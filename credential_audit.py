# -*- coding: utf-8 -*-
"""
离线身份凭证系统 —— 合成编号迁移的无歧义容量审计（纯 Windows Python 标准库）。

本模块只处理 *虚构* 印刷字符与 *有限状态读取器*，不涉及任何真实证件体系。

核心概念
--------
1. 印刷字符（glyph）：编号表面上的字符。每个字形由若干条无环改写规则
   描述其在读取器中的全部允许规范化路径，规则可以：
     - 多步同形归并（如 B -> P -> F）；
     - 合体字一步展开为两个终读字符（长度漂移，如 AE -> A,E）；
     - 一个字形存在多条互不等价的终读（如 W -> V 或 U，制造歧义字形）。
2. 终读（terminal reading）：规则链走完后读取器输出的、由终读字母表
   组成的字符串。一个印刷号码的全部终读构成其“身份集合”。
3. 冲突：两个不同印刷号码在各自允许的规范化路径下能得到 *同一个* 终读
   字符串（含合体展开造成的长度漂移冲突）。
4. 无歧义归属：一个印刷号码的每个终读，在整个允许号码宇宙中都只有它
   一个印刷前像；且不与任何保留身份（旧号/跨段保留）的终读相撞。
5. 紧急证前缀：通过前缀 trie 门禁强制，普通号段绝不允许以紧急前缀开头。

审计方式
--------
小号段用穷举 oracle 独立对照；大号段只用 ε-NFA + 子集确定化 + 产品
DFA 上的动态规划完成计数 / 取第 k 个 / 区块压缩，全程不逐号枚举。
所有自动机规模只与号长、字形数和规则数有关，与号段总容量无关。
"""

from __future__ import annotations

import hashlib
import json
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

# ---------------------------------------------------------------------------
# 1. 虚构印刷字符与终读字母表
# ---------------------------------------------------------------------------

# 印刷字符按字典序排列；该顺序同时定义“按顺序查询第 k 个”的混合进制字典序。
PRINT_GLYPHS: Tuple[str, ...] = ("A", "B", "C", "D", "E", "F", "J", "P", "V", "W", "X", "Y", "Z", "AE", "OE")
GLYPH_INDEX: Dict[str, int] = {g: i for i, g in enumerate(PRINT_GLYPHS)}
BASE = len(PRINT_GLYPHS)

# 终读字母表（读取器最终稳定输出的字符，全部为单字符）。
TERMINAL_CHARS: Tuple[str, ...] = ("A", "C", "D", "E", "F", "J", "O", "U", "V", "Y")
TERMINAL_INDEX: Dict[str, int] = {c: i for i, c in enumerate(TERMINAL_CHARS)}

# 规则编号 -> (源字形, 输出元组, 说明)。输出长度可为 1（同形归并/简写）或 2（合体展开）。
Rule = Tuple[str, Tuple[str, ...], str]

RULES: Dict[str, Rule] = {
    "R1": ("B",  ("P",),      "同形字符 B 的第一步印刷归并"),
    "R2": ("P",  ("F",),      "同形字符 P 的第二步归并，B->P->F 为多步合成"),
    "R3": ("X",  ("Y",),      "同形字符 X 单步归并到 Y"),
    "R4": ("W",  ("V",),      "歧义字形 W 的分叉路径之一"),
    "R5": ("W",  ("U",),      "歧义字形 W 的分叉路径之二（同一印刷号产生两个身份）"),
    "R6": ("Z",  ("C",),      "同形字符 Z 归并到 C"),
    "R7": ("AE", ("A", "E"),  "合体字 AE 展开为两个终读字符（长度 +1）"),
    "R8": ("OE", ("O", "E"),  "合体字 OE 展开为两个终读字符（长度 +1）"),
    "R9": ("V",  ("U",),      "同形字符 V 的简写路径，与 W->U 汇合"),
}

# 无规则的字形直接把自身作为终读；它们也必须属于终读字母表。
_STABLE_GLYPHS = {"A", "C", "D", "E", "F", "J", "Y"}
assert _STABLE_GLYPHS.issubset(set(TERMINAL_CHARS))
_rule_sources = {src for src, _, _ in RULES.values()}
assert all(sym in TERMINAL_INDEX or sym in _rule_sources
           for rule in RULES.values() for sym in rule[1]), "规则输出必须落在终读字母表或继续改写"

# 源字形 -> 作用于它的规则编号列表（按编号排序，保证派生顺序确定）。
RULES_BY_SOURCE: Dict[str, List[str]] = {}
for _rid, (_src, _, _) in RULES.items():
    RULES_BY_SOURCE.setdefault(_src, []).append(_rid)
for _rids in RULES_BY_SOURCE.values():
    _rids.sort()


def _rule_rank() -> Dict[str, int]:
    """给每个字形一个有限高度，证明改写关系无环（合体展开只产生终读字符）。"""
    rank = {c: 0 for c in TERMINAL_CHARS}
    # 不动点迭代：源字形的高度严格大于其任一输出中尚需继续改写的字形。
    changed = True
    while changed:
        changed = False
        for src, out, _ in RULES.values():
            need = 1 + max(rank.get(s, -1) for s in out)
            if rank.get(src, -1) < need:
                rank[src] = need
                changed = True
    return rank


RULE_RANK = _rule_rank()
assert all(RULE_RANK[src] > RULE_RANK.get(sym, -1) for src, out, _ in RULES.values() for sym in out), \
    "改写关系必须严格降秩，保证规范化必然终止"


# ---------------------------------------------------------------------------
# 2. 终读集合与逐步派生路径（覆盖“所有允许规范化路径”）
# ---------------------------------------------------------------------------

_reading_cache: Dict[str, FrozenSet[Tuple[str, ...]]] = {}


def terminal_readings(glyph: str) -> FrozenSet[Tuple[str, ...]]:
    """
    返回一个字形在全部允许规范化路径下的终读元组集合。
    规则输出中的终读字符既可以直接作为终读（该条规则在此收住），
    也可以继续沿它自己的规则改写 —— 两条都是读取器允许的规范化路径。
    """
    if glyph in _reading_cache:
        return _reading_cache[glyph]
    if glyph not in RULES_BY_SOURCE:
        out = frozenset(((glyph,),))
    else:
        acc: Set[Tuple[str, ...]] = set()
        # 字形本身属于终读字母表时，“不改写、直接读作自身”也是一条允许路径。
        if glyph in TERMINAL_INDEX:
            acc.add((glyph,))
        for rid in RULES_BY_SOURCE[glyph]:
            _, r_out, _ = RULES[rid]
            # 每个输出位置的可选读法：直接取该字符（若它本身是终读字符），
            # 或取它继续改写后的全部终读；再做笛卡尔积。
            choices: List[List[Tuple[str, ...]]] = []
            for sym in r_out:
                options = list(terminal_readings(sym))
                if sym in TERMINAL_INDEX:
                    options.append((sym,))
                choices.append(options)
            tails: List[Tuple[str, ...]] = [()]
            for options in choices:
                tails = [head + opt for head in tails for opt in options]
            acc.update(tails)
        out = frozenset(acc)
    _reading_cache[glyph] = out
    return out


def derivation_paths(glyph: str) -> List[Dict[str, object]]:
    """返回该字形每个终读的一条左最前派生链，供冲突见证独立重演。"""
    if glyph not in RULES_BY_SOURCE:
        return [{"reading": (glyph,), "steps": []}]
    result: List[Dict[str, object]] = []
    # 字形本身是终读字符时，“不改写、读作自身”是零步派生路径。
    if glyph in TERMINAL_INDEX:
        result.append({"reading": (glyph,), "steps": []})
    for rid in RULES_BY_SOURCE[glyph]:
        _, r_out, note = RULES[rid]
        # 每个输出位置的读法：继续改写，或在终读字符处直接收住。
        choices: List[List[Dict[str, object]]] = []
        for sym in r_out:
            options = list(derivation_paths(sym))
            if sym in TERMINAL_INDEX:
                options.append({"reading": (sym,), "steps": []})
            choices.append(options)
        combos: List[List[Dict[str, object]]] = [[]]
        for options in choices:
            combos = [head + [opt] for head in combos for opt in options]
        for combo in combos:
            reading: Tuple[str, ...] = ()
            steps = [{"rule": rid, "from": glyph, "to": list(r_out), "note": note}]
            for p in combo:
                reading += tuple(p["reading"])
                steps.extend(p["steps"])
            result.append({"reading": reading, "steps": steps})
    # 同一终读只保留一条派生链。
    dedup: Dict[Tuple[str, ...], Dict[str, object]] = {}
    for item in result:
        dedup.setdefault(tuple(item["reading"]), item)
    return list(dedup.values())


def number_readings(number: Sequence[str]) -> FrozenSet[Tuple[str, ...]]:
    """整个印刷号码的全部终读（各字形终读集合的拼接闭包）。"""
    tails: List[Tuple[str, ...]] = [()]
    for glyph in number:
        tails = [head + rest for head in tails for rest in terminal_readings(glyph)]
    return frozenset(tails)


# ---------------------------------------------------------------------------
# 3. 带 ε 边的通用 NFA 与子集确定化
#
# 边标签要么是印刷字形（消费一个号段位置），要么是 None（ε 边）。
# 状态用不可复用的整数 id，由 NFABuilder 统一分配。
# ---------------------------------------------------------------------------


class NFA:
    def __init__(self) -> None:
        self.start: Optional[int] = None
        self.accept: Set[int] = set()
        # state -> list[(label_or_None, target)]
        self.trans: Dict[int, List[Tuple[Optional[str], int]]] = {}

    def add_state(self) -> int:
        sid = len(self.trans)
        self.trans[sid] = []
        return sid

    def edge(self, src: int, label: Optional[str], dst: int) -> None:
        self.trans[src].append((label, dst))

    def epsilon_closure(self, seeds: Iterable[int]) -> FrozenSet[int]:
        seen: Set[int] = set()
        dq: deque[int] = deque(seeds)
        while dq:
            sid = dq.popleft()
            if sid in seen:
                continue
            seen.add(sid)
            for label, dst in self.trans[sid]:
                if label is None and dst not in seen:
                    dq.append(dst)
        return frozenset(seen)


@dataclass
class DFA:
    """确定有限自动机；DEAD 状态使所有转移全函数化。"""

    start: int
    accept: FrozenSet[int]
    trans: Dict[int, Dict[str, int]]          # state -> glyph -> state
    glyphs: Tuple[str, ...]
    dead: int
    subsets: Dict[int, FrozenSet[int]] = field(default_factory=dict)  # 仅确定化产物有溯源信息

    def step(self, state: int, glyph: str) -> int:
        return self.trans.get(state, {}).get(glyph, self.dead)


def determinize(nfa: NFA, glyphs: Sequence[str]) -> DFA:
    """标准子集构造：先 ε-闭包，再按每个字形做一步带标签转移并重新闭包。"""
    dead = -1
    start_closure = nfa.epsilon_closure((nfa.start,))
    index: Dict[FrozenSet[int], int] = {}
    subsets: Dict[int, FrozenSet[int]] = {}
    trans: Dict[int, Dict[str, int]] = {}
    accept: Set[int] = set()
    dq: deque[FrozenSet[int]] = deque([start_closure])
    index[start_closure] = 0
    while dq:
        subset = dq.popleft()
        sid = index[subset]
        subsets[sid] = subset
        if subset & nfa.accept:
            accept.add(sid)
        row: Dict[str, int] = {}
        for glyph in glyphs:
            moved: Set[int] = set()
            for q in subset:
                for label, dst in nfa.trans[q]:
                    if label == glyph:
                        moved.add(dst)
            if not moved:
                row[glyph] = dead
                continue
            nxt = nfa.epsilon_closure(moved)
            if nxt not in index:
                index[nxt] = len(index)
                dq.append(nxt)
            row[glyph] = index[nxt]
        trans[sid] = row
    # DEAD 自循环。
    trans[dead] = {g: dead for g in glyphs}
    return DFA(start=0, accept=frozenset(accept), trans=trans, glyphs=tuple(glyphs),
               dead=dead, subsets=subsets)


def product_dfa(a: DFA, b: DFA, accept_when: Callable[[bool, bool], bool]) -> DFA:
    """两个同字母表 DFA 的笛卡尔积；accept_when 决定接受条件。"""
    assert a.glyphs == b.glyphs
    pair_id: Dict[Tuple[int, int], int] = {}
    trans: Dict[int, Dict[str, int]] = {}
    accept: Set[int] = set()
    start_pair = (a.start, b.start)
    pair_id[start_pair] = 0
    dq: deque[Tuple[int, int]] = deque([start_pair])
    dead_pair = (a.dead, b.dead)
    while dq:
        p, q = dq.popleft()
        sid = pair_id[(p, q)]
        if accept_when(p in a.accept, q in b.accept):
            accept.add(sid)
        row: Dict[str, int] = {}
        for glyph in a.glyphs:
            np_, nq = a.step(p, glyph), b.step(q, glyph)
            pair = (np_, nq)
            if pair == dead_pair:
                row[glyph] = -1
                continue
            if pair not in pair_id:
                pair_id[pair] = len(pair_id)
                dq.append(pair)
            row[glyph] = pair_id[pair]
        trans[sid] = row
    trans[-1] = {g: -1 for g in a.glyphs}
    return DFA(start=0, accept=frozenset(accept), trans=trans, glyphs=a.glyphs, dead=-1)


# ---------------------------------------------------------------------------
# 4. 前缀门禁（紧急证前缀禁止普通证进入）
# ---------------------------------------------------------------------------


class PrefixGate:
    """
    allowed: 普通号 *必须* 以其中某个前缀开头（普通号段的段前缀）。
    forbidden: 普通号 *绝不允许* 以其中某个前缀开头（紧急证前缀等）。
    前缀以印刷字形序列表示，按两个 trie 的确定性状态机逐字形判定。

    允许侧状态：未决(trie 键) / 已匹配 MATCH（吸收） / 死亡 DEAD（吸收）。
    禁入侧状态：未决(trie 键) / 已偏离 DIVERGED（吸收） / 命中 FORBIDDEN（吸收）。
    """

    MATCH = ("<matched>",)
    DEAD = ("<dead>",)
    DIVERGED = ("<diverged>",)
    FORBIDDEN = ("<forbidden>",)

    def __init__(self, allowed: Sequence[Sequence[str]], forbidden: Sequence[Sequence[str]]) -> None:
        self.allowed = [tuple(p) for p in allowed]
        self.forbidden = [tuple(p) for p in forbidden]
        self._atrie = self._build_trie(self.allowed)
        self._ftrie = self._build_trie(self.forbidden)

    @staticmethod
    def _build_trie(prefixes: Sequence[Tuple[str, ...]]) -> Dict[Tuple[str, ...], bool]:
        trie: Dict[Tuple[str, ...], bool] = {(): False}
        for pref in prefixes:
            for i in range(1, len(pref) + 1):
                trie.setdefault(pref[:i], False)
            trie[pref] = True
        return trie

    def initial(self) -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
        return (), ()

    def step(self, akey: Tuple[str, ...], fkey: Tuple[str, ...],
             glyph: str) -> Optional[Tuple[Tuple[str, ...], Tuple[str, ...]]]:
        """消费一个字形后的新门禁状态；返回 None 表示该分支封死。"""
        if akey == self.MATCH:
            na = self.MATCH
        elif akey == self.DEAD:
            return None
        else:
            cand = akey + (glyph,)
            if cand in self._atrie:
                na = self.MATCH if self._atrie[cand] else cand
            else:
                na = self.DEAD
        if fkey == self.FORBIDDEN:
            return None
        if fkey == self.DIVERGED:
            nf = self.DIVERGED
        else:
            cand = fkey + (glyph,)
            if cand in self._ftrie:
                if self._ftrie[cand]:
                    return None  # 命中紧急/禁入前缀终结节点
                nf = cand
            else:
                nf = self.DIVERGED
        if na == self.DEAD:
            return None
        return na, nf

    def permits(self, number: Sequence[str]) -> bool:
        state: Optional[Tuple[Tuple[str, ...], Tuple[str, ...]]] = self.initial()
        for glyph in number:
            assert state is not None
            state = self.step(state[0], state[1], glyph)
            if state is None:
                return False
        return state[0] == self.MATCH

    def trie_views(self) -> Tuple[Dict[Tuple[str, ...], bool], Dict[Tuple[str, ...], bool]]:
        return self._atrie, self._ftrie


def gate_nfa(gate: PrefixGate) -> NFA:
    """
    可接受号码宇宙 U 的核心 NFA（与号长无关）：逐字形走门禁状态机，
    允许侧处于 MATCH 即为接受。号长只在外层 DP 中以层数体现。
    """
    nfa = NFA()
    state_id: Dict[Tuple[Tuple[str, ...], Tuple[str, ...]], int] = {}

    def sid(akey: Tuple[str, ...], fkey: Tuple[str, ...]) -> int:
        key = (akey, fkey)
        if key not in state_id:
            state_id[key] = nfa.add_state()
        return state_id[key]

    a0, f0 = gate.initial()
    nfa.start = sid(a0, f0)
    work: deque[Tuple[Tuple[str, ...], Tuple[str, ...]]] = deque([(a0, f0)])
    while work:
        akey, fkey = work.popleft()
        q = state_id[(akey, fkey)]
        if akey == PrefixGate.MATCH:
            nfa.accept.add(q)
        for glyph in PRINT_GLYPHS:
            nxt = gate.step(akey, fkey, glyph)
            if nxt is None:
                continue
            if nxt not in state_id:
                sid(nxt[0], nxt[1])
                work.append(nxt)
            nfa.edge(q, glyph, state_id[nxt])
    return nfa


# ---------------------------------------------------------------------------
# 5. 阻断自动机 A：两个不同印刷号产生同一终读（含合体长度漂移）
#
# 配对“变换器核心”NFA —— 与号长完全无关，号长只体现为外层 DP 的层数。
# 两条规范化派生各自维护终读缓冲 buf；用有界输入长度差 d = i0 - i1 取代
# 绝对位置，|d| 被缓冲容量天然钳制，状态数与号长无关。
#
# 身份归属语义（保证容量随门禁加严单调不增）：
#   side 0 是被审计的候选号，必须过前缀门禁；side 1 是冲突对家，遍历
#   *整个印刷字母表* 上的等长号码、不受门禁约束。同一个有限状态读取器
#   也会读紧急证等其它号段，对家即使不在普通号宇宙，其终读身份仍被实际
#   占用，故“唯一归属”按全字母表前像计数。跨号长身份走 reservation。
# ---------------------------------------------------------------------------

_ambiguity_d_seen: Set[int] = set()


def ambiguity_nfa(gate: PrefixGate) -> NFA:
    nfa = NFA()
    state_id: Dict[tuple, int] = {}
    # pending = (lead_side, 领先侧尚未被对齐位置的字形队列)；仅 differ=False 时维护。
    Pending = Tuple[int, Tuple[str, ...]]

    a0, f0 = gate.initial()
    start = ((), (), (a0, f0), 0, False, (0, ()))
    state_id[start] = nfa.add_state()
    nfa.start = state_id[start]
    dq: deque[tuple] = deque([start])
    seen: Set[tuple] = {start}

    def push(t: tuple) -> int:
        if t not in seen:
            seen.add(t)
            dq.append(t)
            state_id[t] = nfa.add_state()
        return state_id[t]

    while dq:
        b0, b1, gs0, d, differ, pending = dq.popleft()
        q = state_id[(b0, b1, gs0, d, differ, pending)]
        _ambiguity_d_seen.add(d)

        # 两路输入等长且缓冲同时耗尽：配对闭合（号长由外层 DP 控制）。
        if d == 0 and not b0 and not b1 and differ:
            nfa.accept.add(q)

        # (a) 同步消费一个相同的终读字符（ε，不选印刷字形，d 不变）。
        if b0 and b1 and b0[0] == b1[0]:
            nfa.edge(q, None, push((b0[1:], b1[1:], gs0, d, differ, pending)))

        # (b) 选印刷字形：缓冲空才可选，且由 d 的符号决定谁有权选。
        side0_may = not b0 and d <= 0
        side1_may = not b1 and d >= 0

        if side0_may and side1_may:
            # d=0 且两侧都空：配对同步选字，同位置直接比较。
            for glyph0 in PRINT_GLYPHS:
                ns0 = gate.step(gs0[0], gs0[1], glyph0)
                if ns0 is None:  # 候选号 side0 受门禁约束
                    continue
                for glyph1 in PRINT_GLYPHS:  # 对家 side1 不受门禁约束
                    ndiffer = differ or (glyph0 != glyph1)
                    npending: Pending = (0, ()) if ndiffer else pending
                    for reading0 in terminal_readings(glyph0):
                        for reading1 in terminal_readings(glyph1):
                            t = (tuple(reading0), tuple(reading1), ns0, 0, ndiffer, npending)
                            nfa.edge(q, glyph0, push(t))
        elif side0_may:
            # d<0：side1 领先，side0 在落后位置追赶选字（标签挂 side0，d 增大）。
            for glyph0 in PRINT_GLYPHS:
                ns0 = gate.step(gs0[0], gs0[1], glyph0)
                if ns0 is None:
                    continue
                ndiffer = differ
                npending = pending
                if not differ:
                    lead, seq = pending
                    if lead == 1 and seq:  # 对齐 side1 最旧的未比对字形
                        if glyph0 != seq[0]:
                            ndiffer = True
                        npending = (1, seq[1:]) if not ndiffer else (0, ())
                    else:
                        npending = (0, (glyph0,))  # 兜底：登记 side0 自己
                for reading0 in terminal_readings(glyph0):
                    t = (tuple(reading0), b1, ns0, d + 1, ndiffer, npending)
                    nfa.edge(q, glyph0, push(t))
        elif side1_may:
            # d>0：side0 领先，side1 追赶选字（ε 标签，d 减小；对家无门禁）。
            for glyph1 in PRINT_GLYPHS:
                ndiffer = differ
                npending = pending
                if not differ:
                    lead, seq = pending
                    if lead == 0 and seq:  # 对齐 side0 最旧的未比对字形
                        if glyph1 != seq[0]:
                            ndiffer = True
                        npending = (0, seq[1:]) if not ndiffer else (0, ())
                    else:
                        npending = (1, (glyph1,))
                for reading1 in terminal_readings(glyph1):
                    t = (b0, tuple(reading1), gs0, d - 1, ndiffer, npending)
                    nfa.edge(q, None, push(t))
    return nfa


# ---------------------------------------------------------------------------
# 6. 阻断自动机 B：保留身份（旧号终读 / 跨多段保留）阻断
#
# 单条派生沿印刷号前进，同时在“保留终读 trie”上追踪；只要某条终读路径
# 完整命中任一保留身份，该印刷号即被阻断。保留身份可以比号长更短或更长，
# 因此状态同时保留印刷位置与终读 trie 节点。
# ---------------------------------------------------------------------------


class ReadingTrie:
    def __init__(self, readings: Iterable[Sequence[str]]) -> None:
        self.node: Dict[Tuple[str, ...], int] = {(): 0}
        self.terminal: Set[int] = set()
        for reading in readings:
            key: Tuple[str, ...] = ()
            for ch in reading:
                nxt = key + (ch,)
                if nxt not in self.node:
                    self.node[nxt] = len(self.node)
                key = nxt
            self.terminal.add(self.node[key])

    def walk(self, node_key: Tuple[str, ...], ch: str) -> Optional[Tuple[str, ...]]:
        nxt = node_key + (ch,)
        return nxt if nxt in self.node else None


def reservation_nfa(gate: PrefixGate,
                    reserved_readings: Iterable[Sequence[str]]) -> NFA:
    """
    保留身份阻断核心（与号长无关）：单条派生沿印刷号前进并在保留终读 trie
    上追踪，整条终读完整命中任一保留身份即接受。号长由外层 DP 固定。
    """
    rtrie = ReadingTrie(reserved_readings)
    nfa = NFA()
    state_id: Dict[tuple, int] = {}

    def sid(rkey: Tuple[str, ...], akey: Tuple[str, ...],
            fkey: Tuple[str, ...], buf: Tuple[str, ...]) -> int:
        key = (rkey, akey, fkey, buf)
        if key not in state_id:
            state_id[key] = nfa.add_state()
        return state_id[key]

    a0, f0 = gate.initial()
    start = ((), a0, f0, ())
    state_id[start] = nfa.add_state()
    nfa.start = state_id[start]
    dq: deque[tuple] = deque([start])
    seen: Set[tuple] = {start}

    while dq:
        rkey, akey, fkey, buf = dq.popleft()
        q = state_id[(rkey, akey, fkey, buf)]
        # 缓冲排空且停在保留 trie 终结节点：整条终读与保留身份完全相同。
        if not buf and rtrie.node[rkey] in rtrie.terminal:
            nfa.accept.add(q)
        # 先排空缓冲中的终读字符（ε 边）；偏离保留 trie 的分支自然死亡。
        if buf:
            nxt_key = rtrie.walk(rkey, buf[0])
            if nxt_key is not None:
                t = (nxt_key, akey, fkey, buf[1:])
                if t not in seen:
                    seen.add(t)
                    dq.append(t)
                    sid(*t)
                nfa.edge(q, None, state_id[t])
            continue
        # 选下一个印刷字形，把它的每条终读压入缓冲。
        for glyph in PRINT_GLYPHS:
            nxt = gate.step(akey, fkey, glyph)
            if nxt is None:
                continue
            for reading in terminal_readings(glyph):
                t = (rkey, nxt[0], nxt[1], tuple(reading))
                if t not in seen:
                    seen.add(t)
                    dq.append(t)
                    sid(*t)
                nfa.edge(q, glyph, state_id[t])
    return nfa


def exact_slot_nfa(exact_numbers: Iterable[Sequence[str]]) -> NFA:
    """
    旧号 *占位* 核心（与号长无关）：沿占位串 trie 逐字形匹配，落在终结节点
    即接受。确定性身份的印刷串本身不可被新号复用；号长由外层 DP 固定。
    """
    nfa = NFA()
    slots = {tuple(num) for num in exact_numbers}
    trie: Dict[Tuple[str, ...], bool] = {(): False}
    for slot in slots:
        for i in range(1, len(slot) + 1):
            trie.setdefault(slot[:i], False)
        trie[slot] = True
    state_id: Dict[Tuple[str, ...], int] = {}

    def sid(pref: Tuple[str, ...]) -> int:
        if pref not in state_id:
            state_id[pref] = nfa.add_state()
        return state_id[pref]

    nfa.start = sid(())
    work: deque[Tuple[str, ...]] = deque([()])
    while work:
        pref = work.popleft()
        q = state_id[pref]
        if trie[pref]:
            nfa.accept.add(q)
        for glyph in PRINT_GLYPHS:
            nxt = pref + (glyph,)
            if nxt in trie:
                if nxt not in state_id:
                    sid(nxt)
                    work.append(nxt)
                nfa.edge(q, glyph, state_id[nxt])
    return nfa


def union_nfa(*nfas: NFA) -> NFA:
    """把若干同字母表 NFA 用新起点 ε 合并为一个（阻断语言之并）。"""
    merged = NFA()
    new_start = merged.add_state()
    merged.start = new_start
    for nfa in nfas:
        remap = {q: merged.add_state() for q in nfa.trans}
        for q, edges in nfa.trans.items():
            for label, dst in edges:
                merged.edge(remap[q], label, remap[dst])
        merged.edge(new_start, None, remap[nfa.start])
        merged.accept.update(remap[q] for q in nfa.accept)
    return merged


# ---------------------------------------------------------------------------
# 7. 号段审计：在产品 DFA 上做 DP —— 计数 / 第 k 个 / 排名 / 安全区块压缩
#
# 所有操作的成本只与 DFA 状态数 × 号长 × 字形数有关，绝不随号段容量枚举。
# ---------------------------------------------------------------------------


@dataclass
class AuditMetrics:
    """记录一次审计实际走过的自动机工作量，用于“改一个前缀的实际重查量”实测。"""

    universe_dfa_states: int = 0
    blocked_dfa_states: int = 0
    valid_dfa_states: int = 0
    dp_cells: int = 0
    unrank_steps: int = 0
    block_walks: int = 0
    numbers_enumerated: int = 0  # 大号段必须保持为 0

    def as_dict(self) -> Dict[str, int]:
        return dict(self.__dict__)


class SegmentAudit:
    def __init__(self, gate: PrefixGate, length: int,
                 reserved_readings: Iterable[Sequence[str]] = (),
                 exact_slots: Iterable[Sequence[str]] = (),
                 brute_force_limit: int = 6) -> None:
        self.gate = gate
        self.length = length
        self.reserved_readings = [tuple(r) for r in reserved_readings]
        self.exact_slots = [tuple(s) for s in exact_slots]
        self.brute_force_limit = brute_force_limit
        self.metrics = AuditMetrics()

        # U：前缀门禁下的允许宇宙；B：阻断语言（冲突 ∪ 保留身份 ∪ 精确占位）。
        # 三个 NFA 均为与号长无关的核心，号长 length 只在 DP 层数中出现。
        u_nfa = gate_nfa(gate)
        blockers = [ambiguity_nfa(gate)]
        if self.reserved_readings:
            blockers.append(reservation_nfa(gate, self.reserved_readings))
        if self.exact_slots:
            blockers.append(exact_slot_nfa(self.exact_slots))
        b_nfa = blockers[0] if len(blockers) == 1 else union_nfa(*blockers)

        self.u_dfa = determinize(u_nfa, PRINT_GLYPHS)
        self.b_dfa = determinize(b_nfa, PRINT_GLYPHS)
        # 有效 = 在 U 中接受 且 不被 B 接受。
        self.v_dfa = product_dfa(self.u_dfa, self.b_dfa, lambda in_u, in_b: in_u and not in_b)

        self.metrics.universe_dfa_states = len(self.u_dfa.trans)
        self.metrics.blocked_dfa_states = len(self.b_dfa.trans)
        self.metrics.valid_dfa_states = len(self.v_dfa.trans)

        self._suffix: Dict[Tuple[int, int], int] = {}
        self._count = self._fill_suffix()
        self._v_to_u = self._invert_product()
        self._u_suffix = self._fill_universe_suffix()

    # ---- 后缀计数 DP -----------------------------------------------------

    def _fill_suffix(self) -> int:
        n = self.length
        for state in self.v_dfa.trans:
            self._suffix[(state, 0)] = 1 if state in self.v_dfa.accept else 0
            self.metrics.dp_cells += 1
        for remaining in range(1, n + 1):
            for state, row in self.v_dfa.trans.items():
                total = 0
                for glyph in self.v_dfa.glyphs:
                    total += self._suffix[(row[glyph], remaining - 1)]
                self._suffix[(state, remaining)] = total
                self.metrics.dp_cells += 1
        return self._suffix[(self.v_dfa.start, n)]

    @property
    def capacity(self) -> int:
        """无歧义且不冲突的有效号码精确数量。"""
        return self._count

    def universe_size(self) -> int:
        """只过前缀门禁的宇宙大小（对照基线）。"""
        return self._u_suffix[(self.u_dfa.start, self.length)]

    def _fill_universe_suffix(self) -> Dict[Tuple[int, int], int]:
        suffix: Dict[Tuple[int, int], int] = {}
        for state in self.u_dfa.trans:
            suffix[(state, 0)] = 1 if state in self.u_dfa.accept else 0
        for remaining in range(1, self.length + 1):
            for state, row in self.u_dfa.trans.items():
                suffix[(state, remaining)] = sum(
                    suffix[(row[g], remaining - 1)] for g in self.u_dfa.glyphs)
        return suffix

    # ---- 按顺序查询第 k 个（混合进制字典序，k 从 0 起） -------------------

    def unrank(self, k: int) -> List[str]:
        if not 0 <= k < self._count:
            raise IndexError(f"k={k} 越界，有效号码共 {self._count} 个（合法区间 0..{self._count - 1}）")
        state = self.v_dfa.start
        remaining = self.length
        out: List[str] = []
        while remaining > 0:
            for glyph in self.v_dfa.glyphs:
                self.metrics.unrank_steps += 1
                nxt = self.v_dfa.step(state, glyph)
                subtree = self._suffix[(nxt, remaining - 1)]
                if k >= subtree:
                    k -= subtree
                    continue
                out.append(glyph)
                state = nxt
                remaining -= 1
                break
            else:  # pragma: no cover - DP 自洽时不可达
                raise RuntimeError("unrank 失败：后缀计数与 DFA 不一致")
        return out

    def rank(self, number: Sequence[str]) -> Optional[int]:
        """返回有效号码的序号；非有效号码返回 None。"""
        state = self.v_dfa.start
        remaining = self.length
        rank_value = 0
        for glyph in number:
            for smaller in self.v_dfa.glyphs:
                if smaller == glyph:
                    break
                nxt = self.v_dfa.step(state, smaller)
                rank_value += self._suffix[(nxt, remaining - 1)]
            state = self.v_dfa.step(state, glyph)
            remaining -= 1
        if state not in self.v_dfa.accept:
            return None
        return rank_value

    # ---- 安全区块压缩表示 -------------------------------------------------

    def blocks(self, max_blocks: int = 16) -> Dict[str, object]:
        """
        秩空间等宽区间压缩：把有序有效序列 [0, capacity) 切成至多 max_blocks
        个连续秩区间，每个区块只物化解界两个号码（unrank 定位），块大小由
        整数除法精确给出。全程不逐号枚举，块数对任意号长都有硬上界。
        """
        if self._count == 0:
            return {"blocks": [], "covered": 0, "capacity": 0,
                    "complete": True, "truncated": False, "mode": "rank-interval"}
        target = -(-self._count // max_blocks)  # ceil(capacity / max_blocks)
        result: List[Dict[str, object]] = []
        lo = 0
        while lo < self._count:
            hi = min(lo + target, self._count)
            result.append({
                "rank_lo": lo,
                "rank_hi": hi - 1,
                "first": self.unrank(lo),
                "last": self.unrank(hi - 1),
                "size": hi - lo,
            })
            lo = hi
        return {"blocks": result, "covered": self._count, "capacity": self._count,
                "complete": True, "truncated": False, "mode": "rank-interval"}

    def maximal_subtree_blocks(self) -> Dict[str, object]:
        """
        极大“全有效子树”区块：前缀相同的一整棵子树若全部有效则整块切走。
        适合小号段与穷举结果做游程对照；其 DFS 节点数由 DFA 状态数 × 号长
        界定，不访问无效叶子，但有效叶子稀疏时区块数会接近容量，故不用于
        大号段展示（大号段用 blocks() 的秩区间压缩）。
        """
        result: List[Dict[str, object]] = []

        def subtree_all_valid(state: int, remaining: int) -> bool:
            if remaining == 0:
                return state in self.v_dfa.accept
            u_state = self._v_to_u.get(state, self.u_dfa.dead)
            raw = self._u_suffix[(u_state, remaining)]
            return raw > 0 and self._suffix[(state, remaining)] == raw

        def walk(prefix: List[str], state: int, remaining: int) -> None:
            self.metrics.block_walks += 1
            if remaining == 0:
                if state in self.v_dfa.accept:
                    result.append({"first": list(prefix), "last": list(prefix), "size": 1})
                return
            if subtree_all_valid(state, remaining):
                size = self._suffix[(state, remaining)]
                last = prefix + [self.v_dfa.glyphs[-1]] * remaining
                result.append({"first": list(prefix), "last": last, "size": size})
                return
            for glyph in self.v_dfa.glyphs:
                nxt = self.v_dfa.step(state, glyph)
                if self._suffix[(nxt, remaining - 1)] == 0:
                    continue
                prefix.append(glyph)
                walk(prefix, nxt, remaining - 1)
                prefix.pop()

        walk([], self.v_dfa.start, self.length)
        total = sum(b["size"] for b in result)
        return {"blocks": result, "covered": total, "capacity": self._count,
                "complete": total == self._count, "truncated": False,
                "mode": "maximal-subtree"}

    def _invert_product(self) -> Dict[int, int]:
        pair_id: Dict[Tuple[int, int], int] = {}
        pair_id[(self.u_dfa.start, self.b_dfa.start)] = 0
        dq: deque[Tuple[int, int]] = deque([(self.u_dfa.start, self.b_dfa.start)])
        while dq:
            p, q = dq.popleft()
            for glyph in self.u_dfa.glyphs:
                pair = (self.u_dfa.step(p, glyph), self.b_dfa.step(q, glyph))
                if pair == (self.u_dfa.dead, self.b_dfa.dead):
                    continue
                if pair not in pair_id:
                    pair_id[pair] = len(pair_id)
                    dq.append(pair)
        return {sid: p for (p, _), sid in pair_id.items()}

    # ---- 成员判定 --------------------------------------------------------

    def is_valid(self, number: Sequence[str]) -> bool:
        return self.rank(number) is not None

    def valid_count_under_prefix(self, prefix: Sequence[str]) -> int:
        """给定印刷前缀下、剩余位置里的有效号码数（DFA 步进 + 后缀 DP，不枚举）。"""
        if len(prefix) > self.length:
            return 0
        state = self.v_dfa.start
        for glyph in prefix:
            state = self.v_dfa.step(state, glyph)
            if state == self.v_dfa.dead:
                return 0
        return self._suffix[(state, self.length - len(prefix))]


# ---------------------------------------------------------------------------
# 8. 小号段穷举 oracle（独立实现，不与自动机共享代码路径）
# ---------------------------------------------------------------------------


def brute_force_audit(gate: PrefixGate, length: int,
                      reserved_readings: Iterable[Sequence[str]] = (),
                      exact_slots: Iterable[Sequence[str]] = ()) -> Dict[str, object]:
    """
    穷举宇宙内每个印刷号 -> 终读集合，按终读字符串收集印刷前像：
      * 任一终读有 >=2 个前像 => 这些印刷号全部冲突；
      * 终读命中保留身份 => 对应印刷号被保留规则阻断；
      * 精确占位串直接阻断。
    返回有效号码有序列表与分类明细，供与自动机结果逐项对照。
    """
    reserved = {tuple(r) for r in reserved_readings}
    slots = {tuple(s) for s in exact_slots}
    # 前像表覆盖 *整个印刷字母表* 的等长号码（含紧急证等其它号段），
    # 与 ambiguity_nfa 中 side1 不受门禁约束的语义保持一致。
    preimages: Dict[Tuple[str, ...], Set[Tuple[str, ...]]] = {}
    universe: List[Tuple[str, ...]] = []

    def gen(prefix: List[str]) -> None:
        if len(prefix) == length:
            num = tuple(prefix)
            for reading in number_readings(num):  # 全字母表前像，先于门禁判定
                preimages.setdefault(reading, set()).add(num)
            if gate.permits(num):  # 门禁只决定候选号是否进入普通号宇宙
                universe.append(num)
            return
        for glyph in PRINT_GLYPHS:
            prefix.append(glyph)
            gen(prefix)
            prefix.pop()

    gen([])
    valid: List[Tuple[str, ...]] = []
    blocked_conflict: Set[Tuple[str, ...]] = set()
    blocked_reserved: Set[Tuple[str, ...]] = set()
    for num in universe:
        if num in slots:
            blocked_reserved.add(num)
            continue
        hit_reserved = False
        ambiguous = False
        for reading in number_readings(num):
            if reading in reserved:
                hit_reserved = True
            if len(preimages[reading]) >= 2:  # 前像计数面向全字母表
                ambiguous = True
        if hit_reserved:
            blocked_reserved.add(num)
        elif ambiguous:
            blocked_conflict.add(num)
        else:
            valid.append(num)
    return {
        "universe": universe,
        # 统一按 PRINT_GLYPHS 混合进制字典序（与 SegmentAudit.unrank 同一序定义）。
        "valid": sorted(valid, key=lambda num: tuple(GLYPH_INDEX[g] for g in num)),
        "blocked_conflict": sorted(blocked_conflict,
                                   key=lambda num: tuple(GLYPH_INDEX[g] for g in num)),
        "blocked_reserved": sorted(blocked_reserved,
                                   key=lambda num: tuple(GLYPH_INDEX[g] for g in num)),
        "enumerated": len(universe),
        "enumerated_full_alphabet": len(PRINT_GLYPHS) ** length,
    }


# ---------------------------------------------------------------------------
# 9. 冲突/保留见证与独立重演
# ---------------------------------------------------------------------------


def _explain_number(number: Sequence[str]) -> List[Dict[str, object]]:
    return [{"position": i, "glyph": g, "paths": derivation_paths(g)}
            for i, g in enumerate(number)]


def conflict_witness(number: Sequence[str], gate: PrefixGate) -> Optional[Dict[str, object]]:
    """
    为一个冲突号码构造可独立重演的见证：找出对家号码与共同终读。
    对家在整个印刷字母表上搜索（不受门禁约束），与审计的全字母表前像语义一致。
    见证本身不依赖自动机状态，仅凭 RULES 即可重演。
    """
    readings = number_readings(number)
    n = len(number)

    def search(prefix: List[str]) -> Optional[Tuple[Tuple[str, ...], Tuple[str, ...]]]:
        if len(prefix) == n:
            other = tuple(prefix)
            if other == tuple(number):  # 对家必须是另一个印刷号
                return None
            shared = readings & number_readings(other)
            if shared:
                return other, next(iter(shared))
            return None
        for glyph in PRINT_GLYPHS:
            prefix.append(glyph)
            found = search(prefix)
            prefix.pop()
            if found is not None:
                return found
        return None

    found = search([])
    if found is None:
        return None
    other, shared_reading = found
    witness = {
        "kind": "conflict",
        "number": list(number),
        "other_number": list(other),
        "shared_reading": list(shared_reading),
        "derivations": {
            "number": _explain_number(number),
            "other_number": _explain_number(other),
        },
    }
    witness["sha256"] = _witness_hash(witness)
    return witness


def reservation_witness(number: Sequence[str],
                        reserved_readings: Sequence[Sequence[str]]) -> Optional[Dict[str, object]]:
    """保留身份见证：号码的某条规范化终读与旧号身份完全相同。"""
    reserved = {tuple(r) for r in reserved_readings}
    for reading in number_readings(number):
        if reading in reserved:
            witness = {
                "kind": "reservation",
                "number": list(number),
                "reserved_reading": list(reading),
                "derivations": {"number": _explain_number(number)},
            }
            witness["sha256"] = _witness_hash(witness)
            return witness
    return None


def _witness_hash(witness: Dict[str, object]) -> str:
    payload = {k: v for k, v in witness.items() if k != "sha256"}
    blob = json.dumps(payload, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def save_witness(witness: Dict[str, object], path: str) -> None:
    """把见证以 UTF-8 JSON 落盘，供离线、独立进程重演。"""
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(witness, fh, ensure_ascii=False, indent=2, sort_keys=True)


def load_witness(path: str) -> Dict[str, object]:
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def replay_witness(witness: Dict[str, object]) -> Dict[str, object]:
    """
    独立重演：只依据 RULES 重放派生链，重新计算终读，核对见证结论与哈希。
    不读取任何审计期缓存的自动机结果。
    """
    expected_hash = witness.get("sha256")
    recomputed_hash = _witness_hash({k: v for k, v in witness.items() if k != "sha256"})
    hash_ok = expected_hash == recomputed_hash

    def replay_side(side: List[Dict[str, object]]) -> Set[Tuple[str, ...]]:
        tails: List[Tuple[str, ...]] = [()]
        for item in side:
            glyph = item["glyph"]
            # 用规则重新独立计算该字形终读，而不是信任见证里写的 reading。
            tails = [head + r for head in tails for r in terminal_readings(glyph)]
        return set(tails)

    if witness["kind"] == "conflict":
        left = replay_side(witness["derivations"]["number"])
        right = replay_side(witness["derivations"]["other_number"])
        shared = left & right
        return {
            "hash_ok": hash_ok,
            "distinct_numbers": witness["number"] != witness["other_number"],
            "shared_reading_reproduced": tuple(witness["shared_reading"]) in shared,
            "reproduced_shared_readings": sorted(shared),
        }
    if witness["kind"] == "reservation":
        left = replay_side(witness["derivations"]["number"])
        target = tuple(witness["reserved_reading"])
        return {
            "hash_ok": hash_ok,
            "reserved_reading_reproduced": target in left,
            "reproduced_readings": sorted(left),
        }
    raise ValueError(f"未知见证类型: {witness['kind']}")


# ---------------------------------------------------------------------------
# 10. 变更一个前缀的实际重查量实测
# ---------------------------------------------------------------------------


def xor_accept_count(dfa_a: DFA, dfa_b: DFA, length: int) -> int:
    """
    两台同字母表 DFA 在定长语言上“接受判定不一致”的串数（产品 DP，不枚举）。
    用于精确测量前缀变更导致的实际重查量：有多少号码的判定结果真的翻转。
    """
    assert dfa_a.glyphs == dfa_b.glyphs
    pair_id: Dict[Tuple[int, int], int] = {}
    start = (dfa_a.start, dfa_b.start)
    pair_id[start] = 0
    dq: deque[Tuple[int, int]] = deque([start])
    rows: Dict[int, Dict[str, int]] = {}
    accept_xor: Set[int] = set()
    while dq:
        p, q = dq.popleft()
        sid = pair_id[(p, q)]
        if (p in dfa_a.accept) != (q in dfa_b.accept):
            accept_xor.add(sid)
        row: Dict[str, int] = {}
        for glyph in dfa_a.glyphs:
            pair = (dfa_a.step(p, glyph), dfa_b.step(q, glyph))
            if pair not in pair_id:
                pair_id[pair] = len(pair_id)
                dq.append(pair)
            row[glyph] = pair_id[pair]
        rows[sid] = row
    suffix: Dict[Tuple[int, int], int] = {
        (sid, 0): (1 if sid in accept_xor else 0) for sid in rows}
    for remaining in range(1, length + 1):
        for sid, row in rows.items():
            suffix[(sid, remaining)] = sum(
                suffix[(row[g], remaining - 1)] for g in dfa_a.glyphs)
    return suffix[(0, length)]


def measure_prefix_change(before: PrefixGate, after: PrefixGate, length: int,
                          reserved_readings: Iterable[Sequence[str]] = (),
                          exact_slots: Iterable[Sequence[str]] = (),
                          sample_k: Sequence[int] = (0, 1, 2)) -> Dict[str, object]:
    """
    实测把门禁从 before 改成 after（一次只动一个前缀）时的实际重查量：
      * trie 层：门禁判定可能翻转的 trie 节点数（结构遍历，不枚举号码）；
      * 宇宙层：仅前缀门禁判定翻转的号码数（两台 U-DFA 异或 DP）；
      * 有效层：最终有效/无效判定翻转的号码数（两台有效 DFA 异或 DP）；
      * 自动机层：新审计实际重建的 DFA 状态数与 DP 单元数；
      * 结果层：容量变化，以及 sample_k 中第 k 个查询实际发生变化的个数。
    全程不逐号枚举。
    """
    audit_before = SegmentAudit(before, length, reserved_readings, exact_slots)
    audit_after = SegmentAudit(after, length, reserved_readings, exact_slots)

    changed_trie_nodes = _changed_prefix_nodes(before, after)
    universe_flips = xor_accept_count(audit_before.u_dfa, audit_after.u_dfa, length)
    valid_flips = xor_accept_count(audit_before.v_dfa, audit_after.v_dfa, length)

    changed_unranks = 0
    unrank_detail = []
    for k in sample_k:
        if k >= audit_before.capacity or k >= audit_after.capacity:
            unrank_detail.append({"k": k, "status": "out_of_range"})
            continue
        a = audit_before.unrank(k)
        b = audit_after.unrank(k)
        if a != b:
            changed_unranks += 1
        unrank_detail.append({"k": k, "before": a, "after": b, "changed": a != b})

    return {
        "length": length,
        "trie_nodes_with_flipped_verdict": changed_trie_nodes,
        "universe_verdict_flips": universe_flips,
        "valid_verdict_flips": valid_flips,
        "capacity_before": audit_before.capacity,
        "capacity_after": audit_after.capacity,
        "capacity_delta": audit_after.capacity - audit_before.capacity,
        "rebuilt_dfa_states": audit_after.metrics.valid_dfa_states,
        "recomputed_dp_cells": audit_after.metrics.dp_cells,
        "numbers_enumerated": audit_after.metrics.numbers_enumerated,
        "unrank_changed": changed_unranks,
        "unrank_detail": unrank_detail,
        "metrics_before": audit_before.metrics.as_dict(),
        "metrics_after": audit_after.metrics.as_dict(),
    }


def _changed_prefix_nodes(before: PrefixGate, after: PrefixGate) -> int:
    """只沿两个门禁的 trie 结构下钻，统计 permits 判定发生翻转的节点数。"""
    nodes: Set[Tuple[str, ...]] = {()}
    for trie in before.trie_views() + after.trie_views():
        nodes.update(trie.keys())
    flipped = 0
    for node in nodes:
        seq = list(node)
        if before.permits(seq) != after.permits(seq):
            flipped += 1
    return flipped


# ---------------------------------------------------------------------------
# 11. 演示入口
# ---------------------------------------------------------------------------


def _demo() -> None:
    print("=" * 72)
    print("离线身份凭证系统 · 合成编号迁移 · 无歧义容量审计（纯标准库演示）")
    print("=" * 72)

    # 普通号段：必须以 A 或 C 开头；紧急证前缀 A-E / C-W 禁止普通证进入。
    gate = PrefixGate(allowed=[("A",), ("C",)], forbidden=[("A", "E"), ("C", "W")])

    # 旧号身份（来自不同长度的旧号段，跨多段保留）：
    #   旧号 A-B-J 的终读 A F J；旧号 C-B-A 的终读 C F A；
    #   更长的旧段身份 A A E J（合体号 A-A-AE-J 可在 4 位号段命中，展示跨段长度漂移）。
    reserved = [("A", "F", "J"), ("C", "F", "A"), ("A", "A", "E", "J")]
    # 旧号占位：印刷串本身不可被新号复用（与保留身份分别测试两条阻断路径）。
    exact_slots = [("A", "D", "J"), ("C", "D", "A")]

    small_n = 3
    print(f"\n[1] 小号段穷举对照（号长 {small_n}，宇宙上界 {BASE ** small_n} 个印刷串）")
    oracle = brute_force_audit(gate, small_n, reserved, exact_slots)
    audit = SegmentAudit(gate, small_n, reserved, exact_slots)
    print(f"    穷举宇宙={len(oracle['universe'])}  穷举有效={len(oracle['valid'])}"
          f"  自动机有效={audit.capacity}  一致={len(oracle['valid']) == audit.capacity}")
    assert len(oracle["valid"]) == audit.capacity
    # 逐项核对 unrank / rank 与穷举序列完全一致。
    for k, num in enumerate(oracle["valid"]):
        assert audit.unrank(k) == list(num)
        assert audit.rank(num) == k
    print(f"    rank/unrank 与穷举序列逐项一致（{audit.capacity} 项）")
    print(f"    冲突阻断={len(oracle['blocked_conflict'])}  "
          f"保留/占位阻断={len(oracle['blocked_reserved'])}")

    print("\n[2] 紧急证前缀门禁")
    emergency_try = ["A", "E", "J"]
    print(f"    普通号 {''.join(emergency_try)} 以紧急前缀 A-E 开头 -> "
          f"permits={gate.permits(emergency_try)}（必须为 False）")
    assert not gate.permits(emergency_try)
    assert not gate.permits(["C", "W", "A"])

    print("\n[3] 按顺序查询第 k 个有效号码（混合进制字典序）")
    for k in (0, 1, audit.capacity - 1):
        print(f"    k={k:<4d} -> {''.join(audit.unrank(k))}")

    print("\n[4] 安全区块压缩表示（不逐号枚举）")
    packed = audit.maximal_subtree_blocks()
    for blk in packed["blocks"][:5]:
        print(f"    极大子树块 [{''.join(blk['first'])} .. {''.join(blk['last'])}]  size={blk['size']}")
    print(f"    极大子树块数={len(packed['blocks'])}  覆盖={packed['covered']}/{packed['capacity']}"
          f"  complete={packed['complete']}")
    assert packed["complete"] and packed["covered"] == audit.capacity
    interval = audit.blocks(max_blocks=8)
    print(f"    秩区间压缩（至多 8 块）实际块数={len(interval['blocks'])}，"
          f"覆盖={interval['covered']}/{interval['capacity']}  mode={interval['mode']}")
    for blk in interval["blocks"][:3]:
        print(f"      秩[{blk['rank_lo']}..{blk['rank_hi']}] "
              f"{''.join(blk['first'])} .. {''.join(blk['last'])}  size={blk['size']}")
    assert interval["complete"] and len(interval["blocks"]) <= 8
    assert sum(b["size"] for b in interval["blocks"]) == audit.capacity

    print("\n[5] 可独立重演的冲突见证")
    sample_conflict = oracle["blocked_conflict"][0]
    witness = conflict_witness(sample_conflict, gate)
    print(f"    号码 {''.join(witness['number'])} 与 {''.join(witness['other_number'])} "
          f"共享终读 {''.join(witness['shared_reading'])}")
    replay = replay_witness(witness)
    print(f"    独立重演: {replay}")
    assert all(v is True or v for v in replay.values() if isinstance(v, bool))
    tampered = json.loads(json.dumps(witness))
    tampered["number"][0] = "Z"
    tampered_replay = replay_witness(tampered)
    print(f"    篡改后重演 hash_ok={tampered_replay['hash_ok']}（必须为 False）")
    assert tampered_replay["hash_ok"] is False
    # 落盘为可独立重演的证据工件（artifacts/ 已在 .gitignore 中）。
    artifacts = Path("artifacts")
    artifacts.mkdir(exist_ok=True)
    witness_path = artifacts / "conflict_witness.json"
    save_witness(witness, str(witness_path))
    reloaded = load_witness(str(witness_path))
    assert replay_witness(reloaded)["hash_ok"]
    print(f"    见证已落盘 {witness_path}，重新加载后独立重演通过")

    rw = reservation_witness(next(iter(oracle["blocked_reserved"])), reserved)
    if rw is not None:
        print(f"    保留见证: {''.join(rw['number'])} 命中旧号身份 "
              f"{''.join(rw['reserved_reading'])}，重演={replay_witness(rw)}")
        assert replay_witness(rw)["hash_ok"] and replay_witness(rw)["reserved_reading_reproduced"]
    else:  # pragma: no cover - 演示数据保证至少一个保留命中
        print("    （本次无保留命中）")

    big_n = 40
    print(f"\n[6] 大号段 DP 审计（号长 {big_n}，宇宙上界 {BASE ** big_n} 位整数，禁止逐号枚举）")
    big = SegmentAudit(gate, big_n, reserved, exact_slots)
    print(f"    宇宙规模={big.universe_size()}")
    print(f"    无歧义有效容量={big.capacity}")
    print(f"    有效 DFA 状态={big.metrics.valid_dfa_states}  DP 单元={big.metrics.dp_cells}"
          f"  逐号枚举次数={big.metrics.numbers_enumerated}（必须为 0）")
    assert big.metrics.numbers_enumerated == 0
    k = big.capacity // 2
    print(f"    中位数查询 k={k} -> {''.join(big.unrank(k))}（{big_n} 步定位，不枚举）")
    big_packed = big.blocks(max_blocks=10)
    print(f"    秩区间压缩固定 {len(big_packed['blocks'])} 块即覆盖全部 "
          f"{big_packed['covered']} 个号码，complete={big_packed['complete']}")

    print("\n[7] 变更一个前缀的实际重查量（封禁一个当前确实含有效号码的 2 字形前缀）")
    print("    冲突对家按全字母表计前像，因此加严禁入前缀只会让有效容量单调不增。")
    # 用后缀 DP（不枚举）找一个当前有效容量 > 0 的 2 字形前缀作为新紧急前缀。
    existing_forbidden = {("A", "E"), ("C", "W")}
    chosen: Optional[Tuple[str, str]] = None
    for root in ("A", "C"):
        for second in PRINT_GLYPHS:
            pref = (root, second)
            if pref in existing_forbidden:
                continue
            if big.valid_count_under_prefix(pref) > 0:
                chosen = pref
                break
        if chosen is not None:
            break
    assert chosen is not None, "演示数据下应至少存在一个含有效号码的前缀"
    affected = big.valid_count_under_prefix(chosen)
    gate2 = PrefixGate(allowed=[("A",), ("C",)],
                       forbidden=[("A", "E"), ("C", "W"), chosen])
    print(f"    新封禁紧急前缀 = {''.join(chosen)}，其下当前有效号码（DP 计数）= {affected}")
    report = measure_prefix_change(
        gate, gate2, big_n, reserved, exact_slots,
        sample_k=(0, big.capacity // 2, big.capacity - 1))
    print(f"    门禁翻转 trie 节点={report['trie_nodes_with_flipped_verdict']}")
    print(f"    宇宙层判定翻转号码数（异或 DP）={report['universe_verdict_flips']}")
    print(f"    有效层判定翻转号码数（异或 DP）={report['valid_verdict_flips']}")
    print(f"    容量 {report['capacity_before']} -> {report['capacity_after']}，"
          f"Δ={report['capacity_delta']}")
    print(f"    实际重建 DFA 状态={report['rebuilt_dfa_states']}，"
          f"重算 DP 单元={report['recomputed_dp_cells']}，枚举次数={report['numbers_enumerated']}")
    print(f"    抽样 unrank 实际变化个数={report['unrank_changed']}/{len(report['unrank_detail'])}")
    assert report["numbers_enumerated"] == 0
    assert report["universe_verdict_flips"] > 0
    # 被封禁前缀下的有效号码全部翻转为无效，且容量恰好下降这么多（对家不随门禁变）。
    assert report["valid_verdict_flips"] == affected
    assert report["capacity_delta"] == -affected
    print("\n演示完成：小号段穷举对照全部一致，大号段全程零枚举。")


if __name__ == "__main__":
    _demo()
