# -*- coding: utf-8 -*-
"""
无歧义容量审计的独立测试：自动机结果一律与独立实现的穷举 oracle 对照，
不信任被测模块内部的任何中间结论。
"""

import json
import random
import tempfile
import unittest
from pathlib import Path

import credential_audit as ca
from credential_audit import (
    GLYPH_INDEX,
    PRINT_GLYPHS,
    RULES,
    RULES_BY_SOURCE,
    TERMINAL_INDEX,
    SegmentAudit,
    PrefixGate,
    brute_force_audit,
    conflict_witness,
    replay_witness,
    reservation_witness,
    save_witness,
    load_witness,
    measure_prefix_change,
    terminal_readings,
    number_readings,
    xor_accept_count,
)


def independent_readings(glyph, memo=None):
    """测试专用：完全独立地按规则递归实现终读闭包，不调用被测模块的读取函数。"""
    memo = {} if memo is None else memo
    if glyph in memo:
        return memo[glyph]
    if glyph not in RULES_BY_SOURCE:
        memo[glyph] = frozenset({(glyph,)})
        return memo[glyph]
    found = set()
    if glyph in TERMINAL_INDEX:
        found.add((glyph,))
    for rid in RULES_BY_SOURCE[glyph]:
        _, out, _ = RULES[rid]
        tails = [()]
        for sym in out:
            opts = list(independent_readings(sym, memo))
            if sym in TERMINAL_INDEX:
                opts.append((sym,))
            tails = [h + o for h in tails for o in opts]
        found.update(tails)
    memo[glyph] = frozenset(found)
    return memo[glyph]


class GlyphSystemTests(unittest.TestCase):
    def test_reading_matches_independent_recursive_spec(self):
        memo = {}
        for glyph in PRINT_GLYPHS:
            self.assertEqual(terminal_readings(glyph), independent_readings(glyph, memo))
        # 随机号码的整体终读也一致。
        rng = random.Random(7)
        for _ in range(30):
            num = [rng.choice(PRINT_GLYPHS) for _ in range(rng.randint(1, 5))]
            expected = frozenset()
            tails = [()]
            for g in num:
                tails = [h + r for h in tails for r in independent_readings(g, memo)]
            expected = frozenset(tails)
            self.assertEqual(number_readings(num), expected)

    def test_multistep_confusable_chain(self):
        # B -> P -> F：多步同形合成收敛到同一终读。
        self.assertEqual(terminal_readings("B"), frozenset({("F",)}))
        self.assertEqual(terminal_readings("P"), frozenset({("F",)}))
        self.assertEqual(terminal_readings("F"), frozenset({("F",)}))

    def test_ambiguous_glyph_has_two_terminal_paths(self):
        # W 的两条允许规范化路径互不等价。
        self.assertEqual(terminal_readings("W"), frozenset({("V",), ("U",)}))

    def test_ligature_length_drift(self):
        # 合体字一步展开为两个终读字符。
        self.assertEqual(terminal_readings("AE"), frozenset({("A", "E")}))
        self.assertEqual(terminal_readings("OE"), frozenset({("O", "E")}))

    def test_rule_termination_rank_strictly_decreases(self):
        # 无环保证：每条规则输出字符的秩都严格小于源字形。
        for src, out, _ in RULES.values():
            for sym in out:
                self.assertGreater(ca.RULE_RANK[src], ca.RULE_RANK[sym])

    def test_reading_cartesian_product(self):
        # 两个歧义字形相邻 -> 4 条终读路径。
        readings = number_readings(["W", "W"])
        self.assertEqual(len(readings), 4)
        self.assertIn(("V", "U"), readings)


class GateTests(unittest.TestCase):
    def setUp(self):
        self.gate = PrefixGate(
            allowed=[("A",), ("C",)], forbidden=[("A", "E"), ("C", "W")])

    def test_forbidden_emergency_prefix_rejected(self):
        self.assertFalse(self.gate.permits(["A", "E", "J"]))
        self.assertFalse(self.gate.permits(["C", "W"]))

    def test_allowed_but_not_forbidden_accepted(self):
        self.assertTrue(self.gate.permits(["A", "J", "C"]))
        self.assertTrue(self.gate.permits(["C", "A"]))

    def test_non_segment_prefix_rejected(self):
        self.assertFalse(self.gate.permits(["J", "A"]))
        self.assertFalse(self.gate.permits(["B"]))

    def test_match_is_absorbing_after_longer_prefix(self):
        # 允许前缀匹配后继续追加字符不改变准入；禁入前缀只在前段命中。
        self.assertTrue(self.gate.permits(["A", "Z", "Z"]))
        self.assertFalse(self.gate.permits(["A", "E", "Z"]))


class AutomatonVsBruteForce(unittest.TestCase):
    def setUp(self):
        self.gate = PrefixGate(
            allowed=[("A",), ("C",)], forbidden=[("A", "E"), ("C", "W")])
        self.reserved = [("A", "F", "J"), ("C", "F", "A"), ("A", "A", "E", "J")]
        self.slots_by_n = {
            1: [("A",), ("C",)],
            2: [("A", "D"), ("C", "D")],
            3: [("A", "D", "J"), ("C", "D", "A")],
            4: [("A", "D", "J", "J"), ("C", "D", "A", "A")],
        }

    def test_universe_capacity_matches_brute_force(self):
        for n in range(1, 5):
            with self.subTest(n=n):
                oracle = brute_force_audit(self.gate, n, self.reserved, self.slots_by_n[n])
                audit = SegmentAudit(self.gate, n, self.reserved, self.slots_by_n[n])
                self.assertEqual(audit.universe_size(), len(oracle["universe"]))
                self.assertEqual(audit.capacity, len(oracle["valid"]))
                self.assertEqual(
                    audit.capacity,
                    len(oracle["universe"])
                    - len(oracle["blocked_conflict"])
                    - len(oracle["blocked_reserved"]))

    def test_rank_unrank_round_trip_matches_brute_force_order(self):
        for n in range(1, 5):
            with self.subTest(n=n):
                oracle = brute_force_audit(self.gate, n, self.reserved, self.slots_by_n[n])
                audit = SegmentAudit(self.gate, n, self.reserved, self.slots_by_n[n])
                for k, num in enumerate(oracle["valid"]):
                    self.assertEqual(audit.unrank(k), list(num))
                    self.assertEqual(audit.rank(num), k)
                # 被阻断号码必须查无序号。
                for bad in oracle["blocked_conflict"][:5] + oracle["blocked_reserved"][:5]:
                    self.assertIsNone(audit.rank(bad))

    def test_unrank_index_guards(self):
        audit = SegmentAudit(self.gate, 2)
        with self.assertRaises(IndexError):
            audit.unrank(audit.capacity)
        with self.assertRaises(IndexError):
            audit.unrank(-1)

    def test_maximal_subtree_blocks_partition_all_valid_numbers(self):
        for n in range(1, 5):
            with self.subTest(n=n):
                oracle = brute_force_audit(self.gate, n, self.reserved, self.slots_by_n[n])
                audit = SegmentAudit(self.gate, n, self.reserved, self.slots_by_n[n])
                packed = audit.maximal_subtree_blocks()
                self.assertTrue(packed["complete"])
                self.assertEqual(packed["covered"], audit.capacity)
                # 用穷举序列核验每个区块是连续游程且大小正确。
                valid = oracle["valid"]
                cursor = 0
                for blk in packed["blocks"]:
                    lo = audit.rank(blk["first"])
                    hi = audit.rank(blk["last"])
                    self.assertEqual(lo, cursor)
                    self.assertEqual(hi - lo + 1, blk["size"])
                    self.assertEqual(valid[lo: hi + 1][0], tuple(blk["first"]))
                    self.assertEqual(valid[lo: hi + 1][-1], tuple(blk["last"]))
                    cursor = hi + 1
                self.assertEqual(cursor, len(valid))

    def test_rank_interval_blocks_are_bounded_and_complete(self):
        for n in range(1, 5):
            audit = SegmentAudit(self.gate, n, self.reserved, self.slots_by_n[n])
            packed = audit.blocks(max_blocks=7)
            self.assertTrue(packed["complete"])
            self.assertLessEqual(len(packed["blocks"]), 7)
            self.assertEqual(sum(b["size"] for b in packed["blocks"]), audit.capacity)
            # 秩区间无缝拼接。
            expected_lo = 0
            for blk in packed["blocks"]:
                self.assertEqual(blk["rank_lo"], expected_lo)
                self.assertEqual(blk["rank_hi"] - blk["rank_lo"] + 1, blk["size"])
                self.assertEqual(audit.unrank(blk["rank_lo"]), blk["first"])
                self.assertEqual(audit.unrank(blk["rank_hi"]), blk["last"])
                expected_lo = blk["rank_hi"] + 1

    def test_random_gates_against_brute_force(self):
        rng = random.Random(20261204)
        for trial in range(6):
            allowed = rng.sample(PRINT_GLYPHS, k=rng.randint(1, 3))
            forbidden = []
            if rng.random() < 0.8:
                root = rng.choice(allowed)
                forbidden.append((root, rng.choice(PRINT_GLYPHS)))
            gate = PrefixGate(allowed=[(g,) for g in allowed], forbidden=forbidden)
            n = rng.randint(1, 3)
            reserved = []
            if rng.random() < 0.6:
                g = rng.choice(PRINT_GLYPHS)
                reserved.append(next(iter(terminal_readings(g))) + tuple(rng.sample(ca.TERMINAL_CHARS, 1)))
            oracle = brute_force_audit(gate, n, reserved)
            audit = SegmentAudit(gate, n, reserved)
            with self.subTest(trial=trial, gate=(allowed, forbidden), n=n):
                self.assertEqual(audit.capacity, len(oracle["valid"]))
                self.assertEqual(audit.universe_size(), len(oracle["universe"]))
                for k, num in enumerate(oracle["valid"]):
                    self.assertEqual(audit.unrank(k), list(num))


class WitnessTests(unittest.TestCase):
    def setUp(self):
        self.gate = PrefixGate(
            allowed=[("A",), ("C",)], forbidden=[("A", "E"), ("C", "W")])

    def test_conflict_witness_replays_independently(self):
        oracle = brute_force_audit(self.gate, 3)
        self.assertTrue(oracle["blocked_conflict"])
        for num in oracle["blocked_conflict"][:8]:
            witness = conflict_witness(num, self.gate)
            self.assertIsNotNone(witness)
            verdict = replay_witness(witness)
            self.assertTrue(verdict["hash_ok"])
            self.assertTrue(verdict["distinct_numbers"])
            self.assertTrue(verdict["shared_reading_reproduced"])
            # 见证声明的共同终读确实由双方的终读集合产生。
            shared = number_readings(witness["number"]) & number_readings(witness["other_number"])
            self.assertIn(tuple(witness["shared_reading"]), shared)

    def test_tampered_witness_hash_fails(self):
        oracle = brute_force_audit(self.gate, 2)
        witness = conflict_witness(oracle["blocked_conflict"][0], self.gate)
        tampered = json.loads(json.dumps(witness))
        tampered["number"][0] = "Z"
        self.assertFalse(replay_witness(tampered)["hash_ok"])
        # 去掉哈希字段也必须判失败。
        no_hash = {k: v for k, v in witness.items() if k != "sha256"}
        self.assertFalse(replay_witness(no_hash)["hash_ok"])

    def test_witness_survives_json_round_trip(self):
        oracle = brute_force_audit(self.gate, 3)
        witness = conflict_witness(oracle["blocked_conflict"][0], self.gate)
        restored = json.loads(json.dumps(witness, ensure_ascii=False))
        self.assertEqual(restored["sha256"], witness["sha256"])
        verdict = replay_witness(restored)
        self.assertTrue(verdict["hash_ok"])
        self.assertTrue(verdict["shared_reading_reproduced"])

    def test_witness_file_round_trip_replays_in_isolation(self):
        oracle = brute_force_audit(self.gate, 2)
        witness = conflict_witness(oracle["blocked_conflict"][0], self.gate)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "witness.json"
            save_witness(witness, str(path))
            raw = path.read_text(encoding="utf-8")  # 纯文本工件，可离线传输
            self.assertIn("sha256", raw)
            reloaded = load_witness(str(path))
        verdict = replay_witness(reloaded)
        self.assertTrue(verdict["hash_ok"])
        self.assertTrue(verdict["distinct_numbers"])

    def test_reservation_witness_for_cross_segment_identity(self):
        reserved = [("A", "F", "J"), ("A", "A", "E", "J")]
        oracle = brute_force_audit(self.gate, 3, reserved)
        hit = next(iter(oracle["blocked_reserved"]))
        witness = reservation_witness(hit, reserved)
        self.assertIsNotNone(witness)
        verdict = replay_witness(witness)
        self.assertTrue(verdict["hash_ok"])
        self.assertTrue(verdict["reserved_reading_reproduced"])

    def test_valid_number_has_no_conflict_witness(self):
        oracle = brute_force_audit(self.gate, 2)
        self.assertIsNone(conflict_witness(oracle["valid"][0], self.gate))


class LigatureDriftTests(unittest.TestCase):
    def test_ligature_conflict_reaches_longer_terminal_reading(self):
        # A-B-AE 的一条终读是 A,F,A,E（合体展开，3 个印刷位置 -> 4 个终读字符），
        # 必须存在另一个印刷号共享它，且自动机与穷举都判为冲突。
        gate = PrefixGate(allowed=[("A",), ("C",)], forbidden=[("A", "E"), ("C", "W")])
        num = ("A", "B", "AE")
        self.assertIn(("A", "F", "A", "E"), number_readings(num))
        audit = SegmentAudit(gate, 3)
        self.assertIsNone(audit.rank(num))
        witness = conflict_witness(num, gate)
        self.assertIsNotNone(witness)
        self.assertEqual(witness["shared_reading"], ["A", "F", "A", "E"])
        self.assertTrue(replay_witness(witness)["shared_reading_reproduced"])
        oracle = brute_force_audit(gate, 3)
        self.assertIn(num, set(oracle["blocked_conflict"]))

    def test_terminal_reading_lengths_drift_with_ligature_count(self):
        # 3 个印刷位置在含两个合体字时可漂移到长度 5 的终读。
        readings = number_readings(["AE", "OE", "A"])
        self.assertIn(("A", "E", "O", "E", "A"), readings)
        self.assertEqual({len(r) for r in readings}, {5})


class CrossSegmentReservationTests(unittest.TestCase):
    def test_reserved_reading_longer_than_segment_blocks_ligature_path(self):
        # 跨段长度漂移：3 位印刷号 A-AE-J 经合体展开成长度 4 的终读，
        # 命中长度 4 的旧号保留身份 A,A,E,J（短号段碰到长身份）。
        gate = PrefixGate(allowed=[("A",), ("C",)], forbidden=[])
        reserved = [("A", "A", "E", "J")]
        audit = SegmentAudit(gate, 3, reserved)
        self.assertIsNone(audit.rank(["A", "AE", "J"]))
        self.assertIn(("A", "A", "E", "J"), number_readings(["A", "AE", "J"]))
        oracle = brute_force_audit(gate, 3, reserved)
        self.assertIn(("A", "AE", "J"), set(oracle["blocked_reserved"]))
        self.assertEqual(audit.capacity, len(oracle["valid"]))

    def test_exact_slot_blocks_print_string_only(self):
        gate = PrefixGate(allowed=[("A",), ("C",)], forbidden=[])
        slots = [("A", "B", "J")]
        audit = SegmentAudit(gate, 3, exact_slots=slots)
        self.assertIsNone(audit.rank(["A", "B", "J"]))
        # 同终读的另一个印刷串若不冲突仍可有效（占位只封印刷串本身）。
        oracle = brute_force_audit(gate, 3, exact_slots=slots)
        self.assertIn(("A", "B", "J"), set(oracle["blocked_reserved"]))
        self.assertEqual(audit.capacity, len(oracle["valid"]))


class LargeSegmentNoEnumerationTests(unittest.TestCase):
    def setUp(self):
        self.gate = PrefixGate(
            allowed=[("A",), ("C",)], forbidden=[("A", "E"), ("C", "W")])
        self.reserved = [("A", "F", "J"), ("C", "F", "A"), ("A", "A", "E", "J")]
        self.slots = [("A", "D", "J"), ("C", "D", "A")]
        self.n = 80
        self.audit = SegmentAudit(self.gate, self.n, self.reserved, self.slots)

    def test_zero_numbers_enumerated_and_state_count_independent_of_length(self):
        self.assertEqual(self.audit.metrics.numbers_enumerated, 0)
        small = SegmentAudit(self.gate, 5, self.reserved, self.slots)
        # 同一套规则/门禁下，DFA 状态数不随号长增长（只有 DP 层数增长）。
        self.assertEqual(small.metrics.valid_dfa_states, self.audit.metrics.valid_dfa_states)
        self.assertEqual(small.metrics.universe_dfa_states, self.audit.metrics.universe_dfa_states)

    def test_dp_state_count_matches_formula(self):
        self.assertEqual(self.audit.metrics.dp_cells,
                         self.audit.metrics.valid_dfa_states * (self.n + 1))

    def test_unrank_always_returns_valid_member(self):
        cap = self.audit.capacity
        for k in (0, cap - 1, cap // 3, (2 * cap) // 3):
            num = self.audit.unrank(k)
            self.assertEqual(len(num), self.n)
            self.assertIsNotNone(self.audit.rank(num))
            self.assertTrue(all(g in GLYPH_INDEX for g in num))

    def test_unrank_order_is_monotone(self):
        cap = self.audit.capacity
        keys = [tuple(GLYPH_INDEX[g] for g in self.audit.unrank(k))
                for k in range(0, min(cap, 50))]
        self.assertEqual(keys, sorted(keys))

    def test_interval_blocks_cover_huge_capacity_with_fixed_block_count(self):
        packed = self.audit.blocks(max_blocks=12)
        self.assertTrue(packed["complete"])
        self.assertLessEqual(len(packed["blocks"]), 12)
        self.assertEqual(packed["covered"], self.audit.capacity)

    def test_empty_segment_capacity_zero(self):
        # 允许前缀与禁入前缀完全重合 -> 宇宙为空，容量为 0 且不报错。
        gate = PrefixGate(allowed=[("A", "E")], forbidden=[("A", "E")])
        audit = SegmentAudit(gate, 4)
        self.assertEqual(audit.universe_size(), 0)
        self.assertEqual(audit.capacity, 0)
        self.assertEqual(audit.blocks()["blocks"], [])


class GlobalPreimageSemanticsTests(unittest.TestCase):
    def test_partner_inside_forbidden_prefix_still_blocks_candidate(self):
        # 对家 C-B 落在禁入前缀 C-B 下（普通宇宙不含它），但读取器仍会读该号；
        # 候选 C-P 与对家 C-B 的终读都是 C-F，故 C-P 必须被判冲突。
        gate = PrefixGate(allowed=[("C",)], forbidden=[("C", "B")])
        audit = SegmentAudit(gate, 2)
        self.assertFalse(gate.permits(["C", "B"]))   # 对家不在普通宇宙
        self.assertTrue(gate.permits(["C", "P"]))    # 候选在普通宇宙
        self.assertIsNone(audit.rank(["C", "P"]))    # 但仍被全字母表对家阻断
        witness = conflict_witness(["C", "P"], gate)
        self.assertIsNotNone(witness)
        self.assertEqual(witness["other_number"], ["C", "B"])
        verdict = replay_witness(witness)
        self.assertTrue(verdict["shared_reading_reproduced"])
        # 与穷举 oracle 一致（oracle 的前像表覆盖全字母表）。
        oracle = brute_force_audit(gate, 2)
        self.assertIn(("C", "P"), set(oracle["blocked_conflict"]))
        self.assertNotIn(("C", "B"), set(oracle["universe"]))
        self.assertEqual(audit.capacity, len(oracle["valid"]))

    def test_capacity_monotone_when_gate_tightens(self):
        gate = PrefixGate(allowed=[("A",), ("C",)], forbidden=[("A", "E"), ("C", "W")])
        stricter = PrefixGate(
            allowed=[("A",), ("C",)],
            forbidden=[("A", "E"), ("C", "W"), ("C", "Y"), ("A", "J")])
        for n in range(1, 5):
            base = SegmentAudit(gate, n).capacity
            tight = SegmentAudit(stricter, n).capacity
            self.assertLessEqual(tight, base)
            # 宇宙本身也单调收缩。
            self.assertLessEqual(SegmentAudit(stricter, n).universe_size(),
                                 SegmentAudit(gate, n).universe_size())

    def test_brute_force_counts_full_alphabet_even_under_tight_gate(self):
        gate = PrefixGate(allowed=[("A", "E")], forbidden=[("A", "E")])
        oracle = brute_force_audit(gate, 2)
        # 全字母表前像扫描不受空宇宙影响。
        self.assertEqual(oracle["enumerated_full_alphabet"], len(PRINT_GLYPHS) ** 2)
        self.assertEqual(oracle["enumerated"], 0)


class PrefixChangeMeasurementTests(unittest.TestCase):
    def setUp(self):
        self.gate = PrefixGate(
            allowed=[("A",), ("C",)], forbidden=[("A", "E"), ("C", "W")])
        self.reserved = [("A", "F", "J"), ("C", "F", "A")]

    def _pick_prefix_with_valid_numbers(self, audit):
        for root in ("A", "C"):
            for second in PRINT_GLYPHS:
                pref = (root, second)
                if (root, second) in {("A", "E"), ("C", "W")}:
                    continue
                if audit.valid_count_under_prefix(pref) > 0:
                    return pref
        self.fail("找不到含有效号码的可封禁前缀")

    def _gate_with_extra_prefix(self, pref):
        return PrefixGate(
            allowed=[("A",), ("C",)],
            forbidden=[("A", "E"), ("C", "W"), pref])

    def test_flip_counts_match_brute_force_on_small_segment(self):
        n = 3
        before = SegmentAudit(self.gate, n, self.reserved)
        pref = self._pick_prefix_with_valid_numbers(before)
        gate2 = self._gate_with_extra_prefix(pref)
        after = SegmentAudit(gate2, n, self.reserved)
        report = measure_prefix_change(self.gate, gate2, n, self.reserved)
        # 独立穷举统计宇宙层与有效层的判定翻转数。
        ob = brute_force_audit(self.gate, n, self.reserved)
        oa = brute_force_audit(gate2, n, self.reserved)
        vb, va = set(ob["valid"]), set(oa["valid"])
        ub, ua = set(ob["universe"]), set(oa["universe"])
        self.assertEqual(report["universe_verdict_flips"], len(ub.symmetric_difference(ua)))
        self.assertEqual(report["valid_verdict_flips"], len(vb.symmetric_difference(va)))
        self.assertEqual(report["capacity_delta"], after.capacity - before.capacity)
        self.assertEqual(report["numbers_enumerated"], 0)
        self.assertGreaterEqual(report["universe_verdict_flips"], 1)
        # 全字母表前像语义下，封禁前缀下的有效号恰好全部翻转为无效。
        self.assertGreater(report["valid_verdict_flips"], 0)
        self.assertEqual(report["valid_verdict_flips"],
                         before.valid_count_under_prefix(pref))
        self.assertEqual(report["capacity_delta"], -report["valid_verdict_flips"])

    def test_large_segment_measurement_does_not_enumerate(self):
        n = 60
        before = SegmentAudit(self.gate, n, self.reserved)
        pref = self._pick_prefix_with_valid_numbers(before)
        gate2 = self._gate_with_extra_prefix(pref)
        report = measure_prefix_change(self.gate, gate2, n, self.reserved)
        self.assertEqual(report["numbers_enumerated"], 0)
        self.assertEqual(report["recomputed_dp_cells"],
                         report["metrics_after"]["valid_dfa_states"] * (n + 1))
        self.assertGreater(report["universe_verdict_flips"], 0)
        self.assertGreater(report["valid_verdict_flips"], 0)
        # 异或 DP 与容量差在算术上自洽：翻转数与容量差同奇偶且不小于其绝对值。
        self.assertGreaterEqual(report["valid_verdict_flips"], abs(report["capacity_delta"]))
        self.assertEqual((report["valid_verdict_flips"] - report["capacity_delta"]) % 2, 0)
        self.assertEqual(report["capacity_delta"],
                         -before.valid_count_under_prefix(pref))

    def test_xor_helper_is_symmetric_and_zero_for_identical(self):
        audit = SegmentAudit(self.gate, 4)
        self.assertEqual(xor_accept_count(audit.v_dfa, audit.v_dfa, 4), 0)

    def test_input_length_drift_is_bounded_independent_of_segment_length(self):
        # 合体字最多输出 2 个终读字符，配对两侧的输入长度差被缓冲容量钳制，
        # 这是歧义自动机状态数与号长无关的机制根因。
        max_output = max(len(r) for _, out, _ in RULES.values() for r in [out])
        for n in (3, 12, 40):
            SegmentAudit(self.gate, n, self.reserved)
        self.assertTrue(ca._ambiguity_d_seen)
        self.assertLessEqual(max(abs(d) for d in ca._ambiguity_d_seen), max_output)


if __name__ == "__main__":
    unittest.main(verbosity=2)
