module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleLeaves

/-!
# The crossing of a colour letter from the left is a tangle (Lemma 14.40, Lemma 14.22)

The crossing of a colour letter `A` with a string `Y` from the left, `A Y → Y A` (`PlusCatalogue.crossPinv`), is the
crossing from the right of the dual string with `Y` bent at its two ends: a cup, the crossing, a cap (`zigzagE`). Its
runs: the colour letter goes to the last place of the target, and the letter `i` of `Y` at the source goes to the
letter `i` at the target, along the cap, the crossing and the cup (`tangle_zigzag`).

Labels of the letters that the joins keep are found part by part: a labelling kept by the joins of the two parts of a
composite and agreeing on the target of the first and the source of the second is kept by the joins of the composite
(`lab_comp`), and likewise for a juxtaposition (`lab_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Zigzag

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram}

/-! ## Labels part by part -/

theorem lab_comp {β : Type} {L : ℕ × ℕ → β} {f g : CExpr S} {o : ℕ}
    (hf : ∀ x y, JoinsAt ws f o x y → L x = L y) (hg : ∀ x y, JoinsAt ws g (o + leafCount f) x y → L x = L y)
    (hz : (runTgt ws f o).map (fun v => L v.1) = (runSrc ws g (o + leafCount f)).map (fun v => L v.1)) :
    ∀ x y, JoinsAt ws (.comp f g) o x y → L x = L y := by
  rintro x y ⟨φ, h | h | ⟨k, a, b, hx, hy, -⟩⟩
  · exact hf x y ⟨φ, h⟩
  · exact hg x y ⟨φ, h⟩
  · have e := congrArg (fun l => l[k]?) hz
    simp only [List.getElem?_map, hx, hy, Option.map_some, Option.some.injEq] at e
    exact e

theorem lab_tensor {β : Type} {L : ℕ × ℕ → β} {f g : CExpr S} {o : ℕ}
    (hf : ∀ x y, JoinsAt ws f o x y → L x = L y) (hg : ∀ x y, JoinsAt ws g (o + leafCount f) x y → L x = L y) :
    ∀ x y, JoinsAt ws (.tensor f g) o x y → L x = L y := by
  rintro x y ⟨φ, h | h⟩
  · exact hf x y ⟨φ, h⟩
  · exact hg x y ⟨φ, h⟩

theorem lab_nojoin {β : Type} {L : ℕ × ℕ → β} {c : CExpr S} {o : ℕ}
    (hc : (∃ w, c = .identity w) ∨ (∃ w, c = .cup w) ∨ (∃ w, c = .cap w)) :
    ∀ x y, JoinsAt ws c o x y → L x = L y := by
  rintro x y ⟨φ, h⟩
  rcases hc with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> exact h.elim

/-! ## The zigzag -/

/-- **The crossing of a colour letter from the left**: a cup of `p`, the crossing `ts → tt` of the dual string with
the colour letter `cp`, and a cap of `p`. -/
def zigzagE (p cp ts tt : ℕ × Bool) (l : ℕ) : CExpr S :=
  .comp (.tensor (.cup p) (.tensor (.identity cp) (.identity p)))
    (.comp (.tensor (.identity p) (.tensor (.table l ts tt) (.identity p)))
      (.tensor (.identity p) (.tensor (.identity cp) (.cap p))))

/-- The pairing of the zigzag on a string of `L` letters: the colour letter at the source with the last place of the
target, the letter `i` of the string at the source with the place `i` of the target. -/
def zigzagTPi (L : ℕ) : TPt → TPt
  | .s k => if k = 0 then .t L else .t (k - 1)
  | .t k => if k = L then .s 0 else .s (k + 1)
  | b => b

theorem range_getElem?_z (m k : ℕ) : (List.range m)[k]? = if k < m then some k else none := by
  split
  · next h => rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_range]
  · next h => rw [List.getElem?_eq_none (by simp; omega)]

theorem lettersAt_getElem?_z (o m k : ℕ) (b : Bool) :
    (lettersAt o m b)[k]? = if k < m then some ((o, k), b) else none := by
  simp only [lettersAt, List.getElem?_map, range_getElem?_z]
  split <;> rfl

theorem lettersAt_rev_getElem?' (o m k : ℕ) (b : Bool) :
    ((lettersAt o m b).reverse)[k]? = if k < m then some ((o, m - 1 - k), b) else none := by
  by_cases h : k < m
  · rw [if_pos h, List.getElem?_eq_getElem (by simp [lettersAt]; omega), List.getElem_reverse]
    simp [lettersAt]
  · rw [if_neg h, List.getElem?_eq_none (by simp [lettersAt]; omega)]

/-- The run of a letter of the zigzag at the leaves `o, …, o + 8`: `0` for the colour letter, `i + 1` for the
letter `i` of the string. -/
def zigzagLab (o L : ℕ) (x : ℕ × ℕ) : ℕ :=
  if x.1 - o = 1 ∨ x.1 - o = 7 then 0
  else if x.1 - o = 4 then (if x.2 < L then L - x.2 else if x.2 ≤ L + 1 then 0 else 2 * L + 2 - x.2)
  else x.2 + 1

/-- The boundary point standing for a run of the zigzag. -/
def zigzagRep : ℕ → TPt
  | 0 => .s 0
  | i + 1 => .s (i + 1)

theorem lettersAt_length_z (o m : ℕ) (b : Bool) : (lettersAt o m b).length = m := by simp [lettersAt]

section Lists

variable (p cp ts tt : ℕ × Bool) (l o : ℕ)

theorem zz_tgt1 : runTgt ws (CExpr.tensor (S := S) (.cup p) (.tensor (.identity cp) (.identity p))) o =
    (lettersAt o (portWordAt ws p).length false ++ (lettersAt o (portWordAt ws p).length true).reverse) ++
      (lettersAt (o + 1) (portWordAt ws cp).length false ++ lettersAt (o + 2) (portWordAt ws p).length false) := rfl

theorem zz_src1 : runSrc ws (CExpr.tensor (S := S) (.cup p) (.tensor (.identity cp) (.identity p))) o =
    lettersAt (o + 1) (portWordAt ws cp).length false ++ lettersAt (o + 2) (portWordAt ws p).length false := rfl

theorem zz_src2 : runSrc ws (CExpr.tensor (S := S) (.identity p) (.tensor (.table l ts tt) (.identity p))) (o + 3) =
    lettersAt (o + 3) (portWordAt ws p).length false ++
      (lettersAt (o + 4) (portWordAt ws ts).length false ++ lettersAt (o + 5) (portWordAt ws p).length false) := rfl

theorem zz_tgt2 : runTgt ws (CExpr.tensor (S := S) (.identity p) (.tensor (.table l ts tt) (.identity p))) (o + 3) =
    lettersAt (o + 3) (portWordAt ws p).length false ++
      ((List.range (portWordAt ws tt).length).map (fun j => ((o + 4, (portWordAt ws ts).length + j), false)) ++
        lettersAt (o + 5) (portWordAt ws p).length false) := rfl

theorem zz_src3 : runSrc ws (CExpr.tensor (S := S) (.identity p) (.tensor (.identity cp) (.cap p))) (o + 6) =
    lettersAt (o + 6) (portWordAt ws p).length false ++
      (lettersAt (o + 7) (portWordAt ws cp).length false ++
        ((lettersAt (o + 8) (portWordAt ws p).length true).reverse ++
          lettersAt (o + 8) (portWordAt ws p).length false)) := rfl

theorem zz_tgt3 : runTgt ws (CExpr.tensor (S := S) (.identity p) (.tensor (.identity cp) (.cap p))) (o + 6) =
    lettersAt (o + 6) (portWordAt ws p).length false ++ (lettersAt (o + 7) (portWordAt ws cp).length false ++ []) :=
  rfl

end Lists

section Main

variable (p cp ts tt : ℕ × Bool) (l o : ℕ)
  (hcp : (portWordAt ws cp).length = 1) (hts : (portWordAt ws ts).length = (portWordAt ws p).length + 1)
  (htt : (portWordAt ws tt).length = (portWordAt ws p).length + 1)

include hcp hts htt in
theorem zz_lab_z1 : (runTgt ws (CExpr.tensor (S := S) (.cup p) (.tensor (.identity cp) (.identity p))) o).map
      (fun v => zigzagLab o (portWordAt ws p).length v.1) =
    (runSrc ws (CExpr.tensor (S := S) (.identity p) (.tensor (.table l ts tt) (.identity p))) (o + 3)).map
      (fun v => zigzagLab o (portWordAt ws p).length v.1) := by
  rw [zz_tgt1, zz_src2, hcp, hts]
  set L := (portWordAt ws p).length
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_map, List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?',
    List.length_append, List.length_reverse, lettersAt_length_z]
  by_cases h1 : k < L
  · simp [h1, zigzagLab, show k < L + L by omega]
  · by_cases h2 : k < L + L
    · simp only [h1, h2, if_true, if_false, show k - L < L by omega, show k - L < L + 1 by omega,
        Option.map_some, zigzagLab]
      simp; omega
    · by_cases h3 : k < L + L + 1
      · have : k = L + L := by omega
        subst this; simp [zigzagLab]
      · by_cases h4 : k < L + L + 1 + L
        · simp only [h1, h2, h3, h4, if_true, if_false, show k - (L + L) - 1 < L by omega,
            show ¬ k - (L + L) < 1 by omega, show ¬ k - L < L by omega, show ¬ k - L < L + 1 by omega,
            show k - L - (L + 1) < L by omega, Option.map_some, zigzagLab]
          simp; omega
        · simp only [h1, h2, h3, h4, if_true, if_false, show ¬ k - (L + L) - 1 < L by omega,
            show ¬ k - (L + L) < 1 by omega, show ¬ k - L < L by omega, show ¬ k - L < L + 1 by omega,
            show ¬ k - L - (L + 1) < L by omega, Option.map_none]

include hcp hts htt in
theorem zz_lab_z2 : (runTgt ws (CExpr.tensor (S := S) (.identity p) (.tensor (.table l ts tt) (.identity p)))
      (o + 3)).map (fun v => zigzagLab o (portWordAt ws p).length v.1) =
    (runSrc ws (CExpr.tensor (S := S) (.identity p) (.tensor (.identity cp) (.cap p))) (o + 6)).map
      (fun v => zigzagLab o (portWordAt ws p).length v.1) := by
  rw [zz_tgt2, zz_src3, hcp, hts, htt]
  set L := (portWordAt ws p).length
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_map, List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?',
    List.length_append, List.length_reverse, lettersAt_length_z, List.length_map, List.length_range,
    range_getElem?_z]
  split_ifs <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, zigzagLab, reduceCtorEq] <;>
    (try split_ifs) <;> omega

omit hcp hts htt in
theorem zz_zip1 {k : ℕ} {x y : ℕ × ℕ} {a b : Bool}
    (hx : (runTgt ws (CExpr.tensor (S := S) (.cup p) (.tensor (.identity cp) (.identity p))) o)[k]? = some (x, a))
    (hy : (runSrc ws (CExpr.tensor (S := S) (.identity p) (.tensor (.table l ts tt) (.identity p))) (o + 3))[k]? =
      some (y, b)) :
    LinkedAt ws (zigzagE (S := S) p cp ts tt l) o x y :=
  linkedAt_zip hx hy

omit hcp hts htt in
theorem zz_zip2 {k : ℕ} {x y : ℕ × ℕ} {a b : Bool}
    (hx : (runTgt ws (CExpr.tensor (S := S) (.identity p) (.tensor (.table l ts tt) (.identity p))) (o + 3))[k]? =
      some (x, a))
    (hy : (runSrc ws (CExpr.tensor (S := S) (.identity p) (.tensor (.identity cp) (.cap p))) (o + 6))[k]? =
      some (y, b)) :
    LinkedAt ws (zigzagE (S := S) p cp ts tt l) o x y :=
  LinkedAt.comp_right (f := CExpr.tensor (.cup p) (.tensor (.identity cp) (.identity p)))
    (linkedAt_zip (f := CExpr.tensor (.identity p) (.tensor (.table l ts tt) (.identity p))) hx hy)

omit hcp htt in
include hts in
theorem zz_tab {j : ℕ} (hj : j < (portWordAt ws tt).length) :
    LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, (portWordAt ws p).length + 1 + j)
      (o + 4, tableCont ws ts (portWordAt ws ts).length j) := by
  have h : JoinsAt ws (CExpr.table (S := S) l ts tt) (o + 4) (o + 4, (portWordAt ws p).length + 1 + j)
      (o + 4, tableCont ws ts (portWordAt ws ts).length j) := ⟨false, j, hj, by rw [hts], rfl, rfl⟩
  have h2 : LinkedAt ws (CExpr.tensor (S := S) (.identity p) (.tensor (.table l ts tt) (.identity p))) (o + 3) _ _ :=
    LinkedAt.tensor_right (f := CExpr.identity p) (LinkedAt.tensor_left (Relation.EqvGen.rel _ _ h))
  exact LinkedAt.comp_right (LinkedAt.comp_left h2)

variable (htc : ∀ j, j < (portWordAt ws p).length + 1 →
    tableCont ws ts (portWordAt ws ts).length j = (j + (portWordAt ws p).length) % ((portWordAt ws p).length + 1))

include hcp hts htt htc in
/-- **The letters of the zigzag on its runs.** -/
theorem zz_runs : (∀ i, i < (portWordAt ws p).length →
      LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 5, i) (o + 2, i) ∧
      LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 8, i) (o + 2, i) ∧
      LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, 2 * (portWordAt ws p).length + 1 - i) (o + 2, i) ∧
      LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, (portWordAt ws p).length - 1 - i) (o + 2, i) ∧
      LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o, i) (o + 2, i) ∧
      LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 3, i) (o + 2, i) ∧
      LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 6, i) (o + 2, i)) ∧
    LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, (portWordAt ws p).length) (o + 1, 0) ∧
    LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, (portWordAt ws p).length + 1) (o + 1, 0) ∧
    LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 7, 0) (o + 1, 0) := by
  set L := (portWordAt ws p).length with hL
  have d1 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 1, 0) (o + 4, L) :=
    zz_zip1 p cp ts tt l o (k := 2 * L) (a := false) (b := false) (by
        rw [zz_tgt1, hcp]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
      (by
        rw [zz_src2, hts]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
  have d2 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, L + 1 + 0) (o + 4, L) := by
    have := zz_tab (S := S) p cp ts tt l o hts (j := 0) (by rw [htt]; omega)
    rw [htc 0 (by omega), show (0 + L) % (L + 1) = L by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have d3 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, L + 1 + 0) (o + 7, 0) :=
    zz_zip2 p cp ts tt l o (k := L) (a := false) (b := false) (by
        rw [zz_tgt2, hts, htt]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
      (by
        rw [zz_src3, hcp]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
  refine ⟨fun i hi => ?_, d1.symm', ?_, ?_⟩
  · have c1 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 2, i) (o + 5, i) :=
      zz_zip1 p cp ts tt l o (k := 2 * L + 1 + i) (a := false) (b := false) (by
        rw [zz_tgt1, hcp]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
        (by
        rw [zz_src2, hts]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
    have c2 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 5, i) (o + 8, i) :=
      zz_zip2 p cp ts tt l o (k := 2 * L + 1 + i) (a := false) (b := false) (by
        rw [zz_tgt2, hts, htt]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
        (by
        rw [zz_src3, hcp]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
    have c3 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, L + 1 + (L - i)) (o + 8, i) :=
      zz_zip2 p cp ts tt l o (k := 2 * L - i) (a := false) (b := true) (by
        rw [zz_tgt2, hts, htt]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
        (by
        rw [zz_src3, hcp]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
    have c4 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, L + 1 + (L - i)) (o + 4, L - 1 - i) := by
      have := zz_tab (S := S) p cp ts tt l o hts (j := L - i) (by rw [htt]; omega)
      rw [htc (L - i) (by omega), show (L - i + L) % (L + 1) = L - 1 - i by
        rw [show L - i + L = (L - 1 - i) + (L + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at this
      exact this
    have c5 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o, i) (o + 4, L - 1 - i) :=
      zz_zip1 p cp ts tt l o (k := L + (L - 1 - i)) (a := true) (b := false) (by
        rw [zz_tgt1, hcp]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
        (by
        rw [zz_src2, hts]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
    have c6 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o, i) (o + 3, i) :=
      zz_zip1 p cp ts tt l o (k := i) (a := false) (b := false) (by
        rw [zz_tgt1, hcp]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
        (by
        rw [zz_src2, hts]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
    have c7 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 3, i) (o + 6, i) :=
      zz_zip2 p cp ts tt l o (k := i) (a := false) (b := false) (by
        rw [zz_tgt2, hts, htt]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
        (by
        rw [zz_src3, hcp]
        simp only [List.getElem?_append, lettersAt_getElem?_z, lettersAt_rev_getElem?', List.length_append,
          List.length_reverse, lettersAt_length_z, List.getElem?_map, List.length_map, List.length_range,
          range_getElem?_z, List.length_nil, List.getElem?_nil]
        split_ifs <;> first
          | rfl
          | (exfalso; omega)
          | (simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
            eq_self_iff_true, and_true, true_and] <;> omega))
    have e8 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 8, i) (o + 2, i) := (c1.trans' c2).symm'
    have e4 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, L + 1 + (L - i)) (o + 2, i) := c3.trans' e8
    have e4' : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o + 4, L - 1 - i) (o + 2, i) := c4.symm'.trans' e4
    have e0 : LinkedAt ws (zigzagE (S := S) p cp ts tt l) o (o, i) (o + 2, i) := c5.trans' e4'
    refine ⟨c1.symm', e8, ?_, e4', e0, c6.symm'.trans' e0, c7.symm'.trans' (c6.symm'.trans' e0)⟩
    rw [show 2 * L + 1 - i = L + 1 + (L - i) by omega]; exact e4
  · exact (show (o + 4, L + 1) = (o + 4, L + 1 + 0) from rfl) ▸ d2.trans' d1.symm'
  · exact d3.symm'.trans' (d2.trans' d1.symm')

omit hcp in
include hts htt htc in
theorem zz_lab_table : ∀ x y, JoinsAt ws (CExpr.table (S := S) l ts tt) (o + 4) x y →
    zigzagLab o (portWordAt ws p).length x = zigzagLab o (portWordAt ws p).length y := by
  rintro x y ⟨φ, j, hj, rfl, rfl, -⟩
  rw [htt] at hj
  rw [htc j hj, hts]
  set L := (portWordAt ws p).length with hL
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [show (0 + L) % (L + 1) = L by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)]
    simp [zigzagLab]
  · rw [show (j + L) % (L + 1) = j - 1 by
      rw [show j + L = (j - 1) + (L + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
    simp only [zigzagLab, Nat.add_sub_cancel_left]
    split_ifs <;> omega

include hcp hts htt htc in
/-- **The crossing of a colour letter from the left is a tangle.** -/
theorem tangle_zigzag (hne : (ts.2 && tt.2 && ts == tt) = false) :
    Tangle ws (zigzagE (S := S) p cp ts tt l) o (zigzagTPi (portWordAt ws p).length) := by
  set L := (portWordAt ws p).length with hL
  set Z := zigzagE (S := S) p cp ts tt l
  obtain ⟨hrun, hc1, hc2, hc3⟩ := zz_runs p cp ts tt l o hcp hts htt htc
  have hsrc : runSrc ws Z o = lettersAt (o + 1) 1 false ++ lettersAt (o + 2) L false := by
    show runSrc ws (CExpr.tensor (S := S) (.cup p) (.tensor (.identity cp) (.identity p))) o = _
    rw [zz_src1, hcp]
  have htgt : runTgt ws Z o = lettersAt (o + 6) L false ++ (lettersAt (o + 7) 1 false ++ []) := by
    show runTgt ws (CExpr.tensor (S := S) (.identity p) (.tensor (.identity cp) (.cap p))) (o + 6) = _
    rw [zz_tgt3, hcp]
  have hends : endsAt Z o = [] := by
    simp only [Z, zigzagE, endsAt, leavesFrom, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      hne]
    rfl
  have hls0 : (TPt.s 0).letter ws Z o = (o + 1, 0) := by
    simp [TPt.letter, srcLs, hsrc, List.getD_eq_getElem?_getD, lettersAt]
  have hlsk : ∀ k, k < L → (TPt.s (k + 1)).letter ws Z o = (o + 2, k) := by
    intro k hk
    simp only [TPt.letter, srcLs, hsrc, List.map_append, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [lettersAt])]
    simp [lettersAt, hk]
  have hltk : ∀ k, k < L → (TPt.t k).letter ws Z o = (o + 6, k) := by
    intro k hk
    simp only [TPt.letter, tgtL, htgt, List.map_append, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [lettersAt]; exact hk)]
    simp [lettersAt, hk]
  have hltL : (TPt.t L).letter ws Z o = (o + 7, 0) := by
    simp only [TPt.letter, tgtL, htgt, List.map_append, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [lettersAt])]
    simp [lettersAt]
  have hvalid : ∀ b : TPt, b.Valid ws Z o ↔ (b = .s 0 ∨ b = .t L ∨ ∃ k, k < L ∧ (b = .s (k + 1) ∨ b = .t k)) := by
    intro b
    cases b with
    | e x => simp [TPt.Valid, hends]
    | s k =>
      simp only [TPt.Valid, hsrc, List.length_append, lettersAt_length_z]
      constructor
      · intro h
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact Or.inl (by rw [h0])
        · exact Or.inr (Or.inr ⟨k - 1, by omega, Or.inl (by congr 1; omega)⟩)
      · rintro (h | h | ⟨k', hk', h | h⟩)
        · cases h; omega
        · cases h
        · cases h; omega
        · cases h
    | t k =>
      simp only [TPt.Valid, htgt, List.length_append, lettersAt_length_z, List.length_nil]
      constructor
      · intro h
        by_cases hk : k = L
        · exact Or.inr (Or.inl (by rw [hk]))
        · exact Or.inr (Or.inr ⟨k, by omega, Or.inr rfl⟩)
      · rintro (h | h | ⟨k', hk', h | h⟩)
        · cases h
        · cases h; omega
        · cases h
        · cases h; omega
  have pi_s0 : zigzagTPi L (.s 0) = .t L := rfl
  have pi_tL : zigzagTPi L (.t L) = .s 0 := by simp [zigzagTPi]
  have pi_sk : ∀ k, zigzagTPi L (.s (k + 1)) = .t k := fun k => by simp [zigzagTPi]
  have pi_tk : ∀ k, k < L → zigzagTPi L (.t k) = .s (k + 1) := fun k hk => by
    simp [zigzagTPi, show k ≠ L by omega]
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun x hx => ?_, ?_⟩
  · rcases (hvalid b).mp hb with rfl | rfl | ⟨k, hk, rfl | rfl⟩
    · rw [pi_s0]; exact (hvalid _).mpr (Or.inr (Or.inl rfl))
    · rw [pi_tL]; exact (hvalid _).mpr (Or.inl rfl)
    · rw [pi_sk]; exact (hvalid _).mpr (Or.inr (Or.inr ⟨k, hk, Or.inr rfl⟩))
    · rw [pi_tk k hk]; exact (hvalid _).mpr (Or.inr (Or.inr ⟨k, hk, Or.inl rfl⟩))
  · rcases (hvalid b).mp hb with rfl | rfl | ⟨k, hk, rfl | rfl⟩
    · rw [pi_s0, pi_tL]
    · rw [pi_tL, pi_s0]
    · rw [pi_sk, pi_tk k hk]
    · rw [pi_tk k hk, pi_sk]
  · rcases (hvalid b).mp hb with rfl | rfl | ⟨k, hk, rfl | rfl⟩
    · rw [pi_s0]; simp
    · rw [pi_tL]; simp
    · rw [pi_sk]; simp
    · rw [pi_tk k hk]; simp
  · rcases (hvalid b).mp hb with rfl | rfl | ⟨k, hk, rfl | rfl⟩
    · rw [pi_s0, hls0, hltL]; exact hc3.symm'
    · rw [pi_tL, hls0, hltL]; exact hc3
    · rw [pi_sk, hlsk k hk, hltk k hk]; exact (hrun k hk).2.2.2.2.2.2.symm'
    · rw [pi_tk k hk, hlsk k hk, hltk k hk]; exact (hrun k hk).2.2.2.2.2.2
  · -- every letter lies on the run of a boundary point
    have bs0 : (TPt.s 0).Valid ws Z o := (hvalid _).mpr (Or.inl rfl)
    have bsk : ∀ k, k < L → (TPt.s (k + 1)).Valid ws Z o := fun k hk => (hvalid _).mpr (Or.inr (Or.inr ⟨k, hk, Or.inl rfl⟩))
    have leaf : ∀ (c : CExpr S) (o' : ℕ), (∀ f g, c ≠ .comp f g) → (∀ f g, c ≠ .tensor f g) →
        LetterAt ws c o' x → x.1 = o' ∧ (x ∈ (runSrc ws c o').map Prod.fst ∨ x ∈ (runTgt ws c o').map Prod.fst) :=
      fun c o' h1 h2 h => (letterAt_leaf_iff h1 h2).mp h
    obtain ⟨x1, x2⟩ := x
    simp only [Z, zigzagE, letterAt_comp, letterAt_tensor, leafCount] at hx
    rcases hx with (hx | hx | hx) | ((hx | hx | hx) | (hx | hx | hx))
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, List.map_nil, List.not_mem_nil, false_or, List.map_append, List.mem_append,
        List.map_reverse, List.mem_reverse, mem_lettersAt_fst] at h2
      have hx2 : x2 < L := by rcases h2 with h | h <;> exact h.2
      simp only at h1; subst h1
      exact ⟨_, bsk x2 hx2, by rw [hlsk x2 hx2]; exact (hrun x2 hx2).2.2.2.2.1⟩
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, List.mem_append, mem_lettersAt_fst, hcp, or_self] at h2
      simp only at h1 h2; subst h1
      exact ⟨_, bs0, by rw [hls0, show x2 = 0 by omega]; exact Relation.EqvGen.refl _⟩
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, List.mem_append, mem_lettersAt_fst, or_self] at h2
      simp only at h1 h2; subst h1
      exact ⟨_, bsk x2 h2.2, by rw [hlsk x2 h2.2]; exact Relation.EqvGen.refl _⟩
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, List.mem_append, mem_lettersAt_fst, or_self] at h2
      simp only at h1 h2; subst h1
      exact ⟨_, bsk x2 h2.2, by rw [hlsk x2 h2.2]; exact (hrun x2 h2.2).2.2.2.2.2.1⟩
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, mem_lettersAt_fst] at h2
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply, Prod.mk.injEq, hts, htt] at h2
      simp only at h1; subst h1
      rcases h2 with h2 | ⟨j, hj, -, hjeq⟩
      · by_cases hjL : x2 < L
        · refine ⟨_, bsk (L - 1 - x2) (by omega), ?_⟩
          rw [hlsk _ (by omega)]
          have := (hrun (L - 1 - x2) (by omega)).2.2.2.1
          rwa [show L - 1 - (L - 1 - x2) = x2 by omega] at this
        · refine ⟨_, bs0, ?_⟩
          rw [hls0, show x2 = L by omega]; exact hc1
      · subst hjeq
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; exact ⟨_, bs0, by rw [hls0]; exact hc2⟩
        · refine ⟨_, bsk (L - j) (by omega), ?_⟩
          rw [hlsk _ (by omega)]
          have := (hrun (L - j) (by omega)).2.2.1
          rwa [show 2 * L + 1 - (L - j) = L + 1 + j by omega] at this
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, List.mem_append, mem_lettersAt_fst, or_self] at h2
      simp only at h1 h2; subst h1
      exact ⟨_, bsk x2 h2.2, by rw [hlsk x2 h2.2]; exact (hrun x2 h2.2).1⟩
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, List.mem_append, mem_lettersAt_fst, or_self] at h2
      simp only at h1 h2; subst h1
      exact ⟨_, bsk x2 h2.2, by rw [hlsk x2 h2.2]; exact (hrun x2 h2.2).2.2.2.2.2.2⟩
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, List.mem_append, mem_lettersAt_fst, hcp, or_self] at h2
      simp only at h1 h2; subst h1
      exact ⟨_, bs0, by rw [hls0, show x2 = 0 by omega]; exact hc3⟩
    · obtain ⟨h1, h2⟩ := leaf _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) hx
      simp only [runSrc, runTgt, List.map_nil, List.not_mem_nil, or_false, List.map_append, List.mem_append,
        List.map_reverse, List.mem_reverse, mem_lettersAt_fst] at h2
      have hx2 : x2 < L := by rcases h2 with h | h <;> exact h.2
      simp only at h1; subst h1
      exact ⟨_, bsk x2 hx2, by rw [hlsk x2 hx2]; exact (hrun x2 hx2).2.1⟩
  · -- the labels
    have hlab : ∀ x y, JoinsAt ws Z o x y → zigzagLab o L x = zigzagLab o L y := by
      refine lab_comp (lab_tensor (lab_nojoin (Or.inr (Or.inl ⟨_, rfl⟩)))
        (lab_tensor (lab_nojoin (Or.inl ⟨_, rfl⟩)) (lab_nojoin (Or.inl ⟨_, rfl⟩)))) ?_
        (zz_lab_z1 p cp ts tt l o hcp hts htt)
      refine lab_comp (lab_tensor (lab_nojoin (Or.inl ⟨_, rfl⟩))
        (lab_tensor (zz_lab_table p ts tt l o hts htt htc) (lab_nojoin (Or.inl ⟨_, rfl⟩))))
        (lab_tensor (lab_nojoin (Or.inl ⟨_, rfl⟩))
          (lab_tensor (lab_nojoin (Or.inl ⟨_, rfl⟩)) (lab_nojoin (Or.inr (Or.inr ⟨_, rfl⟩)))))
        (zz_lab_z2 p cp ts tt l o hcp hts htt)
    refine ⟨fun x => tanglePair (zigzagTPi L) (zigzagRep (zigzagLab o L x)), fun x y h => congrArg (fun z => tanglePair (zigzagTPi L) (zigzagRep z)) (hlab x y h),
      fun b hb => ?_⟩
    have swap : ∀ B B' : TPt, zigzagTPi L B = B' → zigzagTPi L B' = B →
        tanglePair (zigzagTPi L) B = tanglePair (zigzagTPi L) B' := by
      intro B B' h1 h2; funext X; simp only [tanglePair, h1, h2, eq_iff_iff]; tauto
    rcases (hvalid b).mp hb with rfl | rfl | ⟨k, hk, rfl | rfl⟩
    · rw [hls0]; show tanglePair _ (zigzagRep (zigzagLab o L (o + 1, 0))) = _
      rw [show zigzagLab o L (o + 1, 0) = 0 by simp [zigzagLab]]; rfl
    · rw [hltL]; show tanglePair _ (zigzagRep (zigzagLab o L (o + 7, 0))) = _
      rw [show zigzagLab o L (o + 7, 0) = 0 by simp [zigzagLab]]
      exact swap _ _ pi_s0 pi_tL
    · rw [hlsk k hk]; show tanglePair _ (zigzagRep (zigzagLab o L (o + 2, k))) = _
      rw [show zigzagLab o L (o + 2, k) = k + 1 by simp [zigzagLab]]; rfl
    · rw [hltk k hk]; show tanglePair _ (zigzagRep (zigzagLab o L (o + 6, k))) = _
      rw [show zigzagLab o L (o + 6, k) = k + 1 by simp [zigzagLab]]
      exact swap _ _ (pi_sk k) (pi_tk k hk)

end Main

end Zigzag

end SymPlGH.Paper.Section14Record
