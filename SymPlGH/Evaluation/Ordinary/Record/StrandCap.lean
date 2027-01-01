module

public import SymPlGH.Evaluation.Ordinary.Record.Strand

/-!
# Strand programs: cups and caps

See Section 17. The arc state moves through a cup (a new arc), a cap closing a curve
(its value becomes a scalar factor) and a cap joining two arcs (one arc, with the pair terms of the
capped slots moved to its ends by the interleaving identity `interleave_coef`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

namespace ArcState

variable {par} (σ : ArcState K d)

/-! ## A cup -/

/-- The state after a cup at `i` with kernel `A` (homogeneous of shift `sA`): a new arc with the
fresh identifier. The pairs of the new slots with the slots on their left contribute
`p_j (p(x) + p(y)) = sA p_j`, compensated in the linear terms. -/
def cupState (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) : ArcState K d where
  len := σ.len + 2
  ids j := if j < i then σ.ids j else if j = i ∨ j = i + 1 then σ.fresh else σ.ids (j - 2)
  partner j := if j < i then ins2 i (σ.partner j) else if j = i then i + 1 else if j = i + 1 then i
    else ins2 i (σ.partner (j - 2))
  lin j := if j < i then σ.lin j + sA else if j = i ∨ j = i + 1 then 0 else σ.lin (j - 2)
  mat := Function.update σ.mat σ.fresh A
  shift := Function.update σ.shift σ.fresh sA
  factor := σ.factor
  const := σ.const
  fresh := σ.fresh + 1

/-- After a cup, the old legs keep their arcs at the skipped positions. -/
theorem cupState_ids_ins2 (i k : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) :
    (σ.cupState i A sA).ids (ins2 i k) = σ.ids k := by
  by_cases hk : k < i
  · simp [cupState, ins2, hk]
  · simp [cupState, ins2, hk, show ¬ k + 2 < i by omega, show k + 2 ≠ i by omega,
      show k + 2 ≠ i + 1 by omega]

/-- After a cup, the old legs keep their partners at the skipped positions. -/
theorem cupState_partner_ins2 (i k : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) :
    (σ.cupState i A sA).partner (ins2 i k) = ins2 i (σ.partner k) := by
  by_cases hk : k < i
  · simp [cupState, ins2, hk]
  · simp [cupState, ins2, hk, show ¬ k + 2 < i by omega, show k + 2 ≠ i by omega,
      show k + 2 ≠ i + 1 by omega]

/-- After a cup, the old legs keep their linear coefficients at the skipped positions. -/
theorem cupState_lin_ins2 (i k : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) :
    (σ.cupState i A sA).lin (ins2 i k) = σ.lin k + if k < i then sA else 0 := by
  by_cases hk : k < i
  · simp [cupState, ins2, hk]
  · simp [cupState, ins2, hk, show ¬ k + 2 < i by omega, show k + 2 ≠ i by omega,
      show k + 2 ≠ i + 1 by omega]

/-- After a cup, the leg at `i` is a fresh arc partnered with `i + 1`. -/
theorem cupState_at_left (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) :
    (σ.cupState i A sA).ids i = σ.fresh ∧ (σ.cupState i A sA).partner i = i + 1 ∧
      (σ.cupState i A sA).lin i = 0 := by
  simp [cupState]

/-- After a cup, the leg at `i + 1` is a fresh arc partnered with `i`. -/
theorem cupState_at_right (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) :
    (σ.cupState i A sA).ids (i + 1) = σ.fresh ∧ (σ.cupState i A sA).partner (i + 1) = i ∧
      (σ.cupState i A sA).lin (i + 1) = 0 := by
  simp [cupState]

/-- The arc product after a cup. -/
theorem cup_arcProd (hwf : σ.WF) {i : ℕ} (hi : i ≤ σ.len) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2)
    (w : List (Fin d)) (hw : w.length = σ.len + 2) :
    (σ.cupState i A sA).arcProd w = σ.arcProd (eraseTwo w i) * A (at' w (i + 1)) (at' w i) := by
  have hw' : i + 1 < w.length := by omega
  obtain ⟨hl1, hl2, -⟩ := σ.cupState_at_left i A sA
  obtain ⟨-, hr2, -⟩ := σ.cupState_at_right i A sA
  rw [arcProd, show (σ.cupState i A sA).len = σ.len + 2 from rfl, prod_range_ins2 _ hi]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k < σ.len := Finset.mem_range.mp hk
    have hne : σ.ids k ≠ σ.fresh := ne_of_lt (hwf.ids_lt k hk')
    rw [σ.cupState_partner_ins2 i k A sA, σ.cupState_ids_ins2 i k A sA]
    simp only [ins2_lt_iff, at'_eraseTwo w hw', cupState, Function.update_of_ne hne]
  · rw [hl2, hl1, hr2]
    simp [cupState]

/-- The linear sum after a cup. -/
theorem cup_linSum {i : ℕ} (hi : i ≤ σ.len) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2)
    (w : List (Fin d)) (hw : w.length = σ.len + 2) :
    (σ.cupState i A sA).linSum (par := par) w = σ.linSum (par := par) (eraseTwo w i) +
      sA * ∑ k ∈ Finset.range σ.len, if k < i then par (at' (eraseTwo w i) k) else 0 := by
  have hw' : i + 1 < w.length := by omega
  obtain ⟨-, -, hl3⟩ := σ.cupState_at_left i A sA
  obtain ⟨-, -, hr3⟩ := σ.cupState_at_right i A sA
  rw [linSum, show (σ.cupState i A sA).len = σ.len + 2 from rfl, sum_range_ins2 _ hi, hl3, hr3]
  simp only [zero_mul, add_zero, σ.cupState_lin_ins2 i _ A sA, linSum, Finset.mul_sum,
    ← Finset.sum_add_distrib, at'_eraseTwo w hw']
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- The pair sum after a cup. -/
theorem cup_pairSum (hwf : σ.WF) {i : ℕ} (hi : i ≤ σ.len) (A : Matrix (Fin d) (Fin d) K)
    (sA : ZMod 2) (w : List (Fin d)) (hw : w.length = σ.len + 2) :
    (σ.cupState i A sA).pairSum (par := par) w = σ.pairSum (par := par) (eraseTwo w i) +
      ∑ k ∈ Finset.range σ.len, if k < i then
        par (at' (eraseTwo w i) k) * (par (at' w i) + par (at' w (i + 1))) else 0 := by
  have hw' : i + 1 < w.length := by omega
  obtain ⟨hl1, -, -⟩ := σ.cupState_at_left i A sA
  obtain ⟨hr1, -, -⟩ := σ.cupState_at_right i A sA
  rw [pairSum, show (σ.cupState i A sA).len = σ.len + 2 from rfl, sum_range_ins2 _ hi]
  simp only [sum_range_ins2 _ hi, σ.cupState_ids_ins2 i _ A sA, hl1, hr1, ins2_lt_iff,
    at'_eraseTwo w hw']
  have hfresh : ∀ k ∈ Finset.range σ.len, ¬ σ.fresh < σ.ids k := fun k hk =>
    not_lt.mpr (le_of_lt (hwf.ids_lt k (Finset.mem_range.mp hk)))
  have hfresh' : ∀ k ∈ Finset.range σ.len, σ.ids k < σ.fresh := fun k hk =>
    hwf.ids_lt k (Finset.mem_range.mp hk)
  have hz1 : ∑ x ∈ Finset.range σ.len,
      (if i < ins2 i x ∧ σ.fresh < σ.ids x then par (at' w i) * par (at' w (ins2 i x)) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [hfresh x hx]
  have hz2 : ∑ x ∈ Finset.range σ.len,
      (if i + 1 < ins2 i x ∧ σ.fresh < σ.ids x then par (at' w (i + 1)) * par (at' w (ins2 i x)) else 0)
        = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [hfresh x hx]
  rw [hz1, hz2]
  simp only [lt_irrefl, and_false, ↓reduceIte, add_zero]
  rw [Finset.sum_add_distrib, pairSum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [at'_eraseTwo w hw']
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hlt := hfresh' k hk
    have h1 : ins2 i k < i ↔ k < i := ins2_lt_left_iff i k
    have h2 : ins2 i k < i + 1 ↔ k < i := by simp only [ins2]; split_ifs <;> omega
    simp only [h1, h2, hlt, and_true]
    split_ifs <;> ring

/-- **A cup** moves the arc state by `cupState`. -/
theorem step_cup (hwf : σ.WF) {i : ℕ} (hi : i ≤ σ.len) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2)
    (hA : ∀ x y, A y x ≠ 0 → par y = par x + sA) :
    step par (.cup i A) (σ.eval (par := par)) = (σ.cupState i A sA).eval (par := par) := by
  funext w
  simp only [step, eval]
  have hlen : (σ.cupState i A sA).len = σ.len + 2 := rfl
  by_cases hw : w.length = σ.len + 2
  · have hw' : i + 1 < w.length := by omega
    have hel : (eraseTwo w i).length = σ.len := by rw [length_eraseTwo w hw']; omega
    simp only [hw', ↓reduceIte]
    simp only [hel, hw, hlen, ↓reduceIte]
    rw [σ.cup_arcProd hwf hi A sA w hw, σ.cup_linSum hi A sA w hw, σ.cup_pairSum hwf hi A sA w hw]
    change _ = σ.factor * _ * bitSign (σ.const + _ + _)
    by_cases h0 : A (at' w (i + 1)) (at' w i) = 0
    · rw [h0]; ring
    · have hpar := hA _ _ h0
      have hsum : par (at' w i) + par (at' w (i + 1)) = sA := by
        rw [hpar]
        have key : ∀ a b : ZMod 2, a + (a + b) = b := by decide
        exact key _ _
      have hcancel : sA * (∑ k ∈ Finset.range σ.len,
            if k < i then par (at' (eraseTwo w i) k) else 0) +
          (∑ k ∈ Finset.range σ.len, if k < i then
            par (at' (eraseTwo w i) k) * (par (at' w i) + par (at' w (i + 1))) else 0) = 0 := by
        rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs
        · have key : ∀ a b : ZMod 2, b * a + a * b = 0 := by decide
          exact key _ _
        · simp
      have hexp : σ.const + (σ.linSum (par := par) (eraseTwo w i) + sA * ∑ k ∈ Finset.range σ.len,
            (if k < i then par (at' (eraseTwo w i) k) else 0)) +
          (σ.pairSum (par := par) (eraseTwo w i) + ∑ k ∈ Finset.range σ.len, if k < i then
            par (at' (eraseTwo w i) k) * (par (at' w i) + par (at' w (i + 1))) else 0) =
          σ.const + σ.linSum (par := par) (eraseTwo w i) + σ.pairSum (par := par) (eraseTwo w i) := by
        linear_combination hcancel
      rw [hexp]
      ring
  · have hne : ∀ h : i + 1 < w.length, (eraseTwo w i).length ≠ σ.len := fun h => by
      rw [length_eraseTwo w h]; omega
    by_cases hw' : i + 1 < w.length
    · simp only [hw', hne hw', hw, hlen, ↓reduceIte, mul_zero]
    · simp only [hw', hw, hlen, ↓reduceIte]

/-! ## A cap closing a curve -/

variable (par) in
/-- The state after a cap at `i` with kernel `A` closing the arc of the slots `i, i + 1`: the
closed curve contributes the scalar `Σ_{x,y} A y x M y x (-1)^{(lin_i + lin_{i+1}) p(x) + lin_{i+1} s}`,
and its pairs with the other slots, `p_k (p(x) + p(y)) = s p_k`, move to the linear terms. -/
def capClose (i : ℕ) (A : Matrix (Fin d) (Fin d) K) : ArcState K d where
  len := σ.len - 2
  ids k := σ.ids (ins2 i k)
  partner k := del2 i (σ.partner (ins2 i k))
  lin k := σ.lin (ins2 i k) + σ.shift (σ.ids i) * edgeCoef σ.ids i i k
  mat := σ.mat
  shift := σ.shift
  factor := σ.factor * ∑ x, ∑ y, A y x * σ.mat (σ.ids i) y x *
    bitSign ((σ.lin i + σ.lin (i + 1)) * par x + σ.lin (i + 1) * σ.shift (σ.ids i))
  const := σ.const
  fresh := σ.fresh

/-- A skipped position is within the enlarged width. -/
theorem ins2_lt_len {i n k : ℕ} (hk : k < n) : ins2 i k < n + 2 := by
  simp only [ins2]; split_ifs <;> omega

/-- When `i` and `i + 1` are partners, no other leg is partnered with them. -/
theorem partner_ins2_ne (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i = i + 1) {k : ℕ}
    (hk : k < σ.len - 2) : σ.partner (ins2 i k) ≠ i ∧ σ.partner (ins2 i k) ≠ i + 1 := by
  have hp' : σ.partner (i + 1) = i := by rw [← hp]; exact hwf.partner_partner i (by omega)
  have hlt : ins2 i k < σ.len := by
    have := ins2_lt_len (i := i) hk; omega
  have hpp := hwf.partner_partner (ins2 i k) hlt
  constructor
  · intro h
    rw [h, hp] at hpp
    exact ins2_ne_right i k hpp.symm
  · intro h
    rw [h, hp'] at hpp
    exact ins2_ne_left i k hpp.symm

/-- The arc product after closing a cap on partner legs. -/
theorem capClose_arcProd (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i = i + 1)
    (A : Matrix (Fin d) (Fin d) K) (w : List (Fin d)) (hw : w.length = σ.len - 2) (x y : Fin d) :
    σ.arcProd (insertTwo w i x y) =
      (σ.capClose par i A).arcProd w * σ.mat (σ.ids i) y x := by
  have hp' : σ.partner (i + 1) = i := by rw [← hp]; exact hwf.partner_partner i (by omega)
  have hiw : i ≤ w.length := by omega
  have hlen : σ.len = (σ.len - 2) + 2 := by omega
  rw [arcProd, hlen, prod_range_ins2 _ (show i ≤ σ.len - 2 by omega)]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k < σ.len - 2 := Finset.mem_range.mp hk
    obtain ⟨hq1, hq2⟩ := σ.partner_ins2_ne hwf hi hp hk'
    have hq := ins2_del2 hq1 hq2
    change _ = if k < del2 i (σ.partner (ins2 i k)) then σ.mat (σ.ids (ins2 i k))
      (at' w (del2 i (σ.partner (ins2 i k)))) (at' w k) else 1
    conv_lhs => rw [← hq]
    simp only [ins2_lt_iff, at'_insertTwo_ins2 w hiw]
  · simp only [hp, hp', lt_add_one, show ¬ i + 1 < i by omega, ↓reduceIte, mul_one]
    rw [at'_insertTwo_right w hiw, at'_insertTwo_left w hiw]

/-- For legs `i` and `i + 1` on the same arc, the edge coefficient from `i` to `i + 1` equals the
    edge coefficient from `i` to itself. -/
theorem edgeCoef_succ_eq {ids : ℕ → ℕ} {i : ℕ} (h : ids (i + 1) = ids i) (k : ℕ) :
    edgeCoef ids i (i + 1) k = edgeCoef ids i i k := by
  have h1 : ins2 i k < i + 1 ↔ ins2 i k < i := by
    have := ins2_ne_left i k; constructor <;> intro <;> omega
  have h2 : i + 1 < ins2 i k ↔ i < ins2 i k := by
    have := ins2_ne_right i k; have := ins2_ne_left i k; constructor <;> intro <;> omega
  simp only [edgeCoef, h, h1, h2]

/-- **A cap closing a curve** moves the arc state by `capClose`. -/
theorem step_cap_close (hwf : σ.WF) (hh : σ.Homog par) {i : ℕ} (hi : i + 1 < σ.len)
    (hp : σ.partner i = i + 1) (A : Matrix (Fin d) (Fin d) K) :
    step par (.cap i A) (σ.eval (par := par)) = (σ.capClose par i A).eval (par := par) := by
  funext w
  simp only [step, eval]
  have hlen : (σ.capClose par i A).len = σ.len - 2 := rfl
  by_cases hw : w.length = σ.len - 2
  · have hiw : i ≤ w.length := by omega
    have hins : ∀ x y, (insertTwo w i x y).length = σ.len := fun x y => by
      rw [length_insertTwo w hiw]; omega
    simp only [hiw, ↓reduceIte]
    simp only [hins, hw, hlen, ↓reduceIte]
    have hlen2 : σ.len = (σ.len - 2) + 2 := by omega
    have hid1 : σ.ids (i + 1) = σ.ids i := by rw [← hp]; exact hwf.ids_partner i (by omega)
    set E : ℕ → ZMod 2 := fun k => edgeCoef σ.ids i i k with hE
    have hlinI : ∀ x y, σ.linSum (par := par) (insertTwo w i x y) =
        ∑ k ∈ Finset.range (σ.len - 2), σ.lin (ins2 i k) * par (at' w k) +
          (σ.lin i * par x + σ.lin (i + 1) * par y) := by
      intro x y
      rw [linSum, hlen2, sum_range_ins2 _ (show i ≤ σ.len - 2 by omega)]
      simp only [at'_insertTwo_ins2 w hiw, at'_insertTwo_left w hiw, at'_insertTwo_right w hiw]
      congr 1
    have hpairI : ∀ x y, σ.pairSum (par := par) (insertTwo w i x y) =
        (σ.capClose par i A).pairSum (par := par) w +
          ∑ k ∈ Finset.range (σ.len - 2), (E k * par (at' w k) * par x + E k * par (at' w k) * par y) := by
      intro x y
      rw [pairSum, hlen2, pairSum_split σ.ids (fun a => par (at' (insertTwo w i x y) a))
        (show i ≤ σ.len - 2 by omega)]
      simp only [at'_insertTwo_ins2 w hiw, at'_insertTwo_left w hiw, at'_insertTwo_right w hiw,
        hid1, lt_irrefl, ↓reduceIte, add_zero, edgeCoef_succ_eq hid1, hE]
      rfl
    have hlinC : (σ.capClose par i A).linSum (par := par) w =
        ∑ k ∈ Finset.range (σ.len - 2), σ.lin (ins2 i k) * par (at' w k) +
          σ.shift (σ.ids i) * ∑ k ∈ Finset.range (σ.len - 2), E k * par (at' w k) := by
      simp only [linSum, capClose, add_mul, Finset.sum_add_distrib, Finset.mul_sum, hE]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hterm : ∀ x y, A y x * (σ.factor * σ.arcProd (insertTwo w i x y) *
        bitSign (σ.const + σ.linSum (par := par) (insertTwo w i x y) +
          σ.pairSum (par := par) (insertTwo w i x y))) =
        (σ.factor * (σ.capClose par i A).arcProd w * bitSign ((σ.capClose par i A).const +
          (σ.capClose par i A).linSum (par := par) w + (σ.capClose par i A).pairSum (par := par) w)) *
        (A y x * σ.mat (σ.ids i) y x *
          bitSign ((σ.lin i + σ.lin (i + 1)) * par x + σ.lin (i + 1) * σ.shift (σ.ids i))) := by
      intro x y
      rw [σ.capClose_arcProd hwf hi hp A w hw x y]
      by_cases h0 : σ.mat (σ.ids i) y x = 0
      · rw [h0]; ring
      · have hpar := hh i (by omega) x y h0
        have hsgn : σ.const + σ.linSum (par := par) (insertTwo w i x y) +
            σ.pairSum (par := par) (insertTwo w i x y) =
            ((σ.capClose par i A).const + (σ.capClose par i A).linSum (par := par) w +
              (σ.capClose par i A).pairSum (par := par) w) +
            ((σ.lin i + σ.lin (i + 1)) * par x + σ.lin (i + 1) * σ.shift (σ.ids i)) := by
          rw [hlinI, hpairI, hlinC, hpar]
          have hsum : ∑ k ∈ Finset.range (σ.len - 2),
              (E k * par (at' w k) * par x + E k * par (at' w k) * (par x + σ.shift (σ.ids i))) =
              σ.shift (σ.ids i) * ∑ k ∈ Finset.range (σ.len - 2), E k * par (at' w k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have key : ∀ a b c : ZMod 2, a * b + a * (b + c) = c * a := by decide
            simpa only [mul_assoc] using key (E k * par (at' w k)) (par x) (σ.shift (σ.ids i))
          rw [hsum]
          change _ = σ.const + _ + _ + _
          ring
        rw [hsgn, bitSign_add]
        change _ = σ.factor * _ * _ * _
        ring
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y]
    simp only [← Finset.mul_sum]
    change _ = σ.factor * _ * _ * _
    ring
  · have hins : ∀ x y, (insertTwo w i x y).length ≠ σ.len := fun x y => by
      simp only [insertTwo, List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega
    simp only [hins, hw, hlen, ↓reduceIte, mul_zero, Finset.sum_const_zero, ite_self]

/-! ## A cap joining two arcs -/

/-- The matrix of the first joined arc, from the far end `a` to the capped slot `i`. -/
def matP (i : ℕ) : Matrix (Fin d) (Fin d) K :=
  if σ.partner i < i then σ.mat (σ.ids i) else (σ.mat (σ.ids i))ᵀ

/-- The matrix of the second joined arc, from the capped slot `i + 1` to the far end `b`. -/
def matQ (i : ℕ) : Matrix (Fin d) (Fin d) K :=
  if i + 1 < σ.partner (i + 1) then σ.mat (σ.ids (i + 1)) else (σ.mat (σ.ids (i + 1)))ᵀ

/-- The pair coefficients entering the joined arc. -/
def mergeG (i k : ℕ) : ZMod 2 :=
  posCoef (del2 i (σ.partner (i + 1))) (σ.ids i) k (σ.ids (ins2 i k)) +
    posCoef (del2 i (σ.partner (i + 1))) (σ.ids (i + 1)) k (σ.ids (ins2 i k))

/-- The coefficient of the pairs of an old slot with the two capped slots, less `mergeG`. -/
def mergeD (i k : ℕ) : ZMod 2 :=
  posCoef i (σ.ids i) (ins2 i k) (σ.ids (ins2 i k)) +
    posCoef (i + 1) (σ.ids (i + 1)) (ins2 i k) (σ.ids (ins2 i k)) + σ.mergeG i k

/-- The state after a cap at `i` with kernel `A` (homogeneous of shift `sA`) joining two distinct
arcs, the arc of `i` (far end `a`) and the arc of `i + 1` (far end `b`): the joined arc keeps the
identifier of the first, its matrix is `M_Q A M_P` from `a` to `b` (transposed if `b < a`), and
the sign terms of the two capped slots are moved to the joined arc's ends. -/
def mergeE (i : ℕ) (sA : ZMod 2) (k : ℕ) : ZMod 2 :=
  posCoef i (σ.ids i) (ins2 i k) (σ.ids (ins2 i k)) * σ.shift (σ.ids i) +
    posCoef (i + 1) (σ.ids (i + 1)) (ins2 i k) (σ.ids (ins2 i k)) * (σ.shift (σ.ids i) + sA) +
    σ.mergeG i k * (σ.shift (σ.ids i) + sA + σ.shift (σ.ids (i + 1)))

/-- The linear coefficient moved to the near end of the joined arc. -/
def mergeLam (i : ℕ) (sA : ZMod 2) : ZMod 2 :=
  σ.mergeD i (del2 i (σ.partner i)) +
    σ.mergeD i (del2 i (σ.partner (i + 1))) * (1 + (σ.shift (σ.ids i) + sA + σ.shift (σ.ids (i + 1)))) +
    σ.lin i + σ.lin (i + 1) + (if σ.ids i < σ.ids (i + 1) then 1 + sA else 0)

/-- The arc state after a cap at position `i` merges the strand through `i` with its partner. -/
def capMerge (i : ℕ) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) : ArcState K d :=
  let a' := del2 i (σ.partner i)
  let b' := del2 i (σ.partner (i + 1))
  let P := σ.ids i
  let Q := σ.ids (i + 1)
  let sP := σ.shift P
  let sR := σ.shift P + sA + σ.shift Q
  let C := σ.matQ i * A * σ.matP i
  { len := σ.len - 2
    ids := Function.update (fun k => σ.ids (ins2 i k)) b' P
    partner := fun k => if k = a' then b' else if k = b' then a' else del2 i (σ.partner (ins2 i k))
    lin := fun k => σ.lin (ins2 i k) + σ.mergeE i sA k + (if k = a' then σ.mergeLam i sA else 0)
    mat := Function.update σ.mat P (if σ.partner i < σ.partner (i + 1) then C else Cᵀ)
    shift := Function.update σ.shift P sR
    factor := σ.factor
    const := σ.const + σ.lin i * sP + σ.lin (i + 1) * (sP + sA) +
      (if P < Q then sP + sP * sA else 0)
    fresh := σ.fresh }

/-- The facts on the two joined arcs. -/
structure MergeFacts (i : ℕ) : Prop where
  a_lt : σ.partner i < σ.len
  b_lt : σ.partner (i + 1) < σ.len
  a_ne : σ.partner i ≠ i ∧ σ.partner i ≠ i + 1
  b_ne : σ.partner (i + 1) ≠ i ∧ σ.partner (i + 1) ≠ i + 1
  ab_ne : σ.partner i ≠ σ.partner (i + 1)
  ids_a : σ.ids (σ.partner i) = σ.ids i
  ids_b : σ.ids (σ.partner (i + 1)) = σ.ids (i + 1)
  PQ_ne : σ.ids i ≠ σ.ids (i + 1)
  other : ∀ j < σ.len, j ≠ i → j ≠ i + 1 → j ≠ σ.partner i → j ≠ σ.partner (i + 1) →
    σ.ids j ≠ σ.ids i ∧ σ.ids j ≠ σ.ids (i + 1) ∧ σ.partner j ≠ i ∧ σ.partner j ≠ i + 1

/-- Merging two adjacent non-partner legs of a well-formed state satisfies the merge facts. -/
theorem merge_facts (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1) :
    σ.MergeFacts i := by
  have hpi := hwf.partner_partner i (by omega)
  have hpi1 := hwf.partner_partner (i + 1) hi
  have hp' : σ.partner (i + 1) ≠ i := fun h => hp (by rw [h] at hpi1; exact hpi1)
  refine ⟨hwf.partner_lt i (by omega), hwf.partner_lt (i + 1) hi, ⟨hwf.partner_ne i (by omega), hp⟩,
    ⟨hp', hwf.partner_ne (i + 1) hi⟩, fun h => by
      have := congrArg σ.partner h; rw [hpi, hpi1] at this; omega,
    hwf.ids_partner i (by omega), hwf.ids_partner (i + 1) hi, σ.ids_ne_of_partner_ne hwf hi hp, ?_⟩
  intro j hj h1 h2 h3 h4
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hwf.ids_eq i (by omega) j hj h with h' | h' <;> contradiction
  · rcases hwf.ids_eq (i + 1) hi j hj h with h' | h' <;> contradiction
  · have := hwf.partner_partner j hj; rw [h] at this; exact h3 this.symm
  · have := hwf.partner_partner j hj; rw [h] at this; exact h4 this.symm

/-- The arc factors other than those of the two joined arcs, at a word of the shorter state. -/
def restMerge (i : ℕ) (w : List (Fin d)) : K :=
  ∏ k ∈ ((Finset.range (σ.len - 2)).erase (del2 i (σ.partner i))).erase (del2 i (σ.partner (i + 1))),
    if ins2 i k < σ.partner (ins2 i k) then
      σ.mat (σ.ids (ins2 i k)) (at' w (del2 i (σ.partner (ins2 i k)))) (at' w k) else 1

/-- A product over `n` positions splits off two positions. -/
theorem prod_two_erase {M : Type} [CommMonoid M] (f : ℕ → M) {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) :
    ∏ k ∈ Finset.range n, f k = f a * (f b * ∏ k ∈ ((Finset.range n).erase a).erase b, f k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr ha),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_range.mpr hb⟩)]

/-- The positions of the partners of two merged legs after deletion. -/
theorem merge_pos (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1) :
    ins2 i (del2 i (σ.partner i)) = σ.partner i ∧ ins2 i (del2 i (σ.partner (i + 1))) = σ.partner (i + 1) ∧
      del2 i (σ.partner i) < σ.len - 2 ∧ del2 i (σ.partner (i + 1)) < σ.len - 2 ∧
      del2 i (σ.partner i) ≠ del2 i (σ.partner (i + 1)) := by
  have F := σ.merge_facts hwf hi hp
  have ha := ins2_del2 F.a_ne.1 F.a_ne.2
  have hb := ins2_del2 F.b_ne.1 F.b_ne.2
  refine ⟨ha, hb, ?_, ?_, fun h => F.ab_ne (by rw [← ha, ← hb, h])⟩
  · have := F.a_lt; have := F.a_ne; simp only [del2]; split_ifs <;> omega
  · have := F.b_lt; have := F.b_ne; simp only [del2]; split_ifs <;> omega

/-- The arc product of the old arcs after merging by a cap. -/
theorem capMerge_arcProd_old (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1)
    (w : List (Fin d)) (hw : w.length = σ.len - 2) (x y : Fin d) :
    σ.arcProd (insertTwo w i x y) = σ.restMerge i w *
      (σ.matP i x (at' w (del2 i (σ.partner i))) *
        σ.matQ i (at' w (del2 i (σ.partner (i + 1)))) y) := by
  have F := σ.merge_facts hwf hi hp
  obtain ⟨ha, hb, ha', hb', hab⟩ := σ.merge_pos hwf hi hp
  have hiw : i ≤ w.length := by omega
  have hpa := hwf.partner_partner i (by omega)
  have hpb := hwf.partner_partner (i + 1) hi
  rw [arcProd, show σ.len = (σ.len - 2) + 2 by omega, prod_range_ins2 _ (show i ≤ σ.len - 2 by omega),
    prod_two_erase _ ha' hb' hab, ha, hb]
  have hrest : ∏ k ∈ ((Finset.range (σ.len - 2)).erase (del2 i (σ.partner i))).erase
      (del2 i (σ.partner (i + 1))), (if ins2 i k < σ.partner (ins2 i k) then
        σ.mat (σ.ids (ins2 i k)) (at' (insertTwo w i x y) (σ.partner (ins2 i k)))
          (at' (insertTwo w i x y) (ins2 i k)) else 1) = σ.restMerge i w := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkb := Finset.ne_of_mem_erase hk
    have hk2 := Finset.mem_of_mem_erase hk
    have hka := Finset.ne_of_mem_erase hk2
    have hkn := Finset.mem_range.mp (Finset.mem_of_mem_erase hk2)
    have hlt : ins2 i k < σ.len := by have := ins2_lt_len (i := i) hkn; omega
    have hxa : ins2 i k ≠ σ.partner i := fun h => hka (by rw [← del2_ins2 i k, h])
    have hxb : ins2 i k ≠ σ.partner (i + 1) := fun h => hkb (by rw [← del2_ins2 i k, h])
    obtain ⟨-, -, hq1, hq2⟩ := F.other _ hlt (ins2_ne_left i k) (ins2_ne_right i k) hxa hxb
    have hq := ins2_del2 hq1 hq2
    by_cases hc : ins2 i k < σ.partner (ins2 i k)
    · simp only [hc, ↓reduceIte]
      conv_lhs => rw [← hq]
      rw [at'_insertTwo_ins2 w hiw, at'_insertTwo_ins2 w hiw]
    · simp only [hc, ↓reduceIte]
  rw [hrest]
  have hPa : σ.ids (σ.partner i) = σ.ids i := F.ids_a
  have hQb : σ.ids (σ.partner (i + 1)) = σ.ids (i + 1) := F.ids_b
  have hu : at' (insertTwo w i x y) (σ.partner i) = at' w (del2 i (σ.partner i)) := by
    rw [← at'_insertTwo_ins2 w hiw x y, ha]
  have hv : at' (insertTwo w i x y) (σ.partner (i + 1)) = at' w (del2 i (σ.partner (i + 1))) := by
    rw [← at'_insertTwo_ins2 w hiw x y, hb]
  have hP : (if σ.partner i < σ.partner (σ.partner i) then σ.mat (σ.ids (σ.partner i))
      (at' (insertTwo w i x y) (σ.partner (σ.partner i))) (at' (insertTwo w i x y) (σ.partner i)) else 1) *
      (if i < σ.partner i then σ.mat (σ.ids i) (at' (insertTwo w i x y) (σ.partner i))
        (at' (insertTwo w i x y) i) else 1) = σ.matP i x (at' w (del2 i (σ.partner i))) := by
    rw [hpa, hPa, hu, at'_insertTwo_left w hiw]
    simp only [matP]
    by_cases hc : σ.partner i < i
    · simp [hc, not_lt.mpr (le_of_lt hc)]
    · have hc' : i < σ.partner i := by have := F.a_ne.1; omega
      simp [hc, hc', Matrix.transpose_apply]
  have hQ : (if σ.partner (i + 1) < σ.partner (σ.partner (i + 1)) then σ.mat (σ.ids (σ.partner (i + 1)))
      (at' (insertTwo w i x y) (σ.partner (σ.partner (i + 1))))
        (at' (insertTwo w i x y) (σ.partner (i + 1))) else 1) *
      (if i + 1 < σ.partner (i + 1) then σ.mat (σ.ids (i + 1)) (at' (insertTwo w i x y) (σ.partner (i + 1)))
        (at' (insertTwo w i x y) (i + 1)) else 1) =
      σ.matQ i (at' w (del2 i (σ.partner (i + 1)))) y := by
    rw [hpb, hQb, hv, at'_insertTwo_right w hiw]
    simp only [matQ]
    by_cases hc : i + 1 < σ.partner (i + 1)
    · simp [hc, not_lt.mpr (le_of_lt hc)]
    · have hc' : σ.partner (i + 1) < i + 1 := by have := F.b_ne.2; omega
      simp [hc, hc', Matrix.transpose_apply]
  rw [← hP, ← hQ]
  ring

/-- The arc product of the new arc after merging by a cap. -/
theorem capMerge_arcProd_new (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1)
    (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) (w : List (Fin d)) :
    (σ.capMerge i A sA).arcProd w = σ.restMerge i w *
      (σ.matQ i * A * σ.matP i) (at' w (del2 i (σ.partner (i + 1)))) (at' w (del2 i (σ.partner i))) := by
  have F := σ.merge_facts hwf hi hp
  obtain ⟨ha, hb, hA', hB', hab⟩ := σ.merge_pos hwf hi hp
  rw [arcProd, show (σ.capMerge i A sA).len = σ.len - 2 from rfl, prod_two_erase _ hA' hB' hab]
  have hrest : ∏ k ∈ ((Finset.range (σ.len - 2)).erase (del2 i (σ.partner i))).erase
      (del2 i (σ.partner (i + 1))),
      (if k < (σ.capMerge i A sA).partner k then (σ.capMerge i A sA).mat ((σ.capMerge i A sA).ids k)
        (at' w ((σ.capMerge i A sA).partner k)) (at' w k) else 1) = σ.restMerge i w := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkb := Finset.ne_of_mem_erase hk
    have hk2 := Finset.mem_of_mem_erase hk
    have hka := Finset.ne_of_mem_erase hk2
    have hkn := Finset.mem_range.mp (Finset.mem_of_mem_erase hk2)
    have hlt : ins2 i k < σ.len := by have := ins2_lt_len (i := i) hkn; omega
    have hxa : ins2 i k ≠ σ.partner i := fun h => hka (by rw [← del2_ins2 i k, h])
    have hxb : ins2 i k ≠ σ.partner (i + 1) := fun h => hkb (by rw [← del2_ins2 i k, h])
    obtain ⟨hidP, -, hq1, hq2⟩ := F.other _ hlt (ins2_ne_left i k) (ins2_ne_right i k) hxa hxb
    have hq := ins2_del2 hq1 hq2
    have hpk : (σ.capMerge i A sA).partner k = del2 i (σ.partner (ins2 i k)) := by
      simp only [capMerge, hka, hkb, ↓reduceIte]
    have hidk : (σ.capMerge i A sA).ids k = σ.ids (ins2 i k) := by
      simp only [capMerge, Function.update_of_ne hkb]
    have hmat : (σ.capMerge i A sA).mat (σ.ids (ins2 i k)) = σ.mat (σ.ids (ins2 i k)) := by
      simp only [capMerge, Function.update_of_ne hidP]
    have hcond : k < del2 i (σ.partner (ins2 i k)) ↔ ins2 i k < σ.partner (ins2 i k) := by
      conv_rhs => rw [← hq]
      exact (ins2_lt_iff i _ _).symm
    simp only [hpk, hidk, hmat, hcond]
  rw [hrest]
  have hpa : (σ.capMerge i A sA).partner (del2 i (σ.partner i)) = del2 i (σ.partner (i + 1)) := by
    simp only [capMerge, ↓reduceIte]
  have hpb : (σ.capMerge i A sA).partner (del2 i (σ.partner (i + 1))) = del2 i (σ.partner i) := by
    simp only [capMerge, Ne.symm hab, ↓reduceIte]
  have hida : (σ.capMerge i A sA).ids (del2 i (σ.partner i)) = σ.ids i := by
    simp only [capMerge]
    rw [Function.update_of_ne hab, ha]
    exact F.ids_a
  have hidb : (σ.capMerge i A sA).ids (del2 i (σ.partner (i + 1))) = σ.ids i := by
    simp only [capMerge, Function.update_self]
  have hmatP : (σ.capMerge i A sA).mat (σ.ids i) =
      if σ.partner i < σ.partner (i + 1) then σ.matQ i * A * σ.matP i
      else (σ.matQ i * A * σ.matP i)ᵀ := by
    simp only [capMerge, Function.update_self]
  have hord : del2 i (σ.partner i) < del2 i (σ.partner (i + 1)) ↔ σ.partner i < σ.partner (i + 1) := by
    rw [← ins2_lt_iff i, ha, hb]
  rw [hpa, hpb, hida, hidb, hmatP]
  by_cases hc : σ.partner i < σ.partner (i + 1)
  · have hc' := hord.mpr hc
    simp only [hc', hc, ↓reduceIte, not_lt.mpr (le_of_lt hc')]
    ring
  · have hc' : ¬ del2 i (σ.partner i) < del2 i (σ.partner (i + 1)) := fun h => hc (hord.mp h)
    have hc'' : del2 i (σ.partner (i + 1)) < del2 i (σ.partner i) := by omega
    simp only [hc', hc, hc'', ↓reduceIte, Matrix.transpose_apply, one_mul]
    ring

/-- The linear sum after inserting two entries. -/
theorem linSum_insertTwo {i : ℕ} (w : List (Fin d)) (hiw : i ≤ w.length) (hlen : σ.len = w.length + 2)
    (x y : Fin d) :
    σ.linSum (par := par) (insertTwo w i x y) =
      ∑ k ∈ Finset.range w.length, σ.lin (ins2 i k) * par (at' w k) +
        (σ.lin i * par x + σ.lin (i + 1) * par y) := by
  rw [linSum, hlen, sum_range_ins2 _ hiw]
  simp only [at'_insertTwo_ins2 w hiw, at'_insertTwo_left w hiw, at'_insertTwo_right w hiw]

/-- The pair sum after inserting two entries. -/
theorem pairSum_insertTwo {i : ℕ} (w : List (Fin d)) (hiw : i ≤ w.length) (hlen : σ.len = w.length + 2)
    (x y : Fin d) :
    σ.pairSum (par := par) (insertTwo w i x y) =
      ∑ k ∈ Finset.range w.length, ∑ l ∈ Finset.range w.length,
          (if k < l ∧ σ.ids (ins2 i k) < σ.ids (ins2 i l) then par (at' w k) * par (at' w l) else 0) +
        ∑ k ∈ Finset.range w.length,
          (posCoef i (σ.ids i) (ins2 i k) (σ.ids (ins2 i k)) * par (at' w k) * par x +
            posCoef (i + 1) (σ.ids (i + 1)) (ins2 i k) (σ.ids (ins2 i k)) * par (at' w k) * par y) +
        (if σ.ids i < σ.ids (i + 1) then par x * par y else 0) := by
  rw [pairSum, hlen, pairSum_split σ.ids (fun a => par (at' (insertTwo w i x y) a)) hiw]
  simp only [at'_insertTwo_ins2 w hiw, at'_insertTwo_left w hiw, at'_insertTwo_right w hiw]
  rfl

/-- The merge coefficient vanishes away from the merged legs. -/
theorem mergeD_eq_zero (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1) {k : ℕ}
    (hk : k < σ.len - 2) (hka : k ≠ del2 i (σ.partner i)) (hkb : k ≠ del2 i (σ.partner (i + 1))) :
    σ.mergeD i k = 0 := by
  have F := σ.merge_facts hwf hi hp
  obtain ⟨ha, hb, -, -, -⟩ := σ.merge_pos hwf hi hp
  have hlt : ins2 i k < σ.len := by have := ins2_lt_len (i := i) hk; omega
  have hxa : ins2 i k ≠ σ.partner i := fun h => hka (by rw [← del2_ins2 i k, h])
  have hxb : ins2 i k ≠ σ.partner (i + 1) := fun h => hkb (by rw [← del2_ins2 i k, h])
  obtain ⟨hP, hQ, -, -⟩ := F.other _ hlt (ins2_ne_left i k) (ins2_ne_right i k) hxa hxb
  have hint := interleave_coef (b := σ.partner (i + 1)) (ins2_ne_left i k) (ins2_ne_right i k) hxb hP hQ
  have hG1 := posCoef_ins2 i (del2 i (σ.partner (i + 1))) (σ.ids i) k (σ.ids (ins2 i k))
  have hG2 := posCoef_ins2 i (del2 i (σ.partner (i + 1))) (σ.ids (i + 1)) k (σ.ids (ins2 i k))
  rw [hb] at hG1 hG2
  simp only [mergeD, mergeG]
  rw [← hG1, ← hG2, hint]
  exact zmod2_add_self _

/-- The sign of a cap merge. -/
theorem capMerge_sign (hwf : σ.WF) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1)
    (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2) (w : List (Fin d)) (hw : w.length = σ.len - 2)
    (x y : Fin d) (hx : par x = par (at' w (del2 i (σ.partner i))) + σ.shift (σ.ids i))
    (hy : par y = par x + sA)
    (hv : par (at' w (del2 i (σ.partner (i + 1)))) = par y + σ.shift (σ.ids (i + 1))) :
    σ.const + σ.linSum (par := par) (insertTwo w i x y) + σ.pairSum (par := par) (insertTwo w i x y) =
      (σ.capMerge i A sA).const + (σ.capMerge i A sA).linSum (par := par) w +
        (σ.capMerge i A sA).pairSum (par := par) w := by
  have F := σ.merge_facts hwf hi hp
  obtain ⟨ha, hb, hA', hB', hab⟩ := σ.merge_pos hwf hi hp
  have hiw : i ≤ w.length := by omega
  have hlen : σ.len = w.length + 2 := by omega
  rw [σ.linSum_insertTwo w hiw hlen, σ.pairSum_insertTwo w hiw hlen]
  set n := w.length with hn
  set a' := del2 i (σ.partner i)
  set b' := del2 i (σ.partner (i + 1))
  set pu := par (at' w a')
  set pv := par (at' w b')
  set Si := ∑ k ∈ Finset.range n, posCoef i (σ.ids i) (ins2 i k) (σ.ids (ins2 i k)) * par (at' w k)
  set Si1 := ∑ k ∈ Finset.range n,
    posCoef (i + 1) (σ.ids (i + 1)) (ins2 i k) (σ.ids (ins2 i k)) * par (at' w k)
  set Gs := ∑ k ∈ Finset.range n, σ.mergeG i k * par (at' w k)
  set L := ∑ k ∈ Finset.range n, σ.lin (ins2 i k) * par (at' w k)
  set PF0 := ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
    (if k < l ∧ σ.ids (ins2 i k) < σ.ids (ins2 i l) then par (at' w k) * par (at' w l) else 0)
  have hlen' : (σ.capMerge i A sA).len = n := by simp only [capMerge, hn]; omega
  -- the bilinear sum of the joined state
  have hpair' : (σ.capMerge i A sA).pairSum (par := par) w = PF0 + pv * Gs := by
    rw [pairSum, hlen']
    have h := pf_update (fun k => σ.ids (ins2 i k)) (fun k => par (at' w k)) (show b' < n by omega)
      (σ.ids i)
    change ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, (if k < l ∧
      Function.update (fun k => σ.ids (ins2 i k)) b' (σ.ids i) k <
      Function.update (fun k => σ.ids (ins2 i k)) b' (σ.ids i) l then
        par (at' w k) * par (at' w l) else 0) = _
    rw [h, hb, F.ids_b]
    rfl
  -- the linear sum of the joined state
  have hlin' : (σ.capMerge i A sA).linSum (par := par) w =
      L + (σ.shift (σ.ids i) * Si + (σ.shift (σ.ids i) + sA) * Si1 +
        (σ.shift (σ.ids i) + sA + σ.shift (σ.ids (i + 1))) * Gs) + σ.mergeLam i sA * pu := by
    have hmid : ∑ k ∈ Finset.range n, σ.mergeE i sA k * par (at' w k) =
        σ.shift (σ.ids i) * Si + (σ.shift (σ.ids i) + sA) * Si1 +
          (σ.shift (σ.ids i) + sA + σ.shift (σ.ids (i + 1))) * Gs := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [mergeE]; ring
    rw [linSum, hlen']
    have ha'n : del2 i (σ.partner i) < n := by omega
    simp only [capMerge, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, hmid, ha'n, ↓reduceIte]
    rfl
  -- the relation of the three sums
  have hrel : Si + Si1 + Gs = σ.mergeD i a' * pu + σ.mergeD i b' * pv := by
    simp only [Si, Si1, Gs, ← Finset.sum_add_distrib]
    have hpt : ∀ k ∈ Finset.range n, posCoef i (σ.ids i) (ins2 i k) (σ.ids (ins2 i k)) * par (at' w k) +
        posCoef (i + 1) (σ.ids (i + 1)) (ins2 i k) (σ.ids (ins2 i k)) * par (at' w k) +
          σ.mergeG i k * par (at' w k) = σ.mergeD i k * par (at' w k) := fun k _ => by
      simp only [mergeD]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_eq_add a' b' hab]
    · intro k hk hne
      rw [σ.mergeD_eq_zero hwf hi hp (by have := Finset.mem_range.mp hk; omega) hne.1 hne.2, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hxu : par x = pu + σ.shift (σ.ids i) := hx
  have hyu : par y = pu + σ.shift (σ.ids i) + sA := by rw [hy, hxu]
  have hvu : pv = pu + σ.shift (σ.ids i) + sA + σ.shift (σ.ids (i + 1)) := by
    rw [hv, hyu]
  have hGs : Gs = Si + Si1 + (σ.mergeD i a' * pu + σ.mergeD i b' * pv) := by
    have h2 : ∀ a b c e : ZMod 2, a + b + c = e → c = a + b + e := by decide
    exact h2 _ _ _ _ hrel
  have hmidL : ∑ k ∈ Finset.range n,
      (posCoef i (σ.ids i) (ins2 i k) (σ.ids (ins2 i k)) * par (at' w k) * par x +
        posCoef (i + 1) (σ.ids (i + 1)) (ins2 i k) (σ.ids (ins2 i k)) * par (at' w k) * par y) =
      par x * Si + par y * Si1 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hconst : (σ.capMerge i A sA).const = σ.const + σ.lin i * σ.shift (σ.ids i) +
      σ.lin (i + 1) * (σ.shift (σ.ids i) + sA) +
      (if σ.ids i < σ.ids (i + 1) then 1 else 0) * (σ.shift (σ.ids i) + σ.shift (σ.ids i) * sA) := by
    simp only [capMerge, ite_mul, one_mul, zero_mul]
  have hlam : σ.mergeLam i sA = σ.mergeD i a' + σ.mergeD i b' *
      (1 + (σ.shift (σ.ids i) + sA + σ.shift (σ.ids (i + 1)))) + σ.lin i + σ.lin (i + 1) +
      (if σ.ids i < σ.ids (i + 1) then 1 else 0) * (1 + sA) := by
    simp only [mergeLam, ite_mul, one_mul, zero_mul]
    rfl
  have hc : (if σ.ids i < σ.ids (i + 1) then par x * par y else 0) =
      (if σ.ids i < σ.ids (i + 1) then 1 else 0) * (par x * par y) := by
    split_ifs <;> simp
  rw [hpair', hlin', hmidL, hconst, hlam, hc, hGs, hvu, hxu, hyu]
  have key := merge_algebra (σ.lin i) (σ.lin (i + 1)) Si Si1
    (if σ.ids i < σ.ids (i + 1) then 1 else 0) pu (σ.shift (σ.ids i)) sA (σ.shift (σ.ids (i + 1)))
    (σ.mergeD i a') (σ.mergeD i b')
  linear_combination key

/-- A nonzero entry of the left merge matrix shifts parities by the arc shift. -/
theorem matP_par (hwf : σ.WF) (hh : σ.Homog par) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1)
    (x u : Fin d) (h : σ.matP i x u ≠ 0) : par x = par u + σ.shift (σ.ids i) := by
  have F := σ.merge_facts hwf hi hp
  have hpa := hwf.partner_partner i (by omega)
  simp only [matP] at h
  split_ifs at h with hc
  · have := hh (σ.partner i) F.a_lt u x (by rw [F.ids_a]; exact h)
    rw [this, F.ids_a]
  · have hc' : i < σ.partner i := by have := F.a_ne.1; omega
    have := hh i (by omega) x u h
    rw [this]
    have key : ∀ a b : ZMod 2, a = a + b + b := by decide
    exact key _ _

/-- A nonzero entry of the right merge matrix shifts parities by the arc shift. -/
theorem matQ_par (hwf : σ.WF) (hh : σ.Homog par) {i : ℕ} (hi : i + 1 < σ.len) (hp : σ.partner i ≠ i + 1)
    (v y : Fin d) (h : σ.matQ i v y ≠ 0) : par v = par y + σ.shift (σ.ids (i + 1)) := by
  have F := σ.merge_facts hwf hi hp
  have hpb := hwf.partner_partner (i + 1) hi
  simp only [matQ] at h
  split_ifs at h with hc
  · exact hh (i + 1) hi y v h
  · have hc' : σ.partner (i + 1) < i + 1 := by have := F.b_ne.2; omega
    have := hh (σ.partner (i + 1)) F.b_lt v y (by rw [F.ids_b]; exact h)
    rw [F.ids_b] at this
    rw [this]
    have key : ∀ a b : ZMod 2, a = a + b + b := by decide
    exact key _ _

/-- **A cap joining two arcs** moves the arc state by `capMerge`. -/
theorem step_cap_merge (hwf : σ.WF) (hh : σ.Homog par) {i : ℕ} (hi : i + 1 < σ.len)
    (hp : σ.partner i ≠ i + 1) (A : Matrix (Fin d) (Fin d) K) (sA : ZMod 2)
    (hA : ∀ x y, A y x ≠ 0 → par y = par x + sA) :
    step par (.cap i A) (σ.eval (par := par)) = (σ.capMerge i A sA).eval (par := par) := by
  funext w
  simp only [step, eval]
  have hlen : (σ.capMerge i A sA).len = σ.len - 2 := rfl
  by_cases hw : w.length = σ.len - 2
  · have hiw : i ≤ w.length := by omega
    have hins : ∀ x y, (insertTwo w i x y).length = σ.len := fun x y => by
      rw [length_insertTwo w hiw]; omega
    simp only [hiw, ↓reduceIte]
    simp only [hins, hw, hlen, ↓reduceIte]
    rw [σ.capMerge_arcProd_new hwf hi hp A sA w]
    set u := at' w (del2 i (σ.partner i))
    set v := at' w (del2 i (σ.partner (i + 1)))
    have hterm : ∀ x y, A y x * (σ.factor * σ.arcProd (insertTwo w i x y) *
        bitSign (σ.const + σ.linSum (par := par) (insertTwo w i x y) +
          σ.pairSum (par := par) (insertTwo w i x y))) =
        (σ.factor * σ.restMerge i w * bitSign ((σ.capMerge i A sA).const +
          (σ.capMerge i A sA).linSum (par := par) w + (σ.capMerge i A sA).pairSum (par := par) w)) *
        (σ.matQ i v y * A y x * σ.matP i x u) := by
      intro x y
      rw [σ.capMerge_arcProd_old hwf hi hp w hw x y]
      by_cases h0 : σ.matQ i v y * A y x * σ.matP i x u = 0
      · rw [h0, mul_zero]
        have : A y x * σ.matQ i v y * σ.matP i x u = 0 := by
          rw [show A y x * σ.matQ i v y * σ.matP i x u = σ.matQ i v y * A y x * σ.matP i x u by ring]
          exact h0
        linear_combination (σ.factor * σ.restMerge i w * bitSign (σ.const +
          σ.linSum (par := par) (insertTwo w i x y) + σ.pairSum (par := par) (insertTwo w i x y))) * this
      · have hQ : σ.matQ i v y ≠ 0 := fun h => h0 (by rw [h]; ring)
        have hA0 : A y x ≠ 0 := fun h => h0 (by rw [h]; ring)
        have hP : σ.matP i x u ≠ 0 := fun h => h0 (by rw [h]; ring)
        rw [σ.capMerge_sign hwf hi hp A sA w hw x y (σ.matP_par hwf hh hi hp x u hP) (hA x y hA0)
          (σ.matQ_par hwf hh hi hp v y hQ)]
        ring
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y]
    simp only [← Finset.mul_sum]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    change _ = σ.factor * _ * _
    ring_nf
  · have hins : ∀ x y, (insertTwo w i x y).length ≠ σ.len := fun x y => by
      simp only [insertTwo, List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega
    simp only [hins, hw, hlen, ↓reduceIte, mul_zero, Finset.sum_const_zero, ite_self]

end ArcState

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
