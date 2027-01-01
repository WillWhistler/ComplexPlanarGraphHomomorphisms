module

public import SymPlGH.Paper.Section15StepsCapsUncutHost
public import SymPlGH.Paper.Section15StepsLiftsWireCrossMate
public import SymPlGH.Paper.Section15StepsLiftsRuleL5Padding
public import SymPlGH.Paper.Section15StepsLiftsPaddingFaithful
public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed
public import SymPlGH.Paper.Section15StepsSingleLiftsEveryPlace
public import SymPlGH.Paper.Section15StepsLiftsConcatRuleShore

/-!
# Section 15.11, Lemma 15.52 ((10h)): the lift of a single wire passes the cups of a leg

The padding of the cup of `Vᵛ V` (of `V Vᵛ`) is the adjoint of the cap of the leg on the two middle letters of
`V Vᵛ V Vᵛ` (of `V V Vᵛ Vᵛ`), uncut, cut by the place at the ends (`padStringMap_cup`, `padStringMap_cup'`). So if the
caps of the leg, uncut, commute with the passages of the fine classes, the lift of a single wire passes the two cups
of the leg unchanged, and its passages respect their caps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {X₁ X₂ Dd : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype Dd] [DecidableEq Dd]

/-- **The adjoint of a map between the ranges carried by two passages is carried back.** -/
theorem passage_map_adjoint (c₁ : Matrix (X₁ × Dd) (Dd × X₁) ℂ) (c₂ : Matrix (X₂ × Dd) (Dd × X₂) ℂ)
    (Q₁ : Matrix X₁ X₁ ℂ) (Q₂ : Matrix X₂ X₂ ℂ) (U : Matrix X₁ X₂ ℂ) (h₁ : PassageOnRange Q₁ c₁)
    (h₂ : PassageOnRange Q₂ c₂) (hQ₁ : Q₁ᴴ = Q₁) (hQ₂ : Q₂ᴴ = Q₂) (hU₁ : Q₁ * U = U) (hU₂ : U * Q₂ = U)
    (h : c₁ * ((1 : Matrix Dd Dd ℂ) ⊗ₖ U) = (U ⊗ₖ (1 : Matrix Dd Dd ℂ)) * c₂) :
    c₂ * ((1 : Matrix Dd Dd ℂ) ⊗ₖ Uᴴ) = (Uᴴ ⊗ₖ (1 : Matrix Dd Dd ℂ)) * c₁ := by
  have hadj : ((1 : Matrix Dd Dd ℂ) ⊗ₖ Uᴴ) * c₁ᴴ = c₂ᴴ * (Uᴴ ⊗ₖ (1 : Matrix Dd Dd ℂ)) := by
    have e := congrArg conjTranspose h
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using e
  have hU1 : Uᴴ * Q₁ = Uᴴ := by rw [← hQ₁, ← conjTranspose_mul, hU₁]
  have hU2 : Q₂ * Uᴴ = Uᴴ := by rw [← hQ₂, ← conjTranspose_mul, hU₂]
  calc c₂ * ((1 : Matrix Dd Dd ℂ) ⊗ₖ Uᴴ)
      = c₂ * ((1 : Matrix Dd Dd ℂ) ⊗ₖ Uᴴ) * ((1 : Matrix Dd Dd ℂ) ⊗ₖ Q₁) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU1]
    _ = c₂ * (((1 : Matrix Dd Dd ℂ) ⊗ₖ Uᴴ) * c₁ᴴ) * c₁ := by rw [← h₁.1]; simp only [Matrix.mul_assoc]
    _ = (c₂ * c₂ᴴ) * (Uᴴ ⊗ₖ (1 : Matrix Dd Dd ℂ)) * c₁ := by rw [hadj]; simp only [Matrix.mul_assoc]
    _ = (Uᴴ ⊗ₖ (1 : Matrix Dd Dd ℂ)) * c₁ := by
        rw [h₂.2.1, ← Matrix.mul_kronecker_mul, hU2, Matrix.one_mul]

variable {Z₁ Z₂ : Type} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]

theorem mul_one_kron_apply_block (K : Matrix (Z₂ × Dd) (Dd × Z₂) ℂ) (P : Matrix Z₂ Z₁ ℂ) (t : Z₂) (a c : Dd) (t' : Z₁) :
    (K * ((1 : Matrix Dd Dd ℂ) ⊗ₖ P)) (t, a) (c, t') = (passageBlock K a c * P) t t' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, passageBlock]
  rw [Finset.sum_comm]
  simp

theorem kron_one_mul_apply_block (K : Matrix (Z₁ × Dd) (Dd × Z₁) ℂ) (P : Matrix Z₂ Z₁ ℂ) (t : Z₂) (a c : Dd) (t' : Z₁) :
    ((P ⊗ₖ (1 : Matrix Dd Dd ℂ)) * K) (t, a) (c, t') = (P * passageBlock K a c) t t' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, passageBlock]

end Generic

section Pad

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M

/-- The cup of `Vᵛ V` beside `𝒩 ⊗ ∅`: `cup e₀^* = 1 ⊗ Ω`. -/
theorem cupMap_emptyIns_eq :
    cupMap (shoreFamily M) (q := q) sort * (emptyIns (M := M) (sort := sort) (q := q))ᴴ =
      (1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [false, true]) (strType q []) ℂ from (legCapVec q)ᴴ) := by
  rw [cupMap_eq_kron, Matrix.mul_assoc, emptyIns_mul_adjoint, Matrix.mul_one]

/-- The list carried past `V` of `1 ⊗ f` is `1 ⊗ 1 ⊗ f`, for a map of the strings alone. -/
theorem vpad_one_kron {S S' : List Bool} (c : Matrix (strType q S') (strType q S) ℂ) (g : G) (x : Fin q)
    (t : strType q S') (g' : G) (x' : Fin q) (t' : strType q S) :
    vpad Ks sort ((1 : Matrix G G ℂ) ⊗ₖ c) (g, (x, t)) (g', (x', t')) =
      (if g = g' then 1 else 0) * (if x = x' then 1 else 0) * c t t' := by
  rw [vpad_apply]
  have hb : strCoordBlock sort ((1 : Matrix G G ℂ) ⊗ₖ c) t t' = c t t' • (1 : Matrix G G ℂ) := by
    ext z z'
    simp only [strCoordBlock, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hu := CodeFamily.cablePass_unitary (fun i => ((shoreKindCharts M).legCarrier true).pass (sort i))
    (fun i => ((shoreKindCharts M).legCarrier true).magic (sort i))
  rw [hb]
  have e : conjV Ks sort (c t t' • (1 : Matrix G G ℂ)) = c t t' • (1 : Matrix (G × Fin q) (G × Fin q) ℂ) := by
    unfold conjV
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    congr 1
    exact hu.2
  rw [e, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all <;> contradiction

variable (M sort) in
/-- The cap of the leg on the two middle letters of `V Vᵛ V Vᵛ` (`b = false`) or of `V V Vᵛ Vᵛ` (`b = true`), uncut,
read on the padded strings. -/
abbrev capMidP (b : Bool) : Matrix (G × strType q (padded [])) (G × strType q (padded [b, !b])) ℂ :=
  uncutCap M sort [true] [false] b

set_option maxHeartbeats 1600000 in
/-- **The padding before the cut of the cup of the two middle letters is the adjoint of the uncut cap.** -/
theorem padCore_cup (b : Bool) :
    padCore Ks sort ((1 : Matrix G G ℂ) ⊗ₖ
        (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ)) =
      (capMidP M sort b)ᴴ := by
  ext ⟨g, t⟩ ⟨g', t'⟩
  obtain ⟨x, y, z, w, ⟨⟩⟩ := t
  obtain ⟨x', w', ⟨⟩⟩ := t'
  have e1 : strAppendEquiv (q := q) [true] [false] (x', (w', ())) = ((x', ()), (w', ())) := rfl
  have e2 : strAppendEquiv (q := q) [true] ([b, !b] ++ [false]) (x, (y, (z, (w, ())))) =
      ((x, ()), (y, (z, (w, ())))) := rfl
  have e3 : strAppendEquiv (q := q) [b, !b] [false] (y, (z, (w, ()))) = ((y, (z, ())), (w, ())) := rfl
  simp only [capMidP, Matrix.conjTranspose_apply, uncutCap, Matrix.of_apply, e1, e2, e3]
  have hv := vpad_one_kron (M := M) (sort := sort) (S := []) (S' := [b, !b])
    (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ) g x (y, (z, ())) g' x' ()
  change vpad Ks sort ((1 : Matrix G G ℂ) ⊗ₖ
        (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ)) (g, (x, (y, (z, ()))))
        (g', (x', ())) * (1 : Matrix (strType q [false]) (strType q [false]) ℂ) (w, ()) (w', ()) = _
  erw [hv]
  change ((if g = g' then (1 : ℂ) else 0) * (if x = x' then 1 else 0) * star (if y = z then (1 : ℂ) else 0)) *
      (1 : Matrix (strType q [false]) (strType q [false]) ℂ) (w, ()) (w', ()) = _
  rw [show (1 : Matrix (strType q [false]) (strType q [false]) ℂ) (w, ()) (w', ()) = if w = w' then 1 else 0 by
    change (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) (w, ()) (w', ()) = _
    rw [Matrix.one_apply]; simp]
  have hP : (strAppendEquiv (q := q) [true] [false] (x', (w', ())) =
      ((strAppendEquiv (q := q) [true] ([b, !b] ++ [false]) (x, (y, (z, (w, ()))))).1,
        (strAppendEquiv (q := q) [b, !b] [false]
          (strAppendEquiv (q := q) [true] ([b, !b] ++ [false]) (x, (y, (z, (w, ()))))).2).2)) ↔
      (x' = x ∧ w' = w) := by
    change ((x', ()), (w', ())) = ((x, ()), (w, ())) ↔ _
    simp
  simp only [hP]
  by_cases h1 : g = g' <;> by_cases h2 : x = x' <;> by_cases h3 : y = z <;> by_cases h4 : w = w' <;>
    simp [h1, h2, h3, h4, eq_comm]
  all_goals first | rfl | exact h3 | exact (ite_eq_right h1).symm |
    (split_ifs <;> first | rfl | exact (ite_eq_left h1).symm | exact absurd rfl ‹_› | exact absurd h1 ‹_›)

/-- The insertion of the cup of the strings commutes with the two actions. -/
theorem cupIns_acts (b : Bool) :
    (∀ η, ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ)) *
        adjLeft (shoreFamily M) sort η =
      adjLeft (shoreFamily M) sort η *
        ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ))) ∧
    (∀ η, ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ)) *
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [b, !b]) η *
        ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ))) := by
  refine ⟨fun η => ?_, fun η => ?_⟩
  · simp only [adjLeft, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  · cases b
    · exact adjRight_carrierHom sort _ _ _ (legCap_hom M).adjoint η
    · exact adjRight_carrierHom sort _ _ _ (legCap'_hom M).adjoint η

variable (hpc : IsPlace M sort pc)
include hpc

/-- **The padding of the cup of the two middle letters is the adjoint of the uncut cap**, cut by the place:
`cup⁺ = (cap)^*` on `(V Vᵛ)^c → (V b !b Vᵛ)^c`. -/
theorem padStringMap_cup (b : Bool) :
    padStringMap (K := Ks) (sort := sort) (pc := pc) [] [b, !b]
        ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ)) =
      (show Matrix (G × strType q (padded [b, !b])) (G × strType q (padded [])) ℂ from
        (uncutCapAt M sort pc [true] [false] b)ᴴ) := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legs hpc
  set f := (1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ)
    with hf
  obtain ⟨hfl, hfr⟩ := cupIns_acts (M := M) (sort := sort) b
  have h1 : padStringMap (K := Ks) (sort := sort) (pc := pc) [] [b, !b] f * padConc Ks sort [] =
      padConc Ks sort [b, !b] * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs Ks sort pc) := by
    unfold padStringMap
    rw [Matrix.mul_assoc, Matrix.mul_assoc, legsMap_gram (K := Ks) (pc := pc) [] [b, !b] f hfl hfr,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, padConc_coisometry, Matrix.one_mul]
  have h2 : padConc Ks sort [b, !b] * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs Ks sort pc) =
      padCore Ks sort f * returning Ks sort pc (padded []) * padConc Ks sort [] := by
    rw [show (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs Ks sort pc =
        (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ legHs Ks sort pc) by
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, padConc_one_kron Ks sort f hfl hfr, Matrix.mul_assoc, ← returning_padConc,
      ← Matrix.mul_assoc]
  have h3 : padStringMap (K := Ks) (sort := sort) (pc := pc) [] [b, !b] f =
      padCore Ks sort f * returning Ks sort pc (padded []) := by
    have k := congrArg (fun X => X * (padConc Ks sort [])ᴴ) (h1.trans h2)
    simp only [Matrix.mul_assoc, padConc_coisometry, Matrix.mul_one] at k
    exact k
  have h4 : returning Ks sort pc (padded [b, !b]) * padStringMap (K := Ks) (sort := sort) (pc := pc) [] [b, !b] f =
      padStringMap (K := Ks) (sort := sort) (pc := pc) [] [b, !b] f := by
    unfold padStringMap
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, returning_padConc, Matrix.mul_assoc (padConc Ks sort [b, !b]),
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP, hQ, Matrix.one_mul]
  change _ = (returning Ks sort pc (padded []) * capMidP M sort b * returning Ks sort pc (padded [b, !b]))ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, returning_herm_of hpc, returning_herm_of hpc,
    ← padCore_cup, ← hf, ← h3]
  exact h4.symm

end Pad

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Ks" => shoreKindCharts M

theorem finePassOf_onRange_cut {T : List Bool} (W : FinePasses Ks sort (shoreFineWires M d) pc T) (bw : Bool) :
    PassageOnRange (returning Ks sort pc T) (finePassOf W bw) := by
  cases bw
  · exact W.onRangeL
  · exact W.onRangeR

/-- **The lift of a single wire respects the cup of the two middle letters** (Lemma 15.52): if the uncut cap commutes
with the passages of the fine classes of the side `bw`, then `R_{X,[b, !b]} (1 ⊗ cup) = (cup ⊗ 1) R_{X,∅}`. -/
theorem lift_anchor_cup (hpc : IsPlace M sort pc) (bw b : Bool)
    (hfine : finePassOf (FPc (padded [])) bw *
        ((1 : Matrix (fineWire d bw) (fineWire d bw) ℂ) ⊗ₖ
          (show Matrix (G × strType q (padded [])) (G × strType q (padded [b, !b])) ℂ from
            uncutCapAt M sort pc [true] [false] b)) =
      ((show Matrix (G × strType q (padded [])) (G × strType q (padded [b, !b])) ℂ from
          uncutCapAt M sort pc [true] [false] b) ⊗ₖ (1 : Matrix (fineWire d bw) (fineWire d bw) ℂ)) *
        finePassOf (FPc (padded [b, !b])) bw)
    (Pw : LiftedString (FP := fun T => FPc (padded T)) [(bw, false)]) :
    anchorRule Pw [] [b, !b]
      ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ)) := by
  obtain ⟨hP, hQ, hM, hH, -⟩ := isPlace_legs hpc
  set U := (show Matrix (G × strType q (padded [])) (G × strType q (padded [b, !b])) ℂ from
    uncutCapAt M sort pc [true] [false] b) with hUdef
  set R2 := returning Ks sort pc (padded []) with hR2
  set R4 := returning Ks sort pc (padded [b, !b]) with hR4
  have hUe : U = R2 * capMidP M sort b * R4 := rfl
  have hR2i := returning_idem_of hpc (padded [])
  have hR4i := returning_idem_of hpc (padded [b, !b])
  have hU1 : R2 * U = U := by rw [hUe, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR2i]
  have hU2 : U * R4 = U := by rw [hUe, Matrix.mul_assoc, hR4i]
  have hR4h : R4ᴴ = R4 := returning_herm_of hpc _
  have hR2h : R2ᴴ = R2 := returning_herm_of hpc _
  have hF := passage_map_adjoint _ _ R2 R4 U (finePassOf_onRange_cut (FPc (padded [])) bw)
    (finePassOf_onRange_cut (FPc (padded [b, !b])) bw) hR2h hR4h hU1 hU2 hfine
  have hFp : padStringMap (K := Ks) (sort := sort) (pc := pc) [] [b, !b]
      ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [b, !b]) (strType q []) ℂ from (legCapVec q)ᴴ)) = Uᴴ :=
    padStringMap_cup (M := M) (sort := sort) (pc := pc) hpc b
  have hR4U : R4 * Uᴴ = Uᴴ := by
    conv_lhs => rw [← hR4h]
    rw [← Matrix.conjTranspose_mul, hU2]
  have hUR2 : Uᴴ * R2 = Uᴴ := by
    conv_lhs => rw [← hR2h]
    rw [← Matrix.conjTranspose_mul, hU1]
  obtain ⟨hfl, hfr⟩ := cupIns_acts (M := M) (sort := sort) b
  have hblock : ∀ (T : List Bool) (a c : stringWire d [(bw, false)]),
      passageBlock (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => FPc (padded T)) T [(bw, false)]) a c =
        passageBlock (finePassOf (FPc (padded T)) bw) a.1 c.1 * returning Ks sort pc (padded T) := by
    intro T a c
    unfold cutStringThrough
    rw [passageBlock_mul_kron_one]
    have e2 : passageBlock (stringThrough M d sort pc (fun T => FPc (padded T)) T [(bw, false)]) a c =
        passageBlock (letterPass d (paddedFinePass M d sort pc (fun T => FPc (padded T)) T) (bw, false)) a.1 c.1 *
          passageBlock (stringPass d (paddedFinePass M d sort pc (fun T => FPc (padded T)) T) []) a.2 c.2 := rfl
    have e3 : passageBlock (stringPass d (paddedFinePass M d sort pc (fun T => FPc (padded T)) T) []) a.2 c.2 = 1 := by
      ext u v
      simp [passageBlock, stringPass, Matrix.one_apply]
    have e4 : letterPass d (paddedFinePass M d sort pc (fun T => FPc (padded T)) T) (bw, false) =
        finePassOf (FPc (padded T)) bw := by
      simp [letterPass]
    rw [e2, e3, Matrix.mul_one, e4]
  have hrule : cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T))
      [b, !b] [(bw, false)] * ((1 : Matrix (stringWire d [(bw, false)]) (stringWire d [(bw, false)]) ℂ) ⊗ₖ Uᴴ) =
      (Uᴴ ⊗ₖ (1 : Matrix (stringWire d [(bw, false)]) (stringWire d [(bw, false)]) ℂ)) *
        cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) [] [(bw, false)] := by
    ext ⟨t, a⟩ ⟨c, t'⟩
    have k : passageBlock (finePassOf (FPc (padded [b, !b])) bw) a.1 c.1 * Uᴴ =
        Uᴴ * passageBlock (finePassOf (FPc (padded [])) bw) a.1 c.1 := by
      ext t t'
      rw [← mul_one_kron_apply_block, ← kron_one_mul_apply_block, hF]
    have k2 : passageBlock (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
          (FP := fun T => FPc (padded T)) [b, !b] [(bw, false)]) a c * Uᴴ =
        Uᴴ * passageBlock (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
          (FP := fun T => FPc (padded T)) [] [(bw, false)]) a c := by
      rw [hblock, hblock, Matrix.mul_assoc, hR4U, k,
        ((finePassOf_onRange_cut (FPc (padded [])) bw).2.2.1 a.1 c.1).1]
    rw [mul_one_kron_apply_block, kron_one_mul_apply_block, k2]
  rw [← hFp] at hrule
  exact liftPassage_anchor_of_padded Pw.Λ (legSize M) (legSize M)
    (mul_ne_zero (shore_size_ne_zero M) (shore_size_ne_zero M)) hM hH hP hQ [] [b, !b] (Pw.isPass [])
    (Pw.isPass [b, !b]) _ hfl hfr hrule

end Lift

section Units

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

theorem cupMap'_eq_kron :
    cupMap' (shoreFamily M) (q := q) sort =
      ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [true, false]) (strType q []) ℂ from (legCapVec q)ᴴ)) *
        emptyIns (M := M) (sort := sort) (q := q) := by
  ext ⟨g, ⟨y, z, v⟩⟩ g'
  simp only [cupMap', insertVec, legCupVec, emptyIns, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  rw [legCapVec_conj_apply]
  by_cases h : g = g' <;> simp [h]

theorem cap_eq_kron_legCap :
    cap M sort = (1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q []) (strType q [false, true]) ℂ from legCapVec q) := by
  ext ⟨g, u⟩ ⟨g', t⟩
  change star (cupMap (shoreFamily M) (q := q) sort (g', t) g) =
    (1 : Matrix G G ℂ) g g' * (if t.1 = t.2.1 then (1 : ℂ) else 0)
  simp only [cupMap, insertVec, Matrix.of_apply, Matrix.one_apply]
  obtain ⟨y, z, v⟩ := t
  simp only [legCupVec]
  rcases eq_or_ne g' g with rfl | h
  · by_cases h' : y = z <;> simp [h']
  · simp [h, Ne.symm h]

theorem realUnit_passed_of_relRules (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (hR0 : liftPassage_empty_statement Y)
    (hcup : LiftPassesUnchanged Y [false, true] (cupMap (shoreFamily M) sort))
    (hcup' : LiftPassesUnchanged Y [true, false] (cupMap' (shoreFamily M) sort))
    (y : G → ℂ) (hj : ∀ S S' : List Bool, relRule Y (S ++ S') (junctionAction (shoreKindCharts M) sort S S' y)) :
    LiftPassesUnchanged Y realString (realUnit (shoreKindCharts M) sort y) := by
  have j₁ : relRule Y realString (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y) :=
    hj [false] [true, false, true]
  have j₃ : relRule Y realString (junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) :=
    hj [false, true, false] [true]
  have j₁₃ : relRule Y realString (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y *
      junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) := by
    unfold relRule at j₁ j₃ ⊢
    rw [show (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y *
        junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ junctionAt (shoreKindCharts M) sort [false] [true, false, true] (T := realString) rfl y) *
          ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ junctionAt (shoreKindCharts M) sort [false, true, false] [true] (T := realString) rfl y) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, j₁, Matrix.mul_assoc, j₃, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  exact passes_of_relRule Y j₁₃ (nestedCup_passed Y hL1 hR0 hcup hcup')

end Units

section Assembly

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **Lemma 15.52 ((10h) The caps of a leg, uncut).** For the passages `FPc` of Lemma 15.39 at a place, for which the
caps of the leg, uncut, commute with the passages of the fine classes of rows and of columns, and the action of every
place at the inner junction of the host commutes with them (15.hostplaces): the lift of a single wire, with (L1) and
(L3), passes the two cups of the leg and their caps, and the realised units `𝗎_{c'}` of all places. -/
theorem capsUncut [Nonempty pair.rightSupport] (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) (hrows : CapsUncutRows M d sort pc FPc) (hcols : CapsUncutCols M d sort pc FPc)
    (hHR : HostPlacesRows M d sort pc FPc) (hHC : HostPlacesCols M d sort pc FPc)
    (hL3 : ∀ (b : Bool) (Pw : LiftedString (FP := fun T => FPc (padded T)) [(b, false)]), rule_L3_string Pw FPc) :
    capsUncut_statement (FP := fun T => FPc (padded T)) FPc := by
  intro hSH
  refine ⟨fun S S' hS hS' b => ⟨hrows S S' hS hS' b, hcols S S' hS hS' b⟩, fun bw Pw => ?_⟩
  have hfine : ∀ b : Bool, finePassOf (FPc (padded [])) bw *
        ((1 : Matrix (fineWire d bw) (fineWire d bw) ℂ) ⊗ₖ
          (show Matrix (G × strType q (padded [])) (G × strType q (padded [b, !b])) ℂ from
            uncutCapAt M sort pc [true] [false] b)) =
      ((show Matrix (G × strType q (padded [])) (G × strType q (padded [b, !b])) ℂ from
          uncutCapAt M sort pc [true] [false] b) ⊗ₖ (1 : Matrix (fineWire d bw) (fineWire d bw) ℂ)) *
        finePassOf (FPc (padded [b, !b])) bw := by
    intro b
    cases bw
    · exact hrows [true] [false] (by simp) (by simp) b
    · exact hcols [true] [false] (by simp) (by simp) b
  have hR0 := liftPassage_empty_of_place hpc Pw
  have hL1 := rule_L1_string hpc h39 Pw
  have ha0 := lift_anchor_cup hpc bw false (hfine false) Pw
  have ha1 := lift_anchor_cup hpc bw true (hfine true) Pw
  have hcup : LiftPassesUnchanged Pw [false, true] (cupMap (shoreFamily M) sort) := by
    have h : LiftPassesUnchanged Pw [false, true]
        (((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [false, true]) (strType q []) ℂ from (legCapVec q)ᴴ)) *
          emptyIns (M := M) (sort := sort) (q := q)) := passes_of_anchor_empty Pw hR0 ha0
    rwa [← cupMap_eq_kron] at h
  have hcup' : LiftPassesUnchanged Pw [true, false] (cupMap' (shoreFamily M) sort) := by
    have h : LiftPassesUnchanged Pw [true, false]
        (((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [true, false]) (strType q []) ℂ from (legCapVec q)ᴴ)) *
          emptyIns (M := M) (sort := sort) (q := q)) := passes_of_anchor_empty Pw hR0 ha1
    rwa [← cupMap'_eq_kron] at h
  have hcap : anchorRule Pw [false, true] [] (cap M sort) := by
    have hc : (show Matrix (strType q [false, true]) (strType q []) ℂ from (legCapVec q)ᴴ)ᴴ =
        (show Matrix (strType q []) (strType q [false, true]) ℂ from legCapVec q) :=
      Matrix.conjTranspose_conjTranspose _
    have h := liftPassage_anchor_adjoint Pw.Λ [] [false, true] (Pw.isPass []) (Pw.isPass [false, true])
      ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [false, true]) (strType q []) ℂ from (legCapVec q)ᴴ))
      (fun η => by
        simp only [conjTranspose_kronecker, conjTranspose_one, adjLeft, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one])
      (fun η => by
        rw [conjTranspose_kronecker, conjTranspose_one, hc]
        exact adjRight_carrierHom sort _ _ _ (legCap_hom M) η) ha0
    rw [conjTranspose_kronecker, conjTranspose_one, hc] at h
    unfold anchorRule
    rw [cap_eq_kron_legCap]
    exact h
  have hcap' : anchorRule Pw [true, false] [] (cap' M sort) := by
    have hc : (show Matrix (strType q [true, false]) (strType q []) ℂ from (legCapVec q)ᴴ)ᴴ =
        (show Matrix (strType q []) (strType q [true, false]) ℂ from legCapVec q) :=
      Matrix.conjTranspose_conjTranspose _
    have h := liftPassage_anchor_adjoint Pw.Λ [] [true, false] (Pw.isPass []) (Pw.isPass [true, false])
      ((1 : Matrix G G ℂ) ⊗ₖ (show Matrix (strType q [true, false]) (strType q []) ℂ from (legCapVec q)ᴴ))
      (fun η => by
        simp only [conjTranspose_kronecker, conjTranspose_one, adjLeft, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one])
      (fun η => by
        rw [conjTranspose_kronecker, conjTranspose_one, hc]
        exact adjRight_carrierHom sort _ _ _ (legCap'_hom M) η) ha1
    rw [conjTranspose_kronecker, conjTranspose_one, hc] at h
    unfold anchorRule
    rw [cap'_eq_kron]
    exact h
  refine ⟨hcup, hcup', hcap, hcap', fun y hy => ?_⟩
  obtain ⟨-, -, hj⟩ := everyPlace hpc hSH hHR hHC bw Pw hL1 (hL3 bw Pw) y hy
  exact realUnit_passed_of_relRules Pw hL1 hR0 hcup hcup' y hj

end Assembly

end SymPlGH.Paper.Section15Steps
