module

public import SymPlGH.Paper.Section15SameKindAlgebra
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftPass
public import SymPlGH.Paper.Section15PiecesT2_1572TpLift
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftReal
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftOnePiece

/-!
# Lemma 15.75 (T2e): the closure of the first letter from the left leaves a map of the lifts

For a map of the lifts `Y` on the string `𝒩 ⊗ (Vᵛ V)^{m+1}` (realisable, commuting with the two actions of `𝒩` and
passed by the lifts of all objects of grade zero), the closure of its first doubled wire from the left,
`closeLeftBeside c Y`, is a map of the lifts on `𝒩 ⊗ (Vᵛ V)^m`: it is realisable (the diagram being plane), it is the
closure by the cup and the cap of `Y` carried past the first copy of the doubled wire, and the cup, the cap and the
operators carried past a doubled wire commute with the left action and are passed by the lifts.

* `strand_cupPass_string`: the strand of a lift passes the cup of the doubled wire beside a string;
* `stringLiftOp_closeLeft`: **the closure of the first letter from the left of a map of the lifts on a string is a map
  of the lifts**.

Paper: Lemma 15.75 (T2e), *closures in any order*; Lemma 15.73 (T0c), the lifts passing the cups and the caps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SLO" => StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρS" Z:max n:max => bundlePassB M xfer roots conj keep positive d Z (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

include lxfer in
/-- **The strand of a lift passes the cup of the doubled wire beside a string**: for every passage `K` of the strand
through a string `X̲`, `(ρ ∘ ρ ∘ K)(1 ⊗ cup) = (cup ⊗ 1) K`. -/
theorem strand_cupPass_string (Z : LiftObj M xfer roots conj keep positive d hpc) {X : Type} [Fintype X]
    [DecidableEq X] (K : Matrix (X × Z.L) (Z.L × X) ℂ) :
    successiveCarrierPassage (ρD Z) (successiveCarrierPassage (ρD Z) K) *
        ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ cupStrand (q := q) X) =
      (cupStrand (q := q) X ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * K := by
  ext ⟨⟨s₁, s₂, b⟩, z⟩ ⟨z₀, b₀⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cupStrand, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single z₀ (fun x _ hx => by simp [hx]) (by simp)]
  simp only [if_true, sum2_ite_comp, Finset.mul_sum]
  rw [actPass_sum3_rot]
  simp only [← mul_assoc]
  simp only [← Finset.sum_mul]
  simp only [strand_cupId M xfer roots conj keep positive d lxfer hpc Z, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
/-- **The closure of the first letter from the left of a map of the lifts on a string is a map of the lifts**
(Lemma 15.75 (T2e), *closures in any order*: the closure is realisable, the diagram being plane; it is the closure by
the cup and the cap of the operator carried past the first copy of the doubled wire, and the cup, the cap and the
operators carried past a doubled wire commute with the left action of `𝒩` and are passed by the lifts; the right
action passes the closed doubled wire). -/
theorem stringLiftOp_closeLeft (m : ℕ) {Y : Matrix (Fin k × (DWn) (m + 1)) (Fin k × (DWn) (m + 1)) ℂ}
    (hY : SLO (m + 1) Y) :
    SLO m (closeLeftBeside (R.carrierPass V₀) (Y.submatrix (doubledSplit m).symm (doubledSplit m).symm)) := by
  set c := R.carrierPass V₀ with hcdef
  set Ξ := Y.submatrix (doubledSplit (q := q) (k := k) m).symm (doubledSplit m).symm with hΞ
  have hcu := R.carrierPass_unitary V₀
  have htp : closeLeftBeside c Ξ = tpCup c dwSwap Ξ :=
    (tpCup_eq_closeLeftBeside c hcu.1 dwSwap dwSwap_involutive
      (doubledPass_cupPass M xfer roots conj keep positive d lxfer hpc R) Ξ).symm
  have hΞa : Ξ.submatrix (Equiv.prodAssoc (Fin k) DW ((DWn) m)).symm (Equiv.prodAssoc (Fin k) DW ((DWn) m)).symm =
      Y.submatrix ((Equiv.refl (Fin k)).prodCongr (strAppendEquiv [false, true] (doubledWord m)).symm)
        ((Equiv.refl (Fin k)).prodCongr (strAppendEquiv [false, true] (doubledWord m)).symm) := by
    ext ⟨i, s, t⟩ ⟨i', s', t'⟩
    rfl
  refine ⟨?_, fun z => ?_, fun w => ?_, fun Z => ?_⟩
  · have hW := legString_wire (M := M) C positive (doubledWord m)
    have h := liftNumberingRealisable_reindex M xfer roots conj keep positive d lxfer hpc hper R
      (chart_arc_split M xfer roots conj keep positive d lxfer hpc m).symm
      (chart_arc_split M xfer roots conj keep positive d lxfer hpc m).symm
      (legString_join_realisable (M := M) positive [false, true] (doubledWord m))
      (legString_split_realisable (M := M) positive [false, true] (doubledWord m)) hY.1
    exact liftNumberingRealisable_closeLeftBeside M xfer roots conj keep positive d lxfer hpc hper R hW hW Ξ
      (by rw [hΞa]; exact h)
  · have hL : ∀ z, ((LA z ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix ((DWn) m) ((DWn) m) ℂ)) * Ξ =
        Ξ * ((LA z ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix ((DWn) m) ((DWn) m) ℂ)) := by
      intro z
      have e' : ((LA z ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix ((DWn) m) ((DWn) m) ℂ)) =
          (LA z ⊗ₖ (1 : Matrix ((DWn) (m + 1)) ((DWn) (m + 1)) ℂ)).submatrix (doubledSplit m).symm
            (doubledSplit m).symm := by
        rw [kron_one_doubledSplit (q := q) m (LA z), Matrix.submatrix_submatrix, Equiv.self_comp_symm,
          Matrix.submatrix_id_id]
      rw [e', hΞ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hY.2.1 z]
    rw [htp]
    exact (tpCup_leftLinear (frobRegAlg R) c hcu.1 dwSwap
      (fun z w => carrierPass_leftMul_conj_comm R V₀ z w) Ξ hL z).symm
  · have hA : Ξ * afterDoubled M xfer roots conj keep positive d lxfer hpc R (Nr m w) =
        afterDoubled M xfer roots conj keep positive d lxfer hpc R (Nr m w) * Ξ := by
      have e : afterDoubled M xfer roots conj keep positive d lxfer hpc R (Nr m w) =
          (Nr (m + 1) w).submatrix (doubledSplit m).symm (doubledSplit m).symm := by
        rw [numRightString_succ, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
      rw [e, hΞ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hY.2.2.1 w]
    have h1 := closeLeftBeside_mul_after c hcu.2 Ξ (Nr m w)
    have h2 := closeLeftBeside_after_mul c hcu.2 Ξ (Nr m w)
    change closeLeftBeside c (Ξ * afterDoubled M xfer roots conj keep positive d lxfer hpc R (Nr m w)) = _ at h1
    change closeLeftBeside c (afterDoubled M xfer roots conj keep positive d lxfer hpc R (Nr m w) * Ξ) = _ at h2
    rw [← h1, hA, h2]
  · show LiftPasses (cZ Z) (ρS Z m) (ρS Z m) (closeLeftBeside c Ξ)
    have hc := (R.carrierPass_unitary (bundleJointCarrier lxfer Wc Z)).2
    have hZu := bundlePassB_unitary M xfer roots conj keep positive d Z
    have eρ : (ρS Z (m + 1)).submatrix (Prod.map (dwCons (q := q) m).symm id) (Prod.map id (dwCons (q := q) m).symm) =
        successiveCarrierPassage (ρD Z) (ρS Z m) := by
      rw [bundlePassB_succ]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp [Matrix.submatrix_apply]
    have h0 : LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (ρS Z m)) (successiveCarrierPassage (ρD Z) (ρS Z m))
        (Ξ.submatrix (Equiv.prodAssoc (Fin k) DW ((DWn) m)).symm (Equiv.prodAssoc (Fin k) DW ((DWn) m)).symm) := by
      have hY4 : LiftPasses (cZ Z) (ρS Z (m + 1)) (ρS Z (m + 1)) Y := hY.2.2.2 Z
      have h := hY4.reindex (dwCons (q := q) m).symm (dwCons (q := q) m).symm
      rw [eρ] at h
      rw [hΞa]
      exact h
    have hP := h0.cons hcu (R.carrierPass_unitary (bundleJointCarrier lxfer Wc Z))
      (passComp_bundle_hom M xfer roots conj keep positive d lxfer hpc Wc R Z)
    have hcup : LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (successiveCarrierPassage (ρD Z) (ρS Z m)))
        (ρS Z m) ((cupBesideNum (k := k) dwSwap ((DWn) m)).submatrix
          (Equiv.prodAssoc (Fin k) DW (DW × (DWn) m)).symm id) := by
      have e : (cupBesideNum (k := k) dwSwap ((DWn) m)).submatrix (Equiv.prodAssoc (Fin k) DW (DW × (DWn) m)).symm id =
          (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupStrand (q := q) ((DWn) m) := by
        ext ⟨i, s₁, s₂, b⟩ ⟨i', b'⟩
        simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, cupBesideNum, cupStrand, Matrix.of_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases h1 : i = i' <;> by_cases h2 : b = b' <;> by_cases h3 : s₁ = dwSwap s₂ <;> simp [h1, h2, h3]
      rw [e]
      exact LiftPasses.oneKron (R.carrierPass_unitary _).1
        (strand_cupPass_string M xfer roots conj keep positive d lxfer hpc Z (ρS Z m))
    have hcap := hcup.adjoint
      (succ_unitary (hZu [false, true]) (succ_unitary (hZu [false, true]) (hZu (doubledWord m)))) (hZu (doubledWord m))
    have e : tpCup c dwSwap Ξ =
        ((cupBesideNum (k := k) dwSwap ((DWn) m)).submatrix (Equiv.prodAssoc (Fin k) DW (DW × (DWn) m)).symm id)ᴴ *
          (passOver c (Ξ.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
            (Equiv.prodAssoc (Fin k) DW (DW × (DWn) m)).symm (Equiv.prodAssoc (Fin k) DW (DW × (DWn) m)).symm *
          ((cupBesideNum (k := k) dwSwap ((DWn) m)).submatrix (Equiv.prodAssoc (Fin k) DW (DW × (DWn) m)).symm id) := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      rfl
    rw [htp, e]
    exact (hcap.mul hc hP).mul hc hcup

end SymPlGH.Paper.Section15Steps
