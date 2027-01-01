module

public import SymPlGH.Paper.OddWeightUnitInjective

/-!
# The lifted unit of a fine wire is injective on the whole numbering algebra (Section 44.4, (Z5))

The last clause of (Z5) asks that `η ↦ η · u_P(1)` be injective for every `η` of the numbering algebra `N`, the
whole reference of the joint opening of the two outer codes, not a cut of it. The lifts of the single wires are built
over the corner `p N p` of the reference at a central projection `p = V Vᴴ` (`CornerData`), and an element `T` of the
reference acts on them through the compression `T ↦ Vᴴ T V` to the corner (`to_corner`); the vector `η · u_P(1)` for
`η` in the reference is `numberingVec`. The supply of the sorted odd branch at a support pair takes the full corner,
`V Vᴴ = 1` (`pairOddSupplyAt`), and there the compression is injective, so the clause holds on all of the reference:

* `toCorner_injective_of_full`: at a full corner the compression is injective;
* `toCorner_one_sub`, `toCorner_injective_iff`: the compression kills `1 - V Vᴴ`, so it is injective exactly when the
  corner is full;
* `shore_unit_injective_numbering`: **at a full corner, for the lifted unit `u_P` of the lift of the single wire of
  every shore, `η ↦ η · u_P(1)` is injective on the whole reference**;
* `shore_unit_injective_numbering_iff`: this injectivity on the whole reference holds exactly when the corner is
  full; at a proper corner the elements `η` with `η p = 0` act by zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddWeight

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix

section CornerGeneric

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {r : ℕ}
  {V : Matrix X (Fin r) ℂ} (hV : CornerData A V)

/-- An element of the algebra compressed to the corner, `T ↦ Vᴴ T V`, as an element of the corner algebra. -/
def to_corner (T : A) : cornerAlg hV := ⟨cornerHom hV T, T, rfl⟩

theorem toCorner_val (T : A) : (to_corner hV T : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * (T : Matrix X X ℂ) * V := rfl

theorem toCorner_zero : to_corner hV 0 = 0 := by
  apply Subtype.ext
  change Vᴴ * (0 : Matrix X X ℂ) * V = 0
  rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **At a full corner the compression is injective.** -/
theorem toCorner_injective_of_full (h_vv : V * Vᴴ = 1) : Function.Injective (to_corner hV) := by
  intro T S h
  have h' : Vᴴ * (T : Matrix X X ℂ) * V = Vᴴ * (S : Matrix X X ℂ) * V := by
    rw [← toCorner_val, ← toCorner_val, h]
  apply Subtype.ext
  calc (T : Matrix X X ℂ) = V * Vᴴ * (T : Matrix X X ℂ) * (V * Vᴴ) := by
        rw [h_vv, Matrix.one_mul, Matrix.mul_one]
    _ = V * (Vᴴ * (T : Matrix X X ℂ) * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (Vᴴ * (S : Matrix X X ℂ) * V) * Vᴴ := by rw [h']
    _ = V * Vᴴ * (S : Matrix X X ℂ) * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
    _ = (S : Matrix X X ℂ) := by rw [h_vv, Matrix.one_mul, Matrix.mul_one]

/-- The compression kills `1 - V Vᴴ`. -/
theorem toCorner_one_sub (hp : V * Vᴴ ∈ A) :
    to_corner hV ⟨1 - V * Vᴴ, A.sub_mem A.one_mem hp⟩ = 0 := by
  apply Subtype.ext
  change Vᴴ * (1 - V * Vᴴ) * V = 0
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc Vᴴ V Vᴴ, hV.iso, Matrix.one_mul, hV.iso,
    sub_self]

/-- **The compression is injective exactly when the corner is full.** -/
theorem toCorner_injective_iff (hp : V * Vᴴ ∈ A) : Function.Injective (to_corner hV) ↔ V * Vᴴ = 1 := by
  refine ⟨fun h => ?_, toCorner_injective_of_full hV⟩
  have h0 := h ((toCorner_one_sub hV hp).trans (toCorner_zero hV).symm)
  have h1 : (1 : Matrix X X ℂ) - V * Vᴴ = 0 := congrArg Subtype.val h0
  exact (sub_eq_zero.1 h1).symm

/-- **The vector `η · u(1)` for `η` in the whole algebra**, acting on a bimodule over the corner through the
compression. -/
def numberingVec {P : BimCat (cornerRefFrobenius hV)} (u : BimCat.unitObj (cornerRefFrobenius hV) ⟶ P) (η : A) :
    P.bim.ι → ℂ :=
  unitVec (cornerRefFrobenius hV) u (to_corner hV η)

end CornerGeneric

section Shores

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open Idempotents SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
  SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

set_option hygiene false in
local notation "Sides" => famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

/-- **The last clause of (Z5) on the whole numbering algebra**: at the full corner (`V Vᴴ = 1`), for the lifted unit
`u_P` of the lift of the single wire of every shore, `η ↦ η · u_P(1)` is injective for `η` in the whole reference of
the joint opening. -/
theorem shore_unit_injective_numbering (h_vv : V * Vᴴ = 1) (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    Function.Injective (numberingVec hV ((Sides) k).probe.unit.hom) :=
  (shore_left_unit_injective M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ k).comp
    (toCorner_injective_of_full hV h_vv)

/-- **The injectivity on the whole reference holds exactly at the full corner**: `η ↦ η · u_P(1)` is injective on the
whole reference if and only if `V Vᴴ = 1`. -/
theorem shore_unit_injective_numbering_iff (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    Function.Injective (numberingVec hV ((Sides) k).probe.unit.hom) ↔ V * Vᴴ = 1 := by
  refine ⟨fun h => (toCorner_injective_iff hV hp).1 ?_, fun h_vv =>
    shore_unit_injective_numbering M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv k⟩
  exact Function.Injective.of_comp (f := unitVec (cornerRefFrobenius hV) ((Sides) k).probe.unit.hom) h

end Shores

end SymPlGH.Paper.OddWeight
