module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits

/-!
# The lifted unit of a fine wire is injective (Section 44.4, (Z5))

The last assertion of (Z5) of Section 44.4 rests on the following property of the lifted unit `u_P : N → P` of a
lift `P` of a single wire: the map `η ↦ η · u_P(1)` is injective, equivalently `u_P^* u_P` is invertible. It follows
from step (10b) of the proof of Section 15: the realisation `ρ_P` of the lift is an isometry (up to a positive
factor) and carries the lifted unit to a nonzero multiple of the nested cup `ω_c`, whose Gram is a nonzero scalar.

In the formalisation a realised lift is a `ChainData.UnitRealization` of a probe side: an isometry `incl` into the word
`Wᵛ W Wᵛ W` carrying the unit to `κ ω` with `κ ≠ 0`, where `ω ω^* = n` with `n ≠ 0`.

* `unitRealization_unit_gram`: `u^* u = κ κ̄ n`, a nonzero scalar (`unitRealization_gram_ne`), so `u^* u` is
  invertible (`unitRealization_isIso_gram`);
* `unitRealization_unit_mono`, `unitRealization_comp_unit_injective`: the unit is a split monomorphism, so
  composing with it is injective;
* `bim_left_unit_injective`, `words_left_unit_injective`: for a map `u` with a left inverse out of the unit object
  of the bimodules over a reference `K` (or of the words read in them), `η ↦ η · u(1)` (`unitVec`) is injective on
  `K`; in coordinates `u(1)` is `mat u` applied to the coordinates `refCoords` of `1`;
* at the lifts of the single wires of all the shores, realised in step (10b) by `famUnitReal`:
  `shore_unit_isIso_gram`, `shore_unit_mono` and `shore_left_unit_injective`, the injectivity of
  `η ↦ η · u_P(1)` for `η` in the reference algebra of the corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddWeight

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Matrix

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}
  {s : D.ProbeSide}

/-- **The Gram of a realised unit**: `u^* u = κ κ̄ n`, from the isometric realisation carrying the unit to `κ ω` and
the Gram `n` of the nested cup `ω`. -/
theorem unitRealization_unit_gram (U : D.UnitRealization s) :
    s.probe.unit ≫ d.adjoint s.probe.unit = (U.κ * (starRingEnd ℂ U.κ * U.n)) • 𝟙 (𝟙_ C) := by
  have h : s.probe.unit ≫ d.adjoint s.probe.unit =
      (s.probe.unit ≫ U.incl) ≫ d.adjoint (s.probe.unit ≫ U.incl) := by
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc U.incl, U.incl_iso, Category.id_comp]
  rw [h, U.unit_eq, map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, U.norm_eq, smul_smul, smul_smul, mul_assoc]

/-- The Gram of a realised unit is not zero. -/
theorem unitRealization_gram_ne (U : D.UnitRealization s) : U.κ * (starRingEnd ℂ U.κ * U.n) ≠ 0 :=
  mul_ne_zero U.κ_ne (mul_ne_zero ((map_ne_zero _).2 U.κ_ne) U.n_ne)

/-- A nonzero multiple of the identity is invertible. -/
theorem isIso_smul_id {X : C} {c : ℂ} (hc : c ≠ 0) : IsIso (c • 𝟙 X) :=
  ⟨⟨c⁻¹ • 𝟙 X, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩⟩

/-- **`u^* u` is invertible** for the unit `u` of a realised lift. -/
theorem unitRealization_isIso_gram (U : D.UnitRealization s) : IsIso (s.probe.unit ≫ d.adjoint s.probe.unit) := by
  rw [unitRealization_unit_gram U]
  exact isIso_smul_id (unitRealization_gram_ne U)

/-- **The unit of a realised lift is a split monomorphism.** -/
theorem unitRealization_unit_mono (U : D.UnitRealization s) : Mono s.probe.unit :=
  (SplitMono.mk U.retract U.unit_retract).mono

/-- Composing with the unit of a realised lift is injective. -/
theorem unitRealization_comp_unit_injective (U : D.UnitRealization s) (X : C) :
    Function.Injective fun f : X ⟶ 𝟙_ C => f ≫ s.probe.unit := by
  have := unitRealization_unit_mono U
  exact fun f g h => (cancel_mono s.probe.unit).1 h

end Generic

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)

/-- The coordinates of an element of the reference in the orthonormal basis of its Frobenius normalization: the
vector of the element in the unit object. -/
def refCoords (x : K) : Fin F.k → ℂ := fun i => F.τ (F.b i * x)

theorem refCoords_injective : Function.Injective (refCoords F) := by
  intro x y h
  have hc : ∀ i, F.τ (F.b i * x) = F.τ (F.b i * y) := fun i => congrFun h i
  rw [← F.expand x, ← F.expand y]
  simp only [hc]

theorem leftMat_apply (a : K) (i j : Fin F.k) : F.leftMat a i j = F.τ (F.b i * (a * F.b j)) := rfl

/-- Left multiplication by `η` carries the coordinates of `1` to those of `η`. -/
theorem leftMat_mulVec_refCoords_one (η : K) : F.leftMat η *ᵥ refCoords F 1 = refCoords F η := by
  ext i
  have h := F.sum_coord 1 (F.τ ∘ₗ LinearMap.mulLeft ℂ (F.b i * η))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at h
  change ∑ j, F.τ (F.b i * (η * F.b j)) * F.τ (F.b j * 1) = F.τ (F.b i * η)
  simp only [mul_one]
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (F.τ _) (F.τ _), ← mul_assoc (F.b i)]


/-- **The vector `η · u(1)`** for a map `u` out of the unit object: the left action of `η` on the image of the
coordinates of `1`. -/
def unitVec {P : BimCat F} (u : BimCat.unitObj F ⟶ P) (η : K) : P.bim.ι → ℂ :=
  P.bim.left η *ᵥ (BimCat.mat u *ᵥ refCoords F 1)

/-- **`η ↦ η · u(1)` is injective** for a map `u` out of the unit object of the bimodules over the reference that has
a left inverse. -/
theorem bim_left_unit_injective {P : BimCat F} (u : BimCat.unitObj F ⟶ P) (r : P ⟶ BimCat.unitObj F)
    (h : u ≫ r = 𝟙 _) : Function.Injective (unitVec F u) := by
  have key : ∀ η : K, P.bim.left η *ᵥ (BimCat.mat u *ᵥ refCoords F 1) = BimCat.mat u *ᵥ refCoords F η := by
    intro η
    rw [Matrix.mulVec_mulVec, ← BimHom.left_comm u η, ← Matrix.mulVec_mulVec]
    exact congrArg (BimCat.mat u *ᵥ ·) (leftMat_mulVec_refCoords_one F η)
  have hm : BimCat.mat r * BimCat.mat u = 1 := by rw [← BimCat.mat_comp, h]; rfl
  intro η η' e
  simp only [unitVec, key] at e
  apply refCoords_injective F
  have e' := congrArg (BimCat.mat r *ᵥ ·) e
  simpa only [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec] using e'

/-- **`η ↦ η · u(1)` is injective** for a map `u` out of the unit of the words in letters read as bimodules over the
reference, when `u` has a left inverse. -/
theorem words_left_unit_injective {L : Type} {read : L → BimCat F} {X : ReadWords.Words read}
    (u : 𝟙_ (ReadWords.Words read) ⟶ X) (r : X ⟶ 𝟙_ (ReadWords.Words read)) (h : u ≫ r = 𝟙 _) :
    Function.Injective (unitVec F u.hom) :=
  bim_left_unit_injective F u.hom r.hom (by
    have h' := congrArg InducedCategory.Hom.hom h
    rw [InducedCategory.comp_hom, InducedCategory.id_hom] at h'
    exact h')

end Bim

section Shores

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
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

set_option hygiene false in
local notation "Real" => famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

/-- **`u_P^* u_P` is invertible** for the lifted unit `u_P` of the lift of the single wire of every shore, realised
in step (10b) by `famUnitReal`. -/
theorem shore_unit_isIso_gram (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    IsIso (((Sides) k).probe.unit ≫ (ReadWords.dagger _ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint
      ((Sides) k).probe.unit) :=
  unitRealization_isIso_gram ((Real) k)

/-- **The lifted unit of the lift of the single wire of every shore is a split monomorphism.** -/
theorem shore_unit_mono (k : Fin (Fm).hR ⊕ Fin (Fm).hL) : Mono ((Sides) k).probe.unit :=
  unitRealization_unit_mono ((Real) k)

/-- **The last clause of (Z5)**: for the lifted unit `u_P` of the lift of the single wire of every shore, the map
`η ↦ η · u_P(1)` is injective on the reference algebra of the corner. -/
theorem shore_left_unit_injective (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    Function.Injective (unitVec (cornerRefFrobenius hV) ((Sides) k).probe.unit.hom) :=
  words_left_unit_injective (cornerRefFrobenius hV) ((Sides) k).probe.unit ((Real) k).retract
    ((Real) k).unit_retract

end Shores

end SymPlGH.Paper.OddWeight
