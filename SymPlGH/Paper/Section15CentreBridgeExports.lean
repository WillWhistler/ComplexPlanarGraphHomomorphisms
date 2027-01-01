module

public import SymPlGH.Paper.Section15CentreBridgeReadings
public import SymPlGH.Paper.Section15CentreExports

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of the host product at the centre-refined cut

At a corner `K` of the numbered centre-refined reference, with the realizability of the slot
projections, the carried product of the fine host is read as the product of the marks compressed to
the corner (`FineCut.CentreCorner.hostMulReading`), and the carried unit of the fine host as the unit of
the marks compressed to the corner (`FineCut.CentreCorner.hostUnitReading`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

/-- The opening of a column on the seed column of the unit word. -/
theorem kron_seedCol {r : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix (Fin r) Unit ℂ)
    (v : Matrix Y Unit ℂ) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ v) * ((A ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix id (fun _ => ((), ()))) =
      columnTensor A v := by
  ext ⟨a, h⟩ u
  simp [Matrix.mul_apply, kroneckerMap_apply, columnTensor_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.submatrix_apply, mul_comm]

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c) (hR : K.ReadersRealizable)

/-- **The reading of the carried host product** as the product of the marks compressed to the corner. -/
def hostMulReading : K.HostMulReading (K.realizable hR) where
  Rm := K.hostMulRm hR
  hom_eq := K.hostMul_hom_eq hR
  mat_eq u w := K.hostMul_mat_eq hR (K.toTower u) (K.toTower w)

set_option hygiene false in
local notation "eT" => extWordIso c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

set_option hygiene false in
local notation "wD" => extWordData c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

attribute [local instance] StrandComponent.positionGroup

/-- The opened seed at the unit of the regular reference is the seed vector. -/
theorem mat_eTempty_refOne :
    BimCat.mat (eT .empty).hom * refOne (cornerRefFrobenius K.hV) =
      (show Matrix (wD .empty).letter.bim.ι Unit ℂ from
        (wD .empty).seedCol (1 : Matrix Unit Unit ℂ)) := by
  have h : BimCat.mat (eT .empty).hom *ᵥ BimCat.unitVec (cornerRefFrobenius K.hV) =
      fun q => (wD .empty).seedVec (1 : Matrix Unit Unit ℂ) q () :=
    seedHom_mulVec_unitVec (wD .empty).letter ((wD .empty).seedVec (1 : Matrix Unit Unit ℂ))
      (fun y => (wD .empty).seedVec_central (extUnitPass_lit c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass) y)
  ext i u
  cases u
  have := congrFun h i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, refOne, BimCat.unitVec, OpenedCarrierData.seedVec] using this

/-- **The reading of the carried host unit** as the unit of the marks compressed to the corner. -/
theorem hostUnitReading : K.HostUnitReading (K.realizable hR) where
  unit_eq := by
    unfold hostFlatUnit
    rw [K.carried_hostUnit_eq hR]
    have h2 : (eT (.tensor (.letter true) (.letter false))).inv =
        (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv :=
      congrArg Iso.inv (Iso.ext K.eT_host)
    change BimCat.mat ((eT .empty).hom ≫ K.hostUnitRu hR ≫ (eT (.tensor (.letter true) (.letter false))).inv) *
      refOne (cornerRefFrobenius K.hV) = _
    rw [BimCat.mat_comp]
    erw [BimCat.mat_comp]
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    erw [K.mat_eTempty_refOne, K.mat_hostUnitRu hR, h2]
    congr 1
    have hs : ((1 : Matrix (Fin K.r') (Fin K.r') ℂ) ⊗ₖ FineCodeData.hostLabelUnit (S := S) (T := T)) *
        (show Matrix (Fin K.r' × Unit) Unit ℂ from (wD .empty).seedCol (1 : Matrix Unit Unit ℂ)) =
        columnTensor (K.V'ᴴ * (FineCut.centreWire c).refUnit) (FineCodeData.hostLabelUnit (S := S) (T := T)) := by
      exact kron_seedCol _ _
    have hc : CentreWireRelations.compress K.towerCorner * (FineCut.centreWire c).markUnit =
        columnTensor (K.towerCornerᴴ * (FineCut.centreWire c).centreRef.η)
          (FineCodeData.hostLabelUnit (S := S) (T := T)) := by
      show (K.towerCornerᴴ ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
        columnTensor (FineCut.centreWire c).centreRef.η (FineCodeData.hostLabelUnit (S := S) (T := T)) = _
      rw [kronecker_mul_columnTensor, Matrix.one_mul]
    have he : K.towerCornerᴴ * (FineCut.centreWire c).centreRef.η = K.V'ᴴ * (FineCut.centreWire c).refUnit := by
      unfold towerCorner
      rw [conjTranspose_mul, Matrix.mul_assoc]
      rfl
    rw [he] at hc
    exact hs.trans (congrArg K.ofTower hc).symm

end FineCut.CentreCorner

end SymPlGH.Paper.Section15
