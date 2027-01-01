module

public import SymPlGH.Problem.Placed.PlacedInverseTraceCap
public import SymPlGH.Core.Native.NativeOccupiedPairingMatrix
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Genuine duality from the occupied cap and cup reads
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut.Chart

open SymPlGH CategoryTheory Idempotents MonoidalCategory OrderedCoordinateMatrix NativeOwner
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {A M : MarkedOwnerCut.Category R embed}

local notation "U" => (Chart.unit (R := R) (embed := embed))
local notation "E" => MarkedOwnerCut.Category R embed

/-- The read of the left unitor is the unit permutation matrix. -/
theorem read_leftUnitor (J : Chart R embed A) :
    ((U).tensor J).read J (λ_ A).hom = ofEquiv (Equiv.uniqueProd J.Index Unit) := by
  let path := Equiv.uniqueProd J.Index Unit
  let f := ((U).tensor J).read J (λ_ A).hom
  have cancel := J.read_comp ((U).tensor J) J (λ_ A).inv (λ_ A).hom
  rw [Iso.inv_hom_id,read_id,read_leftUnitorInv] at cancel
  have inverse : ofEquiv path.symm * ofEquiv path = 1 := by
    rw [ofEquiv_trans,Equiv.self_trans_symm,ofEquiv_refl]
  calc
    f = (f * ofEquiv path.symm) * ofEquiv path := by rw [Matrix.mul_assoc,inverse,Matrix.mul_one]
    _ = ofEquiv path := by
      rw [show f * ofEquiv path.symm = 1 from cancel.symm,Matrix.one_mul]

/-- The read of the right unitor is the unit permutation matrix. -/
theorem read_rightUnitor (J : Chart R embed A) :
    (J.tensor U).read J (ρ_ A).hom = ofEquiv (Equiv.prodUnique J.Index Unit) := by
  let V := MixedMatrixWord.Index (Fin l ⊕ Fin r) Unit A.X.word
  let e := Equiv.prodUnique V Unit
  let d := Equiv.prodUnique J.Index Unit
  let source := J.tensor U
  let W : Matrix (V × Unit) (J.Index × Unit) ℂ := J.matrix ⊗ₖ (1 : Matrix Unit Unit ℂ)
  let p : Matrix (V × Unit) (V × Unit) ℂ := fullRead R embed (𝟙 (A ⊗ (𝟙_ E)))
  have rho : fullRead R embed (ρ_ A).hom = ofEquiv e * p := rfl
  have projector : p = W * Wᴴ := source.projector
  have iso : Wᴴ * W = 1 := source.isometry
  apply read_of_columns
  rw [rho]
  change (ofEquiv e * p) * W = J.matrix * ofEquiv d
  rw [projector,Matrix.mul_assoc (ofEquiv e),Matrix.mul_assoc W,iso,Matrix.mul_one,ofEquiv_mul,mul_ofEquiv]
  ext i ⟨j,⟨⟩⟩
  change J.matrix i j * (1 : Matrix Unit Unit ℂ) () () = J.matrix i j
  rw [Matrix.one_apply_eq,mul_one]

/-- The readout of the inverse right unitor is the matrix of the inverse of `Equiv.prodUnique`. -/
theorem read_rightUnitorInv (J : Chart R embed A) :
    J.read (J.tensor U) (ρ_ A).inv = ofEquiv (Equiv.prodUnique J.Index Unit).symm := by
  let path := Equiv.prodUnique J.Index Unit
  let f := J.read (J.tensor U) (ρ_ A).inv
  have cancel := (J.tensor U).read_comp J (J.tensor U) (ρ_ A).hom (ρ_ A).inv
  rw [Iso.hom_inv_id,read_id,read_rightUnitor] at cancel
  have inverse : ofEquiv path * ofEquiv path.symm = 1 := by
    rw [ofEquiv_trans,Equiv.symm_trans_self,ofEquiv_refl]
  calc
    f = (f * ofEquiv path) * ofEquiv path.symm := by rw [Matrix.mul_assoc,inverse,Matrix.mul_one]
    _ = ofEquiv path.symm := by
      rw [show f * ofEquiv path = 1 from cancel.symm,Matrix.one_mul]

variable (J : Chart R embed A) (K : Chart R embed M)
variable (cup : (𝟙_ (MarkedOwnerCut.Category R embed)) ⟶ (A ⊗ M))
variable (cap : (M ⊗ A) ⟶ (𝟙_ (MarkedOwnerCut.Category R embed)))
variable (S : Matrix K.Index J.Index ℂ) (T : Matrix J.Index K.Index ℂ)

theorem check_right_snake
    (capRead : (K.tensor J).read U cap = pairingRow S)
    (cupRead : (U).read (J.tensor K) cup = copairingColumn T)
    (right : S * T = 1) :
    (M ◁ cup) ≫ (α_ M A M).inv ≫ (cap ▷ M) = (ρ_ M).hom ≫ (λ_ M).inv := by
  let start := K.tensor U
  let first := K.tensor (J.tensor K)
  let second := (K.tensor J).tensor K
  let stop := (U).tensor K
  have openCup : start.read first (M ◁ cup) = (1 : Matrix K.Index K.Index ℂ) ⊗ₖ copairingColumn T := by
    simpa only [id_tensorHom,read_id,cupRead] using read_tensor K (U) K (J.tensor K) (𝟙 M) cup
  have closeCap : second.read stop (cap ▷ M) = pairingRow S ⊗ₖ (1 : Matrix K.Index K.Index ℂ) := by
    simpa only [tensorHom_id,read_id,capRead] using read_tensor (K.tensor J) K (U) K cap (𝟙 M)
  apply start.read_injective stop
  calc
    _ = (pairingRow S ⊗ₖ (1 : Matrix K.Index K.Index ℂ)) *
        ofEquiv (Equiv.prodAssoc K.Index J.Index K.Index).symm *
        ((1 : Matrix K.Index K.Index ℂ) ⊗ₖ copairingColumn T) := by
      rw [start.read_comp first stop,first.read_comp second stop,openCup,closeCap,read_associator_inv]
    _ = _ := by
      rw [start.read_comp K stop,read_rightUnitor,read_leftUnitorInv,ofEquiv_trans]
      exact pairingMatrix_rightSnake S T right

theorem check_left_snake
    (capRead : (K.tensor J).read U cap = pairingRow S)
    (cupRead : (U).read (J.tensor K) cup = copairingColumn T)
    (left : T * S = 1) :
    (cup ▷ A) ≫ (α_ A M A).hom ≫ (A ◁ cap) = (λ_ A).hom ≫ (ρ_ A).inv := by
  let start := (U).tensor J
  let first := (J.tensor K).tensor J
  let second := J.tensor (K.tensor J)
  let stop := J.tensor U
  have openCup : start.read first (cup ▷ A) = copairingColumn T ⊗ₖ (1 : Matrix J.Index J.Index ℂ) := by
    simpa only [tensorHom_id,read_id,cupRead] using read_tensor (U) J (J.tensor K) J cup (𝟙 A)
  have closeCap : second.read stop (A ◁ cap) = (1 : Matrix J.Index J.Index ℂ) ⊗ₖ pairingRow S := by
    simpa only [id_tensorHom,read_id,capRead] using read_tensor J (K.tensor J) J (U) (𝟙 A) cap
  apply start.read_injective stop
  calc
    _ = ((1 : Matrix J.Index J.Index ℂ) ⊗ₖ pairingRow S) *
        ofEquiv (Equiv.prodAssoc J.Index K.Index J.Index) *
        (copairingColumn T ⊗ₖ (1 : Matrix J.Index J.Index ℂ)) := by
      rw [start.read_comp first stop,first.read_comp second stop,openCup,closeCap,read_associator]
    _ = _ := by
      rw [start.read_comp J stop,read_leftUnitor,read_rightUnitorInv,ofEquiv_trans]
      exact pairingMatrix_leftSnake S T left


/-- The marked cap and cup are exact duality maps when their
occupied matrices are inverse in the two given orders. -/
@[instance_reducible]
def exactPairingOfRead
    (capRead : (K.tensor J).read U cap = pairingRow S)
    (cupRead : (U).read (J.tensor K) cup = copairingColumn T)
    (right : S * T = 1) (left : T * S = 1) : ExactPairing A M where
  coevaluation' := cup
  evaluation' := cap
  coevaluation_evaluation' := check_right_snake J K cup cap S T capRead cupRead right
  evaluation_coevaluation' := check_left_snake J K cup cap S T capRead cupRead left

end SymPlGH.TwoSorted.MarkedOwnerCut.Chart
