module

public import SymPlGH.Problem.Marked.MarkedCheckerboardChartTransition
public import SymPlGH.Problem.Marked.MarkedWireCopyCoproduct
public import SymPlGH.Problem.Checkerboard.CheckerboardMatrixCopyAlgebra
public import SymPlGH.Problem.Marked.MarkedParallelSupportedCut
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition

/-!
# Actual opposite passage of the placed checkerboard current

Insert the physical diagonal beside the placed projector
and contract with ordinary matrix multiplication on each side.
Sew the two lifts along the original matrix word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.UniformNeutralMarkedOperator
open scoped Matrix Kronecker Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I M : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype M]
  (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "hostPair" => Fin.append host host
local notation "leftWord" => Fin.append site host
local notation "rightWord" => Fin.append host site
local notation "pin" => singleHostNumbering colour
local notation "pins" => physicalChannelNumbering colour
local notation "leftPins" => returnAppendPins pin pins
local notation "rightPins" => returnAppendPins pins pin
local notation "pairPins" => physicalMatrixProductPins colour
local notation "Id" => (1 : Matrix I I ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The original neutral wire and the one placed projector
give the opposite passage on the ordered physical cuts.
All table scalars come from the exact coefficient field. -/
theorem exists_nativeCheckerboardOpposite_of_placedProjector
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (J : Matrix (I × I) M ℂ)
    (wire : UniformNeutralMarkedOperator R side 1 1)
    (Q : MarkedRectangularOperator R host host 0 0)
    (t u : P.field.K) (tLive : t ≠ 0) (uLive : u ≠ 0)
    (identity : ∀ i j : I, wire.table (pin i) (pin j) = if i = j then t else 0)
    (projector : (Q.table.submatrix pins pins).map embed = embed u • (J * Jᴴ))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x))) :
    let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
    ∃ T : MarkedRectangularOperator R leftWord rightWord 0 0, ∃ s : P.field.K,
      s ≠ 0 ∧ (T.table.submatrix rightPins leftPins).map embed =
      embed s • ((J ⊗ₖ Id) * checkerboardCurrentOppositePassage scale J * (Id ⊗ₖ J)ᴴ) := by
  let D := wireCopyCoproduct wire mirror
  let prod := wire.nativeMatrixHostProduct
  let A : MarkedRectangularOperator R leftWord hostPair 0 0 :=
    (D.parallel Q).castWordsAndCurrents rfl rfl
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
  let B : MarkedRectangularOperator R rightWord hostPair 0 0 :=
    (Q.parallel D).castWordsAndCurrents rfl rfl
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
  let r := conjugate (t^2)
  let lift : P.field.K := t^3 * (r*u)
  have liftLive : lift ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ tLive) (mul_ne_zero ((map_ne_zero conjugate).mpr (pow_ne_zero _ tLive)) uLive)
  have delta : (D.table.submatrix pins pin).map embed = embed r • (coordinateCopy : Matrix (I×I) I ℂ) :=
    table_map_wireCopyCoproduct wire mirror colour embed t identity conjugate compatible edge left right
  have readProd : (prod.table.submatrix pins pairPins).map embed =
      embed (t^3) • (matrixHostProductMatrix : Matrix (I×I) ((I×I)×(I×I)) ℂ) := by
    ext ⟨i,j⟩ ⟨⟨x,y⟩,⟨z,w⟩⟩
    change embed (wire.nativeMatrixHostProduct.table (pins (i,j)) (pairPins ((x,y),(z,w)))) = _
    rw [wire.nativeMatrixHostProduct_table colour t identity]
    by_cases exactPins : i = x ∧ y = z ∧ j = w <;>
      simp [exactPins,matrixHostProductMatrix,Matrix.smul_apply]
  have leftPair : (A.table.submatrix pairPins leftPins).map embed =
      embed (r*u) • (coordinateCopy ⊗ₖ (J*Jᴴ)) := by
    rw [show A.table = (D.parallel Q).table from table_castWordsAndCurrents _ _ _ _ _]
    change ((D.parallel Q).table.submatrix
      (fun p : (I×I)×(I×I) => Fin.append (pins p.1) (pins p.2))
      (fun p : I×(I×I) => Fin.append (pin p.1) (pins p.2))).map embed = _
    rw [table_map_parallel_submatrix D Q embed,delta,projector,Matrix.smul_kronecker,
      Matrix.kronecker_smul,smul_smul,map_mul]
  have rightPair : (B.table.submatrix pairPins rightPins).map embed =
      embed (u*r) • ((J*Jᴴ) ⊗ₖ coordinateCopy) := by
    rw [show B.table = (Q.parallel D).table from table_castWordsAndCurrents _ _ _ _ _]
    change ((Q.parallel D).table.submatrix
      (fun p : (I×I)×(I×I) => Fin.append (pins p.1) (pins p.2))
      (fun p : (I×I)×I => Fin.append (pins p.1) (pin p.2))).map embed = _
    rw [table_map_parallel_submatrix Q D embed,projector,delta,Matrix.smul_kronecker,
      Matrix.kronecker_smul,smul_smul,map_mul]
  have leftAlgebra : matrixHostProductMatrix * (coordinateCopy ⊗ₖ (J*Jᴴ)) =
      checkerboardCurrentLeftChart 1 J * (Id ⊗ₖ J)ᴴ := by
    rw [← matrixHostProduct_coordinateCopy_left J, Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  have rightAlgebra : matrixHostProductMatrix * ((J*Jᴴ) ⊗ₖ coordinateCopy) =
      checkerboardCurrentRightChart 1 J * (J ⊗ₖ Id)ᴴ := by
    rw [← matrixHostProduct_coordinateCopy_right J, Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  have readLeft : ((A.series prod).table.submatrix pins leftPins).map embed =
      embed lift • (checkerboardCurrentLeftChart 1 J * (Id ⊗ₖ J)ᴴ) := by
    rw [table_series_submatrix _ _ _ _ _ (physicalMatrixProductPins_complete colour complete),
      Matrix.map_mul,readProd,leftPair,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    exact (congrArg ((embed (t^3) * embed (r*u)) • ·) leftAlgebra).trans
      (congrArg (· • (checkerboardCurrentLeftChart 1 J * (Id ⊗ₖ J)ᴴ)) (map_mul embed _ _).symm)
  have readRight : ((B.series prod).table.submatrix pins rightPins).map embed =
      embed lift • (checkerboardCurrentRightChart 1 J * (J ⊗ₖ Id)ᴴ) := by
    rw [table_series_submatrix _ _ _ _ _ (physicalMatrixProductPins_complete colour complete),
      Matrix.map_mul,readProd,rightPair,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm u r]
    exact (congrArg ((embed (t^3) * embed (r*u)) • ·) rightAlgebra).trans
      (congrArg (· • (checkerboardCurrentRightChart 1 J * (J ⊗ₖ Id)ᴴ)) (map_mul embed _ _).symm)
  exact exists_nativeCheckerboardChartTransition colour embed complete J leftPins rightPins
    (A.series prod) (B.series prod) lift lift liftLive liftLive readLeft readRight
    mirror conjugate compatible edge left right

end SymPlGH.TwoSorted.MarkedRectangularOperator
