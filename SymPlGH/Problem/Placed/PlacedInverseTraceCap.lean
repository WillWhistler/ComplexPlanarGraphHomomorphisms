module

public import SymPlGH.Problem.Native.NativeInverseBankEvaluation
public import SymPlGH.Problem.Placed.PlacedInverseVacuumCap

/-!
# The vacuum cap as a placed evaluation

The actual trace map and the inverse bank's marked vacuum
give the same morphism as the genuine vacuum adjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut.Chart

open SymPlGH CategoryTheory Idempotents MonoidalCategory OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {A : MarkedOwnerCut.Category R embed}

/-- Prepending the empty cut uses the original unit permutation
of the occupied coordinates. -/
theorem read_leftUnitorInv (J : Chart R embed A) :
    J.read ((unit (R := R) (embed := embed)).tensor J) (λ_ A).inv =
      ofEquiv (Equiv.uniqueProd J.Index Unit).symm := by
  let B := MixedMatrixWord.Index (Fin l ⊕ Fin r) Unit A.X.word
  let e := Equiv.uniqueProd B Unit
  let d := Equiv.uniqueProd J.Index Unit
  let P₀ : Matrix B B ℂ := fullRead R embed (𝟙 A)
  have same : fullRead R embed (λ_ A).inv = (ofEquiv e)ᴴ * P₀ := rfl
  have projectorRead : P₀ = J.matrix * J.matrixᴴ := J.projector
  apply read_of_columns
  rw [same]
  change ((ofEquiv e)ᴴ * P₀) * J.matrix =
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ J.matrix) * ofEquiv d.symm
  rw [projectorRead, Matrix.mul_assoc (ofEquiv e)ᴴ, Matrix.mul_assoc J.matrix, J.isometry,
    Matrix.mul_one, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  ext ⟨⟨⟩,i⟩ j
  change J.matrix i j = (1 : Matrix Unit Unit ℂ) () () * J.matrix i j
  rw [Matrix.one_apply_eq, one_mul]

end SymPlGH.TwoSorted.MarkedOwnerCut.Chart

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "E" => MarkedOwnerCut.Category R embed
local notation "Atom" => Fin C.split.blockCount
local notation "Colour" => Fin l ⊕ Fin r
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed

/-- The literal marked trace acts on the actual pair of
occupied current objects. -/
theorem exists_placedTraceEvaluation (x inverse : D.Label) :
    ∃ f : (D.labelChart inverse).1 ⊗ (D.labelChart x).1 ⟶ 𝟙_ E,
      ((D.labelChart inverse).2.tensor (D.labelChart x).2).read (Chart.unit (R := R) (embed := embed)) f =
        D.inverseEvaluationRow x inverse := by
  obtain ⟨G,s,read,_⟩ := D.exists_markedTraceEvaluation x inverse
  let J := C.physicalCarriedAtomChart x.selected.representative D.root
  let K := C.physicalCarriedAtomChart inverse.selected.representative D.root
  let S : Matrix (Fin 0 → Colour) Unit ℂ := fun _ _ => 1
  let pin : Unit ↪ (Fin 0 → Colour) := ⟨fun _ => Fin.elim0, fun _ _ _ => Subsingleton.elim _ _⟩
  let s₀ := embed (s : P.field.K)
  let row := D.inverseEvaluationRow x inverse
  change G.table.map embed = s₀ • (physicalPinChart pin * row * (orderedProductChart K J)ᴴ) at read
  have emptyChart : physicalPinChart pin = S := by
    ext y ⟨⟩
    simp only [physicalPinChart, Matrix.of_apply, Subsingleton.elim y (pin ()), ite_true, S]
  rw [emptyChart] at read
  let cut := bankCut side
  let g : Placement R (.tensor (.tensor .site .site) (.tensor .site .site)) .empty :=
    ⟨cut.pair cut,.empty,G⟩
  have full := placedRead_of_charts R embed g (orderedProductChart K J) S row s₀
    ((map_ne_zero embed).mpr s.ne_zero) read
  have unitRead : S.submatrix (MarkedOwnerCut.empty.numbering Colour) id = (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    exact (Matrix.one_apply_eq ()).symm
  change MixedMatrixCategory.read (normalized R embed g s₀) =
    S.submatrix (MarkedOwnerCut.empty.numbering Colour) id * row *
      ((orderedProductChart K J).submatrix ((cut.pair cut).numbering Colour) id)ᴴ at full
  rw [unitRead, orderedProductChart_numbering (l := l) (r := r) cut cut K J] at full
  let U := (D.labelChart inverse).2.tensor (D.labelChart x).2
  let V := Chart.unit (R := R) (embed := embed)
  exact ⟨Chart.place g s₀, U.read_place V g s₀ row full⟩

end SymPlGH.TwoSorted.NativeBankShoreData
