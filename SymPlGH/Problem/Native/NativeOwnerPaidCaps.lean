module

public import SymPlGH.Problem.Native.NativeBankPayments
public import SymPlGH.Problem.Placed.PlacedInverseTraceCap

/-!
# Field payment of the owner vacuum cap and trace

Both normalized caps have a recipe in the original marked field.
The first removes one occupied cut. The second removes the two
ordered original cuts of the trace pairing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "E" => MarkedOwnerCut.Category R embed
local notation "Atom" => Fin C.split.blockCount
local notation "Colour" => Fin l ⊕ Fin r
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "U" => (Chart.unit (R := R) (embed := embed))
local notation "zeroCut" => (MeasuredCut.empty (R := R) (embed := embed))

private theorem trace_multiplier (x inverse : D.Label) (s : P.field.Kˣ) :
    ((D.labelCut inverse).tensor (D.labelCut x)).multiplier zeroCut (s * D.atomSizeUnit) =
      embed (s : P.field.K) := by
  change embed ((s : P.field.K) * (D.atomSizeUnit : P.field.K)) *
    (((1 : ℂˣ) / (D.labelGauge * D.labelGauge) : ℂˣ) : ℂ) = _
  rw [map_mul, ← D.labelGauge_sq, Units.val_div_eq_div_val, Units.val_one, Units.val_mul,
    one_div, mul_assoc, mul_inv_cancel₀ (mul_ne_zero D.labelGauge.ne_zero D.labelGauge.ne_zero), mul_one]

set_option backward.isDefEq.respectTransparency.types false in
/-- Pay the actual trace cap on the selected original charts. -/
theorem exists_paidTraceEvaluation (x inverse : D.Label)
    (f : (D.labelChart inverse).1 ⊗ (D.labelChart x).1 ⟶ 𝟙_ E)
    (fRead : ((D.labelChart inverse).2.tensor (D.labelChart x).2).read U f = D.inverseEvaluationRow x inverse) :
    Nonempty (PaidMap ((D.labelCut inverse).tensor (D.labelCut x)) zeroCut f) := by
  obtain ⟨G,s,read,_⟩ := D.exists_markedTraceEvaluation x inverse
  let J := C.physicalCarriedAtomChart x.selected.representative D.root
  let K := C.physicalCarriedAtomChart inverse.selected.representative D.root
  let S : Matrix (Fin 0 → Colour) Unit ℂ := fun _ _ => 1
  let pin : Unit ↪ (Fin 0 → Colour) := ⟨fun _ => Fin.elim0, fun _ _ _ => Subsingleton.elim _ _⟩
  let row := D.inverseEvaluationRow x inverse
  change G.table.map embed = embed (s : P.field.K) •
    (physicalPinChart pin * row * (orderedProductChart K J)ᴴ) at read
  have emptyChart : physicalPinChart pin = S := by
    ext y ⟨⟩
    simp only [physicalPinChart, Matrix.of_apply, Subsingleton.elim y (pin ()), ite_true, S]
  rw [emptyChart] at read
  let cut := bankCut side
  let g : Placement R (.tensor (.tensor .site .site) (.tensor .site .site)) .empty :=
    ⟨cut.pair cut,.empty,G⟩
  have full := placedRead_of_charts R embed g (orderedProductChart K J) S row
    (embed (s : P.field.K)) ((map_ne_zero embed).mpr s.ne_zero) read
  have unitRead : S.submatrix (MarkedOwnerCut.empty.numbering Colour) id = (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    exact (Matrix.one_apply_eq ()).symm
  change MixedMatrixCategory.read (normalized R embed g (embed (s : P.field.K))) =
    S.submatrix (MarkedOwnerCut.empty.numbering Colour) id * row *
      ((orderedProductChart K J).submatrix ((cut.pair cut).numbering Colour) id)ᴴ at full
  rw [unitRead, orderedProductChart_numbering (l := l) (r := r) cut cut K J] at full
  refine ⟨PaidMap.ofNormalized g rfl rfl (s * D.atomSizeUnit) ?_⟩
  rw [D.trace_multiplier, ((D.labelChart inverse).2.tensor (D.labelChart x).2).fullRead_eq U, fRead]
  exact full

end SymPlGH.TwoSorted.NativeBankShoreData
