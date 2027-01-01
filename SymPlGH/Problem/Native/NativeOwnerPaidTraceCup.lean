module

public import SymPlGH.Problem.Marked.MarkedOwnerLiteralPayment
public import SymPlGH.Problem.Native.NativeOwnerPaidCaps

/-!
# The adjoint of the opposite ordered trace

The marked trace in the opposite order gives the cup on the
same two occupied charts. Its field payment includes the
reciprocal of the cap's chart-length correction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "E" => MarkedOwnerCut.Category R embed
local notation "Colour" => Fin l ⊕ Fin r
local notation "U" => (Chart.unit (R := R) (embed := embed))
local notation "zeroCut" => (MeasuredCut.empty (R := R) (embed := embed))

private theorem cup_multiplier (x inverse : D.Label) (scale : P.field.Kˣ) :
    (zeroCut).multiplier ((D.labelCut x).tensor (D.labelCut inverse)) (scale / D.atomSizeUnit) =
      embed (scale : P.field.K) := by
  change embed ((scale / D.atomSizeUnit : P.field.Kˣ) : P.field.K) *
    (((D.labelGauge * D.labelGauge) / (1 : ℂˣ) : ℂˣ) : ℂ) = _
  rw [div_one,Units.val_mul,Units.val_div_eq_div_val,map_div₀,← D.labelGauge_sq]
  exact div_mul_cancel₀ _ (mul_ne_zero D.labelGauge.ne_zero D.labelGauge.ne_zero)

set_option backward.isDefEq.respectTransparency.types false in
/-- The real marked adjoint of the swapped cap places the
coevaluation candidate with the conjugated trace coefficients. -/
theorem exists_literalTraceCoevaluation (x inverse : D.Label) :
    ∃ cup : 𝟙_ E ⟶ (D.labelChart x).1 ⊗ (D.labelChart inverse).1,
      (U).read ((D.labelChart x).2.tensor (D.labelChart inverse).2) cup =
        (D.inverseEvaluationRow inverse x)ᴴ ∧
      Nonempty (LiteralPayment zeroCut ((D.labelCut x).tensor (D.labelCut inverse)) cup) := by
  obtain ⟨G,s,_,read⟩ := D.exists_markedTraceEvaluation inverse x
  let J := C.physicalCarriedAtomChart x.selected.representative D.root
  let K := C.physicalCarriedAtomChart inverse.selected.representative D.root
  let t : P.field.Kˣ := Units.map D.control.conjugate.toMonoidHom s
  let S : Matrix (Fin 0 → Colour) Unit ℂ := fun _ _ => 1
  let row := (D.inverseEvaluationRow inverse x)ᴴ
  let pin : Unit ↪ (Fin 0 → Colour) := ⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩
  change (G.adjoint D.control.mirror).table.map embed = embed (t : P.field.K) •
    (orderedProductChart J K * row * (physicalPinChart pin)ᴴ) at read
  have emptyChart : physicalPinChart pin = S := by
    ext y ⟨⟩
    simp only [physicalPinChart,Matrix.of_apply,Subsingleton.elim y (pin ()),ite_true,S]
  rw [emptyChart] at read
  let cut := bankCut side
  let g : Placement R .empty (.tensor (.tensor .site .site) (.tensor .site .site)) :=
    ⟨.empty,cut.pair cut,G.adjoint D.control.mirror⟩
  let t₀ := embed (t : P.field.K)
  have full := placedRead_of_charts R embed g S (orderedProductChart J K) row t₀
    ((map_ne_zero embed).mpr t.ne_zero) read
  have unitRead : S.submatrix (MarkedOwnerCut.empty.numbering Colour) id = (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    exact (Matrix.one_apply_eq ()).symm
  change MixedMatrixCategory.read (normalized R embed g t₀) =
    (orderedProductChart J K).submatrix ((cut.pair cut).numbering Colour) id * row *
      (S.submatrix (MarkedOwnerCut.empty.numbering Colour) id)ᴴ at full
  rw [unitRead,orderedProductChart_numbering (l := l) (r := r) cut cut J K] at full
  let V := (D.labelChart x).2.tensor (D.labelChart inverse).2
  let f : 𝟙_ E ⟶ (D.labelChart x).1 ⊗ (D.labelChart inverse).1 := Chart.place g t₀
  have fRead : (U).read V f = row := (U).read_place V g t₀ row full
  have normalizedRead : MixedMatrixCategory.read
      (normalized R embed g ((zeroCut).multiplier ((D.labelCut x).tensor (D.labelCut inverse))
        (t / D.atomSizeUnit))) = fullRead R embed f := by
    rw [D.cup_multiplier,(U).fullRead_eq V,fRead]
    exact full
  let paid : PaidMap zeroCut ((D.labelCut x).tensor (D.labelCut inverse)) f :=
    PaidMap.ofNormalized g rfl rfl (t / D.atomSizeUnit) normalizedRead
  exact ⟨f,fRead,⟨⟨g.marked,t / D.atomSizeUnit,paid.read⟩⟩⟩

/-- The same single marked coevaluation also supplies the paid
owner recipe on its original occupied cuts. -/
theorem exists_paidTraceCoevaluation (x inverse : D.Label) :
    ∃ cup : 𝟙_ E ⟶ (D.labelChart x).1 ⊗ (D.labelChart inverse).1,
      (U).read ((D.labelChart x).2.tensor (D.labelChart inverse).2) cup =
        (D.inverseEvaluationRow inverse x)ᴴ ∧
      Nonempty (PaidMap zeroCut ((D.labelCut x).tensor (D.labelCut inverse)) cup) := by
  obtain ⟨g,read,⟨paid⟩⟩ := D.exists_literalTraceCoevaluation x inverse
  exact ⟨g,read,⟨paid.toPaid⟩⟩

end SymPlGH.TwoSorted.NativeBankShoreData
