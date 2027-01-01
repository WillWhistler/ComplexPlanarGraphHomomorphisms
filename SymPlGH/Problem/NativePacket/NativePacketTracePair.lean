module

public import SymPlGH.Problem.NativePacket.NativePacketCompletionPay
public import SymPlGH.Problem.NativePacket.NativePacketPaidBend

/-!
# The literal trace pair on the native bank cuts

Evaluation reads the two selected words in order. Coevaluation takes
the adjoint with the words swapped. Both stay in the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin C.split.blockCount
local notation "empty" => NativePacketCut.empty R embed

private theorem empty_pin_chart (f : Unit ↪ (Fin 0 → Colour)) : physicalPinChart f = emptyPacketChart := by
  ext x ⟨⟩
  simp only [physicalPinChart, Matrix.of_apply, Subsingleton.elim x (f ()), ite_true, emptyPacketChart]

private theorem two_current_words_zero :
    Fin.append (0 : Fin 2 → R.PortCurrent) (0 : Fin 2 → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private theorem paidCap_factor (x inverse : D.Label) (s : P.field.Kˣ) :
    ((D.labelPacketCut inverse).tensor (D.labelPacketCut x)).multiplier empty (s * D.atomSizeUnit) =
      embed (s : P.field.K) := by
  change embed ((s * D.atomSizeUnit : P.field.Kˣ) : P.field.K) *
    (((1 : ℂˣ) / (D.labelGauge * D.labelGauge) : ℂˣ) : ℂ) = _
  rw [Units.val_div_eq_div_val,Units.val_one,Units.val_mul,Units.val_mul,map_mul,← D.labelGauge_sq]
  field_simp [D.labelGauge.ne_zero]

private theorem paidCup_factor (x inverse : D.Label) (s : P.field.Kˣ) :
    (empty).multiplier ((D.labelPacketCut x).tensor (D.labelPacketCut inverse)) (s / D.atomSizeUnit) =
      embed (s : P.field.K) := by
  change embed ((s / D.atomSizeUnit : P.field.Kˣ) : P.field.K) *
    (((D.labelGauge * D.labelGauge) / (1 : ℂˣ) : ℂˣ) : ℂ) = _
  rw [div_one,Units.val_mul,Units.val_div_eq_div_val,map_div₀,← D.labelGauge_sq]
  exact div_mul_cancel₀ _ (mul_ne_zero D.labelGauge.ne_zero D.labelGauge.ne_zero)

/-- The literal trace cap on the selected inverse followed by the
original label, with the exact unit needed to undo the chart lengths. -/
theorem exists_packetTraceCap (x inverse : D.Label) :
    Nonempty (((D.labelPacketCut inverse).tensor (D.labelPacketCut x)).PaidMap empty
      (D.inverseEvaluationRow x inverse)) := by
  obtain ⟨G,s,read,_⟩ := D.exists_markedTraceEvaluation x inverse
  let raw := G.castWordsAndCurrents rfl rfl (two_current_words_zero (R := R)).symm rfl
  refine ⟨⟨raw,s * D.atomSizeUnit,?_⟩⟩
  rw [D.paidCap_factor,show raw.table = G.table from table_castWordsAndCurrents _ _ _ _ _]
  have value := read
  rw [empty_pin_chart] at value
  change _ = embed (s : P.field.K) •
    (emptyPacketChart * D.inverseEvaluationRow x inverse *
      (orderedProductChart (D.labelPacketCut inverse).chart (D.labelPacketCut x).chart)ᴴ)
  rw [D.labelPacketCut_chart,D.labelPacketCut_chart]
  exact value

/-- The cup is the adjoint of the trace with the two cuts swapped.
It puts the original label first and its selected inverse second. -/
theorem exists_packetTraceCup (x inverse : D.Label) :
    Nonempty ((empty).PaidMap ((D.labelPacketCut x).tensor (D.labelPacketCut inverse))
      (D.inverseEvaluationRow inverse x)ᴴ) := by
  obtain ⟨G,s,_,read⟩ := D.exists_markedTraceEvaluation inverse x
  let raw := (G.adjoint D.control.mirror).castWordsAndCurrents rfl rfl rfl (two_current_words_zero (R := R)).symm
  let t := Units.map D.control.conjugate.toMonoidHom s
  refine ⟨⟨raw,t / D.atomSizeUnit,?_⟩⟩
  rw [D.paidCup_factor,show raw.table = (G.adjoint D.control.mirror).table from table_castWordsAndCurrents _ _ _ _ _]
  have value := read
  rw [empty_pin_chart] at value
  change _ = embed (D.control.conjugate (s : P.field.K)) •
    (orderedProductChart (D.labelPacketCut x).chart (D.labelPacketCut inverse).chart *
      (D.inverseEvaluationRow inverse x)ᴴ * emptyPacketChartᴴ)
  rw [D.labelPacketCut_chart,D.labelPacketCut_chart]
  exact value

/-- The fixed vacuum coordinate in every selected cut of this shore. -/
def packetVacuumColumn : Matrix Atom Unit ℂ := Matrix.of fun i _ => (Pi.single D.root 1 : Atom → ℂ) i

theorem packetVacuum_chart_column (x : D.Label) (y : Fin 2 → Colour) :
    ((D.labelPacketCut x).chart * D.packetVacuumColumn) y () = (D.labelPacketCut x).chart y D.root := by
  change ((D.labelPacketCut x).chart *ᵥ Pi.single D.root 1) y = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem traceVacuum_scale (x : D.Label) (s : P.field.Kˣ) :
    (D.labelPacketCut x).multiplier empty (s*D.atomSizeUnit) =
      embed (s : P.field.K) * (D.labelGauge : ℂ) := by
  change embed ((s * D.atomSizeUnit : P.field.Kˣ) : P.field.K) *
    (((1 : ℂˣ) / D.labelGauge : ℂˣ) : ℂ) = _
  rw [Units.val_div_eq_div_val, Units.val_one, Units.val_mul, map_mul, ← D.labelGauge_sq]
  field_simp [D.labelGauge.ne_zero]

/-- The same original marked cap reads the normalized vacuum row
with the chart length restored over the original field. -/
def packetVacuumCap {otherSide : Bool} {otherColour : I ↪ Colour}
    {probe : CheckerboardEncoderControl R otherSide otherColour embed} {x : D.Label}
    {source : PlacedCheckerboardSource R side otherSide colour otherColour embed}
    (T : D.InverseBankVacuum probe x source) : (D.labelPacketCut x).PaidMap empty D.packetVacuumColumnᴴ where
  placed := T.cap
  scale := T.capScale*D.atomSizeUnit
  read := by
    rw [D.traceVacuum_scale]
    ext y z
    rw [Matrix.map_apply, T.capRead]
    let α := C.codeAtomLength D.root
    have real : star α = α := Complex.conj_ofReal _
    have chart : C.unnormalizedPhysicalAtomChart x.selected.representative D.root =
        α • (D.labelPacketCut x).chart := by
      rw [D.labelPacketCut_chart]
      exact Matrix.mul_smul _ _ _
    rw [chart, Matrix.smul_apply, smul_eq_mul, star_mul, real]
    change _ = (embed (T.capScale : P.field.K) * α) *
      (emptyPacketChart * D.packetVacuumColumnᴴ * (D.labelPacketCut x).chartᴴ) y z
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.conjTranspose_apply, D.packetVacuum_chart_column]
    change _ = _ * (1 * star ((D.labelPacketCut x).chart z D.root))
    rw [one_mul]
    ring

end SymPlGH.TwoSorted.NativeBankShoreData
