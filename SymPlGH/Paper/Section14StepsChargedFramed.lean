module

public import SymPlGH.Paper.Section14StepsFiveWireCharged

/-!
# Wires at neutral currents: charged wires and framed wires (Section 13.1)

A wire whose legs all carry the current `0` is the same object in the two forms of the library:

* `neutralBank_of_currentBank`: a realisable map at the currents `0` is a realisable map with neutral cuts.
* `currentBank_of_neutralBank_trace`: a realisable map with neutral cuts whose trace in the charts is nonzero is a
  realisable map at the currents `0` (the scale is read from the trace, an element of the field).
* `ChargedWire.toFramed`: a charged wire at the currents `0` as a framed wire, with the same string and chart.
* `FramedWire.toCharged`: a framed wire as a charged wire at the currents `0`, with the same string and chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "Colour" => Fin l ⊕ Fin r

/-- **A realisable map at the currents `0` is realisable with neutral cuts.** -/
theorem neutralBank_of_currentBank {a b : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {u : Fin a → Bool}
    {v : Fin b → Bool} {A : Matrix (Fin a → Colour) X ℂ} {B : Matrix (Fin b → Colour) Y ℂ} {T : Matrix Y X ℂ}
    (h : T ∈ D.residuePalette.currentCodeMapBank u v 0 0 A B) : T ∈ D.neutralCodeMapBank u v A B := by
  obtain ⟨G, s, hs, tab⟩ := h
  exact ⟨G, D.presentation.field.complexEmbedding s, (map_ne_zero _).mpr hs, tab⟩

/-- **A realisable map with neutral cuts and nonzero trace in the charts is realisable at the currents `0`**:
the scale is the trace of the gadget table over the trace of `B T Aᴴ`, an element of the field. -/
theorem currentBank_of_neutralBank_trace {a : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {u v : Fin a → Bool}
    {A : Matrix (Fin a → Colour) X ℂ} {B : Matrix (Fin a → Colour) Y ℂ} {T : Matrix Y X ℂ}
    (h : T ∈ D.neutralCodeMapBank u v A B) {k : D.presentation.field.K}
    (trace : D.presentation.field.complexEmbedding k = Matrix.trace (B * T * Aᴴ)) (live : k ≠ 0) :
    T ∈ D.residuePalette.currentCodeMapBank u v 0 0 A B := by
  obtain ⟨G, scale, hs, tab⟩ := h
  have tr := congrArg Matrix.trace tab
  rw [Matrix.trace_smul, ← trace] at tr
  have e : Matrix.trace (G.table.map D.presentation.field.complexEmbedding) =
      D.presentation.field.complexEmbedding (Matrix.trace G.table) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  rw [e, smul_eq_mul] at tr
  have kl : D.presentation.field.complexEmbedding k ≠ 0 := (map_ne_zero _).mpr live
  refine ⟨G, Matrix.trace G.table / k, ?_, ?_⟩
  · refine div_ne_zero ?_ live
    intro z
    rw [z, map_zero] at tr
    exact mul_ne_zero hs kl tr.symm
  · rw [tab, map_div₀, tr, mul_div_cancel_right₀ _ kl]

namespace ChargedWire

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A charged wire at the currents `0` is a framed wire**, with the same string and chart. -/
def toFramed (W : ChargedWire D X) (neutral : W.cur = 0) : FramedWire D X where
  len := W.len
  word := W.word
  chart := W.chart
  iso := W.iso
  unit := neutralBank_of_currentBank (by rw [← neutral]; exact W.unit)

@[simp] theorem toFramed_word (W : ChargedWire D X) (neutral : W.cur = 0) : (W.toFramed neutral).word = W.word :=
  rfl

@[simp] theorem toFramed_chart (W : ChargedWire D X) (neutral : W.cur = 0) :
    (W.toFramed neutral).chart = W.chart := rfl

end ChargedWire

namespace FramedWire

variable {X : Type} [Fintype X] [DecidableEq X]

theorem trace_chart (W : FramedWire D X) :
    Matrix.trace (W.chart * (1 : Matrix X X ℂ) * W.chartᴴ) = (Fintype.card X : ℂ) := by
  rw [Matrix.mul_one, Matrix.trace_mul_comm, W.iso, Matrix.trace_one]

/-- The unit of a framed wire is realisable at the currents `0`. -/
theorem unit_current (W : FramedWire D X) :
    (1 : Matrix X X ℂ) ∈ D.residuePalette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart := by
  by_cases e : IsEmpty X
  · obtain ⟨G, scale, hs, tab⟩ := W.unit
    refine ⟨G, 1, one_ne_zero, ?_⟩
    have z : W.chart * (1 : Matrix X X ℂ) * W.chartᴴ = 0 := by
      ext i j; simp [Matrix.mul_apply]
    rw [tab, z, smul_zero, smul_zero]
  · have ne : Nonempty X := not_isEmpty_iff.mp e
    have cpos : (Fintype.card X : D.presentation.field.K) ≠ 0 := by
      have : CharZero D.presentation.field.K := D.presentation.field.charZero
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact currentBank_of_neutralBank_trace W.unit (k := (Fintype.card X : D.presentation.field.K))
      (by rw [map_natCast, W.trace_chart]) cpos

/-- **A framed wire is a charged wire at the currents `0`**, with the same string and chart. -/
def toCharged (W : FramedWire D X) : ChargedWire D X where
  len := W.len
  word := W.word
  cur := 0
  chart := W.chart
  iso := W.iso
  unit := W.unit_current

@[simp] theorem toCharged_word (W : FramedWire D X) : W.toCharged.word = W.word := rfl
@[simp] theorem toCharged_cur (W : FramedWire D X) : W.toCharged.cur = 0 := rfl
@[simp] theorem toCharged_chart (W : FramedWire D X) : W.toCharged.chart = W.chart := rfl

theorem toCharged_toFramed (W : FramedWire D X) : W.toCharged.toFramed rfl = W := rfl

end FramedWire

theorem ChargedWire.toFramed_toCharged {X : Type} [Fintype X] [DecidableEq X] (W : ChargedWire D X)
    (neutral : W.cur = 0) : (W.toFramed neutral).toCharged = W := by
  cases W
  simp only at neutral
  unfold FramedWire.toCharged ChargedWire.toFramed
  congr 1
  exact neutral.symm

end SymPlGH.Paper.StepsFiveWire
