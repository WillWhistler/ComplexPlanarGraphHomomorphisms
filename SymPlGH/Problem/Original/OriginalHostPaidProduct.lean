module

public import SymPlGH.Problem.FirstWhitePaidRegularEmbedding
public import SymPlGH.Problem.Native.NativeGradedMatrixHost
public import SymPlGH.Core.StaticHostActionMatrices
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicCap

/-!
# The actual matrix product on the two original charged host rails
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R}
    {V : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
      (rightCarryColour q q) D.presentation.field.complexEmbedding}
    (C : D.RightEntranceCarriers V period phasePeriod)
    {L : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}

local notation "Field" => D.presentation.field.K
local notation "Colour" => Fin q ⊕ Fin q
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "colour" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Colour)
local notation "pins" => physicalChannelNumbering colour
local notation "mulPins" => physicalMatrixProductPins colour
local notation "embed" => D.presentation.field.complexEmbedding

/-- The same opposite-current wires used in the original host chart. -/
def originalHostWire : MarkedRectangularOperator D.residuePalette one[false] one[false] one[1] one[1] :=
  signedLeftPath D.residuePalette period (Nat.zero_lt_of_lt C.large) C.rightDivides C.leftDivides

/-- The host wire is `q ^ 2` on matching left colours and zero otherwise. -/
theorem originalHostWire_table (i j : Fin q) :
    C.originalHostWire.table one[Sum.inl i] one[Sum.inl j] =
      if i = j then (q : Field)^2 else 0 := by
  have path (a b : Fin q) : parallelPathConnector D.presentation.block period a b =
      scaledEqualityConnector (q : Field) a b := by
    simpa only [one_pow,mul_one] using cyclicParallelPath_eq_scaledEquality
      (P := D.presentation) (H := D.presentation) period (Nat.zero_lt_of_lt C.large) (RingHom.id Field) 1
      (by intro x y; simp) C.torsion C.hadamard a b
  rw [originalHostWire,signedLeftPath_table _ _ _ _ _ _ path]
  by_cases same : i = j <;> simp [same,shoreSide,pow_two]

variable {C} (chart : C.OriginalHostPacketChart L)

theorem numbered_host_chart : chart.cut.chart = physicalPinChart pins := by
  rw [chart.chart]
  congr 1
  ext ⟨a,b⟩ i
  fin_cases i <;> rfl

set_option maxRecDepth 2100 in
/-- Apply the genuine middle cap to the inner matrix coordinates
and read the outer pair in the same chart as the paid passage. -/
def originalHostPaidProduct :
    (chart.cut.tensor chart.cut).PaidMap chart.cut (staticHostCompositionMatrix (K := ℂ)) := by
  let T := C.originalHostWire.nativeGradedHostProduct
  let _ : CharZero Field := D.presentation.field.intoQbar.charZero
  let scale : Fieldˣ := Units.mk0 (((q : Field)^2)^3) (pow_ne_zero _
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr C.positive.ne')))
  refine ⟨T,scale,?_⟩
  have numbered : (T.table.submatrix pins mulPins).map embed = embed (scale : Field) •
      (staticHostCompositionMatrix (K := ℂ)) := by
    ext ⟨i,j⟩ ⟨⟨a,b⟩,c,d⟩
    change embed (T.table (pins (i,j)) (mulPins ((a,b),(c,d)))) =
      embed (((q : Field)^2)^3) * staticHostCompositionMatrix (i,j) ((a,b),(c,d))
    rw [C.originalHostWire.table_nativeGradedHostProduct colour ((q : Field)^2) (C.originalHostWire_table) i j a b c d]
    by_cases matchPins : i = a ∧ b = c ∧ j = d <;> simp [staticHostCompositionMatrix,matchPins]
  have complete (z : Colour) (on : shoreSide z = false) : z ∈ Set.range colour := by
    rcases z with a | a
    · exact ⟨a,rfl⟩
    · cases on
  have out := physicalChannelNumbering_complete colour complete
  have inp := physicalMatrixProductPins_complete colour complete
  have raw := T.table_map_numberedSupport mulPins pins inp out embed _ (scale : Field) numbered
  have tensorChart : (chart.cut.tensor chart.cut).chart = physicalPinChart mulPins := by
    change orderedProductChart chart.cut.chart chart.cut.chart = _
    rw [numbered_host_chart chart]
    exact (physicalPinChart_returnAppendPins pins pins).symm
  have factor : (chart.cut.tensor chart.cut).multiplier chart.cut scale = embed (scale : Field) := by
    change embed (scale : Field) * ((chart.cut.gauge / (chart.cut.gauge * chart.cut.gauge) : ℂˣ) : ℂ) = _
    simp [chart.gauge]
  rw [tensorChart,numbered_host_chart chart,factor]
  exact raw

/-- The original uniform left input yields the ordinary host unit
on the two charged rails. Its field multiplier is still recorded. -/
def originalHostPaidUnit :
    (NativePacketCut.empty D.residuePalette embed).PaidMap chart.cut
      (Matrix.of fun ab (_ : Unit) => (1 : Matrix (Fin q) (Fin q) ℂ) ab.1 ab.2) := by
  let _ : Nonempty (Fin q) := ⟨⟨0,C.positive⟩⟩
  let supplied := L.paidUnit.series (originalHostPaidRegularRow chart)
  have total : (∑ i : Fin q, checkerboardRowProjection (K := ℂ) i) = 1 := by
    have live : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have unit := map_one (checkerboardRegularHostEmbedding (C.source L (nativeSourceOne C.large)).hadamard live false)
    change (∑ i : Fin q, (1 : Fin q → ℂ) i • checkerboardRowProjection (K := ℂ) i) = 1 at unit
    simpa only [Pi.one_apply,one_smul] using unit
  have value : checkerboardRegularHost (C.source L (nativeSourceOne C.large)).matrix false *
      (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) =
      Matrix.of (fun ab : Fin q × Fin q => fun _ : Unit => (1 : Matrix (Fin q) (Fin q) ℂ) ab.1 ab.2) := by
    ext ⟨a,b⟩ ⟨⟩
    change (∑ i : Fin q, checkerboardRowProjection (K := ℂ) i a b * 1) = _
    simp only [mul_one,← Matrix.sum_apply,total,Matrix.of_apply]
  exact value ▸ supplied

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
