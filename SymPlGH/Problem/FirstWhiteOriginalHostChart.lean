module

public import SymPlGH.Core.Checkerboard.CheckerboardHostFringeInterchange
public import SymPlGH.Problem.Cyclic.CyclicSingletonHostChart
public import SymPlGH.Problem.NativeSource.NativeSourceOneMatrix
public import SymPlGH.Problem.EvenLocalNonzeroRouting
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

/-!
# The original paid chart at either two-port host bank
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedCyclicPresentation
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)
  (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)

local notation "Field" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "one[" s "]" => (fun _ : Fin 1 => s)
local notation "Mixed" => Fin.append one[false] one[true]
local notation "Host" => Fin.append one[false] one[false]

abbrev hostGrade (S : ResiduePalette D.presentation) : Fin 2 → S.PortCurrent :=
  Fin.append one[(1 : S.PortCurrent)] one[(-1 : S.PortCurrent)]

abbrev FirstWhiteOriginalHostChart.hostChart (S : ResiduePalette D.presentation) :=
  MarkedRectangularOperator S Mixed Host 0 (hostGrade S)
open FirstWhiteOriginalHostChart

private def hostChartOnPalette {S T : ResiduePalette D.presentation}
    (same : S = T) (G : hostChart (D := D) S) : hostChart (D := D) T := same ▸ G

private theorem hostChart_onPalette_table {S T : ResiduePalette D.presentation}
    (same : S = T) (G : hostChart (D := D) S) :
    (hostChartOnPalette same G).table = G.table := by
  subst T
  rfl

private theorem cyclicHostMatrix_left (A : FramedCyclicPresentation D period) (x : Fin q) :
    (A.hostMatrix false x).map embed = checkerboardRowProjection (K := ℂ) x := by
  ext a b
  rw [Matrix.map_apply,checkerboardRowProjection_apply]
  change embed (if a=x ∧ b=x then 1 else 0) = (if a=x ∧ b=x then 1 else 0)
  simp only [apply_ite embed,map_zero,map_one]

private theorem cyclicHostMatrix_right (A : FramedCyclicPresentation D period) (y : Fin q) :
    (A.hostMatrix true y).map embed = checkerboardColumnProjection D.presentation.complexMatrix y := by
  ext a b
  rw [Matrix.map_apply,checkerboardColumnProjection_apply]
  have powered : ((D.presentation.complexMatrix) b y) ^ A.tagPeriod = 1 := by
    change (embed (D.presentation.block b y)) ^ A.tagPeriod = 1
    rw [← map_pow,A.tagPeriod_block_pow,map_one]
  have opposite := finiteOrderPhase_conjugate_eq_power ((D.presentation.complexMatrix) b y)
    A.tagPeriod A.tag_period_positive powered
  change embed ((q : Field)⁻¹ * (D.presentation.block a y * D.presentation.block b y ^ (A.tagPeriod-1))) =
    (Fintype.card (Fin q) : ℂ)⁻¹ * (D.presentation.complexMatrix a y * star (D.presentation.complexMatrix b y))
  simp only [map_mul,map_inv₀,map_natCast,map_pow,Fintype.card_fin]
  exact congrArg (fun z => (q : ℂ)⁻¹ * (D.presentation.complexMatrix a y * z)) opposite.symm

set_option maxRecDepth 2200 in
/-- The ordinary source-one period realizes the actual two-shore
chart in the full original palette. The physical adjoint gives
its inverse chart with precisely one reciprocal colour factor. -/
theorem exists_sourceOneOriginalHostChart :
    let source := (C.source leftControl (nativeSourceOne C.large)).matrix
    let T := checkerboardHostLR source
    let inverse := (q : ℂ) • Tᴴ
    ∃ (placed : hostChart D.residuePalette) (forwardScale reverseScale : Fieldˣ),
      (∀ a b x y : Fin q,
        embed (placed.table (Fin.append (decoderOutput false a) (decoderOutput false b))
          (Fin.append (decoderOutput false x) (decoderOutput true y))) =
          embed (forwardScale : Field) * T (a,b) (x,y)) ∧
      (∀ a b x y : Fin q,
        embed ((placed.adjoint leftControl.mirror).table (Fin.append (decoderOutput false x) (decoderOutput true y))
          (Fin.append (decoderOutput false a) (decoderOutput false b))) =
          embed (reverseScale : Field) * inverse (x,y) (a,b)) := by
  intro source T inverse
  let _ : CharZero Field := D.presentation.field.charZero
  have positivePeriod : 0 < period := (by decide : 0 < 1).trans C.large
  obtain ⟨A⟩ := D.exists_cyclicPresentation period C.positive positivePeriod C.torsion C.hadamard
  let same : localPalette D period = D.residuePalette :=
    D.residuePalette.phaseLoosened_eq_of_orders_dvd C.leftDivides C.rightDivides
  let placed := hostChartOnPalette same A.singletonHostChartPlacement
  let s := Units.mk0 (singletonHostChartScale D) (singletonHostChartScale_ne_zero C.positive)
  have qLive : (q : Field) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  have cqLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.positive.ne'
  let reverse := Units.map leftControl.conjugate.toMonoidHom s / Units.mk0 (q : Field) qLive
  have source_read : source = D.presentation.complexMatrix := C.sourceOne_matrix leftControl
  have forward (a b x y : Fin q) :
      embed (placed.table (Fin.append (decoderOutput false a) (decoderOutput false b))
        (Fin.append (decoderOutput false x) (decoderOutput true y))) =
        embed (s : Field) * T (a,b) (x,y) := by
    rw [show placed.table = A.singletonHostChartPlacement.table from hostChart_onPalette_table _ _,
      A.singletonHostChartPlacement_table C.positive,map_mul]
    congr 1
    rw [show T (a, b) (x, y) = (checkerboardRowProjection (K := ℂ) x * checkerboardColumnProjection source y) a
        b from rfl,
      source_read]
    have product : (A.hostMatrix false x * A.hostMatrix true y).map embed =
        checkerboardRowProjection x * checkerboardColumnProjection D.presentation.complexMatrix y := by
      rw [Matrix.map_mul,cyclicHostMatrix_left A x,cyclicHostMatrix_right A y]
    exact congrFun (congrFun product a) b
  refine ⟨placed,s,reverse,forward,?_⟩
  intro a b x y
  let h := placed.table_map_adjoint leftControl.mirror embed leftControl.edge leftControl.left leftControl.right
  let mixed := Fin.append (decoderOutput false x) (decoderOutput true y)
  let matrix := Fin.append (decoderOutput false a) (decoderOutput false b)
  have exactReverse := congrFun (congrFun h mixed) matrix
  change embed ((placed.adjoint leftControl.mirror).table mixed matrix) =
      star (embed (placed.table matrix mixed)) at exactReverse
  rw [exactReverse,forward,star_mul']
  have price : embed (reverse : Field) = star (embed (s : Field)) / (q : ℂ) := by
    simp only [reverse,Units.val_div_eq_div_val, Units.val_mk0,Units.coe_map,
      RingHom.toMonoidHom_eq_coe,MonoidHom.coe_ofClass,map_div₀,leftControl.compatible,map_natCast]
  rw [price]
  change star (embed (s : Field)) * star (T (a,b) (x,y)) =
    (star (embed (s : Field)) / (q : ℂ)) * ((q : ℂ) * star (T (a,b) (x,y)))
  rw [← mul_assoc,div_mul_cancel₀ _ cqLive]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
