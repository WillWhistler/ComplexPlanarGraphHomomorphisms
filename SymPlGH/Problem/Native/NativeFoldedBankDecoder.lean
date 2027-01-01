module

public import SymPlGH.Problem.ClockZeroOwnDecoderGroup
public import SymPlGH.Problem.Native.NativeSelectedBankPacket
public import SymPlGH.Problem.Native.NativeBankTraceMates
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCopyNaturality
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# The paid diagonal decoder of the selected folded current

The occupied bank projector followed by the original COPY adjoint
reads the diagonal. Its chart length stays in the analytic decoder
and its field payment uses only the wire and the selected projector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side other : Bool}
  {colour otherColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "Id" => (1 : Matrix I I ℂ)
local notation "Δ" => (coordinateCopy (C := I))

/-- Read the selected current on its original diagonal, with
the chart length for the equally paid occupied projector. -/
def foldedDecoder (x : D.Label) : Matrix I Atom ℂ :=
  (D.labelGauge : ℂ) • (Δᴴ * C.carriedAtomProbeChart x.selected.representative D.root)

omit [Nonempty I] in
private theorem copyAdjoint_row {X : Type} (J : Matrix (I × I) X ℂ) (i : I) (a : X) :
    (Δᴴ * J) i a = J (i,i) a := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (i,i)]
  · simp [coordinateCopy,Matrix.conjTranspose_apply]
  · intro x _ off
    simp [coordinateCopy,Matrix.conjTranspose_apply,off]
  · simp

/-- The selected original projector and COPY adjoint make
one literal decoder on the original bank and site cuts. -/
def paidFoldedDecoder (x : D.Label) :
    (D.labelPacketCut x).PaidMap D.control.hostPacketCut (D.foldedDecoder x) := by
  let A := D.labelPacketCut x
  let H := D.control.hostPacketCut
  let J := C.carriedAtomProbeChart x.selected.representative D.root
  let K := physicalPinChart (physicalChannelNumbering colour)
  let product := D.control.paidProduct
  let product' : MarkedRectangularOperator R (neutralChannelWord side) (fun _ : Fin 1 => side) 0 0 :=
    product.placed.castWordsAndCurrents rfl rfl (by funext i; fin_cases i <;> rfl) rfl
  have chart : A.chart = K * J := D.labelPacketCut_chart x
  have pair : (H.tensor H).chart = K := by
    change orderedProductChart (physicalPinChart (singleHostNumbering colour))
      (physicalPinChart (singleHostNumbering colour)) = K
    rw [← physicalPinChart_returnAppendPins]
    congr 1
    ext p i
    fin_cases i <;> rfl
  have prodRead : product'.table.map embed = embed ((D.control.wireScale : P.field.K)^2) •
      (H.chart * Δᴴ * Kᴴ) := by
    rw [show product'.table = product.placed.table from table_castWordsAndCurrents _ _ _ _ _,
      product.read,pair]
    have gain : (H.tensor H).multiplier H product.scale = embed ((D.control.wireScale : P.field.K)^2) := by
      change embed ((D.control.wireScale^2 : P.field.Kˣ) : P.field.K) * ((1/(1*1) : ℂˣ) : ℂ) = _
      simp
    rw [gain]
  let s := D.control.wireScale^2 * A.projectorScale
  have gain : A.multiplier H s * (D.labelGauge : ℂ) = embed (s : P.field.K) := by
    change (embed (s : P.field.K) * (((1 : ℂˣ) / D.labelGauge : ℂˣ) : ℂ)) * (D.labelGauge : ℂ) = _
    rw [mul_assoc,Units.val_div_eq_div_val,Units.val_one,div_mul_cancel₀ _ D.labelGauge.ne_zero,mul_one]
  refine ⟨A.projector.series product',s,?_⟩
  rw [table_map_series,prodRead,A.projectorRead,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  change _ = A.multiplier H s • (H.chart * ((D.labelGauge : ℂ) • (Δᴴ * J)) * A.chartᴴ)
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,gain]
  have inclusion : Kᴴ * A.chart = J := by
    first | rw [chart,← Matrix.mul_assoc,physicalPinChart_isometry,Matrix.one_mul] | (rw [chart]; dsimp only; rw [← Matrix.mul_assoc, physicalPinChart_isometry, Matrix.one_mul])
  rw [show embed ((D.control.wireScale : P.field.K)^2) * embed (A.projectorScale : P.field.K) =
    embed (s : P.field.K) by rw [← map_mul]; rfl]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Kᴴ,inclusion]

open scoped ComplexOrder in
omit [Nonempty I] in
private theorem own_diagonal_column {X : Type} [Fintype X] [DecidableEq X]
    (J : Matrix (I × I) X ℂ) (a scale : ℂ) (scaleLive : scale ≠ 0)
    (blocks : CheckerboardBlockProjections (checkerboardCurrentOppositePassage scale J)) (i : I) :
    let w := checkerboardCurrentOppositePassage scale J
    let decoder := a • (Δᴴ * J)
    passageBlock w i i *ᵥ decoderᴴ.col i = decoderᴴ.col i := by
  intro w decoder
  let v (x : X) := star (J (i,i) x)
  let normalization := star scale * scale
  let k := normalization * (star v ⬝ᵥ v)
  let p := passageBlock w i i
  have outer : p = normalization • Matrix.vecMulVec v (star v) :=
    checkerboardCurrentOppositePassage_block scale J i i
  have column : decoderᴴ.col i = star a • v := by
    funext x
    simp only [decoder,Matrix.col_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
      star_mul,copyAdjoint_row,Pi.smul_apply,v]
    exact mul_comm _ _
  rw [column,Matrix.mulVec_smul]
  suffices fixed : p *ᵥ v = v by exact congrArg (star a • ·) fixed
  have line : p *ᵥ v = k • v := by
    funext x
    simp only [outer,Matrix.mulVec_apply,Matrix.row,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,
      Pi.smul_apply,dotProduct,k,Finset.mul_sum]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  by_cases zero : v = 0
  · rw [zero,Matrix.mulVec_zero]
  · have idempotent : p * p = p := (blocks.columnProduct i i i).trans (ite_eq_left rfl)
    have coeffs := congrArg (· *ᵥ v) idempotent
    rw [← Matrix.mulVec_mulVec,line,Matrix.mulVec_smul,line,smul_smul] at coeffs
    obtain ⟨x,live⟩ : ∃ x, v x ≠ 0 := not_forall.mp (fun h => zero (funext h))
    have kLive : k ≠ 0 := mul_ne_zero (mul_ne_zero (star_ne_zero.mpr scaleLive) scaleLive)
      (fun h => zero (dotProduct_star_self_eq_zero.mp h))
    have coeff : k * k = k := mul_right_cancel₀ live (congrFun coeffs x)
    have one : k = 1 := mul_left_cancel₀ kLive (coeff.trans (mul_one k).symm)
    rw [line,one,one_smul]

/-- The diagonal includes zero columns. The scaled outer
product is idempotent on the occupied current's own passage. -/
theorem selectedBank_foldedDecoder_ownDiagonal (x : D.Label)
    {source : PlacedCheckerboardSource R side other colour otherColour embed}
    (A : D.SelectedBankPacket x source) (i : I) :
    passageBlock A.own.operator i i *ᵥ (D.foldedDecoder x)ᴴ.col i =
      (D.foldedDecoder x)ᴴ.col i := by
  have blocks := A.own.blocks
  rw [A.ownRead] at blocks ⊢
  let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
  have live : scale ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  exact own_diagonal_column _ _ scale live blocks i

/-- The opposite square of the paid decoder is the exact
diagonal slide, compressed onto the same selected mark. -/
theorem selectedBank_foldedDecoder_opposite (x : D.Label)
    {source : PlacedCheckerboardSource R side other colour otherColour embed}
    (A : D.SelectedBankPacket x source) :
    let S := checkerboardSourceCrossing source.matrix
    S * (Id ⊗ₖ D.foldedDecoder x) = (D.foldedDecoder x ⊗ₖ Id) * A.opposite.operator := by
  intro S
  let J := C.carriedAtomProbeChart x.selected.representative D.root
  let T := mixedProbePassage S S
  let U := A.opposite.operator
  have ji : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso _
  obtain ⟨si,sc⟩ := checkerboardSourceCrossing_unitary source.hadamard
  have ti : Tᴴ * T = 1 := (mixedProbePassage_unitary S S si sc si sc).1
  have compressed : (restrictProbePassage J T)ᴴ * restrictProbePassage J T = 1 := by
    rw [← show U = restrictProbePassage J T from A.oppositeRead]
    exact A.opposite.unitary.1
  have slide : T * (Id ⊗ₖ J) = (J ⊗ₖ Id) * U := by
    rw [show U = restrictProbePassage J T from A.oppositeRead]
    exact restrictProbePassage_slide_of_isometry J ji T ti compressed
  have forward : T * (Id ⊗ₖ Δ) = (Δ ⊗ₖ Id) * S :=
    checkerboardSourceCrossing_coordinateCopy source.hadamard
  have adjoint : (Id ⊗ₖ Δᴴ) * Tᴴ = Sᴴ * (Δᴴ ⊗ₖ Id) := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose forward
  have diagonal : S * (Id ⊗ₖ Δᴴ) = (Δᴴ ⊗ₖ Id) * T := by
    calc
      _ = S * ((Id ⊗ₖ Δᴴ) * Tᴴ) * T := by rw [Matrix.mul_assoc S,Matrix.mul_assoc (Id ⊗ₖ Δᴴ),ti,Matrix.mul_one]
      _ = _ := by rw [adjoint,← Matrix.mul_assoc S,sc,Matrix.one_mul]
  have natural : S * (Id ⊗ₖ (Δᴴ * J)) = ((Δᴴ * J) ⊗ₖ Id) * U := by
    calc
      _ = (S * (Id ⊗ₖ Δᴴ)) * (Id ⊗ₖ J) := by rw [Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul]
      _ = (Δᴴ ⊗ₖ Id) * (T * (Id ⊗ₖ J)) := by rw [diagonal,Matrix.mul_assoc]
      _ = _ := by rw [slide,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  change S * (Id ⊗ₖ ((D.labelGauge : ℂ) • (Δᴴ * J))) =
    (((D.labelGauge : ℂ) • (Δᴴ * J)) ⊗ₖ Id) * U
  rw [Matrix.kronecker_smul,Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul,natural]

end SymPlGH.TwoSorted.NativeBankShoreData
