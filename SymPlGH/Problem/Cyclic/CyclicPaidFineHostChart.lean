module

public import SymPlGH.Problem.Masked.MaskedFineProductCompression
public import SymPlGH.Core.Matrix.MatrixBlockCentreGram
public import Mathlib.LinearAlgebra.Matrix.Vec
public import SymPlGH.Core.ProjectionProductChart
public import SymPlGH.Problem.Masked.MaskedOwnFinePassage
public import SymPlGH.Problem.FramedCheckerboardHostCorners
public import SymPlGH.Problem.Cyclic.CyclicSingletonHostChart
public import SymPlGH.Problem.Numbered.NumberedCarrierPassage
public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid

@[expose] public section

attribute [local simp] Function.swap

/-!
# The paid fine inclusion into the original charged host

The original left-first placement receives the two fine
projections. Its output remains the original ordered charged
pair, with a fixed exact scalar from the coefficient field.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)
  {S T : Finset (Fin q)}

local notation "Local" => localPalette D entry
local notation "K" => D.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "H" => (Matrix.of fun i j : Fin q => emb (D.presentation.block i j))
local notation "Ht" => (Matrix.of fun i j : Fin q => D.presentation.transpose.field.complexEmbedding
  (D.presentation.transpose.block i j))
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "LL" => decoderOutputEmbedding (q := q) false
local notation "RR" => decoderOutputEmbedding (q := q) true
local notation "L" => physicalPinChart LL
local notation "Rr" => physicalPinChart RR
local notation "Current" => ResiduePalette.PortCurrent (localPalette D entry)
local notation "zero" => (0 : Fin 1 → Current)
local notation "hostGrade" => Fin.append one[(1 : Current)] one[-1]

/-- The matrix columns and rows of `vec` name the two original
host ports in reverse index order. -/
def hostVectorNumbering (q : ℕ) : (Fin q × Fin q) ↪ (Fin 2 → Fin q ⊕ Fin q) :=
  (Equiv.prodComm (Fin q) (Fin q)).toEmbedding.trans
    (returnAppendPins (decoderOutputEmbedding false) (decoderOutputEmbedding false))

private theorem hostVectorNumbering_complete (x : Fin 2 → Fin q ⊕ Fin q)
    (typed : ∀ j, shoreSide (x j) = Fin.append one[false] one[false] j) :
    x ∈ Set.range (hostVectorNumbering q) := by
  obtain ⟨ij,read⟩ := returnAppendPins_complete LL LL (decoderOutputEmbedding_complete false)
    (decoderOutputEmbedding_complete false) x typed
  exact ⟨ij.swap, by simpa only [hostVectorNumbering, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.prodComm_apply,Prod.swap_swap] using read⟩

abbrev fullHostChart (D : FramedProductData P R) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  projectionProductChart (Real.sqrt (q : ℝ) : ℂ) checkerboardRowProjection
    (checkerboardColumnProjection (Matrix.of fun i j : Fin q =>
      D.presentation.field.complexEmbedding (D.presentation.block i j)))

include C

/-- The original host graph reads the normalized rank-one product
chart on the full typed tables. -/
theorem paid_fullHostProductChart (positive : 0 < q) (root : K)
    (rootRead : emb root = (Real.sqrt (q : ℝ) : ℂ)) :
    fullHostChart D ∈ (Local).currentCodeMapBank (Fin.append one[false] one[true])
      (Fin.append one[false] one[false]) (Fin.append zero zero) hostGrade
      (orderedProductChart L Rr) (physicalPinChart (hostVectorNumbering q)) := by
  let g := C.singletonHostChartPlacement
  let source := returnAppendPins LL RR
  let output := hostVectorNumbering q
  have neutral : (0 : Fin 2 → (Local).PortCurrent) = Fin.append zero zero := by
    funext i
    fin_cases i <;> rfl
  have rootLive : emb root ≠ 0 := by
    rw [rootRead]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)).ne'
  let k := singletonHostChartScale D / root
  have kLive : k ≠ 0 := div_ne_zero (singletonHostChartScale_ne_zero positive) ((map_ne_zero emb).mp rootLive)
  have read : (g.table.submatrix output source).map emb = emb k • fullHostChart D := by
    ext ⟨b,a⟩ ⟨x,y⟩
    change emb (g.table (Fin.append (decoderOutput false a) (decoderOutput false b))
      (Fin.append (decoderOutput false x) (decoderOutput true y))) =
      emb k * ((Real.sqrt (q : ℝ) : ℂ) *
        (checkerboardRowProjection x * checkerboardColumnProjection H y : Matrix (Fin q) (Fin q) ℂ) a b)
    have corners := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M a b)
      (show (C.hostMatrix false x * C.hostMatrix true y).map emb =
          checkerboardRowProjection x * checkerboardColumnProjection H y by
        rw [Matrix.map_mul, C.hostMatrix_map_corner positive, C.hostMatrix_map_corner positive]
        rfl)
    change emb ((C.hostMatrix false x * C.hostMatrix true y) a b) =
      (checkerboardRowProjection x * checkerboardColumnProjection H y : Matrix (Fin q) (Fin q) ℂ) a b at corners
    rw [C.singletonHostChartPlacement_table positive, map_mul, corners]
    change _ = emb (singletonHostChartScale D / root) * _
    rw [map_div₀, ← rootRead, ← mul_assoc, div_mul_cancel₀ _ rootLive]
  have supported := g.table_map_numberedSupport source output
    (returnAppendPins_complete LL RR (decoderOutputEmbedding_complete false) (decoderOutputEmbedding_complete true))
    hostVectorNumbering_complete emb (fullHostChart D) k read
  refine ⟨g.castWordsAndCurrents rfl rfl neutral rfl,k,kLive,?_⟩
  rw [table_castWordsAndCurrents, supported, physicalPinChart_returnAppendPins]

end SymPlGH.TwoSorted.FramedCyclicPresentation
