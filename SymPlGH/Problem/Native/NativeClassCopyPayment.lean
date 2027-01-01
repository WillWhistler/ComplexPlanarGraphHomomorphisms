module

public import SymPlGH.Core.Native.NativeSameClassProduct
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Marked.MarkedSplitInput
public import SymPlGH.Problem.Marked.MarkedChartSupport
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition

/-!
# Paid graded COPY on the original class projectors

The coordinate merge and split join the two original marked
projectors at their common physical colour. Their three occupied
cuts use the common phased class basis. The rational field
factor of the split records the common class width.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {p q : R.PortCurrent}

local notation "site" => (fun _ : Fin 1 => side)
local notation "curr[" p "]" => (fun _ : Fin 1 => p)
local notation "pins" => singleHostNumbering colour
local notation "H" => physicalPinChart pins
local notation "Colour" => Fin l ⊕ Fin r
local notation "μ" => (coordinateCopy (C := C))ᴴ
local notation "Δ" => coordinateCopy (C := C)

variable (A : NativePacketCut R embed (fun _ : Fin 1 => side) (fun _ => p) C)
  (B : NativePacketCut R embed (fun _ : Fin 1 => side) (fun _ => q) C)
  (T : NativePacketCut R embed (fun _ : Fin 1 => side) (fun _ => p+q) C)
  (label : I → C) (width : ℕ) (phaseA phaseB : I → ℂ)

local notation "U" => phasedClassChart label width phaseA
local notation "V" => phasedClassChart label width phaseB
local notation "W" => phasedClassChart label width (fun i => phaseA i * phaseB i)
local notation "σ" => balancedCopyScale width

/-- The original shared class labels, ordered phases and chart
lengths supporting a ternary graded COPY. -/
structure CommonClassProductCharts : Prop where
  first : A.chart = H * U
  last : B.chart = H * V
  product : T.chart = H * W
  firstLength : (↑A.gauge : ℂ) = σ
  lastLength : (↑B.gauge : ℂ) = σ
  productLength : (↑T.gauge : ℂ) = σ
  positive : 0 < width

theorem projector_table_on_pin {s : R.PortCurrent}
    (G : NativePacketCut R embed site curr[s] C)
    (Q : Matrix I C ℂ) (chart : G.chart = H * Q) (y x : I) :
    embed (G.projector.table (pins y) (pins x)) =
      embed (G.projectorScale : P.field.K) * (Q * Qᴴ) y x := by
  have read := congrFun (congrFun G.projectorRead (pins y)) (pins x)
  change embed (G.projector.table (pins y) (pins x)) =
    embed (G.projectorScale : P.field.K) * (G.chart * G.chartᴴ) (pins y) (pins x) at read
  first | rw [read,chart,Matrix.conjTranspose_mul] | (rw [read, chart]; dsimp only; rw [Matrix.conjTranspose_mul])
  congr 1
  have sandwich (F : Matrix I I ℂ) : (H * F * Hᴴ) (pins y) (pins x) = F y x := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, physicalPinChart, (pins).injective.eq_iff,
      ite_mul, mul_ite]
  simpa only [Matrix.mul_assoc] using sandwich (Q * Qᴴ)

variable {A B T label width phaseA phaseB}
variable (D : CommonClassProductCharts (colour := colour) A B T label width phaseA phaseB)
  (complete : ∀ x : Fin l ⊕ Fin r, shoreSide x = side → x ∈ Set.range colour)

include D complete in
/-- The exact original normalized class merge uses the two
actual projected inputs. Its gain is the product field scale. -/
def paidClassMerge : (A.tensor B).PaidMap T μ where
  placed := A.projector.mergeMarkedOutputs B.projector
  scale := A.projectorScale * B.projectorScale
  read := by
    let G := A.projector.mergeMarkedOutputs B.projector
    let pair := returnAppendPins pins pins
    let scale := (↑A.projectorScale : P.field.K) * ↑B.projectorScale
    have sites := singleHostNumbering_complete colour (side := side) complete
    have pairs := returnAppendPins_complete pins pins sites sites
    have raw : (G.table.submatrix pins pair).map embed =
        embed scale • ((coordinateCopy (C := I))ᴴ * ((U * Uᴴ) ⊗ₖ (V * Vᴴ))) := by
      ext y ⟨x,z⟩
      change embed (G.table (pins y) (Fin.append (pins x) (pins z))) = _
      rw [show G = A.projector.mergeMarkedOutputs B.projector from rfl,table_mergeMarkedOutputs,map_mul,
        projector_table_on_pin A U D.first,projector_table_on_pin B V D.last,
        Matrix.smul_apply,smul_eq_mul,coordinateCopy_adjoint_mul_apply,Matrix.kronecker_apply,
        show embed scale = embed (A.projectorScale : P.field.K) * embed (B.projectorScale : P.field.K) from
          map_mul _ _ _]
      ring
    have supported : (G.table.submatrix pins pair).map embed =
        embed scale • (W * (σ⁻¹ • μ) * (U ⊗ₖ V)ᴴ) := by
      rw [raw,Matrix.mul_kronecker_mul,← Matrix.mul_assoc,coordinateProduct_sameClassCharts,
        Matrix.conjTranspose_kronecker,Matrix.mul_smul]
    have actual := G.table_map_numberedCode pair pins pairs sites embed (U ⊗ₖ V) W (σ⁻¹ • μ) scale supported
    rw [← orderedProductChart_numbered pins pins U V] at actual
    have length : ((↑(T.gauge / (A.gauge * B.gauge)) : ℂ)) = σ⁻¹ := by
      rw [Units.val_div_eq_div_val, Units.val_mul,D.firstLength,D.lastLength,D.productLength]
      field_simp [balancedCopyScale_ne_zero width D.positive]
    change G.table.map embed = (embed scale * (↑(T.gauge / (A.gauge * B.gauge)) : ℂ)) •
      (T.chart * μ * (orderedProductChart A.chart B.chart)ᴴ)
    rw [actual,length,D.first,D.last,D.product,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

include D complete in
/-- The original graded split uses the same two projectors
in the same output order. Its field scale is the product
scale divided by the common class width. -/
def paidClassSplit : T.PaidMap (A.tensor B) Δ where
  placed := A.projector.splitMarkedInput B.projector
  scale := (A.projectorScale * B.projectorScale) /
    Units.mk0 (width : P.field.K) (fun vanished =>
      (Nat.cast_ne_zero.mpr D.positive.ne' : (width : ℂ) ≠ 0)
        (by simpa only [map_natCast,map_zero] using congrArg embed vanished))
  read := by
    let G := A.projector.splitMarkedInput B.projector
    let pair := returnAppendPins pins pins
    let scale := (↑A.projectorScale : P.field.K) * ↑B.projectorScale
    have sites := singleHostNumbering_complete colour (side := side) complete
    have pairs := returnAppendPins_complete pins pins sites sites
    have raw : (G.table.submatrix pair pins).map embed =
        embed scale • (((U * Uᴴ) ⊗ₖ (V * Vᴴ)) * coordinateCopy (C := I)) := by
      ext ⟨y,z⟩ x
      change embed (G.table (Fin.append (pins y) (pins z)) (pins x)) = _
      rw [show G = A.projector.splitMarkedInput B.projector from rfl,table_splitMarkedInput,map_mul,
        projector_table_on_pin A U D.first,projector_table_on_pin B V D.last,
        Matrix.smul_apply,smul_eq_mul,mul_coordinateCopy_apply,Matrix.kronecker_apply,
        show embed scale = embed (A.projectorScale : P.field.K) * embed (B.projectorScale : P.field.K) from
          map_mul _ _ _]
      ring
    have adj := congrArg Matrix.conjTranspose (coordinateProduct_sameClassCharts label width phaseA phaseB)
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_smul,
      star_inv₀,balancedCopyScale_star] at adj
    have supported : (G.table.submatrix pair pins).map embed =
        embed scale • ((U ⊗ₖ V) * (σ⁻¹ • Δ) * Wᴴ) := by
      rw [raw,Matrix.mul_kronecker_mul,Matrix.mul_assoc,← Matrix.conjTranspose_kronecker,adj,
        Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    have actual := G.table_map_numberedCode pins pair sites pairs embed W (U ⊗ₖ V) (σ⁻¹ • Δ) scale supported
    rw [← orderedProductChart_numbered pins pins U V] at actual
    have live := balancedCopyScale_ne_zero width D.positive
    have length : ((↑((A.gauge * B.gauge) / T.gauge) : ℂ)) = σ := by
      rw [Units.val_div_eq_div_val, Units.val_mul,D.firstLength,D.lastLength,D.productLength]
      field_simp [live]
    have factor : embed (scale / (width : P.field.K)) * σ = embed scale * σ⁻¹ := by
      rw [map_div₀,map_natCast,← balancedCopyScale_sq width]
      field_simp [live]
    rw [multiplier,Units.val_div_eq_div_val,Units.val_mk0]
    change G.table.map embed = (embed (scale / (width : P.field.K)) *
      (↑((A.gauge * B.gauge) / T.gauge) : ℂ)) • (orderedProductChart A.chart B.chart * Δ * T.chartᴴ)
    rw [actual,length,factor,D.first,D.last,D.product,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

end SymPlGH.TwoSorted.NativePacketCut
