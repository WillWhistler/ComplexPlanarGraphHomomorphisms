module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSaturatedReturn
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSourceCable
public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts
public import SymPlGH.Problem.Native.NativeCarriedAtomProjector
public import SymPlGH.Problem.Native.NativeSupportedProbePassage
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardOpposite
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoderRead
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentConstruction

/-!
# The complete return table on the native carried support

Saturation, the two chart lifts, and the marked source cable
all use one physical code and one implementing unitary.
The field-valued projector realizes the support of the chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix ComplexOrder Kronecker Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Fintype Y]
  {side probeSide : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "probe" => (fun _ : Fin 1 => probeSide)
local notation "pins" => physicalChannelNumbering colour
local notation "K" => physicalPinChart (singleHostNumbering colour)
local notation "J[" c "]" => physicalPinChart (singleHostNumbering c)
local notation "leftPins" => returnAppendPins (singleHostNumbering colour) pins
local notation "rightPins" => returnAppendPins pins (singleHostNumbering colour)
local notation "Id" => (1 : Matrix I I ℂ)
local notation "IdPacket" => (1 : Matrix X X ℂ)
local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom

omit [Nonempty I] in
/-- The saturated factor's columns are the transported atoms in
the same matrix-entry order used by the carried chart. -/
theorem mem_carriedAtomKrausSpan (W X₀ : Matrix I I ℂ) :
    entries X₀ ∈ krausColumnSpan (leftKrausFactor W (checkerboardCodeAtomFactor A)) ↔
      ∃ c : Atom → ℂ, X₀ = ∑ a, c a • (W * A a) := by
  let F := leftKrausFactor W (checkerboardCodeAtomFactor A)
  have col (a : Atom) : (krausColumnFactor F).col a = entries (W * A a) := rfl
  change entries X₀ ∈ Submodule.span ℂ (Set.range (krausColumnFactor F).col) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  simp only [col]
  constructor
  · intro h
    ext i j
    simpa only [Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,Pi.smul_apply,entries,smul_eq_mul]
      using (congrFun h (i,j)).symm
  · intro h
    funext p
    simpa only [Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,Pi.smul_apply,entries,smul_eq_mul]
      using (congrArg (fun T : Matrix I I ℂ => T p.1 p.2) h).symm

end SymPlGH.TwoSorted.NativeUniformCodeModel
