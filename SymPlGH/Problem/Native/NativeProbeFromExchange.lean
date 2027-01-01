module

public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid
public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Marked.MarkedSelfDualProbe

/-!
# A paid exchange at an original self-dual probe

The exchange's unit and COPY equations provide the probe laws
at the physical host numbering. The wire and COPY placements
keep their original field scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeProbeExchange

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {colour : I ↪ Fin l ⊕ Fin r} {side : Bool} {word : Fin n → Bool}
  {J : Matrix (Fin n → Fin l ⊕ Fin r) A ℂ}

local notation "emb" => P.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => side)
local notation "K" => physicalPinChart (singleHostNumbering colour)

/-- Give the paid exchange its probe presentation on the same
original host, including its placed identity and COPY. -/
def toProbePlacement (X : NativeProbeExchange R emb word site J K)
    (iso : Jᴴ * J = 1) (reversed : word ∘ Fin.rev = word) (dual : reverseDualProbeChart J = J)
    (wire : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank word word 0 0 J J)
    (copy : coordinateCopy (C := A) ∈ R.currentCodeMapBank word (Fin.append word word) 0 0
      J (orderedProductChart J J)) : NativeProbePlacement R colour emb side word J where
  chartIso := iso
  reversedWord := reversed
  chartDual := dual
  passage := X.exchange
  iso := X.iso
  coiso := X.coiso
  hostUnit a b := by
    funext x
    simp only [Matrix.mulVec,dotProduct,passageBlock,mul_one,apply_ite (fun f : I → ℂ => f x),Pi.zero_apply]
    exact X.units.second x a b
  probeUnit a := by
    ext x y
    simpa only [Matrix.sum_apply,passageBlock,Matrix.one_apply] using X.units.first x a y
  copyNatural := X.copyLeft
  identity := wire.choose
  identityScale := wire.choose_spec.choose
  identityLive := wire.choose_spec.choose_spec.1
  identityRead := by simpa only [Matrix.mul_one] using wire.choose_spec.choose_spec.2
  copy := copy.choose
  copyScale := copy.choose_spec.choose
  copyLive := copy.choose_spec.choose_spec.1
  copyRead := copy.choose_spec.choose_spec.2
  placement := X.placement
  placementScale := X.scale
  placementLive := X.scaleLive
  placementRead := X.read

end SymPlGH.TwoSorted.NativeProbeExchange
