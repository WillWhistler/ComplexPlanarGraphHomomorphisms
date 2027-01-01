module

public import SymPlGH.Core.ProbeHalfBraidDualRail
public import SymPlGH.Core.RestrictedMixedProbeCable

/-!
# The original code exchange through two labelled source rails

The forward rail uses the passage at its source. The dual rail uses
the turned inverse at its own source. The mixed product inherits the
same code exchange before compression to the occupied current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {L U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X]
  [DecidableEq U] [DecidableEq V] [DecidableEq X]
  {cross : Matrix (V × U) (U × V) ℂ}
  {p : L → Matrix (X × U) (U × X) ℂ} {q : L → Matrix (X × V) (V × X) ℂ} {a b : L}

/-- The ordered mixed cable uses separately the forward braid at
the first source and the dual braid at the second source. -/
theorem ProbeHalfBraid.mixed_source_rails
    (first : ProbeHalfBraid cross (p a) (q a))
    (second : ProbeHalfBraid cross (p b) (q b))
    (pIso : (p b)ᴴ * p b = 1) (pCoiso : p b * (p b)ᴴ = 1)
    (qIso : (q b)ᴴ * q b = 1) (qCoiso : q b * (q b)ᴴ = 1)
    (pHerm : ∀ i j, (passageBlock (p b) i j).IsHermitian)
    (qHerm : ∀ i j, (passageBlock (q b) i j).IsHermitian) :
    ProbeHalfBraid cross (mixedProbePassage (p a) (p b)) (mixedProbePassage (q a) (q b)) :=
  first.successiveCarrier (second.opposite_dual_rail pIso pCoiso qIso qCoiso pHerm qHerm)

variable [Fintype Y] [DecidableEq Y]

end SymPlGH.CopyPartition
