module

public import SymPlGH.Bridge.Group.GroupCopyAmplitudeGramInterleaveRoute
/-!
# Matrix of the layered actual amplitude-Gram circuit

The physical source, fixed four-block route, and paired translated
effects evaluate to the finite five-sum contraction. The route's
projective scalar is kept outside that contraction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d width : ℕ}
variable {palette : Palette F d}
variable {combine : (Fin width → Domain d) →
  (Fin width → Domain d) → (Fin width → Domain d)}
variable {mark conjugateMark : (Fin width → Domain d) → F}

private theorem sum_append
    {m n : ℕ} (f : (Fin (m + n) → Domain d) → F) :
    (∑ word : Fin (m + n) → Domain d, f word) =
    ∑ first : Fin m → Domain d, ∑ second : Fin n → Domain d,
      f (Fin.append first second) := by
  calc
    _ = ∑ pair : (Fin m → Domain d) × (Fin n → Domain d),
        f (Fin.append pair.1 pair.2) := by
      symm
      apply Fintype.sum_equiv (Fin.appendEquiv m n)
      intro pair
      rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

namespace ActualCableAmplitudeGramLocals

end ActualCableAmplitudeGramLocals

end SymPlGH.Bridge
