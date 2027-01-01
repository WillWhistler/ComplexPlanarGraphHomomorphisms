module

public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeLanguage
public import SymPlGH.Core.Finite.FiniteGroupFaceRecordFunction
public import Mathlib.Tactic

/-!
# Bent face records as fixed-language face functions

The gauge chart writes a local tensor as an initial face state, an
ordered list of nonfinal prefix states, and a total charge. This
adapter places those entries in the host-then-charge port order used
by the fixed face-gauge CSP language.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Core

/-- The bent record of an ordered local tensor, with one host port
for the initial face, one per nonfinal prefix, and a final charge
port. -/
def groupFaceRecordFunction
    {G R : Type} [Group G]
    (frontCount : ℕ)
    (tensor : (List G × G) → R) :
    GroupFaceFunction G R where
  hostArity := frontCount + 1
  weight := fun host =>
    faceRecordFunction tensor (host 0)
      ((List.ofFn fun slot : Fin frontCount =>
          host ⟨slot.val + 1, by omega⟩),
        host ⟨frontCount + 1, by omega⟩)

end SymPlGH.Problem.CSP
