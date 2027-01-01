module

public import PlanarHom.NoncrossingBouquetAdjacentPair

/-!
# Close a cut pair in the presence of retained exterior ports

Each cut occurrence contributes a distinct forward and reverse port.
The other labels are exterior ports. A noncrossing cut pair with
minimal gap is consecutive provided the gap contains no exterior port.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

open Kasteleyn

variable {E B : Type*} [DecidableEq E] [DecidableEq B]

/-- A linear contour of a selected tree, cut at an exterior gap. -/
structure BodyContour (E B : Type*) [DecidableEq E] [DecidableEq B] where
  ports : List (Dart E ⊕ B)
  remaining : Finset E
  nodup : ports.Nodup
  atPair : ∀ e s, Sum.inl (e,s) ∈ ports ↔ e ∈ remaining
  noncrossing : ∀ e ∈ remaining, ∀ f ∈ remaining, e ≠ f →
    PortNoncrossing (ports.idxOf (.inl (e,true))) (ports.idxOf (.inl (e,false)))
      (ports.idxOf (.inl (f,true))) (ports.idxOf (.inl (f,false)))
  exterior : ∀ e ∈ remaining, ∀ b, Sum.inr b ∈ ports →
    ¬(min (ports.idxOf (.inl (e,true))) (ports.idxOf (.inl (e,false))) < ports.idxOf (.inr b) ∧
      ports.idxOf (.inr b) < max (ports.idxOf (.inl (e,true))) (ports.idxOf (.inl (e,false))))

namespace BodyContour

variable (W : BodyContour E B)

private def first (e : E) : ℕ :=
  min (W.ports.idxOf (.inl (e,true))) (W.ports.idxOf (.inl (e,false)))

private def last (e : E) : ℕ :=
  max (W.ports.idxOf (.inl (e,true))) (W.ports.idxOf (.inl (e,false)))

private theorem first_lt_last {e : E} (used : e ∈ W.remaining) : W.first e < W.last e := by
  have ranks : W.ports.idxOf (.inl (e,true)) ≠ W.ports.idxOf (.inl (e,false)) := by
    intro same
    have equal := (List.idxOf_inj ((W.atPair e true).mpr used)).mp same
    exact Bool.noConfusion (congrArg Prod.snd (Sum.inl.inj equal))
  unfold first last
  omega

end BodyContour
end PlanarHom.MultiGraph
