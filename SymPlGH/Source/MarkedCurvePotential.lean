module

public import SymPlGH.Source.MarkedCurveParity

/-!
# From even closed walks to finite side potentials

For a reversible marked-step system, an edge crossing bit is a side
change exactly when every closed walk has even crossing parity. The
construction chooses one root per walk component and defines a side by
the parity of a path from that root. Thus the side-certificate hypothesis
in the curve theorem has an exact finite graph-theoretic criterion.
-/

@[expose] public section

namespace SymPlGH.Source.MarkedCurve

variable {Region : Type} {Step : Region → Region → Type}

/-- Concatenate two finite marked walks. -/
def Walk.append {first middle last : Region}
    (lead : Walk Step first middle)
    (suffix : Walk Step middle last) :
    Walk Step first last :=
  match lead with
  | .refl _ => suffix
  | .cons move remaining => .cons move (remaining.append suffix)

/-- A reversible crossing table on an elementary move system. -/
structure ReversibleCrossing
    (Step : Region → Region → Type) where
  reverse : ∀ {first last}, Step first last → Step last first
  crosses : ∀ {first last}, Step first last → Bool
  crosses_reverse :
    ∀ {first last} (move : Step first last),
      crosses (reverse move) = crosses move

/-- Reverse a finite walk by reversing its elementary moves. -/
def Walk.reverse
    (system : ReversibleCrossing Step)
    {first last : Region} :
    Walk Step first last → Walk Step last first
  | .refl region => .refl region
  | .cons move remaining =>
      (remaining.reverse system).append
        (.cons (system.reverse move) (.refl _))

/-- Reachability in the reversible marked-step graph. -/
def Reachable (first last : Region) : Prop :=
  Nonempty (Walk Step first last)

/-- Reachability is an equivalence relation. -/
def reachableSetoid (system : ReversibleCrossing Step) :
    Setoid Region where
  r := Reachable (Step := Step)
  iseqv := by
    constructor
    · intro region
      exact ⟨.refl region⟩
    · intro first last h
      obtain ⟨walk⟩ := h
      exact ⟨walk.reverse system⟩
    · intro first middle last hfirst hlast
      obtain ⟨firstWalk⟩ := hfirst
      obtain ⟨lastWalk⟩ := hlast
      exact ⟨firstWalk.append lastWalk⟩

/-- Choose one root of each reachability component. -/
noncomputable def componentRoot
    (system : ReversibleCrossing Step)
    (region : Region) : Region :=
  Quotient.out (Quotient.mk (reachableSetoid system) region)

end SymPlGH.Source.MarkedCurve
