module

public import SymPlGH.Problem.Numbered.NumberedBodyCapTrace

/-!
# Read each numbered cap instruction as its genuine evaluation

The same adjacent pair determines the numerical deletion and the
typed cap. The remaining addresses are unchanged between them.
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory MonoidalCategory ExactPairing
open PlanarHom MultiGraph Kasteleyn BodyContour SymPlGH.PhysicalPassage

variable {E B : Type} [DecidableEq E] [DecidableEq B]
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  (kind : Dart E ⊕ B → C)
  (pairings : ∀ e : E, ∀ s : Bool, ExactPairing (kind (.inl (e,!s))) (kind (.inl (e,s))))

/-- The printed deletion offset and its evaluation come from the
same occurrence in the current measured word. -/
inductive NumberedNaturalCap : (W : BodyContour E B) → List BodyEdit →
    (tensorWord kind W.ports ⟶ tensorWord kind W.exteriorPorts) → Prop
  | done (W : BodyContour E B) (empty : W.remaining = ∅) :
    NumberedNaturalCap W [] (eqToHom (congrArg (tensorWord kind) (ports_eq_exterior_of_empty W empty)))
  | close (W : BodyContour E B) (e : E) (live : e ∈ W.remaining) (s : Bool)
      (front back : List (Dart E ⊕ B))
      (read : W.ports = front ++ .inl (e,s) :: .inl (e,!s) :: back)
      {rest : List BodyEdit} {f : tensorWord kind (W.erasePair e).ports ⟶ tensorWord kind (W.erasePair e).exteriorPorts}
      (next : NumberedNaturalCap (W.erasePair e) rest f) :
    NumberedNaturalCap W ((front.length,2,[]) :: rest) (capStep kind pairings W e s front back read ≫ f ≫
      eqToHom (congrArg (tensorWord kind ∘ List.map (Sum.inr : B → Dart E ⊕ B)) (exteriorWord_erasePair W e)))

namespace NumberedNaturalCap

variable {kind pairings} {W : BodyContour E B} {edits : List BodyEdit}
  {f : tensorWord kind W.ports ⟶ tensorWord kind W.exteriorPorts}

/-- A numbered natural cap is natural for the passages. -/
theorem natural (cap : NumberedNaturalCap kind pairings W edits f)
    (pass : ∀ a, Passages host (kind a))
    (evaluation : ∀ e s, letI := pairings e s
      Natural (pair (pass (.inl (e,s))) (pass (.inl (e,!s)))) (unit host)
        (ε_ (kind (.inl (e,!s))) (kind (.inl (e,s))))) :
    Natural (wordPassages kind pass W.ports) (wordPassages kind pass W.exteriorPorts) f := by
  induction cap with
  | done W empty => exact tensorWord_eqToHom_natural kind pass (ports_eq_exterior_of_empty W empty)
  | close W e live s front back read rest finish =>
    let orientedPairing := pairings e s
    have first : Natural (wordPassages kind pass W.ports) (wordPassages kind pass (W.erasePair e).ports)
        (capStep kind pairings W e s front back read) :=
      natural_comp (tensorWord_eqToHom_natural kind pass read)
        (natural_comp (capAdjacentWord_natural kind pass front back (.inl (e,s)) (.inl (e,!s)) (evaluation e s))
          (tensorWord_eqToHom_natural kind pass (W.erasePair_ports_of_adjacent e s front back read).symm))
    exact natural_comp first (natural_comp finish (tensorWord_eqToHom_natural kind pass
      (congrArg (List.map (Sum.inr : B → Dart E ⊕ B)) (exteriorWord_erasePair W e))))

end NumberedNaturalCap

/-- Interpret the exact produced edit list, including the types
and the direction of each mate at its original deletion offset. -/
theorem NumberedBodyCapTrace.exists_numberedNaturalCap {W : BodyContour E B} {edits : List BodyEdit}
    (trace : NumberedBodyCapTrace W edits) : ∃ f, NumberedNaturalCap kind pairings W edits f := by
  induction trace with
  | done W empty => exact ⟨_,.done W empty⟩
  | close W e live s front back read rest prior =>
    obtain ⟨f,closed⟩ := prior
    exact ⟨_,.close W e live s front back read closed⟩

end SymPlGH
