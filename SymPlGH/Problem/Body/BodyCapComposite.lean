module

public import SymPlGH.Problem.Body.BodyCapWordAction

/-!
# Apply the genuine caps of an ordered body schedule

The composition certificate records each cap at its literal
ordered cut. Every stage is natural for both physical passages,
and the final target word consists of exactly the retained ports.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory ExactPairing Kasteleyn
open SymPlGH.PhysicalPassage

variable {C E B : Type*} [Category* C] [MonoidalCategory C]
variable [DecidableEq E] [DecidableEq B] {host : Bool → C}

/-- The exterior ports of a body contour. -/
abbrev exteriorPorts (W : BodyContour E B) : List (Dart E ⊕ B) :=
  W.exteriorWord.map Sum.inr

/-- When no edges remain, the ports of a body contour are its exterior ports. -/
theorem ports_eq_exterior_of_empty (W : BodyContour E B) (empty : W.remaining = ∅) :
    W.ports = W.exteriorPorts := by
  have noCut (a : Dart E) : Sum.inl a ∉ W.ports := by
    intro present
    exact Finset.notMem_empty a.1 (empty ▸ (W.atPair a.1 a.2).mp present)
  have read (word : List (Dart E ⊕ B)) (noPairs : ∀ a : Dart E, Sum.inl a ∉ word) :
      word = (word.filterMap (Sum.elim (fun _ => none) some)).map Sum.inr := by
    induction word with
    | nil => rfl
    | cons p word earlier =>
      cases p with
      | inl a => exact (noPairs a (List.mem_cons_self ..)).elim
      | inr b =>
        have keeps := earlier (fun a hab => noPairs a (List.mem_cons_of_mem _ hab))
        simpa only [List.filterMap_cons,Sum.elim_inr,List.map_cons] using congrArg (List.cons (.inr b)) keeps
  exact read W.ports noCut

variable (kind : Dart E ⊕ B → C)
variable (pairings : ∀ e : E, ∀ s : Bool, ExactPairing (kind (.inl (e,!s))) (kind (.inl (e,s))))

/-- One scheduled cap, with the original word equality on both sides. -/
def capStep (W : BodyContour E B) (e : E) (s : Bool) (front back : List (Dart E ⊕ B))
    (read : W.ports = front ++ .inl (e,s) :: .inl (e,!s) :: back) :
    tensorWord kind W.ports ⟶ tensorWord kind (W.erasePair e).ports := by
  letI := pairings e s
  exact eqToHom (congrArg (tensorWord kind) read) ≫
    capAdjacentWord kind front back (.inl (e,s)) (.inl (e,!s)) ≫
    eqToHom (congrArg (tensorWord kind) (W.erasePair_ports_of_adjacent e s front back read).symm)

/-- A typed cap composition has exactly the listed number of
genuine evaluations and no exchange of surviving old ports. -/
inductive CapComposite : (W : BodyContour E B) → ℕ →
    (tensorWord kind W.ports ⟶ tensorWord kind W.exteriorPorts) → Prop
  | done (W : BodyContour E B) (empty : W.remaining = ∅) :
    CapComposite W 0 (eqToHom (congrArg (tensorWord kind) (ports_eq_exterior_of_empty W empty)))
  | close (W : BodyContour E B) (e : E) (live : e ∈ W.remaining) (s : Bool)
      (front back : List (Dart E ⊕ B))
      (read : W.ports = front ++ .inl (e,s) :: .inl (e,!s) :: back)
      {n : ℕ} {f : tensorWord kind (W.erasePair e).ports ⟶ tensorWord kind (W.erasePair e).exteriorPorts}
      (chosen : CapComposite (W.erasePair e) n f) :
    CapComposite W (n+1) (capStep kind pairings W e s front back read ≫ f ≫
      eqToHom (congrArg (tensorWord kind ∘ List.map (Sum.inr : B → Dart E ⊕ B)) (exteriorWord_erasePair W e)))

end PlanarHom.MultiGraph.BodyContour
