module

public import SymPlGH.Problem.Body.BodyComponentInsertion
public import SymPlGH.Core.MixedMatrixMonoidal

/-!
# Scalar factors of components with no retained ports

A component disjoint from the exterior contributes its actual
closed scalar. Compose these scalars at the unit before inserting
the nonempty component words.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory
open SymPlGH.PhysicalPassage

variable {C P J : Type*} [Category* C] [MonoidalCategory C] [DecidableEq J] {host : Bool → C}

/-- The component word of a label absent from the word is empty. -/
theorem componentWord_eq_nil_of_not_mem {component : P → J} {word : List P} {j : J}
    (absent : j ∉ (word.map component).toFinset) :
    componentWord component word j = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p atPort
  simp only [decide_eq_true_eq]
  intro equal
  exact absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,atPort,equal⟩))

/-- Compose one scalar for each occurrence in the given list. -/
def scalarWord (scalar : J → (𝟙_ C ⟶ 𝟙_ C)) : List J → (𝟙_ C ⟶ 𝟙_ C)
  | [] => 𝟙 _
  | j :: rest => scalar j ≫ scalarWord scalar rest

omit [DecidableEq J] in
/-- A word of natural scalars is natural. -/
theorem scalarWord_natural (scalar : J → (𝟙_ C ⟶ 𝟙_ C)) :
    ∀ labels : List J, (∀ j ∈ labels, Natural (unit host) (unit host) (scalar j)) →
      Natural (unit host) (unit host) (scalarWord scalar labels)
  | [], _ => natural_id (unit host)
  | j :: rest, square => natural_comp (square j (List.mem_cons_self ..))
      (scalarWord_natural scalar rest (fun k hk => square k (List.mem_cons_of_mem _ hk)))

/-- The labels of the selected components without an exterior port. -/
noncomputable def closedComponentLabels (component : P → J) (word : List P) (selected : Finset J) : List J :=
  (selected \ (word.map component).toFinset).toList

/-- Reuse the specified empty component states at the unit. The arbitrary
extension outside the closed roster is never read by `scalarWord`. -/
def componentScalar (kind : P → C) (component : P → J) (word : List P)
    (state : ∀ j, 𝟙_ C ⟶ tensorWord kind (componentWord component word j))
    (j : J) : 𝟙_ C ⟶ 𝟙_ C :=
  if absent : j ∉ (word.map component).toFinset then
    state j ≫ eqToHom (congrArg (tensorWord kind) (componentWord_eq_nil_of_not_mem absent))
  else 𝟙 _

/-- The scalar of a closed component is natural. -/
theorem componentScalar_natural (kind : P → C) (pass : ∀ p, Passages host (kind p))
    (component : P → J) (word : List P)
    (state : ∀ j, 𝟙_ C ⟶ tensorWord kind (componentWord component word j))
    (squares : ∀ j, Natural (unit host) (wordPassages kind pass (componentWord component word j))
      (state j)) (j : J) :
    Natural (unit host) (unit host) (componentScalar kind component word state j) := by
  unfold componentScalar
  split
  · rename_i absent
    exact natural_comp (squares j)
      (tensorWord_eqToHom_natural kind pass (componentWord_eq_nil_of_not_mem absent))
  · exact natural_id (unit host)

/-- Use every selected component once. Closed components enter as their
actual unit maps, and all other components enter at their prescribed gaps. -/
theorem exists_fullComponentInsertion_of_schedule (kind : P → C) (pass : ∀ p, Passages host (kind p))
    (component : P → J) {word : List P} {n : ℕ} (schedule : ComponentBlockSchedule component word n)
    (selected : Finset J)
    (covers : (word.map component).toFinset ⊆ selected)
    (state : ∀ j, 𝟙_ C ⟶ tensorWord kind (componentWord component word j))
    (squares : ∀ j, Natural (unit host) (wordPassages kind pass (componentWord component word j))
      (state j)) :
    ∃ result : 𝟙_ C ⟶ tensorWord kind word,
      ComponentInsertion kind component word state word n result ∧
      (closedComponentLabels component word selected).length +
        n = selected.card ∧
      Natural (unit host) (wordPassages kind pass word)
        (scalarWord (componentScalar kind component word state)
          (closedComponentLabels component word selected) ≫ result) := by
  obtain ⟨result,insertion,square⟩ :=
    exists_naturalInsertion_of_schedule kind pass component word state squares schedule (fun _ _ => rfl)
  refine ⟨result,insertion,?_,natural_comp ?_ square⟩
  · simpa [closedComponentLabels,schedule.count_eq_card] using Finset.card_sdiff_add_card_eq_card covers
  · exact scalarWord_natural _ _ (fun j _ => componentScalar_natural kind pass component word state squares j)

end PlanarHom.MultiGraph.BodyContour

namespace SymPlGH.MixedMatrixCategory

open CategoryTheory MonoidalCategory
open PlanarHom.MultiGraph.BodyContour

variable {V A J : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {F : MixedMatrixAlphabet V A}

local notation "C" => MixedMatrixCategory F

end SymPlGH.MixedMatrixCategory
