module

public import SymPlGH.Problem.Body.BodyComponentBlockSchedule
public import SymPlGH.Problem.Body.BodyInsertComponent

/-!
# Fill a noncrossing exterior word with prescribed component tensors

Each tensor has its component's original exterior subword. An insertion
fills exactly one gap, so the construction needs no permutation of the
surviving boundary or of the component's own ports.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory
open SymPlGH.PhysicalPassage

variable {C P J : Type*} [Category* C] [MonoidalCategory C] [DecidableEq J]
  {host : Bool → C}

/-- The ports of one component in their inherited order. -/
def componentWord (component : P → J) (word : List P) (label : J) : List P :=
  word.filter (fun p => decide (component p = label))

private theorem componentWord_block (component : P → J) (front block back : List P) (label : J)
    (same : ∀ p ∈ block, component p = label)
    (outside : ∀ p ∈ front ++ back, component p ≠ label) :
    componentWord component (front ++ block ++ back) label = block := by
  unfold componentWord
  rw [List.filter_append, List.filter_append,
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [outside p (List.mem_append_left _ hp)]),
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (same p hp)),
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [outside p (List.mem_append_right _ hp)])]
  simp

private theorem componentWord_keep (component : P → J) (front block back : List P) {label j : J}
    (different : j ≠ label) (same : ∀ p ∈ block, component p = label) :
    componentWord component (front ++ block ++ back) j =
      componentWord component (front ++ back) j := by
  have removed : block.filter (fun p => decide (component p = j)) = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp => by simp [same p hp,different.symm])
  simp only [componentWord,List.filter_append,removed,List.append_nil]

/-- An ordered composition of the specified component states. -/
inductive ComponentInsertion (kind : P → C) (component : P → J) (original : List P)
    (state : ∀ j, 𝟙_ C ⟶ tensorWord kind (componentWord component original j)) :
    (word : List P) → ℕ → (𝟙_ C ⟶ tensorWord kind word) → Prop
  | nil : ComponentInsertion kind component original state [] 0 (𝟙 (𝟙_ C))
  | insert (front block back : List P) (label : J) (nonempty : block ≠ [])
      (read : componentWord component original label = block)
      {n : ℕ} {earlier : 𝟙_ C ⟶ tensorWord kind (front ++ back)}
      (previous : ComponentInsertion kind component original state (front ++ back) n earlier) :
      ComponentInsertion kind component original state (front ++ block ++ back) (n+1)
        (earlier ≫ insertComponentWord kind front block back
          (state label ≫ eqToHom (congrArg (tensorWord kind) read)))

/-- A schedule gives a natural insertion of a component. -/
theorem exists_naturalInsertion_of_schedule (kind : P → C) (pass : ∀ p, Passages host (kind p))
    (component : P → J) (original : List P)
    (state : ∀ j, 𝟙_ C ⟶ tensorWord kind (componentWord component original j))
    (squares : ∀ j, Natural (unit host) (wordPassages kind pass (componentWord component original j))
      (state j))
    {word : List P} {n : ℕ} (schedule : ComponentBlockSchedule component word n)
    (aligned : ∀ j ∈ (word.map component).toFinset,
      componentWord component original j = componentWord component word j) :
    ∃ result : 𝟙_ C ⟶ tensorWord kind word,
      ComponentInsertion kind component original state word n result ∧
      Natural (unit host) (wordPassages kind pass word) result := by
  induction schedule with
  | nil => exact ⟨𝟙 _, .nil, natural_id (unit host)⟩
  | insert front block back label live same outside previous ih =>
    have named : label ∈ ((front ++ block ++ back).map component).toFinset := by
      cases block with
      | nil => exact (live rfl).elim
      | cons p tail =>
        have there : p ∈ p :: tail := List.mem_cons_self ..
        exact List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨p,List.mem_append_left _ (List.mem_append_right _ there),same p there⟩)
    have alignment : componentWord component original label = block :=
      (aligned label named).trans (componentWord_block component front block back label same outside)
    have earlierAlignment : ∀ j ∈ ((front ++ back).map component).toFinset,
        componentWord component original j = componentWord component (front ++ back) j := by
      intro j notRemoved
      obtain ⟨p,here,read⟩ := List.mem_map.mp (List.mem_toFinset.mp notRemoved)
      have different : j ≠ label := by
        rw [← read]
        exact outside p here
      have inWhole : p ∈ front ++ block ++ back := by
        rcases List.mem_append.mp here with before | after
        · exact List.mem_append_left _ (List.mem_append_left _ before)
        · exact List.mem_append_right _ after
      exact (aligned j (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,inWhole,read⟩))).trans
        (componentWord_keep component front block back different same)
    obtain ⟨earlier,build,square⟩ := ih earlierAlignment
    refine ⟨_, .insert front block back label live alignment build, natural_comp square ?_⟩
    exact insertComponentWord_natural kind pass front block back
      (natural_comp (squares label) (tensorWord_eqToHom_natural kind pass alignment))

end PlanarHom.MultiGraph.BodyContour
