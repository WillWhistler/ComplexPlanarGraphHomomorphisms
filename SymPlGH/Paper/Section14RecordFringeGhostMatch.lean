module

public import SymPlGH.Paper.Section14RecordMoveM2NextLegless
public import SymPlGH.Paper.Section14RecordMoveM2DenotesGhosts
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf

/-!
# Ghost fringes match empty hanging trees (Lemma 14.23)

A fringe tree with no ghost child that is not a ghost, or is an empty COPY vertex, is a ghost exactly when the record
tree it matches is an empty equality tensor (`matches_isGhost_iff`): the record tree has the structure of the cleaned
fringe tree, an empty equality tensor stands for an empty COPY vertex, and a tree that cleans to an empty COPY vertex
fades, so it is a ghost or holds one. Hence filtering the ghosts of the fringes and the empty equality tensors of the
stretches keeps a match (`forall₂_filter_ghost`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem merged_copy_nil_left {T : CTree} (h : CTree.Merged (.copy .nil) T) : T = .copy .nil := by
  cases h with
  | copy cs CS hm => rw [mergedF_nil_right_m2d hm rfl]

theorem merged_copy_nil_right {t : CTree} (h : CTree.Merged t (.copy .nil)) : t = .copy .nil := by
  generalize hT : CTree.copy .nil = T at h
  cases h with
  | leaf k => cases hT
  | decoder d a => cases hT
  | strip ps c C hps _ _ =>
    cases ps with
    | nil => exact absurd rfl hps
    | cons x ps => simp [stackOn] at hT
  | copy cs CS hm =>
    cases hT
    cases hm with
    | nil => rfl

theorem toCTree_eq_copy_nil {ws : WordProgram} {nm : Naming} {u : RTree} (h : u.toCTree ws nm = .copy .nil) :
    u = .equality .nil := by
  cases u with
  | equality cs =>
    cases cs with
    | nil => rfl
    | cons t rest => simp [RTree.toCTree, RForest.toCForest] at h
  | crossing key p inv c => simp [RTree.toCTree] at h
  | readout key k p d =>
    simp only [RTree.toCTree] at h
    cases hp : (peel ws p d).1 with
    | nil => rw [hp] at h; simp [readoutC] at h
    | cons X Xs => rw [hp] at h; simp [readoutC] at h
  | corner c => simp [RTree.toCTree] at h

/-- **A fringe tree is a ghost exactly when the record tree it matches is an empty equality tensor**, when it has no
ghost child and is not a ghost or is an empty COPY vertex. -/
theorem matches_isGhost_iff {Kt : OpenKit} {s : Bool} {f : CTree} {u : RTree} {ws : WordProgram} {nm : Naming}
    (hg : f.hasGhost = false) (hf : f.isGhost = false ∨ f = .copy .nil)
    (hm : CTree.Matches Kt s f (u.toCTree ws nm)) : f.isGhost = u.isEmptyEq := by
  have hM := hm.2
  by_cases hu : u = .equality .nil
  · subst hu
    have hc : f.clean = .copy .nil := merged_copy_nil_left hM
    have hfd : f.Fades := CTree.fades_of_fades_clean (by rw [hc]; trivial)
    rcases CTree.isGhost_or_hasGhost_of_fades hfd with h | h
    · rw [h]; rfl
    · rw [hg] at h; cases h
  · have hne : u.isEmptyEq = false := by
      cases e : u.isEmptyEq
      · rfl
      · exact absurd ((RTree.isEmptyEq_iff u).mp e) hu
    rw [hne]
    rcases hf with h | rfl
    · exact h
    · exact absurd (toCTree_eq_copy_nil (merged_copy_nil_right hM)) hu

/-- Filtering both sides of a match by predicates that agree on matched pairs keeps the match. -/
theorem forall₂_filter_of_iff {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, R a b → p a = q b) : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ R (l₁.filter p) (l₂.filter q)
  | [], [], .nil => .nil
  | a :: l₁, b :: l₂, .cons h t => by
    have ih := forall₂_filter_of_iff hpq t
    simp only [List.filter_cons, hpq a b h]
    split
    · exact .cons h ih
    · exact ih

/-- **Dropping the ghost fringes and the empty hanging trees keeps the match of the fringes with the stretch.** -/
theorem forall₂_filter_ghost {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {F : List (Bool × CTree)}
    {G : List (Bool × RTree)} (hF : ∀ f ∈ F, f.2.hasGhost = false ∧ (f.2.isGhost = false ∨ f.2 = .copy .nil))
    (h : List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) F G) :
    List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) (F.filter notGhostF) (G.filter fun g => !g.2.isEmptyEq) := by
  refine (forall₂_filter_of_iff (R := fun f g => (f.1 = g.1 ∧ CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) ∧ f ∈ F)
    (fun a b hab => ?_) (forall₂_and_mem h)).imp fun _ _ x => x.1
  obtain ⟨⟨-, hm⟩, ha⟩ := hab
  obtain ⟨hg, hf⟩ := hF a ha
  simp only [notGhostF, matches_isGhost_iff hg hf hm]
where
  forall₂_and_mem {R : Bool × CTree → Bool × RTree → Prop} :
      ∀ {F : List (Bool × CTree)} {G : List (Bool × RTree)}, List.Forall₂ R F G →
        List.Forall₂ (fun f g => R f g ∧ f ∈ F) F G
    | [], [], .nil => .nil
    | a :: F, b :: G, .cons h t =>
      .cons ⟨h, List.mem_cons_self⟩ ((forall₂_and_mem t).imp fun _ _ x => ⟨x.1, List.mem_cons_of_mem _ x.2⟩)

end SymPlGH.Paper.Section14Record
