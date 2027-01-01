module

public import SymPlGH.Paper.Section14RecordNormRecStubs
public import SymPlGH.Paper.Section14RecordNormRecGaps

/-!
# The runs of a contour under the normal form (proof of Lemma 14.23, `Trees`)

The normal form of a tree makes every run of its contour between two corners into the run of the contour of the
normal form at the same place: the steps make the run into it, and it reads the legs of the run with the sides of
the removed crossings deleted (`RTree.norm_runs`). The deletion of items is `DelR`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **Deletion of items from a run**: every item is kept, or is a side of a crossing that a step removes, of which
the steps make nothing. -/
inductive DelR (steps : List NormStep) : List RItem → List RItem → Prop
  | nil : DelR steps [] []
  | keep (it : RItem) {l l₀ : List RItem} : DelR steps l l₀ → DelR steps (it :: l) (it :: l₀)
  | drop (it : RItem) {l l₀ : List RItem} : it.side.isSome = true →
      (∃ p inv, NormStep.stub it.key p inv ∈ steps) → NormStep.applyAll steps [it] = [] →
      DelR steps l l₀ → DelR steps (it :: l) l₀

namespace DelR

variable {steps : List NormStep}

theorem toSublist : ∀ {l l₀ : List RItem}, DelR steps l l₀ → l₀.Sublist l
  | _, _, .nil => .slnil
  | _, _, .keep _ h => (toSublist h).cons₂ _
  | _, _, .drop _ _ _ _ h => (toSublist h).cons _

/-- The steps make the same of a run and of the run with its deleted items. -/
theorem applyAll_eq : ∀ {l l₀ : List RItem}, DelR steps l l₀ → NormStep.applyAll steps l = NormStep.applyAll steps l₀
  | _, _, .nil => rfl
  | it :: l, _ :: l₀, .keep _ h => by
    rw [NormStep.applyAll_eq_flatMap, NormStep.applyAll_eq_flatMap steps (it :: l₀), List.flatMap_cons,
      List.flatMap_cons, ← NormStep.applyAll_eq_flatMap, ← NormStep.applyAll_eq_flatMap, applyAll_eq h]
  | it :: l, l₀, .drop _ _ _ hn h => by
    rw [NormStep.applyAll_eq_flatMap, List.flatMap_cons, hn, List.nil_append, ← NormStep.applyAll_eq_flatMap,
      applyAll_eq h]

end DelR

theorem delR_drop_all {steps : List NormStep} : ∀ (G : List RItem) {l l₀ : List RItem},
    (∀ it ∈ G, it.side.isSome = true ∧ (∃ p inv, NormStep.stub it.key p inv ∈ steps) ∧
      NormStep.applyAll steps [it] = []) → DelR steps l l₀ → DelR steps (G ++ l) l₀
  | [], _, _, _, h => h
  | it :: G, _, _, hG, h => by
    obtain ⟨a, b, c⟩ := hG it List.mem_cons_self
    exact .drop it a b c (delR_drop_all G (fun x hx => hG x (List.mem_cons_of_mem _ hx)) h)

/-- **Deleting blocks from a contour deletes items from its runs**, run by run. -/
theorem runs_del {steps : List NormStep} : ∀ {L L₀ : List (RItem ⊕ ℕ)}, Del steps L L₀ →
    List.Forall₂ (DelR steps) (contourRuns L) (contourRuns L₀)
  | _, _, .nil => .cons .nil .nil
  | _, _, .keep (.inr c) h => by
    simp only [contourRuns]
    exact .cons .nil (runs_del h)
  | _, _, @Del.keep _ (.inl a) L L₀ h => by
    have ih := runs_del h
    obtain ⟨g, gs, h₁, h₂⟩ := runs_cons_inl (β := ℕ) a L
    obtain ⟨g₀, gs₀, h₃, h₄⟩ := runs_cons_inl (β := ℕ) a L₀
    rw [h₁, h₃] at ih
    rw [h₂, h₄]
    cases ih with
    | cons hg hgs => exact .cons (.keep a hg) hgs
  | _, _, @Del.drop _ B L L₀ hB h => by
    have ih := runs_del h
    obtain ⟨t₀, rfl, hl, hlift, hst⟩ := hB
    have hall := RTree.citems_leafless t₀ hl
    have hinl : ∀ y ∈ t₀.citems, ∃ it, y = .inl it := fun y hy => by
      obtain ⟨it, h₁, -⟩ := hall y hy; exact ⟨it, h₁⟩
    rw [eq_map_inl_of_all hinl]
    obtain ⟨g, gs, h₁, h₂⟩ := runs_append_inl (β := ℕ) (t₀.citems.filterMap Sum.getLeft?) L
    rw [h₂]
    rw [h₁] at ih
    obtain ⟨g₀, gs₀, hg, hgs, he⟩ := List.forall₂_cons_left_iff.mp ih
    rw [he]
    · refine .cons (delR_drop_all _ (fun it hit => ?_) hg) hgs
      have hm : Sum.inl it ∈ t₀.citems := by
        obtain ⟨y, hy, hyi⟩ := List.mem_filterMap.mp hit
        cases y with
        | inl x => simp at hyi; rw [← hyi]; exact hy
        | inr _ => simp at hyi
      obtain ⟨it', he, hs, hk⟩ := hall _ hm
      cases he
      refine ⟨hs, hst _ hk, ?_⟩
      have hnil := List.flatMap_eq_nil_iff.mp hlift _ hm
      simpa [liftSteps] using hnil

/-- **The normal form of a tree on the runs of its contour**: every run of the contour is made by the steps into the
run of the contour of the normal form at its place, which reads the legs of the run with some sides of removed
crossings deleted. -/
theorem RTree.norm_runs (Kt : OpenKit) (t : RTree) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2) (hf : t.ReadoutsFit s.1) (hnd : t.keys.Nodup)
    (nm : Naming) :
    List.Forall₂ (fun G G' : List RItem => ∃ G₀, DelR (t.norm s).2.2 G G₀ ∧
        NormStep.applyAll (t.norm s).2.2 G = G' ∧
        readingLegs (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm) G' = readingLegs s.1 nm G₀)
      (contourRuns t.citems) (contourRuns (t.norm s).1.citems) := by
  obtain ⟨L₀, hD, hC⟩ := RTree.norm_scoarse Kt t s hB hb hk hf hnd nm
  have h₁ := runs_del hD
  have h₂ := hC.contourRuns
  clear hD hC
  revert h₁ h₂
  generalize contourRuns L₀ = M
  generalize contourRuns t.citems = A
  generalize contourRuns (t.norm s).1.citems = A'
  intro h₁ h₂
  induction h₁ generalizing A' with
  | nil => cases h₂; exact .nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hc hcs =>
      obtain ⟨e₁, e₂⟩ := hc.eq
      exact .cons ⟨_, hab, by rw [hab.applyAll_eq, e₁], e₂⟩ (ih _ hcs)

end SymPlGH.Paper.Section14Record
