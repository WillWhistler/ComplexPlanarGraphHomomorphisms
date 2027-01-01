module

public import SymPlGH.Paper.Section14RecordNormRecWords

/-!
# The runs of a contour between its corners (proof of Lemma 14.23, `Trees`)

The contour of a tree is cut at its corners into runs of items (`contourRuns`). A coarsening of the contour is a coarsening
run by run (`runs_coarse`). A run of the contour of a tree of the diagram is the run of the contour of the record
tree, spelt out by its legs (`runs_flatMap`), and a piece between two corners (or an end) is a run
(`mem_runs_of_split`). Lists of items of the trees with distinct legs are determined by their legs
(`items_eq_of_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Runs -/

/-- **The runs of a list between its corners** (the `inr` entries). -/
def contourRuns {α β : Type} : List (α ⊕ β) → List (List α)
  | [] => [[]]
  | .inl a :: L => match contourRuns L with
    | [] => [[a]]
    | g :: gs => (a :: g) :: gs
  | .inr _ :: L => [] :: contourRuns L

section Runs

variable {α β : Type}

theorem runs_ne_nil : ∀ L : List (α ⊕ β), contourRuns L ≠ []
  | [] => by simp [contourRuns]
  | .inl a :: L => by
    simp only [contourRuns]
    cases contourRuns L <;> simp
  | .inr _ :: L => by simp [contourRuns]

theorem runs_cons_inl (a : α) (L : List (α ⊕ β)) :
    ∃ g gs, contourRuns L = g :: gs ∧ contourRuns (.inl a :: L) = (a :: g) :: gs := by
  obtain ⟨g, gs, h⟩ : ∃ g gs, contourRuns L = g :: gs := by
    cases e : contourRuns L with
    | nil => exact absurd e (runs_ne_nil L)
    | cons g gs => exact ⟨g, gs, rfl⟩
  exact ⟨g, gs, h, by simp [contourRuns, h]⟩

theorem runs_append_inl : ∀ (G : List α) (L : List (α ⊕ β)),
    ∃ g gs, contourRuns L = g :: gs ∧ contourRuns (G.map Sum.inl ++ L) = (G ++ g) :: gs
  | [], L => by
    obtain ⟨g, gs, h⟩ : ∃ g gs, contourRuns L = g :: gs := by
      cases e : contourRuns L with
      | nil => exact absurd e (runs_ne_nil L)
      | cons g gs => exact ⟨g, gs, rfl⟩
    exact ⟨g, gs, h, by simp [h]⟩
  | a :: G, L => by
    obtain ⟨g, gs, h₁, h₂⟩ := runs_append_inl G L
    refine ⟨g, gs, h₁, ?_⟩
    simp only [List.map_cons, List.cons_append, contourRuns, h₂]

theorem runs_map_inl (G : List α) : contourRuns (G.map (Sum.inl (β := β))) = [G] := by
  obtain ⟨g, gs, h₁, h₂⟩ := runs_append_inl (β := β) G []
  simp only [contourRuns, List.cons.injEq] at h₁
  obtain ⟨rfl, rfl⟩ := h₁
  simpa using h₂

theorem runs_append_corner : ∀ (A : List (α ⊕ β)) (c : β) (B : List (α ⊕ β)),
    contourRuns (A ++ .inr c :: B) = contourRuns A ++ contourRuns B
  | [], c, B => by simp [contourRuns]
  | .inr c' :: A, c, B => by simp [contourRuns, runs_append_corner A c B]
  | .inl a :: A, c, B => by
    obtain ⟨g, gs, h₁, h₂⟩ := runs_cons_inl a A
    simp only [List.cons_append, contourRuns, runs_append_corner A c B, h₁, List.cons_append]

/-- **A piece between two corners, or a corner and an end, is a run.** -/
theorem mem_runs_of_split {L CA CB : List (α ⊕ β)} {G : List α} (h : L = CA ++ G.map Sum.inl ++ CB)
    (hA : CA = [] ∨ ∃ CA₀ c, CA = CA₀ ++ [.inr c]) (hB : CB = [] ∨ ∃ c CB₀, CB = .inr c :: CB₀) :
    G ∈ contourRuns L := by
  have hmid : G ∈ contourRuns (G.map Sum.inl ++ CB) := by
    rcases hB with rfl | ⟨c, CB₀, rfl⟩
    · simp [runs_map_inl]
    · rw [runs_append_corner, runs_map_inl]; simp
  subst h
  rcases hA with rfl | ⟨CA₀, c, rfl⟩
  · simpa using hmid
  · rw [List.append_assoc, List.append_assoc, List.singleton_append, runs_append_corner]
    exact List.mem_append_right _ hmid

/-- **Runs after spelling out**: each item becomes a run of its letters, each corner a corner. -/
theorem runs_flatMap {γ δ : Type} (f : α ⊕ β → List (γ ⊕ δ)) (g : α → List γ) (k : β → δ)
    (hf : ∀ a, f (.inl a) = (g a).map Sum.inl) (hk : ∀ b, f (.inr b) = [.inr (k b)]) :
    ∀ L : List (α ⊕ β), contourRuns (L.flatMap f) = (contourRuns L).map fun r => r.flatMap g
  | [] => by simp [contourRuns]
  | .inr b :: L => by
    simp only [List.flatMap_cons, hk, List.singleton_append, contourRuns, runs_flatMap f g k hf hk L, List.map_cons,
      List.flatMap_nil]
  | .inl a :: L => by
    obtain ⟨r, rs, h₁, h₂⟩ := runs_cons_inl a L
    have ih := runs_flatMap f g k hf hk L
    rw [h₁] at ih
    obtain ⟨g', gs', h₃, h₄⟩ := runs_append_inl (g a) (L.flatMap f)
    rw [List.flatMap_cons, hf, h₄, h₂]
    rw [ih] at h₃
    simp only [List.map_cons, List.cons.injEq] at h₃
    obtain ⟨rfl, rfl⟩ := h₃
    simp

end Runs

/-! ## Coarsenings run by run -/

/-- **A coarsening of a run of items.** -/
def ICoarse (steps : List NormStep) (ws : WordProgram) (nm : Naming) (ws' : WordProgram) (nm' : Naming)
    (G G' : List RItem) : Prop :=
  Coarse steps ws nm ws' nm' (G.map Sum.inl) (G'.map Sum.inl)

theorem eq_map_inl_of_all {l : List (RItem ⊕ ℕ)} (h : ∀ y ∈ l, ∃ it, y = .inl it) :
    l = (l.filterMap Sum.getLeft?).map Sum.inl := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨it, rfl⟩ := h y List.mem_cons_self
    simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
    exact congrArg _ (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- **A coarsening is a coarsening run by run.** -/
theorem runs_coarse {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} :
    ∀ (bs : List (List (RItem ⊕ ℕ) × (RItem ⊕ ℕ))), (∀ b ∈ bs, NBlock steps ws nm ws' nm' b.1 b.2) →
      List.Forall₂ (ICoarse steps ws nm ws' nm') (contourRuns (bs.map Prod.fst).flatten) (contourRuns (bs.map Prod.snd))
  | [], _ => .cons Coarse.nil .nil
  | b :: bs, hb => by
    have ih := runs_coarse bs fun b' h => hb b' (List.mem_cons_of_mem _ h)
    have hb₀ := hb b List.mem_cons_self
    rcases hb₀.shape with ⟨c, h₁, h₂⟩ | ⟨⟨it, h₂⟩, hall⟩
    · simp only [List.map_cons, List.flatten_cons, h₁, h₂, List.singleton_append, contourRuns]
      exact .cons Coarse.nil ih
    · obtain ⟨g, gs, e₁, e₂⟩ := runs_append_inl (β := ℕ) (b.1.filterMap Sum.getLeft?) (bs.map Prod.fst).flatten
      obtain ⟨g', gs', e₃, e₄⟩ := runs_cons_inl (β := ℕ) it (bs.map Prod.snd)
      rw [e₁, e₃] at ih
      cases ih with
      | cons hg hgs =>
        simp only [List.map_cons, List.flatten_cons, h₂]
        rw [← eq_map_inl_of_all hall] at e₂
        rw [e₂, e₄]
        refine .cons ?_ hgs
        unfold ICoarse
        rw [List.map_append, ← eq_map_inl_of_all hall, List.map_cons]
        exact Coarse.cons (h₂ ▸ hb₀) hg

theorem Coarse.contourRuns {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} {L L' : List (RItem ⊕ ℕ)}
    (h : Coarse steps ws nm ws' nm' L L') : List.Forall₂ (ICoarse steps ws nm ws' nm') (contourRuns L) (contourRuns L') := by
  obtain ⟨bs, rfl, rfl, hb⟩ := h
  exact runs_coarse bs hb

/-- What a coarsening of a run keeps: the items the steps make, and the legs. -/
theorem ICoarse.eq {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} {G G' : List RItem}
    (h : ICoarse steps ws nm ws' nm' G G') :
    NormStep.applyAll steps G = G' ∧ readingLegs ws' nm' G' = readingLegs ws nm G := by
  obtain ⟨h₁, h₂⟩ := Coarse.map_eq h
  constructor
  · rw [NormStep.applyAll_eq_flatMap]
    have : (G.map Sum.inl).flatMap (liftSteps steps) = ((G.flatMap fun it => NormStep.applyAll steps [it]).map
        (Sum.inl : RItem → RItem ⊕ ℕ)) := by
      simp [List.flatMap_map, liftSteps, List.map_flatMap]
    rw [this] at h₁
    exact List.map_injective_iff.mpr Sum.inl_injective h₁
  · have e : ∀ (w : WordProgram) (n : Naming) (l : List RItem),
        (l.map Sum.inl).flatMap (cexp w n) = (readingLegs w n l).map (Sum.inl : ℕ → ℕ ⊕ ℕ) := by
      intro w n l
      simp [readingLegs, List.flatMap_map, cexp, List.map_flatMap]
    rw [e, e] at h₂
    exact (List.map_injective_iff.mpr Sum.inl_injective h₂).symm

/-! ## Lists of items with distinct legs -/

theorem legs_disjoint_norm {ws : WordProgram} {nm : Naming} {U : List RItem}
    (hnd : (U.flatMap (RItem.legs ws nm)).Nodup) {a b : RItem} (ha : a ∈ U) (hb : b ∈ U) {n : ℕ}
    (hna : n ∈ a.legs ws nm) (hnb : n ∈ b.legs ws nm) : a = b := by
  by_contra hab
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem ha
  rw [List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd
  rcases List.mem_append.mp hb with hb | hb
  · exact hnd.2.2 n (List.mem_flatMap.mpr ⟨b, hb, hnb⟩) n (List.mem_append_left _ hna) rfl
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact hab rfl
    · exact hnd.2.1.2.2 n hna n (List.mem_flatMap.mpr ⟨b, hb, hnb⟩) rfl

/-- **Lists of items with distinct nonempty legs are determined by their legs.** -/
theorem items_eq_of_legs {ws : WordProgram} {nm : Naming} {U : List RItem}
    (hnd : (U.flatMap (RItem.legs ws nm)).Nodup) (hne : ∀ it ∈ U, it.legs ws nm ≠ []) :
    ∀ l₁ l₂ : List RItem, (∀ x ∈ l₁, x ∈ U) → (∀ x ∈ l₂, x ∈ U) →
      readingLegs ws nm l₁ = readingLegs ws nm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: l₂, _, h₂, h => by
    have := hne b (h₂ b List.mem_cons_self)
    simp only [readingLegs, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 this
  | a :: l₁, [], h₁, _, h => by
    have := hne a (h₁ a List.mem_cons_self)
    simp only [readingLegs, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 this
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    have ha := h₁ a List.mem_cons_self
    have hb := h₂ b List.mem_cons_self
    simp only [readingLegs, List.flatMap_cons] at h
    obtain ⟨n, la, hla⟩ := List.exists_cons_of_ne_nil (hne a ha)
    obtain ⟨n', lb, hlb⟩ := List.exists_cons_of_ne_nil (hne b hb)
    have hn : n = n' := by
      have := congrArg List.head? h
      rw [hla, hlb] at this
      simpa using this
    have hab : a = b := legs_disjoint_norm hnd ha hb (n := n) (by rw [hla]; simp) (by rw [hlb, hn]; simp)
    subst hab
    have h' := List.append_cancel_left h
    rw [items_eq_of_legs hnd hne l₁ l₂ (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) (by exact h')]

/-! ## The legs of a tree of the diagram -/

theorem flatMap_cexp_left (ws : WordProgram) (nm : Naming) :
    ∀ L : List (RItem ⊕ ℕ), (L.flatMap (cexp ws nm)).filterMap Sum.getLeft? =
      readingLegs ws nm (L.filterMap Sum.getLeft?)
  | [] => rfl
  | .inl it :: L => by
    simp only [List.flatMap_cons, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inl,
      flatMap_cexp_left ws nm L, cexp, readingLegs, List.flatMap_cons]
    congr 1
    simp [Function.comp_def]
  | .inr c :: L => by
    simp only [List.flatMap_cons, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inr,
      flatMap_cexp_left ws nm L, cexp]
    rfl

/-- **The legs of the tree of the diagram are the legs of the items of the tree.** -/
theorem RTree.legs_toCTree (ws : WordProgram) (nm : Naming) (t : RTree) (h : t.ReadoutsFit ws) :
    (t.toCTree ws nm).legs = readingLegs ws nm t.ritems := by
  rw [CTree.legs_eq_items, RTree.items_toCTree ws nm t h, flatMap_cexp_left, RTree.ritems_eq]

end SymPlGH.Paper.Section14Record
