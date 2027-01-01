module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesRuns

/-!
# Runs of a contour between named corners (proof of Lemma 14.23)

A run of the contour of a tree with its corners lies between two corners, or a corner and an end (`Delim`). Re-rooted
at a corner leaf `k`, the tree reads the run re-keyed, between the same corners, the corner `k` becoming an end and
an end becoming the old root (`Delim.rerootIn`); with a tree without corners in place of a corner leaf that is not
one of its two corners, the run stays a run between them (`Delim.subst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The left end of a run: nothing before it, or the corner `c`. -/
def LeftEnd (c : Option ℕ) (CA : List (RItem ⊕ ℕ)) : Prop :=
  match c with
  | none => CA = []
  | some c => ∃ CA₀, CA = CA₀ ++ [.inr c]

/-- The right end of a run: nothing after it, or the corner `c`. -/
def RightEnd (c : Option ℕ) (CB : List (RItem ⊕ ℕ)) : Prop :=
  match c with
  | none => CB = []
  | some c => ∃ CB₀, CB = .inr c :: CB₀

/-- **A run between two ends**: `G` stands in `L` between the left end `c₁` and the right end `c₂`. -/
def Delim (c₁ c₂ : Option ℕ) (G : List RItem) (L : List (RItem ⊕ ℕ)) : Prop :=
  ∃ CA CB, L = CA ++ G.map Sum.inl ++ CB ∧ LeftEnd c₁ CA ∧ RightEnd c₂ CB

theorem Delim.mem_runs {c₁ c₂ : Option ℕ} {G : List RItem} {L : List (RItem ⊕ ℕ)} (h : Delim c₁ c₂ G L) :
    G ∈ contourRuns L := by
  obtain ⟨CA, CB, e, hA, hB⟩ := h
  refine mem_runs_of_split e ?_ ?_
  · cases c₁ with
    | none => exact .inl hA
    | some c => obtain ⟨CA₀, h⟩ := hA; exact .inr ⟨CA₀, c, h⟩
  · cases c₂ with
    | none => exact .inl hB
    | some c => obtain ⟨CB₀, h⟩ := hB; exact .inr ⟨c, CB₀, h⟩

/-! ## Substitution -/

theorem flatMap_substCitem_of_not_mem (k : ℕ) (S : List (RItem ⊕ ℕ)) :
    ∀ L : List (RItem ⊕ ℕ), Sum.inr k ∉ L → L.flatMap (substCitem k S) = L
  | [], _ => rfl
  | .inl it :: L, h => by
    simp only [List.flatMap_cons, substCitem]
    rw [flatMap_substCitem_of_not_mem k S L fun h' => h (List.mem_cons_of_mem _ h')]
    rfl
  | .inr c :: L, h => by
    have hc : c ≠ k := fun e => h (e ▸ List.mem_cons_self)
    simp only [List.flatMap_cons, substCitem, hc, ite_false]
    rw [flatMap_substCitem_of_not_mem k S L fun h' => h (List.mem_cons_of_mem _ h')]
    rfl

theorem flatMap_substCitem_map_inl (k : ℕ) (S : List (RItem ⊕ ℕ)) (G : List RItem) :
    (G.map Sum.inl).flatMap (substCitem k S) = G.map Sum.inl :=
  flatMap_substCitem_of_not_mem k S _ (by simp)

/-- **A run between corners other than the one replaced** stays a run between them. -/
theorem Delim.subst {c₁ c₂ : Option ℕ} {G : List RItem} {L : List (RItem ⊕ ℕ)} (h : Delim c₁ c₂ G L) (k : ℕ)
    (S : List (RItem ⊕ ℕ)) (h₁ : c₁ ≠ some k) (h₂ : c₂ ≠ some k) :
    Delim c₁ c₂ G (L.flatMap (substCitem k S)) := by
  obtain ⟨CA, CB, rfl, hA, hB⟩ := h
  refine ⟨CA.flatMap (substCitem k S), CB.flatMap (substCitem k S), by
    simp only [List.flatMap_append, flatMap_substCitem_map_inl], ?_, ?_⟩
  · cases c₁ with
    | none => simp only [LeftEnd] at hA ⊢; rw [hA]; rfl
    | some c =>
      obtain ⟨CA₀, rfl⟩ := hA
      have hc : c ≠ k := fun e => h₁ (by rw [e])
      exact ⟨CA₀.flatMap (substCitem k S), by simp [List.flatMap_append, substCitem, hc]⟩
  · cases c₂ with
    | none => simp only [RightEnd] at hB ⊢; rw [hB]; rfl
    | some c =>
      obtain ⟨CB₀, rfl⟩ := hB
      have hc : c ≠ k := fun e => h₂ (by rw [e])
      exact ⟨CB₀.flatMap (substCitem k S), by simp [List.flatMap_cons, substCitem, hc]⟩

/-! ## Re-rooting -/

/-- The left end after re-rooting at `k` with the old root `c₀`. -/
def rerootLeft (k c₀ : ℕ) : Option ℕ → Option ℕ
  | none => some c₀
  | some c => if c = k then none else some c

/-- The right end after re-rooting at `k` with the old root `c₀`. -/
def rerootRight (k c₀ : ℕ) : Option ℕ → Option ℕ
  | none => some c₀
  | some c => if c = k then none else some c

theorem map_citemReroot_inl (b : ℕ) (keys : List ℕ) (G : List RItem) :
    (G.map Sum.inl).map (citemReroot b keys) = (G.map fun it => it.reroot b keys).map Sum.inl := by
  simp [citemReroot]

/-- **An element that occurs once splits a list in one way.** -/
theorem split_of_once {α : Type} {a : α} : ∀ {X Y P Q : List α}, X ++ a :: Y = P ++ a :: Q → a ∉ P → a ∉ Q →
    X = P ∧ Y = Q
  | [], Y, [], Q, h, _, _ => ⟨rfl, by simpa using h⟩
  | [], Y, p :: P, Q, h, hP, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hP
  | x :: X, Y, [], Q, h, _, hQ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ by simp) hQ
  | x :: X, Y, p :: P, Q, h, hP, hQ => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e₁, e₂⟩ := split_of_once h.2 (fun hm => hP (List.mem_cons_of_mem _ hm)) hQ
    exact ⟨by rw [h.1, e₁], e₂⟩

theorem citemReroot_inr (b : ℕ) (keys : List ℕ) (c : ℕ) : citemReroot b keys (.inr c) = .inr c := rfl

/-- **A run re-keyed after re-rooting at the corner `k`**, the old root `c₀` attached: between the same corners, `k`
becoming an end and an end becoming `c₀`. -/
theorem Delim.reroot_lists {c₁ c₂ : Option ℕ} {G : List RItem} {P Q : List (RItem ⊕ ℕ)} {k : ℕ}
    (h : Delim c₁ c₂ G (P ++ .inr k :: Q)) (hP : Sum.inr k ∉ P) (hQ : Sum.inr k ∉ Q) (b c₀ : ℕ) (keys : List ℕ) :
    Delim (rerootLeft k c₀ c₁) (rerootRight k c₀ c₂) (G.map fun it => it.reroot b keys)
      (Q.map (citemReroot b keys) ++ .inr c₀ :: P.map (citemReroot b keys)) := by
  obtain ⟨CA, CB, e, hA, hB⟩ := h
  set g := citemReroot b keys
  have hG : Sum.inr k ∉ G.map (Sum.inl : RItem → RItem ⊕ ℕ) := by simp
  have hk : Sum.inr k ∈ CA ++ G.map Sum.inl ++ CB := by rw [← e]; simp
  rcases List.mem_append.mp hk with hk | hk
  · rcases List.mem_append.mp hk with hk | hk
    · -- the corner `k` before the run
      obtain ⟨X, Y, rfl⟩ := List.append_of_mem hk
      have e' : X ++ .inr k :: (Y ++ G.map Sum.inl ++ CB) = P ++ .inr k :: Q := by rw [e]; simp
      obtain ⟨rfl, rfl⟩ := split_of_once e' hP hQ
      refine ⟨Y.map g, CB.map g ++ .inr c₀ :: X.map g, by simp [g, citemReroot], ?_, ?_⟩
      · cases c₁ with
        | none => simp [LeftEnd] at hA
        | some c =>
          obtain ⟨CA₀, hCA⟩ := hA
          rcases List.eq_nil_or_concat Y with rfl | ⟨Y₀, y, rfl⟩
          · have : c = k := by
              have h' : X = CA₀ ∧ k = c := by simpa using hCA
              exact h'.2.symm
            simp [rerootLeft, this, LeftEnd]
          · have hy : y = .inr c := by
              have h' := (List.append_inj' (s₁ := X ++ .inr k :: Y₀) (by simpa using hCA) (by simp)).2
              simpa using h'
            subst hy
            have hc : c ≠ k := fun hck => hQ (by subst hck; simp)
            simp only [rerootLeft, hc, ite_false, LeftEnd]
            exact ⟨Y₀.map g, by simp [g, citemReroot_inr]⟩
      · cases c₂ with
        | none => simp only [RightEnd] at hB; subst hB; exact by simp [rerootRight, RightEnd]
        | some c =>
          obtain ⟨CB₀, rfl⟩ := hB
          have hc : c ≠ k := fun hck => hQ (by subst hck; simp)
          simp only [rerootRight, hc, ite_false, RightEnd]
          exact ⟨CB₀.map g ++ .inr c₀ :: X.map g, by simp [g, citemReroot_inr]⟩
    · exact absurd hk hG
  · -- the corner `k` after the run
    obtain ⟨X, Y, rfl⟩ := List.append_of_mem hk
    have e' : (CA ++ G.map Sum.inl ++ X) ++ .inr k :: Y = P ++ .inr k :: Q := by rw [e]; simp
    obtain ⟨rfl, rfl⟩ := split_of_once e' hP hQ
    have hX : Sum.inr k ∉ CA ++ G.map Sum.inl ++ X := hP
    refine ⟨Y.map g ++ .inr c₀ :: CA.map g, X.map g, by simp [g, citemReroot], ?_, ?_⟩
    · cases c₁ with
      | none => simp only [LeftEnd] at hA; subst hA; exact ⟨Y.map g, by simp [rerootLeft]⟩
      | some c =>
        obtain ⟨CA₀, rfl⟩ := hA
        have hc : c ≠ k := fun hck => hP (by subst hck; simp)
        simp only [rerootLeft, hc, ite_false, LeftEnd]
        exact ⟨Y.map g ++ .inr c₀ :: CA₀.map g, by simp [g, citemReroot_inr]⟩
    · cases c₂ with
      | none => simp [RightEnd] at hB
      | some c =>
        obtain ⟨CB₀, hCB⟩ := hB
        cases X with
        | nil =>
          have : c = k := by simp at hCB; exact hCB.1.symm
          simp [rerootRight, this, RightEnd]
        | cons x X₀ =>
          simp only [List.cons_append, List.cons.injEq] at hCB
          obtain ⟨rfl, -⟩ := hCB
          have hc : c ≠ k := fun hck => hX (by subst hck; simp)
          simp only [rerootRight, hc, ite_false, RightEnd]
          exact ⟨X₀.map g, by simp [g, citemReroot_inr]⟩

mutual
theorem RTree.citems_corners : ∀ t : RTree, t.citems.filterMap (fun x => x.getRight?) = t.cornerNames
  | .equality cs => RForest.citems_corners cs
  | .crossing _ _ _ c => by
    rw [RTree.citems, List.filterMap_cons, List.filterMap_append, RTree.citems_corners c]
    simp [RTree.cornerNames]
  | .readout _ _ _ _ => by simp [RTree.citems, RTree.cornerNames]
  | .corner c => by simp [RTree.citems, RTree.cornerNames]

theorem RForest.citems_corners : ∀ cs : RForest, cs.citems.filterMap (fun x => x.getRight?) = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.citems, RForest.cornerNames, List.filterMap_append, RTree.citems_corners t,
      RForest.citems_corners rest]
end

theorem not_mem_of_corners_nodup {P Q : List (RItem ⊕ ℕ)} {k : ℕ}
    (h : ((P ++ .inr k :: Q).filterMap fun x => x.getRight?).Nodup) : Sum.inr k ∉ P ∧ Sum.inr k ∉ Q := by
  simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.nodup_append, List.nodup_cons,
    List.mem_cons] at h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · exact h.2.2 k (List.mem_filterMap.mpr ⟨_, hm, rfl⟩) k (.inl rfl) rfl
  · exact h.2.1.1 (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)

/-- **A run of a tree, re-rooted at the corner leaf `k`** with the old root `c₀` attached. -/
theorem Delim.rerootIn {c₁ c₂ : Option ℕ} {G : List RItem} (b k c₀ : ℕ) (t : RTree) (hk : k ∈ t.cornerNames)
    (hnd : t.keys.Nodup) (hcn : t.cornerNames.Nodup) (h : Delim c₁ c₂ G t.citems) :
    Delim (rerootLeft k c₀ c₁) (rerootRight k c₀ c₂) (G.map fun it => it.reroot b (t.sbPathKeys k))
      (t.rerootIn b k (.corner c₀)).citems := by
  obtain ⟨P, Q, e₁, e₂⟩ := RTree.citems_rerootIn b k t (.corner c₀) hk hnd
  have hPQ := not_mem_of_corners_nodup (P := P) (Q := Q) (k := k) (by rw [← e₁, RTree.citems_corners]; exact hcn)
  rw [e₂, show (RTree.corner c₀).citems = [.inr c₀] from rfl, List.append_assoc, List.singleton_append]
  rw [e₁] at h
  exact h.reroot_lists hPQ.1 hPQ.2 b c₀ _

end SymPlGH.Paper.Section14Record
