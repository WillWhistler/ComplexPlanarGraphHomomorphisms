module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormTrace

/-!
# The groups of a step in the entries of the readings (Lemma 14.40)

Bring the trees of a record to normal form one after another with a corner leaf after each of them (`sepTrees`):
the steps, the crossings, the readout leaves, the program and the fresh key are those of the normal form of the trees
themselves (`normListT_sep`, `normList_sep`, `flatMap_sep`), and the contour of the state is cut at the end of every
tree. Every entry of every reading is then a concatenation of runs of the contour of the state (`PiecesOK`), at the
start (the items of a stretch are the runs of its hanging trees, the rest a run of the tree of a vertex) and after
every step (`piecesOK_step`). Where the sides of a step stand in groups in the contour, they stand in groups in every
run (`mergeSegs_runs`, `absorbSegs_runs`), so in every entry (`mergeSegs_of_pieces`, `absorbSegs_of_pieces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The trees with a corner leaf after each -/

/-- **The trees with a corner leaf after each.** -/
def sepTrees (ts : List RTree) : List RTree := ts.flatMap fun t => [t, RTree.corner 0]

theorem sepTrees_cons (t : RTree) (ts : List RTree) : sepTrees (t :: ts) = t :: .corner 0 :: sepTrees ts := by
  simp [sepTrees]

theorem normListT_sep : ∀ (ts : List RTree) (s : WordProgram × ℕ), normListT (sepTrees ts) s = normListT ts s
  | [], _ => rfl
  | t :: ts, s => by
    rw [sepTrees_cons]
    simp only [normListT, RTree.normT, RTree.norm, List.nil_append, normListT_sep ts]

theorem normList_sep : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    normList (sepTrees ts) s = (sepTrees (normList ts s).1, (normList ts s).2)
  | [], _ => rfl
  | t :: ts, s => by
    rw [sepTrees_cons]
    simp only [normList, RTree.norm, List.nil_append, normList_sep ts, sepTrees_cons]

theorem flatMap_sep {α : Type} (F : RTree → List α) (hF : F (.corner 0) = []) (ts : List RTree) :
    (sepTrees ts).flatMap F = ts.flatMap F := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sepTrees_cons, List.flatMap_cons, hF, ih, List.nil_append]

theorem sep_keys (ts : List RTree) : (sepTrees ts).flatMap RTree.keys = ts.flatMap RTree.keys :=
  flatMap_sep _ rfl ts

theorem sep_stubFree {ts : List RTree} (h : ∀ t ∈ ts, t.StubFree) : ∀ t ∈ sepTrees ts, t.StubFree := by
  intro t ht
  simp only [sepTrees, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨u, hu, e | e⟩ := ht
  · rw [e]; exact h u hu
  · rw [e]; trivial

/-- **The runs of the contour of the trees with a corner leaf after each**: the runs of each tree, and an empty
run. -/
theorem runs_sep : ∀ ts : List RTree,
    contourRuns ((sepTrees ts).flatMap RTree.citems) = ts.flatMap (fun t => contourRuns t.citems) ++ [[]]
  | [] => rfl
  | t :: ts => by
    simp only [sepTrees_cons, List.flatMap_cons]
    rw [show (RTree.corner 0).citems = [.inr 0] from rfl, List.singleton_append, runs_append_corner, runs_sep ts,
      List.append_assoc]

/-! ## Entries as concatenations of runs -/

/-- **Every entry of the readings `L` is a concatenation of runs of the contour `C`.** -/
def PiecesOK (C : List (RItem ⊕ ℕ)) (L : List (List ℕ × List (List RItem) × ℕ)) : Prop :=
  ∀ f ∈ L, ∀ its ∈ f.2.1, ∃ pieces : List (List RItem), its = pieces.flatten ∧ ∀ g ∈ pieces, g ∈ contourRuns C

/-- The runs of the contour after a step are the runs before, after the step. -/
theorem runs_step (x : NormStep) (C : List (RItem ⊕ ℕ)) :
    contourRuns (C.flatMap (liftSteps [x])) = (contourRuns C).map x.applyItems := by
  rw [runs_flatMap (liftSteps [x]) (fun it => NormStep.applyAll [x] [it]) id (fun _ => rfl) (fun _ => rfl)]
  refine List.map_congr_left fun g _ => ?_
  rw [← NormStep.applyAll_eq_flatMap]
  rfl

/-- **After a step, every entry is still a concatenation of runs of the contour.** -/
theorem piecesOK_step (x : NormStep) {C : List (RItem ⊕ ℕ)} {L : List (List ℕ × List (List RItem) × ℕ)}
    (h : PiecesOK C L) :
    PiecesOK (C.flatMap (liftSteps [x])) (L.map fun f => (f.1, f.2.1.map x.applyItems, f.2.2)) := by
  intro f hf its hits
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
  obtain ⟨ps, rfl, hps⟩ := h f₀ hf₀ its₀ hits₀
  refine ⟨ps.map x.applyItems, NormStep.applyItems_flatten x ps, fun g hg => ?_⟩
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  rw [runs_step]
  exact List.mem_map.mpr ⟨g₀, hps g₀ hg₀, rfl⟩

/-! ## Groups in the runs -/

section Good

variable (T : RItem → Prop) (gs : List (List RItem))

/-- **A list of items and corners cut into segments**, each free of the items that `T` marks, or one of the
groups `gs`. -/
def SegsC (L : List (RItem ⊕ ℕ)) : Prop :=
  ∃ segs : List (List (RItem ⊕ ℕ)), L = segs.flatten ∧ ∀ g ∈ segs, (∀ it, Sum.inl it ∈ g → ¬ T it) ∨
    ∃ G ∈ gs, g = G.map Sum.inl

/-- **A list of items cut into segments**, each free of the items that `T` marks, or one of the groups `gs`. -/
def SegsI (l : List RItem) : Prop :=
  ∃ segs : List (List RItem), l = segs.flatten ∧ ∀ g ∈ segs, (∀ it ∈ g, ¬ T it) ∨ g ∈ gs

variable {T gs}

theorem SegsI.nil : SegsI T gs [] := ⟨[], rfl, by simp⟩

theorem SegsI.append {a b : List RItem} (ha : SegsI T gs a) (hb : SegsI T gs b) : SegsI T gs (a ++ b) := by
  obtain ⟨s₁, rfl, h₁⟩ := ha
  obtain ⟨s₂, rfl, h₂⟩ := hb
  refine ⟨s₁ ++ s₂, by rw [List.flatten_append], fun g hg => ?_⟩
  rcases List.mem_append.mp hg with hg | hg
  · exact h₁ g hg
  · exact h₂ g hg

theorem SegsI.free {it : RItem} (h : ¬ T it) : SegsI T gs [it] :=
  ⟨[[it]], by simp, fun g hg => by rw [List.mem_singleton] at hg; subst hg; exact .inl (by simpa using h)⟩

theorem SegsI.group {G : List RItem} (h : G ∈ gs) : SegsI T gs G :=
  ⟨[G], by simp, fun g hg => by rw [List.mem_singleton] at hg; subst hg; exact .inr h⟩

theorem SegsI.flatten {ps : List (List RItem)} (h : ∀ g ∈ ps, SegsI T gs g) : SegsI T gs ps.flatten := by
  induction ps with
  | nil => exact SegsI.nil
  | cons p ps ih =>
    rw [List.flatten_cons]
    exact (h p List.mem_cons_self).append (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- A free segment followed by a list whose runs are cut into segments. -/
theorem runs_free_append : ∀ (g : List (RItem ⊕ ℕ)) (X : List (RItem ⊕ ℕ)), (∀ it, Sum.inl it ∈ g → ¬ T it) →
    (∀ G ∈ contourRuns X, SegsI T gs G) → ∀ G ∈ contourRuns (g ++ X), SegsI T gs G
  | [], X, _, hX => by simpa using hX
  | .inr c :: g, X, hg, hX => by
    have ih := runs_free_append g X (fun it h => hg it (List.mem_cons_of_mem _ h)) hX
    intro G hG
    simp only [List.cons_append, contourRuns, List.mem_cons] at hG
    rcases hG with rfl | hG
    · exact SegsI.nil
    · exact ih G hG
  | .inl a :: g, X, hg, hX => by
    have ih := runs_free_append g X (fun it h => hg it (List.mem_cons_of_mem _ h)) hX
    obtain ⟨h₀, hs, e₁, e₂⟩ := runs_cons_inl (β := ℕ) a (g ++ X)
    intro G hG
    rw [List.cons_append, e₂, List.mem_cons] at hG
    rcases hG with rfl | hG
    · exact (SegsI.free (hg a List.mem_cons_self)).append (ih h₀ (by rw [e₁]; exact List.mem_cons_self))
    · exact ih G (by rw [e₁]; exact List.mem_cons_of_mem _ hG)

/-- **Where a contour is cut into segments, so is every run of it.** -/
theorem segsC_runs {L : List (RItem ⊕ ℕ)} (h : SegsC T gs L) : ∀ G ∈ contourRuns L, SegsI T gs G := by
  obtain ⟨segs, rfl, hsegs⟩ := h
  induction segs with
  | nil => intro G hG; simp [contourRuns] at hG; subst hG; exact SegsI.nil
  | cons g segs ih =>
    have ih' := ih fun g' hg' => hsegs g' (List.mem_cons_of_mem _ hg')
    rw [List.flatten_cons]
    rcases hsegs g List.mem_cons_self with hfree | ⟨G₀, hG₀, rfl⟩
    · exact runs_free_append g _ hfree ih'
    · obtain ⟨h₀, hs, e₁, e₂⟩ := runs_append_inl (β := ℕ) G₀ segs.flatten
      intro G hG
      rw [e₂, List.mem_cons] at hG
      rcases hG with rfl | hG
      · exact (SegsI.group hG₀).append (ih' h₀ (by rw [e₁]; exact List.mem_cons_self))
      · exact ih' G (by rw [e₁]; exact List.mem_cons_of_mem _ hG)

/-- **An entry that is a concatenation of runs of a contour cut into segments is cut into segments.** -/
theorem segsI_of_pieces {C : List (RItem ⊕ ℕ)} (h : SegsC T gs C) {its : List RItem}
    (hp : ∃ pieces : List (List RItem), its = pieces.flatten ∧ ∀ g ∈ pieces, g ∈ contourRuns C) : SegsI T gs its := by
  obtain ⟨ps, rfl, hps⟩ := hp
  exact SegsI.flatten fun g hg => segsC_runs h g (hps g hg)

end Good

/-! ## The groups of a merging and of an absorption -/

theorem mergeSegsC_segsC {k₁ k₂ p₁ p₂ : ℕ} {L : List (RItem ⊕ ℕ)} (h : MergeSegsC k₁ k₂ p₁ p₂ L) :
    SegsC (MergeTouch k₁ k₂) [[⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩], [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩]]
      L := by
  obtain ⟨segs, e, hs⟩ := h
  refine ⟨segs, e, fun g hg => ?_⟩
  rcases hs g hg with h | rfl | rfl
  · exact .inl h
  · exact .inr ⟨_, List.mem_cons_self, rfl⟩
  · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

theorem segsI_mergeSegs {k₁ k₂ p₁ p₂ : ℕ} {l : List RItem}
    (h : SegsI (MergeTouch k₁ k₂) [[⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩],
      [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩]] l) : MergeSegs k₁ k₂ p₁ p₂ l := by
  obtain ⟨segs, e, hs⟩ := h
  refine ⟨segs, e, fun g hg => ?_⟩
  rcases hs g hg with h | h
  · exact .inl h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact .inr h

theorem absorbSegsC_segsC {kc kr pc z : ℕ} {L : List (RItem ⊕ ℕ)} (h : AbsorbSegsC kc kr pc z L) :
    SegsC (AbsorbTouch kc kr) [[⟨kc, some false, pc⟩, ⟨kr, none, z⟩, ⟨kc, some true, pc⟩]] L := by
  obtain ⟨segs, e, hs⟩ := h
  refine ⟨segs, e, fun g hg => ?_⟩
  rcases hs g hg with h | rfl
  · exact .inl h
  · exact .inr ⟨_, List.mem_cons_self, rfl⟩

theorem segsI_absorbSegs {kc kr pc z : ℕ} {l : List RItem}
    (h : SegsI (AbsorbTouch kc kr) [[⟨kc, some false, pc⟩, ⟨kr, none, z⟩, ⟨kc, some true, pc⟩]] l) :
    AbsorbSegs kc kr pc z l := by
  obtain ⟨segs, e, hs⟩ := h
  refine ⟨segs, e, fun g hg => ?_⟩
  rcases hs g hg with h | h
  · exact .inl h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact .inr h

/-- **The sides of a merging in groups in every entry.** -/
theorem mergeSegs_of_pieces {k₁ k₂ p₁ p₂ : ℕ} {C : List (RItem ⊕ ℕ)} {L : List (List ℕ × List (List RItem) × ℕ)}
    (hC : MergeSegsC k₁ k₂ p₁ p₂ C) (hL : PiecesOK C L) : ∀ f ∈ L, ∀ its ∈ f.2.1, MergeSegs k₁ k₂ p₁ p₂ its :=
  fun f hf its hits => segsI_mergeSegs (segsI_of_pieces (mergeSegsC_segsC hC) (hL f hf its hits))

/-- **The items of an absorption in groups in every entry.** -/
theorem absorbSegs_of_pieces {kc kr pc z : ℕ} {C : List (RItem ⊕ ℕ)} {L : List (List ℕ × List (List RItem) × ℕ)}
    (hC : AbsorbSegsC kc kr pc z C) (hL : PiecesOK C L) : ∀ f ∈ L, ∀ its ∈ f.2.1, AbsorbSegs kc kr pc z its :=
  fun f hf its hits => segsI_absorbSegs (segsI_of_pieces (absorbSegsC_segsC hC) (hL f hf its hits))

/-! ## The entries at the start -/

section Init

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **At the start every entry is a concatenation of runs of the contour of the trees with a corner leaf after
each**: the runs of the hanging trees of its stretch, then a run of the tree of a vertex. -/
theorem piecesOK_init (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
    (hs : StageInv K letters r) : PiecesOK ((sepTrees r.trees).flatMap RTree.citems) r.faces := by
  intro f hf its hits
  obtain ⟨ds, R, reading, hm, hwhite⟩ := face_match_of_mem hd hu f hf
  obtain ⟨i, t, ht, G, hG, rfl⟩ := entry_split hd hu hs hf hm hwhite its hits
  refine ⟨((r.stretches.lookup i).getD []).map (fun g => g.2.ritems) ++ [G], ?_, fun g hg => ?_⟩
  · rw [List.flatten_append, Record.stretchItems, List.flatMap_def]; simp
  · rw [runs_sep]
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      obtain ⟨s, hs', -, hx⟩ := mem_lookup_getD_key hg₀
      obtain ⟨d, hde, hF⟩ := stretch_match hd hs s hs'
      obtain ⟨fT, hfT, -, hmT⟩ := forall₂_mem_right_norm hF g₀ hx
      have hgt := mem_rtrees_of_stretch hs' hx
      obtain ⟨-, -, -, hci⟩ := hang_facts hu hng hs (black_of_stretch hd hu hs hs' hde) hfT hgt hmT
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨g₀.2, hgt, ?_⟩)
      rw [hci, runs_map_inl]; exact List.mem_singleton_self _
    · rw [List.mem_singleton] at hg; subst hg
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, hG⟩)

end Init

/-! ## Keys, lookups and the program along the steps -/

theorem perm_keys_aux {a₁ a₂ c₁ c₂ d₁ d₂ : List ℕ} (h₁ : a₁.Perm (c₁ ++ d₁)) (h₂ : a₂.Perm (c₂ ++ d₂)) :
    (a₁ ++ a₂).Perm ((c₁ ++ c₂) ++ (d₁ ++ d₂)) := by
  rw [List.perm_iff_count] at *
  intro x
  have e₁ := h₁ x
  have e₂ := h₂ x
  simp only [List.count_append] at *
  omega

mutual
/-- **The keys of a tree are those of its crossings and its readout leaves.** -/
theorem RTree.keys_perm_parts : ∀ t : RTree,
    t.keys.Perm (t.crossT.map Prod.fst ++ t.readoutsKND.map Prod.fst)
  | .equality cs => RForest.keys_perm_parts cs
  | .crossing key p inv c => by
    simp only [RTree.keys, RTree.crossT, RTree.readoutsKND, List.map_cons, List.cons_append]
    exact (RTree.keys_perm_parts c).cons key
  | .readout key k p d => by simp [RTree.keys, RTree.crossT, RTree.readoutsKND]
  | .corner _ => by simp [RTree.keys, RTree.crossT, RTree.readoutsKND]

theorem RForest.keys_perm_parts : ∀ cs : RForest,
    cs.keys.Perm (cs.crossT.map Prod.fst ++ cs.readoutsKND.map Prod.fst)
  | .nil => by simp [RForest.keys, RForest.crossT, RForest.readoutsKND]
  | .cons t rest => by
    simp only [RForest.keys, RForest.crossT, RForest.readoutsKND, List.map_append]
    exact perm_keys_aux (RTree.keys_perm_parts t) (RForest.keys_perm_parts rest)
end

theorem keys_perm_flat : ∀ ts : List RTree,
    (ts.flatMap RTree.keys).Perm ((ts.flatMap RTree.crossT).map Prod.fst ++ (ts.flatMap RTree.readoutsKND).map Prod.fst)
  | [] => by simp
  | t :: ts => by
    simp only [List.flatMap_cons, List.map_append]
    exact perm_keys_aux (RTree.keys_perm_parts t) (keys_perm_flat ts)

theorem crossT_kn_flat (ts : List RTree) :
    (ts.flatMap RTree.crossT).map (fun c => (c.1, c.2.1)) = ts.flatMap RTree.crossingsKN := by
  rw [List.map_flatMap]; exact List.flatMap_congr fun t _ => RTree.crossT_kn t

theorem crossT_ki_flat (ts : List RTree) :
    (ts.flatMap RTree.crossT).map (fun c => (c.1, c.2.2)) = ts.flatMap RTree.crossingsKI := by
  rw [List.map_flatMap]; exact List.flatMap_congr fun t _ => RTree.crossT_ki t

theorem lookup_ki_none {l : List (ℕ × ℕ × Bool)} {k : ℕ} (h : ∀ c ∈ l, c.1 ≠ k) :
    (l.map fun c => (c.1, c.2.2)).lookup k = none := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.lookup]
    rw [show (k == c.1) = false by simpa using Ne.symm (h c List.mem_cons_self)]
    exact ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

theorem lookup_of_mem_ki {l : List (ℕ × ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup) {k p : ℕ} {v : Bool}
    (h : (k, p, v) ∈ l) : (l.map fun c => (c.1, c.2.2)).lookup k = some v := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have hne : c.1 ≠ k := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      simp only [List.map_cons, List.lookup]
      rw [show (k == c.1) = false by simpa using Ne.symm hne]
      exact ih hnd.2 h

/-- **Two lists of crossings with the same members, the first with distinct keys, have the same passages.** -/
theorem lookup_ki_eq {l : List (ℕ × ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup) (k : ℕ) :
    ∀ {l' : List (ℕ × ℕ × Bool)}, (∀ c ∈ l', c ∈ l) → (∀ c ∈ l, c.1 = k → c ∈ l') →
      (l'.map fun c => (c.1, c.2.2)).lookup k = (l.map fun c => (c.1, c.2.2)).lookup k
  | [], _, h₂ => by
    rw [lookup_ki_none (l := l) (fun c hc e => by simpa using h₂ c hc e)]; rfl
  | c :: l', h₁, h₂ => by
    simp only [List.map_cons, List.lookup]
    by_cases hk : k = c.1
    · rw [show (k == c.1) = true by simpa using hk]
      obtain ⟨a, b, v⟩ := c
      simp only at hk
      subst hk
      exact (lookup_of_mem_ki hnd (h₁ _ List.mem_cons_self)).symm
    · rw [show (k == c.1) = false by simpa using hk]
      refine lookup_ki_eq hnd k (fun c' hc' => h₁ c' (List.mem_cons_of_mem _ hc')) fun c' hc' e => ?_
      rcases List.mem_cons.mp (h₂ c' hc' e) with rfl | h
      · exact absurd e.symm hk
      · exact h

/-- **The readings after steps.** -/
def facesAfter (steps : List NormStep) (L : List (List ℕ × List (List RItem) × ℕ)) :
    List (List ℕ × List (List RItem) × ℕ) :=
  L.map fun f => (f.1, f.2.1.map (NormStep.applyAll steps), f.2.2)

theorem facesAfter_nil (L : List (List ℕ × List (List RItem) × ℕ)) : facesAfter [] L = L := by
  unfold facesAfter
  rw [show NormStep.applyAll [] = id from rfl]
  simp

theorem facesAfter_cons (x : NormStep) (s : List NormStep) (L : List (List ℕ × List (List RItem) × ℕ)) :
    facesAfter (x :: s) L = facesAfter s (L.map fun f => (f.1, f.2.1.map x.applyItems, f.2.2)) := by
  simp only [facesAfter, List.map_map]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp, List.map_map]
  rfl

theorem mergeNodes_append_lt (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) :
    (∃ m, (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 = ws ++ m) ∧
      (mergeNodes ws p₁ inv₁ p₂ inv₂).1 < (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2.length := by
  unfold mergeNodes
  split
  · exact ⟨⟨_, rfl⟩, by simp⟩
  · split
    · exact ⟨⟨_, rfl⟩, by simp⟩
    · exact ⟨⟨_, rfl⟩, by simp⟩

theorem absorbNodes_length (ws : WordProgram) (p z : ℕ) (inv : Bool) : (absorbNodes ws p z inv).length = 3 := by
  unfold absorbNodes; split <;> rfl

/-- **Along a run of steps the program only grows.** -/
theorem NRun.ws_prefix : ∀ {tr : List TStep} {σ σ' : NState}, NRun tr σ σ' → ∃ m, σ'.ws = σ.ws ++ m
  | [], _, _, h => ⟨[], by rw [h.2.2.2.1]; simp⟩
  | x :: tr, σ, σ', ⟨hp, h⟩ => by
    obtain ⟨m, hm⟩ := NRun.ws_prefix h
    cases x with
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      obtain ⟨hws, -⟩ := hp
      obtain ⟨⟨m', hm'⟩, -⟩ := mergeNodes_append_lt ws p₁ inv₁ p₂ inv₂
      refine ⟨m' ++ m, ?_⟩
      rw [hm]; simp only [TStep.apply]; rw [hm', hws, List.append_assoc]
    | absorb key kc kr pc inv z d ws =>
      obtain ⟨hws, -⟩ := hp
      refine ⟨absorbNodes ws pc z inv ++ m, ?_⟩
      rw [hm]; simp only [TStep.apply]; rw [hws, List.append_assoc]
    | stub => exact hp.elim

theorem applyItems_merge_key {key k₁ k₂ n₁ n₂ P : ℕ} {l : List RItem} {it : RItem}
    (h : it ∈ (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems l) : it ∈ l ∨ it.key = key := by
  simp only [NormStep.applyItems, List.mem_filterMap] at h
  obtain ⟨a, ha, e⟩ := h
  split at e
  · cases e; exact .inr rfl
  · split at e
    · cases e
    · cases e; exact .inl ha

theorem applyItems_absorb_key {key kc kr n m P : ℕ} {l : List RItem} {it : RItem}
    (h : it ∈ (NormStep.absorb key kc kr n m P).applyItems l) : it ∈ l ∨ it.key = key := by
  simp only [NormStep.applyItems, List.mem_filterMap] at h
  obtain ⟨a, ha, e⟩ := h
  split at e
  · cases e; exact .inr rfl
  · split at e
    · cases e
    · cases e; exact .inl ha

end SymPlGH.Paper.Section14Record
