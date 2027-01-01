module

public import SymPlGH.Even.Direct.CircleCutsCount
public import SymPlGH.Even.Direct.RetireKeeps
public import SymPlGH.Even.Direct.Bigon.BigonOldNodes

/-!
# The number of circle cuts through the writers that write no new circle

Lemmas 14.23 and 14.34 (a strand is a circle inside an owner only when every end of its
letters is joined), Lemmas 14.22 and 14.23 (no reader reads a rail letter).

The number of circle cuts of a state is the sum of the numbers of its owners (`length_circleCuts_respellState`), and
the number of an owner reads only the words at its addresses, which appended words keep. So a writer changes it only
where it writes owner recipes:

* the coupons have no cut, so the number is that of the nodes that are not physical (`ReplayTable.nodeCutSum_nonPhys`);
* a writer whose new nodes that are not physical are the old ones renamed and grouping junctions, with words appended
  (`ReplayTable.OldSteps`), keeps the number (`ReplayTable.nodeCutSum_oldSteps`): a junction has no cap; the writer of
  the black bigon move is one (`ReplayTable.nodeCutSum_tag1Write`);
* the retirement of a root tree replaces coupons by the island owner, whose only caps close the dual strand, a rail
  word (`TreeAddrs.capAddrs_islandJE`), so it keeps the number when the strands are rails
  (`ReplayTable.nodeCutSum_retireState`), and so does the deletion of a bare COPY node and the whole retirement
  (`ReplayTable.nodeCutSum_retireAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- Erasing a node without circle cuts keeps the number of circle cuts of a list of nodes. -/
theorem nodeCutSum_erase (ws : WordProgram) (vs : List MacroVertex) {v : MacroVertex}
    (hv : nodeCutCount listOne tsrc rail ws v = 0) :
    nodeCutSum listOne tsrc rail ws (vs.erase v) = nodeCutSum listOne tsrc rail ws vs := by
  by_cases hm : v ∈ vs
  · have h := nodeCutSum_perm listOne tsrc rail ws (List.perm_cons_erase hm)
    rw [h, nodeCutSum_cons, hv, Nat.zero_add]
  · rw [List.erase_of_not_mem hm]

/-- A coupon node has no circle cuts. -/
theorem nodeCutCount_inl (ws : WordProgram) {v : MacroVertex} {l : ℕ} (h : v.1 = .inl l) :
    nodeCutCount listOne tsrc rail ws v = 0 := by
  simp [nodeCutCount, h]

/-- A list of coupons has no circle cut. -/
theorem nodeCutSum_coupons (ws : WordProgram) {vs : List MacroVertex} (h : ∀ v ∈ vs, ∃ l, v.1 = .inl l) :
    nodeCutSum listOne tsrc rail ws vs = 0 := by
  unfold nodeCutSum
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  obtain ⟨l, hl⟩ := h v hv
  exact nodeCutCount_inl listOne tsrc rail ws hl

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The circle cuts are those of the nodes that are not physical**: the physical nodes are coupons. -/
theorem nodeCutSum_nonPhys (ws : WordProgram) (vs : List MacroVertex) :
    nodeCutSum listOne tsrc rail ws (T.nonPhys vs) = nodeCutSum listOne tsrc rail ws vs :=
  nodeCutSum_filter listOne tsrc rail ws _ (fun v recipe hr => by simp [ReplayTable.physNode, hr]) vs

/-- **A writer with old steps keeps the number of circle cuts** (Section 14): its nodes that are not physical are those
of the drawing renamed, with the same recipes on the same words, and grouping junctions, which have no cap. -/
theorem nodeCutSum_oldSteps {ws₀ : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.OldSteps ws₀ e₀ σ m m')
    (hwf : ∀ v ∈ m.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length) :
    nodeCutSum listOne tsrc rail m'.1 m'.2.2 = nodeCutSum listOne tsrc rail m.1 m.2.2 := by
  obtain ⟨⟨J, hJ, hJo⟩, more, hm, -⟩ := h
  have hJ0 : nodeCutSum listOne tsrc rail m'.1 J = 0 := by
    unfold nodeCutSum
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    obtain ⟨w, hw, -, -⟩ := hJo v hv
    simp only [nodeCutCount, hw]
    exact cutCount_junctionRecipe listOne tsrc rail _ e₀ w
  rw [← T.nodeCutSum_nonPhys listOne tsrc rail m'.1 m'.2.2, hJ, nodeCutSum_append_nodes, hJ0, Nat.add_zero,
    nodeCutSum_renameNode, hm,
    nodeCutSum_append listOne tsrc rail more (vs := T.nonPhys m.2.2) fun v hv => hwf v (List.mem_filter.mp hv).1,
    T.nodeCutSum_nonPhys]

/-- **The writer of the black bigon move keeps the number of circle cuts** (Section 14): its nodes that are
not physical are the old nodes and grouping junctions on the extended program. -/
theorem nodeCutSum_tag1Write {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (bb : M.BlackBigonAt d) {b : ℕ}
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (hwf : ∀ v ∈ m.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length) :
    nodeCutSum listOne tsrc rail (T.tag1Write M hostIn legs root stem fringe d b m).1
        (T.tag1Write M hostIn legs root stem fringe d b m).2.2 = nodeCutSum listOne tsrc rail m.1 m.2.2 := by
  obtain ⟨J, hperm, hJ⟩ := T.tag1Write_oldNodes M m hostIn legs physical old root stem fringe W d bb b hb oldNP oldPorts
  obtain ⟨more, hmore⟩ := T.progExtends_tag1Write M hostIn legs root stem fringe d b m
  have pm := T.nonPhys_written W oldNP
  have hold : ∀ v ∈ old, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length :=
    fun v hv => hwf v (List.mem_filter.mp (pm.symm.subset hv)).1
  have hJ0 : nodeCutSum listOne tsrc rail (T.tag1Write M hostIn legs root stem fringe d b m).1 J = 0 := by
    unfold nodeCutSum
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    obtain ⟨w, hw⟩ := hJ v hv
    simp only [nodeCutCount, hw]
    exact cutCount_junctionRecipe listOne tsrc rail _ _ w
  rw [← T.nodeCutSum_nonPhys listOne tsrc rail _ (T.tag1Write M hostIn legs root stem fringe d b m).2.2,
    nodeCutSum_perm listOne tsrc rail _ hperm, nodeCutSum_append_nodes, hJ0, Nat.add_zero, hmore,
    nodeCutSum_append listOne tsrc rail more hold, ← nodeCutSum_perm listOne tsrc rail _ pm, T.nodeCutSum_nonPhys]

end ReplayTable

/-! ## The island owners -/

namespace TreeAddrs

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)

/-- The caps of a decoder step are on the dual strand. -/
theorem capAddrs_decoderStep (dec j : ℕ) : ∀ a ∈ Expr.capAddrs (ta.decoderStep dec j), a = ta.dualStrand := by
  intro a ha
  simpa [TreeAddrs.decoderStep, Expr.capAddrs] using ha

/-- The caps of an enlarged leaf are on the dual strand. -/
theorem capAddrs_enlargedLeaf (dec j : ℕ) :
    ∀ a ∈ Expr.capAddrs (ta.enlargedLeaf ea ws lab A dec j), a = ta.dualStrand := by
  intro a ha
  simp only [TreeAddrs.enlargedLeaf, Expr.capAddrs, List.nil_append, List.append_nil] at ha
  exact ta.capAddrs_decoderStep dec j a ha

/-- The caps of an enlarged branch are on the dual strand. -/
theorem capAddrs_enlargedBranch (dec j : ℕ) : ∀ (k : ℕ) (links : List StripLink),
    ∀ a ∈ Expr.capAddrs (ta.enlargedBranch ea ws lab A dec j k links), a = ta.dualStrand
  | _, [] => ta.capAddrs_enlargedLeaf ea ws lab A dec j
  | k, _ :: rest => by
      intro a ha
      simp only [TreeAddrs.enlargedBranch, Expr.capAddrs, List.nil_append, List.append_nil] at ha
      exact capAddrs_enlargedBranch dec j (k + 1) rest a ha

/-- The caps of an enlarged comb are on the dual strand. -/
theorem capAddrs_enlargedComb : ∀ (j : ℕ) (gs : List GraftedDecoder),
    ∀ a ∈ Expr.capAddrs (ta.enlargedComb ea ws lab A j gs), a = ta.dualStrand
  | _, [] => by simp [TreeAddrs.enlargedComb, Expr.capAddrs]
  | j, [g] => ta.capAddrs_enlargedBranch ea ws lab A g.decoder j 0 g.links
  | j, g :: g' :: gs => by
      intro a ha
      simp only [TreeAddrs.enlargedComb, Expr.capAddrs, List.nil_append] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ta.capAddrs_enlargedBranch ea ws lab A g.decoder j 0 g.links a ha
      · exact capAddrs_enlargedComb (j + 1) (g' :: gs) a ha

/-- **The only caps of the enlarged recipe of an island owner close the dual strand** (Lemma 14.22: the decoder step
closes the strand between the two rails). -/
theorem capAddrs_islandJE (ad : IslandAddrs) (N chartL : ℕ) (gs : List GraftedDecoder) :
    ∀ a ∈ Expr.capAddrs (islandJE ta ea ws lab A ad N chartL gs), a = ta.dualStrand := by
  intro a ha
  simp only [islandJE, TreeAddrs.enlargedTree, Expr.capAddrs, List.nil_append] at ha
  exact ta.capAddrs_enlargedComb ea ws lab A 0 gs a ha

end TreeAddrs

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The owner of a retired root tree has no circle cut when the strands are rails**
(Lemmas 14.22 and 14.36): its only caps
close the dual strand, whose word is one letter of the strand of its shore. -/
theorem nodeCutCount_owner (lab : IslandShape → ℕ) (hrail : ∀ b, rail (T.L.strand b, true) = true) (m : Macro)
    (wf : m.WellFormed) (t : RootTree) (good : t.Good T (macroWord m)) (sub : (t.nodes T).Subperm m.2.2) {ℓ : ℕ}
    (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ) :
    nodeCutCount listOne tsrc rail (m.1 ++ islandProgramE m.address m.1.length N ℓ t)
      (t.owner T lab m N chartL ω ℓ) = 0 := by
  have hfits := (RootTree.ownerFits T t m wf good sub hℓ N).2.1
  unfold nodeCutCount
  rw [RootTree.owner_fst]
  refine Expr.cutCount_eq_zero_of_railCaps _ listOne tsrc rail
    (RootTree.owner_within T lab m N chartL ω ℓ t _ (RootTree.owner_fst T lab m N chartL ω ℓ t)) ?_
  intro a ha x hx
  have ha' : a ∈ Expr.capAddrs (t.ownerMap T lab m N chartL ℓ) := by
    simp only [Expr.capAddrs, islandVacua] at ha
    split_ifs at ha <;> simpa [Expr.capAddrs] using ha
  rw [TreeAddrs.capAddrs_islandJE _ _ _ _ _ _ _ _ _ a ha', hfits.dualStrand, List.mem_singleton] at hx
  rw [hx]
  exact hrail t.shore

/-- **The retirement of a root tree keeps the number of circle cuts when the strands are rails** (Lemma 14.22): the
nodes of the tree are coupons and the owner has no circle cut. -/
theorem nodeCutSum_retireState (lab : IslandShape → ℕ) (hrail : ∀ b, rail (T.L.strand b, true) = true)
    (s : MacroState) (wf : s.1.WellFormed) (t : RootTree) (good : t.Good T (macroWord s.1))
    (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ) :
    nodeCutSum listOne tsrc rail (T.retireState lab s t N chartL ω ℓ).1.1 (T.retireState lab s t N chartL ω ℓ).1.2.2 =
      nodeCutSum listOne tsrc rail s.1.1 s.1.2.2 := by
  have hnodes : (T.retireState lab s t N chartL ω ℓ).1.2.2 = eraseAll s.1.2.2 (t.nodes T) ++
      [t.owner T lab s.1 N chartL ω ℓ] := rfl
  have hwords : (T.retireState lab s t N chartL ω ℓ).1.1 = s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t :=
    rfl
  have hcoup : ∀ v ∈ t.nodes T, ∃ l, v.1 = .inl l := by
    intro v hv
    simp only [RootTree.nodes, List.mem_cons, List.mem_flatMap] at hv
    rcases hv with rfl | ⟨g, -, hv⟩
    · exact ⟨_, rfl⟩
    · simp only [GraftedDecoder.nodes, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · suffices ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes (T.strip g.shore) prev links, ∃ l, v.1 = .inl l
          from this _ _ v hv
        intro prev links
        induction links generalizing prev with
        | nil => intro v hv; exact absurd hv List.not_mem_nil
        | cons l rest ih =>
            intro v hv
            obtain ⟨y₁, y₂, next, fromRoot⟩ := l
            simp only [linkNodes, List.mem_cons] at hv
            rcases hv with rfl | hv
            · split_ifs <;> exact ⟨_, rfl⟩
            · exact ih next v hv
      · exact ⟨_, rfl⟩
  have hR0 : nodeCutSum listOne tsrc rail s.1.1 (t.nodes T) = 0 := nodeCutSum_coupons listOne tsrc rail _ hcoup
  have herase := sum_eraseAll_of_subperm sub (nodeCutCount listOne tsrc rail s.1.1)
  rw [hnodes, hwords, nodeCutSum_append_nodes, nodeCutSum_singleton,
    T.nodeCutCount_owner listOne tsrc rail lab hrail s.1 wf t good sub hℓ N chartL ω, Nat.add_zero,
    nodeCutSum_append listOne tsrc rail _ (vs := eraseAll s.1.2.2 (t.nodes T))
      fun v hv => wf.recipes v ((eraseAll_sublist' _ _).subset hv)]
  unfold nodeCutSum at hR0 ⊢
  omega

/-- **Deleting a bare COPY node keeps the number of circle cuts.** -/
theorem nodeCutSum_deleteBareState (s : MacroState) :
    nodeCutSum listOne tsrc rail (T.deleteBareState s).1.1 (T.deleteBareState s).1.2.2 =
      nodeCutSum listOne tsrc rail s.1.1 s.1.2.2 :=
  nodeCutSum_erase listOne tsrc rail s.1.1 s.1.2.2 (nodeCutCount_inl listOne tsrc rail s.1.1 rfl)

variable [DecidableEq K]

/-- **The retirement keeps the number of circle cuts when the strands are rails** (Lemma 14.22): each step
deletes a bare COPY node or retires a root tree. -/
theorem nodeCutSum_retireAll {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    (hrail : ∀ b, rail (T.L.strand b, true) = true) {s : MacroState} (h : StateWithDetached T entrance M s) :
    nodeCutSum listOne tsrc rail (T.retireAll X I s).1.1 (T.retireAll X I s).1.2.2 =
      nodeCutSum listOne tsrc rail s.1.1 s.1.2.2 := by
  obtain ⟨hostIn, legs, detached, physical, old, shape⟩ := h
  refine T.retireRun_induction ι hι I cand cubes apart col
    (fun a b => nodeCutSum listOne tsrc rail b.1.1 b.1.2.2 = nodeCutSum listOne tsrc rail a.1.1 a.1.2.2)
    (fun _ => rfl) (fun _ _ _ h₁ h₂ => h₂.trans h₁) ?_ ?_ s.1.2.2.length detached s physical old
    shape.detached_length_le shape
  · intro a _ _ _ _ _
    exact T.nodeCutSum_deleteBareState listOne tsrc rail a
  · intro a _ _ _ t ω ℓ shape' _ hℓ good sub _
    exact T.nodeCutSum_retireState listOne tsrc rail T.islandLabel hrail a shape'.wellFormed t good sub hℓ _ _ ω

end ReplayTable

end SymPlGH.Record.Direct
