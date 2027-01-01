module

public import SymPlGH.Even.Direct.StemInsertWritten
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAWritten
public import SymPlGH.Even.Direct.Bigon.BigonSeparation

/-!
# The written drawing after the clearing of the stem of a black dart through its COPY node

See Section 14. In a written drawing whose COPY node at the vertex of `i` reads the root of
`i` first and then the roots of the other black darts `ds` at the vertex, the clearing of the stem of `i`
(`clearOpt`) leaves the stem of `i` bare, its corner leg a leg of the COPY node, and puts one strip of the moved chain at
the root of every other dart of the vertex: its new root is the new leg of the chain at its old root (`clearLeg`), and
its stem begins with the strip read towards the root (`clearLinks`). The two junctions of the bundle join the old nodes.
The drawing after the step writes the same live map (`clearRoot_written`).

* `clearedRoot`, `clearedStem`, `flatMap_perm_of_sub`, `ReplayTable.clearRoot_written`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The roots after the clearing of the stem of `i` with the chain `ts`: the corner leg `e` of `i`, the new legs of the
chain at the other roots. -/
def clearedRoot (root : ℕ → ℕ) (i e : ℕ) (ts : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  if k = i then e else clearLeg (revChain ts) (root k)

/-- The stems after the clearing of the stem of `i` with the chain `ts` from the bundle `B`: the stem of `i` bare, the
moved strip first on the stem of every other dart at the vertex. -/
def clearedStem (root : ℕ → ℕ) (stem : ℕ → List StripLink) (i B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    List StripLink :=
  if k = i then [] else ((clearLinks B (revChain ts)).lookup (root k)).toList ++ stem k

/-- Looking up a key that does not occur gives nothing. -/
alias lookup_none_of_not_mem' := SymPlGH.Record.Direct.lookup_eq_none_of_not_mem

/-- A flat map over a list is a flat map over a sublist outside which the map is empty. -/
theorem flatMap_perm_of_sub {α : Type} (g : ℕ → List α) (L S : List ℕ) (ndL : L.Nodup) (ndS : S.Nodup)
    (sub : ∀ x ∈ S, x ∈ L) (off : ∀ x ∈ L, x ∉ S → g x = []) : (L.flatMap g).Perm (S.flatMap g) := by
  have sp := perm_split L S ndL ndS sub
  refine (sp.flatMap_right g).trans ?_
  rw [List.flatMap_append]
  have : (L.filter fun x => decide (x ∉ S)).flatMap g = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun x hx => ?_
    obtain ⟨hx, hS⟩ := List.mem_filter.mp hx
    exact off x hx (of_decide_eq_true hS)
  rw [this, List.append_nil]

/-- Two lists in a set on which a map is injective are equal when their images are. -/
theorem list_eq_of_map_injOn {f : ℕ → ℕ} {S : List ℕ} (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∀ l₁ l₂ : List ℕ, (∀ x ∈ l₁, x ∈ S) → (∀ x ∈ l₂, x ∈ S) → l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, h => by
      simp only [List.map_cons,List.cons.injEq] at h
      rw [inj a (h₁ a List.mem_cons_self) b (h₂ b List.mem_cons_self) h.1,
        list_eq_of_map_injOn inj l₁ l₂ (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
          (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) h.2]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option maxHeartbeats 1600000 in
/-- **The clearing of the stem of a black dart through its COPY node** (Section 14): value, the written
drawing after the step, and the ribbons kept and created. -/
theorem clearRoot_written (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ds : List ℕ) (hl : legs (M.vertex i) = root i :: ds.map root)
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (ne : stem i ≠ [])
    (ts : List (ℕ × ℕ × ℕ)) (tsne : ts ≠ []) (tsOthers : ts.map (·.1) = ds.map root) (B B' e₀ : ℕ)
    (tsOut : chainOut B ts = B') (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst) (BB' : B ≠ B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    let m' := T.clearOpt m (M.shore i) (root i) (stem i) ts B B' e₀
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧
      WrittenData T M m' hostIn (Function.update legs (M.vertex i) (legName (M.name i) :: ts.map (·.2.1)))
        (T.stemPhysical M (clearedRoot root i (legName (M.name i)) ts) (clearedStem root stem i B ts) fringe)
        (old ++ bundleJunctions m (stem i) B B' e₀) (clearedRoot root i (legName (M.name i)) ts)
        (clearedStem root stem i B ts) fringe ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ clearRemoved (root i) (stem i) →
        e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∧
      (∀ e ∈ m'.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ clearFresh (stem i) ts B B') ∧
      WordsVia m m' (fun e w =>
        (stem i ≠ [] ∧ (e = B ∨ e = B' ∨ e ∈ chainMiddles ts) ∧ w = crossWord (macroWord m) (chainCross (stem i))) ∨
          (stem i ≠ [] ∧ e ∈ ts.map (·.2.1) ∧ w = macroWord m (root i))) ∧
      (m'.1.length ≥ m.1.length ∧ ∀ x < m.1.length, m'.1.word x = m.1.word x) ∧
      (m.toMap.IsPlanar → m'.toMap.IsPlanar) ∧
      (∃ X : List MacroVertex, m.2.2.Perm ((copyNode T.L (root i :: ds.map root) ::
          linkNodes (T.strip (M.shore i)) (root i) (stem i)) ++ X) ∧
        (ds.map root ++ (linkLegs (root i) (stem i) ++ chainYs (stem i))).Nodup ∧
        ∀ o ∈ ds.map root, macroWord m o = [(T.L.strand (M.shore i),false)]) := by
  intro m'
  have col := W.coloured
  have sh := W.shored
  obtain ⟨ilt, ib⟩ := (M.mem_blackDarts i).mp hi
  have vi : M.vertex i ∈ M.vertexReps := col.vertex_mem_reps i ilt
  -- the separation of the slots
  obtain ⟨ndG, sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys
    W.ends W.copyLegs W.paths
  set P := shapePiece M root stem fringe with hP
  set SL := shapeSlots M with hSL
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ SL := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j k' j' e, k < 3 → j ∈ M.blackDarts → k' < 3 → j' ∈ M.blackDarts → (k,j) ≠ (k',j') →
      e ∈ P (k,j) → e ∈ P (k',j') → False := fun k j k' j' e hk hj hk' hj' n h h' =>
    slot_apart P SL ndG (slotIn k j hk hj) (slotIn k' j' hk' hj') n h h'
  have GO : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → e ∉ O := fun k j e hk hj he =>
    sepG e (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,he⟩)
  have ysO : ∀ k ∈ M.blackDarts, ∀ e ∈ chainYs (stem k), e ∈ O := fun k hk e he =>
    List.mem_flatMap.mpr ⟨k,hk,List.mem_append_left _ he⟩
  have rootsApart : ∀ j ∈ M.blackDarts, ∀ k ∈ M.blackDarts, j ≠ k → root j ≠ root k := by
    intro j hj k hk jk e
    exact apart 0 j 0 k (root j) (by omega) hj (by omega) hk (by simp [jk]) (head_mem_linkLegs _ _)
      (e ▸ head_mem_linkLegs _ _)
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have namesB := fun k (hk : k ∈ M.blackDarts) => W.names_of_black T hk
  -- the darts at the vertex of `i`
  have ndI : (i :: ds).Nodup := hds.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have dsSub : ∀ k ∈ ds, k ∈ M.blackDarts ∧ M.vertex k = M.vertex i := by
    intro k hk
    have := List.mem_filter.mp (hds.subset (List.mem_cons_of_mem _ hk))
    exact ⟨this.1, of_decide_eq_true this.2⟩
  have iNotDs : i ∉ ds := (List.nodup_cons.mp ndI).1
  have ndDs : ds.Nodup := (List.nodup_cons.mp ndI).2
  have ndRoots : (ds.map root).Nodup := by
    refine ndDs.map_on fun a ha b hb e => ?_
    by_contra ab
    exact rootsApart a (dsSub a ha).1 b (dsSub b hb).1 ab e
  have shoreDs : ∀ k ∈ ds, M.shore k = M.shore i := fun k hk =>
    shore_of_vertex col sh ((M.mem_blackDarts k).mp (dsSub k hk).1).1 ilt (dsSub k hk).2
  have atV : ∀ k ∈ M.blackDarts, M.vertex k = M.vertex i → k = i ∨ k ∈ ds := by
    intro k hk v
    have := hds.symm.subset (List.mem_filter.mpr ⟨hk, by simpa using v⟩)
    exact List.mem_cons.mp this
  have offV : ∀ k ∈ M.blackDarts, k ≠ i → k ∉ ds → root k ∉ ds.map root := by
    intro k hk ki kd h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    exact rootsApart j (dsSub j hj).1 k hk (fun h' => kd (h' ▸ hj)) e
  have rootI : root i ∉ ds.map root := by
    intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    exact rootsApart j (dsSub j hj).1 i hi (fun h' => iNotDs (h' ▸ hj)) e
  -- the chain moved through the COPY node
  have revFst : (revChain ts).map (·.1) = (ds.map root).reverse := by rw [revChain_fst, tsOthers]
  have ndRev : ((revChain ts).map (·.1)).Nodup := by rw [revFst]; exact List.nodup_reverse.mpr ndRoots
  have outs : chainMiddles ts ++ [B'] = ts.map (·.2.2) := by rw [← tsOut]; exact chainMiddles_last' ts B tsne
  have revOuts : (revChain ts).map (·.2.2) = ts.map (·.2.2) := revChain_out ts
  have ndOuts : (B :: ts.map (·.2.2)).Nodup := by
    rw [← outs]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨(List.nodup_append.mp ndts).2.1,
      List.nodup_singleton _, fun a ha c hc e => ?_⟩⟩
    · rcases List.mem_append.mp h with h | h
      · exact (tsFresh B (List.mem_append_right _ h)).2.1 rfl
      · exact BB' (List.mem_singleton.mp h)
    · rw [List.mem_singleton.mp hc] at e
      exact (tsFresh a (List.mem_append_right _ ha)).2.2 e
  have newLegs : ∀ k ∈ ds, clearLeg (revChain ts) (root k) ∈ ts.map (·.2.1) := by
    intro k hk
    rw [revChain_legs ts (by rw [tsOthers]; exact ndRoots), tsOthers]
    exact List.mem_map_of_mem (List.mem_map_of_mem hk)
  have lookDs : ∀ k ∈ ds, ∃ l, (clearLinks B (revChain ts)).lookup (root k) = some l ∧ l.2.2.1 = root k ∧
      l.2.2.2 = false ∧ l.1 ∈ B :: ts.map (·.2.2) ∧ l.2.1 ∈ ts.map (·.2.2) ∧ l.1 ≠ l.2.1 := by
    intro k hk
    have hr : root k ∈ (revChain ts).map (·.1) := by
      rw [revFst, List.mem_reverse]; exact List.mem_map_of_mem hk
    obtain ⟨l, hl, e₁, e₂, m₁, m₂, -, nd'⟩ := clearLinks_lookup B (revChain ts) (root k) hr
    rw [revOuts] at m₁ m₂ nd'
    exact ⟨l, hl, e₁, e₂, m₁, m₂, nd' ndOuts⟩
  have lookOff : ∀ r, r ∉ ds.map root → (clearLinks B (revChain ts)).lookup r = none ∧ clearLeg (revChain ts) r = r := by
    intro r hr
    have hr' : r ∉ (revChain ts).map (·.1) := by rw [revFst, List.mem_reverse]; exact hr
    refine ⟨?_, ?_⟩
    · refine lookup_none_of_not_mem' _ r ?_
      intro h
      apply hr'
      have key : ∀ (y : ℕ) (us : List (ℕ × ℕ × ℕ)), (clearLinks y us).map Prod.fst = us.map (·.1) := by
        intro y us
        induction us generalizing y with
        | nil => rfl
        | cons u us ih => obtain ⟨o, f, w⟩ := u; simp [clearLinks, ih]
      rwa [key] at h
    · unfold clearLeg
      have : (revChain ts).find? (fun t => t.1 = r) = none := by
        refine List.find?_eq_none.mpr fun t ht e => hr' ?_
        exact List.mem_map.mpr ⟨t, ht, by simpa using e⟩
      rw [this]; rfl
  -- the words of the stem of `i` and the legs at the vertex
  have cw := W.chains i hi
  have wOthers : ∀ o ∈ ds.map root, macroWord m o = [(T.L.strand (M.shore i),false)] := by
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho
    rw [← shoreDs k hk]
    exact (W.chains k (dsSub k hk).1).1 _ (head_mem_linkLegs _ _)
  have ndLegs : (linkLegs (root i) (stem i)).Nodup := (List.nodup_flatMap.mp ndG).1 _ (slotIn 0 i (by omega) hi)
  have nd : (ds.map root ++ (linkLegs (root i) (stem i) ++ chainYs (stem i))).Nodup := by
    refine List.nodup_append.mpr ⟨ndRoots, List.nodup_append.mpr ⟨ndLegs, W.stemYs i hi, fun a ha b hb e => ?_⟩,
      fun a ha b hb e => ?_⟩
    · subst e; exact GO 0 i a (by omega) hi ha (ysO i hi a hb)
    · subst e
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      have ki : k ≠ i := fun h => iNotDs (h ▸ hk)
      rcases List.mem_append.mp hb with hb | hb
      · exact apart 0 k 0 i (root k) (by omega) (dsSub k hk).1 (by omega) hi
          (by simp [ki]) (head_mem_linkLegs _ _) hb
      · exact GO 0 k (root k) (by omega) (dsSub k hk).1 (head_mem_linkLegs _ _) (ysO i hi _ hb)
  -- the layout before the step
  set CR := (M.vertexReps.filter fun x => decide (x ∉ [M.vertex i])).map fun x => copyNode T.L (legs x) with hCR
  set rest := (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k =>
    linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T)) with hrest
  set X := M.corners T.L hostIn ++ CR ++ ((fringe i).flatMap (FringeLeaf.nodes T) ++ rest) ++ old with hX
  have hn : m.2.2.Perm ((copyNode T.L (root i :: ds.map root) :: linkNodes (T.strip (M.shore i)) (root i) (stem i)) ++ X) := by
    refine (W.bundleLayout hi).trans ?_
    have c := copies_perm M T.L legs vi
    rw [hl] at c
    have big := (List.Perm.refl (linkNodes (T.strip (M.shore i)) (root i) (stem i))).append
      ((((List.Perm.refl (M.corners T.L hostIn)).append c).append (List.Perm.refl
        ((fringe i).flatMap (FringeLeaf.nodes T) ++ rest))).append (List.Perm.refl old))
    refine big.trans ?_
    rw [List.perm_iff_count]; intro z
    simp only [hX, hCR, hrest, List.count_append, List.count_cons, List.cons_append]
    omega
  have inRoot : root i ∈ m.2.1.map Prod.fst := stem_in i hi _ (List.mem_append_left _ (head_mem_linkLegs _ _))
  have rootOut : root i ∉ (linkLegs (root i) (stem i)).tail.dropLast := by
    intro h
    have := linkLegs_eq_cons_tail (root i) (stem i)
    rw [this] at ndLegs
    exact (List.nodup_cons.mp ndLegs).1 (List.dropLast_subset _ h)
  have inCross : ∀ e ∈ (chainCross (stem i)).map Prod.fst, e ∈ m.2.1.map Prod.fst := fun e he =>
    stem_in i hi e (List.mem_append_right _ (chainCross_ys _ e he))
  obtain ⟨v, wf', n', keep, names, plen, pword⟩ := T.clearOpt_spec m W.wf (M.shore i) (root i) (ds.map root) (stem i)
    X hn nd cw wOthers B B' e₀ BNew B'New BB' empty helen (fun W h => T.matesOn_old W h) ts tsne tsOthers tsOut
    tsFresh ndts
  obtain ⟨-, words⟩ := T.clearOpt_words m (NamesOK.of_wellFormed W.wf) (M.shore i) (root i) (stem i) ts B B' e₀
    inRoot rootOut inCross BNew B'New BB' tsFresh ndts
  have planar' : m.toMap.IsPlanar → m'.toMap.IsPlanar := fun planar =>
    clearOpt_isPlanar T m W.wf (M.shore i) (root i) (ds.map root) (stem i) X hn nd B B' e₀ BNew B'New BB' ts tsne
      tsOthers tsOut tsFresh ndts n' planar
  refine ⟨v, ?_, keep, names, words, ⟨by rw [plen]; omega, pword⟩, planar', X, hn, nd, wOthers⟩
  -- the ribbons kept by the step
  have remIn : ∀ e ∈ clearRemoved (root i) (stem i), e ∈ P (0,i) := by
    intro e he
    simp only [clearRemoved, ne, ↓reduceIte, List.mem_cons] at he
    rcases he with rfl | he
    · exact head_mem_linkLegs _ _
    · exact List.mem_of_mem_tail (List.dropLast_subset _ he)
  have offSlot : ∀ k j e, k < 3 → j ∈ M.blackDarts → (k,j) ≠ (0,i) → e ∈ P (k,j) → e ∉ clearRemoved (root i) (stem i) :=
    fun k j e hk hj n he hr => apart k j 0 i e hk hj (by omega) hi n he (remIn e hr)
  have offO : ∀ e ∈ O, e ∉ clearRemoved (root i) (stem i) := fun e he hr => GO 0 i e (by omega) hi (remIn e hr) he
  have kw : ∀ e ∈ m.2.1.map Prod.fst, e ∉ clearRemoved (root i) (stem i) → macroWord m' e = macroWord m e :=
    fun e he hr => (keep e he hr).2
  have offLeaf : ∀ k ∈ M.blackDarts, ∀ f ∈ fringe k, ∀ e ∈ leafRibbons f, e ∉ clearRemoved (root i) (stem i) := by
    intro k hk f hf e he
    rcases mem_leafRibbons he with h | h | h
    · exact offSlot 1 k e (by omega) hk (by simp) (by rw [h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    · exact offSlot 2 k e (by omega) hk (by simp) (List.mem_flatMap.mpr ⟨f, hf, h⟩)
    · exact offO e (List.mem_flatMap.mpr ⟨k, hk, List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, h⟩)⟩)
  have offStem : ∀ k ∈ M.blackDarts, k ≠ i → ∀ e ∈ linkLegs (root k) (stem k) ++ chainYs (stem k),
      e ∉ clearRemoved (root i) (stem i) := by
    intro k hk ki e he
    rcases List.mem_append.mp he with h | h
    · exact offSlot 0 k e (by omega) hk (by simp [ki]) h
    · exact offO e (ysO k hk e h)
  have offYs : ∀ e ∈ chainYs (stem i), e ∉ clearRemoved (root i) (stem i) := fun e he => offO e (ysO i hi e he)
  have hend : linkEnd (root i) (stem i) = legName (M.name i) := W.ends i hi
  have endOff : legName (M.name i) ∉ clearRemoved (root i) (stem i) := by
    simp only [clearRemoved, ne, ↓reduceIte, List.mem_cons, not_or]
    refine ⟨fun h => ?_, fun h => linkEnd_not_tail_dropLast _ _ ndLegs (hend ▸ h)⟩
    -- the root is not the corner leg of a nonempty stem
    obtain ⟨⟨y₁, y₂, nx, fr⟩, rest₀, hst⟩ := List.exists_cons_of_ne_nil ne
    have hm : linkEnd (root i) (stem i) ∈ (linkLegs (root i) (stem i)).tail := by
      rw [hst]; simp only [linkLegs, linkEnd, List.tail_cons]; exact linkEnd_mem _ _
    have e : linkEnd (root i) (stem i) = root i := hend.trans h
    rw [e] at hm
    rw [linkLegs_eq_cons_tail] at ndLegs
    exact (List.nodup_cons.mp ndLegs).1 hm
  -- the new wires and legs
  have wiresNew : ∀ x ∈ B :: ts.map (·.2.2), x ∉ m.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact BNew
    rw [← outs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (tsFresh x (List.mem_append_right _ hx)).1
    · rw [List.mem_singleton.mp hx]; exact B'New
  have legsNew : ∀ x ∈ ts.map (·.2.1), x ∉ m.2.1.map Prod.fst := fun x hx =>
    (tsFresh x (List.mem_append_left _ hx)).1
  have legNotWire : ∀ x ∈ ts.map (·.2.1), x ∉ B :: ts.map (·.2.2) := by
    intro x hx hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (tsFresh x (List.mem_append_left _ hx)).2.1 rfl
    rw [← outs] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact (List.nodup_append.mp ndts).2.2 x hx x hw rfl
    · exact (tsFresh x (List.mem_append_left _ hx)).2.2 (List.mem_singleton.mp hw)
  -- the layout after the step
  set ξ := chainCross (stem i) with hξ
  have extra : T.clearExtra m (M.shore i) (stem i) ts B B' e₀ =
      bundleJunctions m (stem i) B B' e₀ ++ stripChain (T.strip (M.shore i)) B (revChain ts) := by
    simp only [clearExtra, ne, ↓reduceIte, bundleJunctions]
  have others : clearOthers (stem i) (ds.map root) ts = ts.map (·.2.1) := by simp [clearOthers, ne]
  rw [extra, others, hend] at n'
  set root' := clearedRoot root i (legName (M.name i)) ts with hroot'
  set stem' := clearedStem root stem i B ts with hstem'
  have rootK : ∀ k, k ≠ i → root' k = clearLeg (revChain ts) (root k) := fun k ki => by
    simp [hroot', clearedRoot, ki]
  have stemK : ∀ k, k ≠ i → stem' k = ((clearLinks B (revChain ts)).lookup (root k)).toList ++ stem k := fun k ki => by
    simp [hstem', clearedStem, ki]
  have rootI' : root' i = legName (M.name i) := by simp [hroot', clearedRoot]
  have stemI' : stem' i = [] := by simp [hstem', clearedStem]
  have notAt : ∀ k ∈ M.blackDarts, k ≠ i → k ∉ ds → root' k = root k ∧ stem' k = stem k := by
    intro k hk ki kd
    obtain ⟨l₁, l₂⟩ := lookOff (root k) (offV k hk ki kd)
    rw [rootK k ki, stemK k ki, l₁, l₂]
    simp
  set E : ℕ → List MacroVertex := fun k =>
    linkNodes (T.strip (M.shore k)) (clearLeg (revChain ts) (root k)) ((clearLinks B (revChain ts)).lookup (root k)).toList
    with hE
  have restNew : ((M.blackDarts.filter fun k => decide (k ≠ i)).flatMap fun k =>
      linkNodes (T.strip (M.shore k)) (root' k) (stem' k) ++ (fringe k).flatMap (FringeLeaf.nodes T)).Perm
      (rest ++ stripChain (T.strip (M.shore i)) B (revChain ts)) := by
    have e₁ : ((M.blackDarts.filter fun k => decide (k ≠ i)).flatMap fun k =>
        linkNodes (T.strip (M.shore k)) (root' k) (stem' k) ++ (fringe k).flatMap (FringeLeaf.nodes T)) =
        (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap fun k =>
          E k ++ (linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T)) := by
      refine List.flatMap_congr fun k hk => ?_
      have ki : k ≠ i := of_decide_eq_true (List.mem_filter.mp hk).2
      rw [rootK k ki, stemK k ki, linkNodes_clearPrefix, List.append_assoc]
    rw [e₁]
    refine (flatMap_append_perm E _ _).trans ?_
    rw [← hrest]
    refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
    have s₁ : ((M.blackDarts.filter fun k => decide (k ≠ i)).flatMap E).Perm (ds.flatMap E) := by
      refine flatMap_perm_of_sub E _ ds (M.blackDarts_nodup.filter _) ndDs (fun k hk => ?_) (fun k hk kd => ?_)
      · exact List.mem_filter.mpr ⟨(dsSub k hk).1, by simpa using fun h : k = i => iNotDs (h ▸ hk)⟩
      · obtain ⟨hk', ki⟩ := List.mem_filter.mp hk
        have ki' : k ≠ i := of_decide_eq_true ki
        obtain ⟨l₁, -⟩ := lookOff (root k) (offV k hk' ki' kd)
        simp [hE, l₁, linkNodes]
    refine s₁.trans ?_
    have e₂ : ds.flatMap E = (ds.map root).flatMap fun r =>
        linkNodes (T.strip (M.shore i)) (clearLeg (revChain ts) r) ((clearLinks B (revChain ts)).lookup r).toList := by
      rw [List.flatMap_map]
      refine List.flatMap_congr fun k hk => ?_
      simp only [hE, shoreDs k hk]
    rw [e₂, stripChain_clearLinks _ B (revChain ts) ndRev, revFst]
    exact (List.reverse_perm _).symm.flatMap_right _
  have physNew : (T.stemPhysical M root' stem' fringe).Perm
      ((fringe i).flatMap (FringeLeaf.nodes T) ++ (rest ++ stripChain (T.strip (M.shore i)) B (revChain ts))) := by
    refine (T.stemPhysical_split M root' stem' fringe hi).trans ?_
    rw [rootI', stemI']
    simp only [linkNodes, List.nil_append]
    exact List.Perm.append_left _ restNew
  have wf'' : m'.WellFormed := wf'
  have inM' : ∀ v ∈ m'.2.2, ∀ p ∈ v.2, p.1 ∈ m'.2.1.map Prod.fst := fun v hv p hp => wf''.ports v hv p hp
  have copyIn : copyNode T.L (legName (M.name i) :: ts.map (·.2.1)) ∈ m'.2.2 :=
    n'.symm.subset (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have chainIn : ∀ v ∈ stripChain (T.strip (M.shore i)) B (revChain ts), v ∈ m'.2.2 := fun v hv =>
    n'.symm.subset (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hv)))
  have legIn' : ∀ x ∈ ts.map (·.2.1), x ∈ m'.2.1.map Prod.fst := by
    intro x hx
    have hx' : x ∈ (copyNode T.L (legName (M.name i) :: ts.map (·.2.1))).2.map Prod.fst := by
      rw [ports_copyNode]; exact List.mem_cons_of_mem _ hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx'
    exact inM' _ copyIn p hp
  have wordLeg : ∀ x ∈ ts.map (·.2.1), macroWord m' x = [(T.L.strand (M.shore i),false)] := by
    intro x hx
    rcases words x (legIn' x hx) with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
    · exact absurd h (legsNew x hx)
    · rcases h with rfl | rfl | h
      · exact absurd (List.mem_cons_self) (legNotWire _ hx)
      · exact absurd (by rw [← outs]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
          (legNotWire _ hx)
      · exact absurd (by rw [← outs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h)) (legNotWire _ hx)
    · rw [h]; exact cw.1 _ (head_mem_linkLegs _ _)
  -- the moved strip of a dart at the vertex
  have movedIn : ∀ k ∈ ds, ∀ l, (clearLinks B (revChain ts)).lookup (root k) = some l →
      l.1 ∈ m'.2.1.map Prod.fst ∧ l.2.1 ∈ m'.2.1.map Prod.fst := by
    intro k hk l hl
    obtain ⟨l', hl', e₁, e₂, -, -, -⟩ := lookDs k hk
    rw [hl] at hl'
    obtain rfl := Option.some.inj hl'
    have node : linkNodes (T.strip (M.shore i)) (clearLeg (revChain ts) (root k)) [l] ⊆
        stripChain (T.strip (M.shore i)) B (revChain ts) := by
      rw [stripChain_clearLinks _ B (revChain ts) ndRev]
      intro v hv
      refine List.mem_flatMap.mpr ⟨root k, by rw [revFst, List.mem_reverse]; exact List.mem_map_of_mem hk, ?_⟩
      rw [hl]; exact hv
    obtain ⟨a, w, o, fr⟩ := l
    simp only at e₁ e₂
    subst e₁ e₂
    have sv : stripNode (T.strip (M.shore i)) (root k) a w (clearLeg (revChain ts) (root k)) ∈ m'.2.2 :=
      chainIn _ (node (by simp [linkNodes]))
    refine ⟨inM' _ sv (a, false) (by simp [stripNode]), inM' _ sv (w, true) (by simp [stripNode])⟩
  have wordWire : ∀ x ∈ B :: ts.map (·.2.2), x ∈ m'.2.1.map Prod.fst →
      macroWord m' x = crossWord (macroWord m) ξ := by
    intro x hx hx'
    rcases words x hx' with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact absurd h (wiresNew x hx)
    · exact h
    · exact absurd hx (legNotWire x h)
  have cross := W.crossWord_props hi (chainCross_ys (stem i))
  -- the `Y` ribbons of the new stems
  have ysNew : ∀ k ∈ M.blackDarts, ∀ z, z ∈ chainYs (stem' k) →
      (k ≠ i ∧ z ∈ chainYs (stem k)) ∨ (k ∈ ds ∧ z ∈ B :: ts.map (·.2.2) ∧ z ∈ m'.2.1.map Prod.fst) := by
    intro k hk z hz
    by_cases ki : k = i
    · subst ki; rw [stemI'] at hz; exact absurd hz (by simp [chainYs])
    by_cases kd : k ∈ ds
    · rw [stemK k ki, chainYs_append'] at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨l, hl, -, -, m₁, m₂, -⟩ := lookDs k kd
        rw [hl] at hz
        have mi := movedIn k kd l hl
        simp only [Option.toList_some, chainYs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inr ⟨kd, m₁, mi.1⟩
        · exact Or.inr ⟨kd, List.mem_cons_of_mem _ m₂, mi.2⟩
      · exact Or.inl ⟨ki, hz⟩
    · rw [(notAt k hk ki kd).2] at hz
      exact Or.inl ⟨ki, hz⟩
  have inputIn : ∀ f : FringeLeaf, f.input ∈ leafRibbons f := fun f => List.mem_cons_of_mem _ List.mem_cons_self
  refine {
    wf := wf'
    coloured := col
    shored := sh
    nodes := ?_
    phys := List.Perm.refl _
    ends := fun k hk => ?_
    copyLegs := fun u hu => ?_
    copy_rot := fun u hu => ?_
    paths := W.paths
    chains := fun k hk => ?_
    leaves := fun k hk f hf => ?_
    hostWord := fun k hk => ?_
    hostOutWord := fun k hk f hf => ?_
    stemOld := fun k hk j hj f hf z hz => ?_
    stemYs := fun k hk => ?_
    stemsApart := fun k hk j hj vne z hz => ?_
    leafOlds := W.leafOlds }
  · -- the nodes
    refine n'.trans ?_
    have c := copies_update_perm M T.L legs vi (legName (M.name i) :: ts.map (·.2.1))
    have big := ((((List.Perm.refl (M.corners T.L hostIn)).append c).append (List.Perm.refl
      (([] : List (List ℕ)).map (copyNode T.L)))).append physNew).append
        (List.Perm.refl (old ++ bundleJunctions m (stem i) B B' e₀))
    refine List.Perm.trans ?_ big.symm
    rw [List.perm_iff_count]; intro z
    simp only [hX, hCR, List.map_nil, List.append_nil, List.count_append, List.count_cons, List.count_nil]
    omega
  · by_cases ki : k = i
    · subst ki; rw [rootI', stemI']; rfl
    · rw [rootK k ki, stemK k ki, linkEnd_clearPrefix]; exact W.ends k hk
  · by_cases e : u = M.vertex i
    · subst e
      rw [Function.update_self]
      refine List.Perm.trans ?_ (hds.map root')
      rw [List.map_cons, rootI']
      refine List.Perm.cons _ (List.Perm.of_eq ?_)
      rw [revChain_legs ts (by rw [tsOthers]; exact ndRoots), tsOthers, List.map_map]
      refine List.map_congr_left fun k hk => ?_
      simp only [Function.comp_apply]
      exact (rootK k (fun h => iNotDs (h ▸ hk))).symm
    · rw [Function.update_of_ne e]
      refine (W.copyLegs u hu).trans (List.Perm.of_eq (List.map_congr_left fun k hk => ?_))
      obtain ⟨hk', hv⟩ := List.mem_filter.mp hk
      have hv' : M.vertex k = u := of_decide_eq_true hv
      have ki : k ≠ i := fun h => e (by rw [← hv', h])
      have kd : k ∉ ds := fun h => e (by rw [← hv', (dsSub k h).2])
      exact (notAt k hk' ki kd).1.symm
  · -- the COPY legs follow the rotation: the cleared node lists the darts of the vertex in the old order
    obtain ⟨bs, p, l, f⟩ := W.copy_rot u hu
    by_cases e : u = M.vertex i
    · subst e
      have memI : ∀ x ∈ i :: ds, x ∈ M.blackDarts := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hi
        · exact (dsSub x hx).1
      have hbs : bs = i :: ds :=
        list_eq_of_map_injOn (fun x hx y hy h => W.root_inj hx hy h) bs (i :: ds)
          (fun x hx => (List.mem_filter.mp (p.subset hx)).1) memI (by rw [← l, hl]; rfl)
      refine ⟨i :: ds, hds, ?_, by rw [← hbs]; exact f⟩
      rw [Function.update_self, List.map_cons, rootI']
      congr 1
      rw [revChain_legs ts (by rw [tsOthers]; exact ndRoots), tsOthers, List.map_map]
      refine List.map_congr_left fun k hk => ?_
      simp only [Function.comp_apply]
      exact (rootK k (fun h => iNotDs (h ▸ hk))).symm
    · refine ⟨bs, p, ?_, f⟩
      rw [Function.update_of_ne e, l]
      refine List.map_congr_left fun k hk => ?_
      obtain ⟨hk', hv⟩ := List.mem_filter.mp (p.subset hk)
      have hv' : M.vertex k = u := of_decide_eq_true hv
      have ki : k ≠ i := fun h => e (by rw [← hv', h])
      have kd : k ∉ ds := fun h => e (by rw [← hv', (dsSub k h).2])
      exact (notAt k hk' ki kd).1.symm
  · by_cases ki : k = i
    · subst ki
      rw [rootI', stemI']
      refine ⟨fun e he => ?_, fun l hl => absurd hl List.not_mem_nil⟩
      simp only [linkLegs, List.mem_singleton] at he
      subst he
      rw [kw _ (namesB k hk).1 endOff, ← hend]
      exact cw.1 _ (linkEnd_mem _ _)
    · have cwk := W.chains k hk
      by_cases kd : k ∈ ds
      · obtain ⟨l, hl, e₁, e₂, m₁, m₂, lne⟩ := lookDs k kd
        have mi := movedIn k kd l hl
        rw [rootK k ki, stemK k ki, hl]
        obtain ⟨a, w, o, fr⟩ := l
        simp only at e₁ e₂ m₁ m₂ mi lne
        subst e₁ e₂
        refine ⟨fun e he => ?_, fun l' hl' => ?_⟩
        · simp only [Option.toList_some, List.singleton_append, linkLegs, List.mem_cons] at he
          rcases he with rfl | he
          · rw [wordLeg _ (newLegs k kd), shoreDs k kd]
          · rw [kw e (stem_in k hk e (List.mem_append_left _ he)) (offStem k hk ki e (List.mem_append_left _ he))]
            exact cwk.1 e he
        · simp only [Option.toList_some, List.singleton_append, List.mem_cons] at hl'
          rcases hl' with rfl | hl'
          · simp only
            rw [wordWire a m₁ mi.1, wordWire w (List.mem_cons_of_mem _ m₂) mi.2]
            exact ⟨rfl, cross.1, cross.2⟩
          · have y₁ : l'.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨l', hl', by simp⟩
            have y₂ : l'.2.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨l', hl', by simp⟩
            rw [kw _ (stem_in k hk _ (List.mem_append_right _ y₁)) (offStem k hk ki _ (List.mem_append_right _ y₁)),
              kw _ (stem_in k hk _ (List.mem_append_right _ y₂)) (offStem k hk ki _ (List.mem_append_right _ y₂))]
            exact cwk.2 l' hl'
      · rw [(notAt k hk ki kd).1, (notAt k hk ki kd).2]
        exact chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (stem_in k hk e he) (offStem k hk ki e he)) cwk
  · obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := W.leaves k hk f hf
    have inL : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∈ leafRibbons f := by
      intro e he
      simp only [leafRibbons,List.mem_cons,List.mem_append]
      rcases List.mem_append.mp he with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    refine ⟨d₁,d₂,chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (leafIn k hk f hf e (inL e he))
      (offLeaf k hk f hf e (inL e he))) d₃,?_,?_⟩
    · rw [kw _ (leafIn k hk f hf _ (inputIn f)) (offLeaf k hk f hf _ (inputIn f))]; exact d₄
    · rw [kw _ (leafIn k hk f hf _ (inputIn f)) (offLeaf k hk f hf _ (inputIn f))]; exact d₅
  · rw [kw _ (namesB k hk).2 (offSlot 1 k _ (by omega) hk (by simp) List.mem_cons_self)]
    exact W.hostWord k hk
  · rw [kw _ (leafIn k hk f hf _ List.mem_cons_self) (offLeaf k hk f hf _ List.mem_cons_self)]
    exact W.hostOutWord k hk f hf
  · have leafOldIn : ∀ y ∈ f.input :: f.links.flatMap (fun l => [l.1,l.2.1]), y ∈ m.2.1.map Prod.fst := by
      intro y h
      refine leafIn j hj f hf _ ?_
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    rcases ysNew k hk z hz with ⟨-, hz'⟩ | ⟨-, hw, -⟩
    · exact W.stemOld k hk j hj f hf z hz'
    · exact fun h => wiresNew z hw (leafOldIn z h)
  · by_cases ki : k = i
    · subst ki; rw [stemI']; exact List.nodup_nil
    by_cases kd : k ∈ ds
    · obtain ⟨l, hl, -, -, m₁, m₂, lne⟩ := lookDs k kd
      rw [stemK k ki, hl]
      simp only [Option.toList_some, List.singleton_append, List.flatMap_cons, List.cons_append, List.nil_append]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, W.stemYs k hk⟩⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨lne, fun h => wiresNew _ m₁ (stem_in k hk _ (List.mem_append_right _ h))⟩
      · exact fun h => wiresNew _ (List.mem_cons_of_mem _ m₂) (stem_in k hk _ (List.mem_append_right _ h))
    · rw [(notAt k hk ki kd).2]; exact W.stemYs k hk
  · rcases ysNew k hk z hz with ⟨ki, hz'⟩ | ⟨kd, hw, -⟩
    · intro hj'
      rcases ysNew j hj z hj' with ⟨-, hj''⟩ | ⟨-, hw', -⟩
      · exact W.stemsApart k hk j hj vne z hz' hj''
      · exact wiresNew z hw' (stem_in k hk _ (List.mem_append_right _ hz'))
    · intro hj'
      have jv : M.vertex j ≠ M.vertex i := fun h => vne (by rw [(dsSub k kd).2, h])
      have ji : j ≠ i := fun h => jv (by rw [h])
      have jd : j ∉ ds := fun h => jv (dsSub j h).2
      rw [(notAt j hj ji jd).2] at hj'
      exact wiresNew z hw (stem_in j hj _ (List.mem_append_right _ hj'))

end ReplayTable

end SymPlGH.Record.Direct
