module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNear

/-!
# The first and the last item read at the first neighbour (Lemma 14.8)

The first neighbour `x` of the contracted vertex, re-rooted at `ra` (`Record.m2Tx`), reads its corners from the white
corner `h` after `ra` to the white corner at `b` (`M2Run.x_contour`). The entry of `ra` reads, after the stretch of
`a`, the contents of `h`, and the entry of `L b` reads, after its stretch, the contents of the corner at `b`; their
items, re-labelled, are items of the re-rooted tree (`M2Run.tx_facts`). So when that tree starts with a crossing, the
entry of `ra` reads its near side first (`M2Run.ra_head`), and the entry of `L b` reads its far side last
(`M2Run.Lb_last`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

theorem right_inv_facePerm (S : PermutationSystem Dt) (w : Dt) : S.right ((facePerm S)⁻¹ w) = S.left⁻¹ w := by
  simp [facePerm, mul_inv_rev, Equiv.Perm.mul_apply]

/-- **The corners of the first neighbour from `ra`**: the white corner `h = L⁻¹ ra` first, a black corner after it,
the white corner at `b` last with a black corner before it. -/
theorem M2Run.x_contour (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ v ∈ st.verts, ∃ rest pre : List Dt,
      CTree.Matches Kt (st.C.shore v.root) v.tree ((r.treeAt (r.m2Ra d)).2.toCTree r.program nm) ∧
      r.treeAt (r.m2Ra d) ∈ r.vertexTrees ∧
      ((r.m2Tx d).toCTree r.program (rerootNaming nm r.keyBound)).items =
        ((st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)) :: rest).map st.cornerItems).flatten ∧
      (∀ h₂ rest', rest = h₂ :: rest' → st.black h₂ = true) ∧
      st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)) :: rest = pre ++ [st.S.right R.x₀] ∧
      (∀ pre' g, pre = pre' ++ [g] → st.black g = true) ∧
      st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)) ∈ v.ds ∧ st.S.right R.x₀ ∈ v.ds ∧
      st.black (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀))) = false ∧ st.black (st.S.right R.x₀) = false := by
  obtain ⟨v, hv, hrav, hM, hmem, hitems, hcyc⟩ := R.x_items hu
  set ra := st.S.left⁻¹ (st.S.right R.x₀) with hra
  have hb := R.ra_black
  have hh : st.black (st.S.left⁻¹ ra) = false := by rw [black_left_inv, hb]; rfl
  have hbw : st.black (st.S.right R.x₀) = false := by
    have := black_left st ra
    rw [show st.S.left ra = st.S.right R.x₀ by simp [hra], hb] at this
    exact this
  have hne : st.S.left⁻¹ ra ≠ ra := fun e => by rw [e, hb] at hh; exact absurd hh (by decide)
  obtain ⟨rest, hds, hnext, pre, hpre, hprev⟩ := IsCycleList.contour hcyc hne
  have hinv : (st.S.left⁻¹)⁻¹ ra = st.S.right R.x₀ := by simp [hra]
  rw [hinv] at hpre hprev
  -- the corners of the cycle are corners of `v` other than its black root
  have hroot : st.black v.root = true := hu.records.rootBlack (v.root, v.ds) (List.mem_map_of_mem hv)
  have hcycv : ∀ y ∈ ra :: (v.reroot st.cname ra).ds, st.black y = false → y ∈ v.ds := by
    intro y hy hyw
    have hs : st.S.left.SameCycle ra y := Equiv.Perm.sameCycle_inv.mp (hcyc.sameCycle_of_mem List.mem_cons_self hy)
    have hs' : st.S.left.SameCycle v.root ra := (vertex_sameCycle_iff hu hv ra).mpr hrav
    have hm := (vertex_sameCycle_iff hu hv y).mp (hs'.trans hs)
    rcases List.mem_cons.mp hm with e | e
    · rw [e, hroot] at hyw; exact absurd hyw (by decide)
    · exact e
  refine ⟨v, hv, rest, pre, hM, hmem, by rw [hitems, hds], fun h₂ rest' hr => ?_, by rw [← hds, hpre],
    fun pre' g hg => ?_, hcycv _ (by rw [hds]; simp) hh, hcycv _ (by rw [hpre]; simp) hbw, hh, hbw⟩
  · have e := hnext h₂ rest' hr
    rw [← e, black_left_inv, hh]; rfl
  · have e := hprev pre' g hg
    have := black_left_inv st g
    rw [e, hbw] at this
    simpa using this.symm

/-- The item of a dart re-labelled keeps its node. -/
theorem relabel_node (B : ℕ) (N : List ℕ) (it : RItem) : (relabel B N it).node = it.node := by
  unfold relabel; split <;> rfl

/-- The naming that reads the re-rooted trees without the move: the re-rooting naming below `2B`. -/
abbrev m2TxNaming (nm : Naming) (B : ℕ) : Naming := m2BaseNaming nm B [] [] [] []

/-- **The items of the re-rooted first neighbour**: distinct, of distinct legs, on nonempty strings; the items of its
old tree re-labelled are among them, with their old legs. -/
theorem M2Run.tx_facts (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) :
    (r.m2Tx d).ritems.Nodup ∧ (readingLegs r.program (m2TxNaming nm r.keyBound) (r.m2Tx d).ritems).Nodup ∧
      (∀ it ∈ (r.m2Tx d).ritems, r.program.word it.node ≠ []) ∧
      (∀ it ∈ (r.treeAt (r.m2Ra d)).2.ritems,
        relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) it ∈ (r.m2Tx d).ritems) ∧
      ∀ l : List RItem, (∀ it ∈ l, it ∈ (r.treeAt (r.m2Ra d)).2.ritems) →
        readingLegs r.program (m2TxNaming nm r.keyBound)
          (l.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys))) = readingLegs r.program nm l := by
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts hu hI hD
  obtain ⟨hthree, -, -, hxx⟩ := R.vertexTrees_three hu
  set tr := (r.treeAt (r.m2Ra d)).2 with htr
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) with hrelab
  obtain ⟨-, -, -, -, hmx, -⟩ := R.x_items hu
  have htrr : tr ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmx)
  have hmc : r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∈ r.vertexTrees := by
    have he : r.graph.R (r.graph.L (r.m2z d)) = (R.e (st.S.right (st.S.left R.x₀))).val := by
      rw [R.hR, R.hL, R.hx]; rfl
    rw [he]; exact (R.treeAt_mem hu _).1
  have hP : (r.m2Tx d).ritems.Perm (tr.ritems.map relab) :=
    rerootAt_ritems_perm hI hmx hmc hxx (fun hne => R.corner_in_ra hu hne)
  have hsub : ∀ it ∈ tr.ritems, it ∈ r.treeItems := fun it hit => List.mem_flatMap.mpr ⟨tr, htrr, hit⟩
  have hlegs : ∀ l : List RItem, (∀ it ∈ l, it ∈ tr.ritems) →
      readingLegs r.program (m2TxNaming nm r.keyBound) (l.map relab) = readingLegs r.program nm l := by
    intro l hl
    have := readingLegs_relabel r.program [] nm r.keyBound [] [] [] [] ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) (fun _ h => absurd h List.not_mem_nil) l
      (fun it hit => ⟨keys_lt_keyBound htrr (RTree.key_mem_of_ritems_path tr it (hl it hit)), List.not_mem_nil, (hTw it (hsub it (hl it hit))).1⟩)
    rwa [List.append_nil] at this
  have hLtr : (readingLegs r.program nm tr.ritems).Nodup := by
    have : readingLegs r.program nm r.treeItems = r.rtrees.flatMap fun t => readingLegs r.program nm t.ritems := by
      simp [Record.treeItems, readingLegs, List.flatMap_assoc]
    rw [this] at hTL
    exact (List.nodup_flatMap.mp hTL).1 tr htrr
  have hL : (readingLegs r.program (m2TxNaming nm r.keyBound) (r.m2Tx d).ritems).Nodup := by
    have h1 := (List.Perm.flatMap_right (RItem.legs r.program (m2TxNaming nm r.keyBound)) hP).nodup_iff
    unfold readingLegs at h1 ⊢
    rw [h1]
    have := hlegs tr.ritems fun it h => h
    unfold readingLegs at this
    rw [this]
    exact hLtr
  have hw : ∀ it ∈ (r.m2Tx d).ritems, r.program.word it.node ≠ [] := by
    intro it hit
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp (hP.mem_iff.mp hit)
    rw [relabel_node]
    exact (hTw it₀ (hsub it₀ h₀)).2
  exact ⟨nodup_of_readingLegs r.program _ hL hw, hL, hw,
    fun it hit => hP.mem_iff.mpr (List.mem_map_of_mem hit), hlegs⟩

/-- The keys of the re-rooted first neighbour lie below `2B`. -/
theorem m2Tx_keys_lt (hI : RunInvCore K r) {κ : ℕ} (hκ : κ ∈ (r.m2Tx d).keys) : κ < 2 * r.keyBound := by
  rcases (rerootAt_keys_facts hI (r.m2Ra d)).2 κ hκ with ⟨-, h⟩ | ⟨κ', hκ', rfl⟩
  · omega
  · have := treeAt_keys_lt hκ'; omega

theorem m2TxNaming_low (nm : Naming) {B κ : ℕ} (h : κ < 2 * B) : m2TxNaming nm B κ = rerootNaming nm B κ := by
  funext s i
  exact m2BaseNaming_other nm B [] [] [] [] (by omega) List.not_mem_nil s i

theorem itemLegs_of_head {l : List SymPlGH.Decision.Even.Open.Item} {n : ℕ} (h : l.head? = some (Sum.inl n)) :
    ∃ rest, itemLegs l = n :: rest := by
  cases l with
  | nil => simp at h
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact ⟨itemLegs l, by simp [itemLegs]⟩

theorem itemLegs_of_getLast {l : List SymPlGH.Decision.Even.Open.Item} {n : ℕ} (h : l.getLast? = some (Sum.inl n)) :
    (itemLegs l).getLast? = some n := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
  · simp at h
  · rw [List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at h
    subst h
    simp [itemLegs, List.filterMap_append]

theorem getLast?_cons_app_app {α : Type} (x : α) (A B : List α) (y : α) :
    (x :: (A ++ (B ++ [y]))).getLast? = some y := by
  rw [← List.cons_append, ← List.append_assoc, List.getLast?_concat]

/-- **The entry of `ra` reads the near side of a crossing at the root of the re-rooted first neighbour first**,
after the items of the stretch of `a`. -/
theorem M2Run.ra_head (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hra : r.m2Ra d ∈ f.1) {k₂ p₂ : ℕ} {inv₂ : Bool} {c₂ : RTree} (htx : r.m2Tx d = .crossing k₂ p₂ inv₂ c₂) :
    ∃ R', ((faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length).map
      (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)) = ⟨k₂, some false, p₂⟩ :: R' := by
  obtain ⟨v, hv, rest, pre, hM, hmem, hitems, hnext, -, -, hhv, -, hhw, -⟩ := R.x_contour hu
  obtain ⟨hTnd, hTL, hTw, hmap, hlegs⟩ := R.tx_facts hu hI hD
  have htrr : (r.treeAt (r.m2Ra d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem)
  have he := R.ra_enum
  obtain ⟨hlD, hsD⟩ := R.entry_at_corner hu hI hD hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [he]; exact hra) hv
    (by rw [right_inv_facePerm]; exact hhv) (by rw [right_inv_facePerm]; exact hhw) hM.1 htrr
  rw [he, right_inv_facePerm] at hlD
  rw [he] at hsD
  set D := (faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length
  have hg : (⟨k₂, some false, p₂⟩ : RItem) ∈ (r.m2Tx d).ritems := by rw [htx]; simp [RTree.ritems]
  have hwp : r.program.word p₂ ≠ [] := hTw _ hg
  have hk₂ : k₂ < 2 * r.keyBound := m2Tx_keys_lt hI (by rw [htx]; simp [RTree.keys])
  -- the contents of `h` start with the first near leg of the crossing
  have hhead : (st.seg (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)))).head? =
      some (Sum.inl (rerootNaming nm r.keyBound k₂ nearSide 0)) := by
    refine head_seg_of_contour st hhw hnext ?_
    rw [← hitems, htx]
    have hlen : 0 < (crossWord r.program p₂ inv₂).length := by
      rw [length_crossWord]; exact List.length_pos_of_ne_nil hwp
    obtain ⟨m, hm⟩ : ∃ m, (crossWord r.program p₂ inv₂).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hlen).symm⟩
    simp [RTree.toCTree, CTree.items, names, hm, List.range_succ_eq_map]
  obtain ⟨rest', hrest'⟩ := itemLegs_of_head hhead
  have hl : ∀ it ∈ D.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)), it ∈ (r.m2Tx d).ritems := by
    intro it hit
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
    exact hmap it₀ (hsD it₀ h₀)
  have hL : readingLegs r.program (m2TxNaming nm r.keyBound)
      (D.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys))) =
      m2TxNaming nm r.keyBound (⟨k₂, some false, p₂⟩ : RItem).key (⟨k₂, some false, p₂⟩ : RItem).sideCode 0 ::
        rest' := by
    rw [hlegs D hsD, hlD, hrest', m2TxNaming_low nm hk₂]
    rfl
  exact head_of_legs r.program _ hTnd hTL hTw hl hg hL

/-- **The entry of `L b` reads the far side of a crossing at the root of the re-rooted first neighbour last.** -/
theorem M2Run.Lb_last (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hLb : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1) {k₂ p₂ : ℕ} {inv₂ : Bool} {c₂ : RTree}
    (htx : r.m2Tx d = .crossing k₂ p₂ inv₂ c₂) :
    ∃ M, ((faceItems f (r.graph.L (r.graph.R (r.m2z d)))).drop
      (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length).map
        (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)) = M ++ [⟨k₂, some true, p₂⟩] := by
  obtain ⟨v, hv, rest, pre, hM, hmem, hitems, -, hpre, hprev, -, hbv, -, hbw⟩ := R.x_contour hu
  obtain ⟨hTnd, hTL, hTw, hmap, hlegs⟩ := R.tx_facts hu hI hD
  have htrr : (r.treeAt (r.m2Ra d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem)
  have he : (R.e (st.S.left (st.S.right R.x₀))).val = r.graph.L (r.graph.R (r.m2z d)) := by
    rw [R.hL, R.hR, R.hx]; rfl
  have hc : st.S.left⁻¹ (st.S.left (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
  obtain ⟨hlD, hsD⟩ := R.entry_at_corner hu hI hD hf (w := st.S.left (st.S.right R.x₀)) (by rw [he]; exact hLb) hv
    (by rw [right_inv_facePerm, hc]; exact hbv) (by rw [right_inv_facePerm, hc]; exact hbw) hM.1 htrr
  rw [he, right_inv_facePerm, hc] at hlD
  rw [he] at hsD
  set D := (faceItems f (r.graph.L (r.graph.R (r.m2z d)))).drop
    (r.stretchItems (r.graph.R (r.graph.L (r.graph.R (r.m2z d))))).length
  have hg : (⟨k₂, some true, p₂⟩ : RItem) ∈ (r.m2Tx d).ritems := by rw [htx]; simp [RTree.ritems]
  have hwp : r.program.word p₂ ≠ [] := hTw _ hg
  have hk₂ : k₂ < 2 * r.keyBound := m2Tx_keys_lt hI (by rw [htx]; simp [RTree.keys])
  obtain ⟨m, hm⟩ : ∃ m, (crossWord r.program p₂ inv₂).length = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by rw [length_crossWord]; exact List.length_pos_of_ne_nil hwp)).symm⟩
  have hlast : (st.seg (st.S.right R.x₀)).getLast? =
      some (Sum.inl (rerootNaming nm r.keyBound k₂ farSide m)) := by
    refine last_seg_of_contour st hbw hprev ?_
    rw [← hpre, ← hitems, htx]
    simp only [RTree.toCTree, CTree.items, names, hm, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.map_map]
    simp only [← List.append_assoc]
    rw [List.getLast?_concat, Nat.zero_add]
  have hl : ∀ it ∈ D.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)), it ∈ (r.m2Tx d).ritems := by
    intro it hit
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
    exact hmap it₀ (hsD it₀ h₀)
  have hn : rerootNaming nm r.keyBound k₂ farSide m ∈
      (⟨k₂, some true, p₂⟩ : RItem).legs r.program (m2TxNaming nm r.keyBound) := by
    simp only [RItem.legs, RItem.sideCode, m2TxNaming_low nm hk₂, names, List.mem_map, List.mem_range]
    refine ⟨m, ?_, by simp⟩
    rw [← length_crossWord r.program p₂ inv₂, hm]; omega
  have hL : (readingLegs r.program (m2TxNaming nm r.keyBound)
      (D.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)))).getLast? =
      some (rerootNaming nm r.keyBound k₂ farSide m) := by
    rw [hlegs D hsD, hlD]
    exact itemLegs_of_getLast hlast
  exact last_of_legs r.program _ hTnd hTL hTw hl hg hn hL

/-- **A first neighbour whose re-rooted tree has no corner leaf has degree two**: the white corner after `ra` is the
corner at `b`, and `ra = L b`. -/
theorem M2Run.x_deg2 (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    (hc : (r.m2Tx d).cornerNames = []) :
    st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ ∧
      r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)) := by
  obtain ⟨v, hv, rest, pre, -, -, hitems, hnext, hpre, -, -, -, -, -⟩ := R.x_contour hu
  have hrest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons h₂ rest' =>
      exfalso
      have hb := hnext h₂ rest' rfl
      have hm : (Sum.inr (st.cname h₂) : SymPlGH.Decision.Even.Open.Item) ∈
          ((r.m2Tx d).toCTree r.program (rerootNaming nm r.keyBound)).items := by
        rw [hitems]
        refine List.mem_flatten.mpr ⟨st.cornerItems h₂, List.mem_map_of_mem (by simp), ?_⟩
        simp [OState.cornerItems, hb]
      have hl : st.cname h₂ ∈ ((r.m2Tx d).toCTree r.program (rerootNaming nm r.keyBound)).leaves := by
        rw [CTree.leaves_eq_items]
        exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      rw [RTree.leaves_toCTree, hc] at hl
      exact List.not_mem_nil hl
  subst hrest
  have hhb : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre', g, rfl⟩
    · simpa using hpre
    · exfalso
      have := congrArg List.length hpre
      simp at this
  refine ⟨hhb, ?_⟩
  rw [← R.ra_enum]
  have : st.S.left⁻¹ (st.S.right R.x₀) = st.S.left (st.S.right R.x₀) := by
    have := congrArg st.S.left hhb
    simpa using this
  rw [this, R.hL, R.hR, R.hx]
  rfl

/-- **With a readout leaf at the root of the re-rooted first neighbour**, `ra = L b` and the entry of `ra` reads,
after the stretch of `a`, exactly that leaf. -/
theorem M2Run.ra_absorb (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hra : r.m2Ra d ∈ f.1) {kr k z dd : ℕ} (htx : r.m2Tx d = .readout kr k z dd) :
    r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)) ∧
      ((faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length).map
        (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)) = [⟨kr, none, z⟩] := by
  obtain ⟨hhb, hLb⟩ := R.x_deg2 hu (by rw [htx]; rfl)
  refine ⟨hLb, ?_⟩
  obtain ⟨v, hv, rest, pre, hM, hmem, hitems, hnext, hpre, -, hhv, -, hhw, -⟩ := R.x_contour hu
  obtain ⟨hTnd, hTL, hTw, hmap, hlegs⟩ := R.tx_facts hu hI hD
  have htrr : (r.treeAt (r.m2Ra d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem)
  have he := R.ra_enum
  obtain ⟨hlD, hsD⟩ := R.entry_at_corner hu hI hD hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [he]; exact hra) hv
    (by rw [right_inv_facePerm]; exact hhv) (by rw [right_inv_facePerm]; exact hhw) hM.1 htrr
  rw [he, right_inv_facePerm] at hlD
  rw [he] at hsD
  set D := (faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length
  set relab := relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)
  have hT : (r.m2Tx d).ritems = [⟨kr, none, z⟩] := by rw [htx]; rfl
  -- the rest of the contour is empty: no black corner follows `h`
  have hrest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons h₂ rest' =>
      exfalso
      have hb := hnext h₂ rest' rfl
      have hm : (Sum.inr (st.cname h₂) : SymPlGH.Decision.Even.Open.Item) ∈
          ((r.m2Tx d).toCTree r.program (rerootNaming nm r.keyBound)).items := by
        rw [hitems]
        refine List.mem_flatten.mpr ⟨st.cornerItems h₂, List.mem_map_of_mem (by simp), ?_⟩
        simp [OState.cornerItems, hb]
      have hl : st.cname h₂ ∈ ((r.m2Tx d).toCTree r.program (rerootNaming nm r.keyBound)).leaves := by
        rw [CTree.leaves_eq_items]
        exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      rw [RTree.leaves_toCTree, htx] at hl
      exact List.not_mem_nil hl
  subst hrest
  -- the legs of the entry are all the legs of the leaf
  have hfit : (r.m2Tx d).ReadoutsFit r.program := by
    have tx : (r.treeAt (r.m2Ra d)).2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, hmem, rfl⟩
    exact (rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.m2Ra d) (hI.treesBelow _ tx) (hI.fit _ tx)).2.1
  have hlegsT : readingLegs r.program (m2TxNaming nm r.keyBound) (r.m2Tx d).ritems =
      itemLegs (st.seg (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)))) := by
    rw [RTree.readingLegs_ritems_fit r.program _ _ hfit, RTree.toCTree_congr r.program (rerootNaming nm r.keyBound) _
      _ (fun κ hκ => m2TxNaming_low nm (m2Tx_keys_lt hI hκ)), CTree.legs_eq_items, hitems, List.map_singleton,
      List.flatten_singleton]
    unfold OState.cornerItems
    rw [if_neg (by rw [hhw]; decide)]
    rfl
  have hl : ∀ it ∈ D.map relab, it ∈ (r.m2Tx d).ritems := by
    intro it hit
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
    exact hmap it₀ (hsD it₀ h₀)
  have hL : readingLegs r.program (m2TxNaming nm r.keyBound) (D.map relab) =
      readingLegs r.program (m2TxNaming nm r.keyBound) [⟨kr, none, z⟩] := by
    rw [hlegs D hsD, hlD, ← hlegsT, hT]
  have hw : ∀ it ∈ D.map relab, r.program.word it.node ≠ [] := fun it hit => hTw it (hl it hit)
  have hnd : (D.map relab).Nodup := by
    refine nodup_of_readingLegs r.program (m2TxNaming nm r.keyBound) ?_ hw
    rw [hL, ← hT]; exact hTL
  rw [hT] at hl
  have hgw : r.program.word z ≠ [] := hTw ⟨kr, none, z⟩ (by rw [hT]; exact List.mem_singleton_self _)
  rcases hD' : D.map relab with _ | ⟨x, l⟩
  · rw [hD'] at hL
    have := congrArg List.length hL
    simp [readingLegs, RItem.legs, length_names] at this
    exact absurd (List.length_eq_zero_iff.mp this.symm) hgw
  · rw [hD'] at hl hnd
    have hx : x = ⟨kr, none, z⟩ := List.mem_singleton.mp (hl x List.mem_cons_self)
    cases l with
    | nil => rw [hx]
    | cons y l =>
      have hy : y = ⟨kr, none, z⟩ := List.mem_singleton.mp (hl y (by simp))
      rw [hx, hy] at hnd
      simp at hnd

end SymPlGH.Paper.Section14Record
