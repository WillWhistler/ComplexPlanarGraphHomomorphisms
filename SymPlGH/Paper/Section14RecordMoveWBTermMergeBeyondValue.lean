module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeBeyondDisk
public import SymPlGH.Paper.Section14RecordNormRecState
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShapeTrees
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvValue

/-!
# The unshaded bigon on records: the content of the face beyond after the merge (Theorem 14.10)

The content of the merged face, read on the legs `U`, the first side of the root strip and `V`, is the sum over the
second sides of the stack of the old map of the disk times the old content beyond (`merge_hval`). The letters of the
far side of `P` are those of the string of its item, the first sides of a stack read the dimensions of its second
sides backwards, and validity depends only on the dimensions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- The dimensions of a dual word are those of the word, backwards. -/
theorem dims_dualWord (f : ℕ → ℕ) (W : Word) :
    (WordNode.dualWord W).map (fun a => f a.1) = (W.map fun a => f a.1).reverse := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

/-- **The first sides of a stack reading its letters have the dimensions of its second sides, backwards.** -/
theorem stack_dims_rev {ltr : ℕ → Letter} (f : ℕ → ℕ) :
    ∀ {ps : StripStack}, StackRead ltr ps →
      (stackFirst ps).map (fun n => f (ltr n).1) = ((stackSecond ps).map fun n => f (ltr n).1).reverse
  | [], _ => rfl
  | x :: ps, h => by
    have hx := h x List.mem_cons_self
    have ih := stack_dims_rev f (ps := ps) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have e₁ : x.2.1.map (fun n => f (ltr n).1) = (x.2.2.map fun n => f (ltr n).1).reverse := by
      have h₁ := congrArg (List.map fun a : Letter => f a.1) hx.1
      have h₂ := congrArg (List.map fun a : Letter => f a.1) hx.2
      simp only [List.map_map, Function.comp_def] at h₁ h₂
      rw [h₁, h₂, dims_dualWord]
    simp only [stackFirst, stackSecond, List.map_cons, List.flatten_cons, List.reverse_cons, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.reverse_append] at ih ⊢
    rw [e₁, ih]

/-- Validity depends only on the dimensions of the letters. -/
theorem valid_of_dims {dim : ℕ → ℕ} : ∀ {W W' : Word} {l : List ℕ},
    W.map (fun a => dim a.1) = W'.map (fun a => dim a.1) → Valid dim W l → Valid dim W' l
  | [], [], _, _, h => h
  | [], _ :: _, _, hd, _ => by simp at hd
  | _ :: _, [], _, hd, _ => by simp at hd
  | a :: W, b :: W', i :: l, hd, h => by
    simp only [List.map_cons, List.cons.injEq] at hd
    cases h with
    | cons h₁ h₂ => exact List.Forall₂.cons (by rw [← hd.1]; exact h₁) (valid_of_dims hd.2 h₂)

mutual
theorem RTree.invOf_mem_keys_mg (κ : ℕ) : ∀ (t : RTree) {v : Bool}, t.invOf κ = some v → κ ∈ t.keys
  | .equality cs, v, h => by simp only [RTree.invOf, RTree.keys] at h ⊢; exact RForest.invOf_mem_keys_mg κ cs h
  | .crossing k _ inv c, v, h => by
    simp only [RTree.invOf, RTree.keys, List.mem_cons] at h ⊢
    split at h
    · exact Or.inl (by simp_all)
    · exact Or.inr (RTree.invOf_mem_keys_mg κ c h)
  | .readout _ _ _ _, _, h => by simp [RTree.invOf] at h
  | .corner _, _, h => by simp [RTree.invOf] at h

theorem RForest.invOf_mem_keys_mg (κ : ℕ) : ∀ (cs : RForest) {v : Bool}, cs.invOf κ = some v → κ ∈ cs.keys
  | .nil, _, h => by simp [RForest.invOf] at h
  | .cons t rest, v, h => by
    simp only [RForest.invOf, RForest.keys, List.mem_append] at h ⊢
    cases ht : t.invOf κ with
    | none => rw [ht] at h; exact Or.inr (RForest.invOf_mem_keys_mg κ rest h)
    | some w => exact Or.inl (RTree.invOf_mem_keys_mg κ t ht)
end

theorem RTree.invOf_none_mg {t : RTree} {κ : ℕ} (h : κ ∉ t.keys) : t.invOf κ = none := by
  cases hv : t.invOf κ with
  | none => rfl
  | some v => exact absurd (RTree.invOf_mem_keys_mg κ t hv) h

theorem reduceOption_nil_mg {α : Type} : ∀ {l : List (Option α)}, (∀ o ∈ l, o = none) → l.reduceOption = []
  | [], _ => rfl
  | o :: l, h => by
    rw [h o List.mem_cons_self, List.reduceOption_cons_of_none]
    exact reduceOption_nil_mg fun o' ho' => h o' (List.mem_cons_of_mem _ ho')

/-- **A record reads the far side of a crossing of a tree through its passage**, when the keys of its trees are
distinct. -/
theorem itemWord_far_of_tree {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {t : RTree} (ht : t ∈ r.rtrees)
    {κ p : ℕ} {inv : Bool} (hinv : t.invOf κ = some inv) :
    r.itemWord ⟨κ, some true, p⟩ = crossWord r.program p inv := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ht
  have hκ : κ ∈ t.keys := RTree.invOf_mem_keys_mg κ t hinv
  have hoff : ∀ u ∈ l₁ ++ l₂, u.invOf κ = none := by
    intro u hu
    refine RTree.invOf_none_mg fun hk => ?_
    rw [hl, List.flatMap_append, List.flatMap_cons] at hnd
    simp only [List.nodup_append] at hnd
    rcases List.mem_append.mp hu with hu | hu
    · exact hnd.2.2 κ (List.mem_flatMap.mpr ⟨u, hu, hk⟩) κ (List.mem_append_left _ hκ) rfl
    · exact hnd.2.1.2.2 κ hκ κ (List.mem_flatMap.mpr ⟨u, hu, hk⟩) rfl
  have hred : (r.rtrees.map (RTree.invOf κ)).reduceOption = [inv] := by
    rw [hl, List.map_append, List.map_cons, List.reduceOption_append, hinv, List.reduceOption_cons_of_some]
    rw [reduceOption_nil_mg (fun o ho => ?_), reduceOption_nil_mg (fun o ho => ?_)]
    · rfl
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho; exact hoff u (List.mem_append_right _ hu)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho; exact hoff u (List.mem_append_left _ hu)
  simp only [Record.itemWord, hred, List.headD_cons]

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Chain

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include inv dat in
/-- **The chain of the deleted `P` in the record reads the stack of the state.** -/
theorem merge_chain_state {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) {ρ : Option (ℕ × ℕ × Bool)}
    (hroot : MergeRootOK r.program nm ρ pl.W pl.a pl.b) :
    ∀ w ∈ r.vertexTrees, w.1 = (e pl.d).val → ∀ (body Ar : RTree) (rest : RForest),
      w.2 = wrapRoot ρ body → (body = .equality (.cons Ar rest) ∨ body = Ar) →
      Ar.chainTo (r.mgKzN (e pl.d).val) = true →
      (∃ κ p inv, Ar = .crossing κ p inv (.corner (r.mgKzN (e pl.d).val)) ∧
        stackFirst pl.ps = names nm κ nearSide 0 (crossWord r.program p inv).length ∧
        stackSecond pl.ps = names nm κ farSide 0 (crossWord r.program p inv).length) ∨
      (Ar = .corner (r.mgKzN (e pl.d).val) ∧ stackFirst pl.ps = [] ∧ stackSecond pl.ps = []) := by
  intro w hw hw1 body Ar rest hw2 hbody hAr
  obtain ⟨vs, hvp, hvf⟩ := hD.2.1.2.2.2.2.2.1
  obtain ⟨v, hv₀, hve, hM⟩ := forall₂_left_of_mem_mg' hvf hw
  have hv : v ∈ st.verts.map cleanV := by rw [← canonU_strip_verts]; exact hvp.subset hv₀
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have hur : u.root = pl.d := by
    apply e.injective; apply Fin.ext
    show (e (cleanV u).root).val = _
    rw [hve, hw1]
  have hux : u = st.mgX pl := by
    have hroots := roots_nodup_mg _ inv.records.vertNodup
    refine List.inj_on_of_nodup_map hroots hu (by rw [dat.verts]; exact List.mem_cons_self) ?_
    rw [hur]; rfl
  subst hux
  have hm := hM.2
  rw [hw2] at hm
  obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kz inv)
  obtain ⟨hg, hng⟩ := gclean_stackOn_leaf (st.cname (st.mgKz pl)) pl.ps
  obtain ⟨e₁, -⟩ := cleanTree_copy (stripMarks_stackOn_leaf_of_ne hk₁ hk₂ pl.ps) hg hng pl.Tr
  have hs₁ : (cleanV (st.mgX pl)).tree = .strip pl.W pl.a pl.b (CTree.copy (.cons
      (SymPlGH.Decision.Even.Open.stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr)).stripMarks.gclean := rfl
  rw [hs₁, stackOn_open, e₁] at hm
  have hcs := chain_sides hroot hbody hAr hm
  rw [stackFirst_eq, stackSecond_eq]
  exact hcs

end Chain

section SideData

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {K : RecordKit}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)

include hD hu hS in
/-- **The sides of the crossing of the deleted `P`**: when `S` is its far side, its near side reads `c` and its far
side reads the letters of the string of `S`; when `S` is empty, `c` and `Sg` are empty. -/
theorem merge_side_data (d : Dt) (vis : Bool) (hsh : MergeContentShape r (e d).val vis)
    {W : Word} {a b c Sg : List ℕ} (hshape : MergeShape r nm (e d).val (r.mgRoot (e d).val vis) W a b)
    (hX : ∃ w ∈ r.vertexTrees, w.1 = (e d).val)
    (hchain : ∀ w ∈ r.vertexTrees, w.1 = (e d).val → ∀ (body Ar : RTree) (rest : RForest),
      w.2 = wrapRoot (r.mgRoot (e d).val vis) body → (body = .equality (.cons Ar rest) ∨ body = Ar) →
      Ar.chainTo (r.mgKzN (e d).val) = true →
      (∃ κ p inv, Ar = .crossing κ p inv (.corner (r.mgKzN (e d).val)) ∧
        c = names nm κ nearSide 0 (crossWord r.program p inv).length ∧
        Sg = names nm κ farSide 0 (crossWord r.program p inv).length) ∨
      (Ar = .corner (r.mgKzN (e d).val) ∧ c = [] ∧ Sg = [])) :
    (∀ κ p, r.mgS (e d).val vis = [⟨κ, some true, p⟩] →
      readingLegs r.program nm [⟨κ, some false, p⟩] = c ∧ r.itemWord ⟨κ, some true, p⟩ = Sg.map st.ltr) ∧
    (r.mgS (e d).val vis = [] → c = [] ∧ Sg = []) := by
  set i := (e d).val with hi
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts_stage hu hS hD
  obtain ⟨w₀, hf₀⟩ : ∃ w₀, r.vertexTrees.find? (fun v => decide (v.1 = i)) = some w₀ := by
    obtain ⟨w, hw, h1⟩ := hX
    exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨w, hw, by simp [h1]⟩)
  have hw₀ : w₀ ∈ r.vertexTrees := List.mem_of_find?_eq_some hf₀
  have hw₀1 : w₀.1 = i := by simpa using List.find?_some hf₀
  have hTX : r.mgTreeX i = w₀.2 := by unfold Record.mgTreeX; rw [hf₀]; rfl
  have hw₀r : w₀.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw₀)
  obtain ⟨body, Ar, rest, hw2, hbody, hAr⟩ := hshape.treeX w₀ hw₀ hw₀1
  have hfB : r.mgFB i ∈ r.faces := by
    unfold Record.mgFB
    rw [List.getD_eq_getElem _ _ hsh.fB_lt]
    exact List.getElem_mem _
  have hSmem : ∀ it ∈ r.mgS i vis, it ∈ r.treeItems := fun it hit => by
    refine hS.itemsOfTrees it (List.mem_flatMap.mpr ⟨r.mgFB i, hfB, ?_⟩)
    have h₁ : it ∈ r.mgEntry i := List.mem_of_mem_drop (List.mem_of_mem_take hit)
    unfold Record.mgEntry at h₁
    by_cases hJ : r.mgJ i < (r.mgFB i).2.1.length
    · rw [List.getD_eq_getElem _ _ hJ] at h₁
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem hJ, h₁⟩
    · rw [List.getD_eq_default _ _ (by omega)] at h₁
      exact absurd h₁ List.not_mem_nil
  rcases hchain w₀ hw₀ hw₀1 body Ar rest hw2 hbody hAr with ⟨κ, p, inv, hArE, hc, hSg⟩ | ⟨hArE, hc, hSg⟩
  · have hPK : r.mgPKey i vis = some κ := by
      unfold Record.mgPKey
      rw [hTX, hw2, pKey_wrapRoot]
      exact (bodyChainKey_chain hbody).1 κ p inv hArE
    refine ⟨fun κ' p' hS' => ?_, fun h => ?_⟩
    · obtain ⟨κ'', p'', hPK', hit, -⟩ := hsh.far _ hS'
      have hκ : κ'' = κ := by rw [hPK] at hPK'; exact (Option.some.inj hPK').symm
      have hκ' : κ = κ' := by
        have := congrArg RItem.key hit
        simp only at this
        rw [this, hκ]
      subst hκ'
      have hfT : (⟨κ, some true, p⟩ : RItem) ∈ r.treeItems := by
        refine List.mem_flatMap.mpr ⟨w₀.2, hw₀r, ?_⟩
        rw [hw2]
        cases r.mgRoot i vis <;>
          rcases hbody with rfl | rfl <;> simp [wrapRoot, RTree.ritems, RForest.ritems, hArE]
      have hgT : (⟨κ, some true, p'⟩ : RItem) ∈ r.treeItems := hSmem _ (by rw [hS']; exact List.mem_singleton_self _)
      have hpe : (⟨κ, some true, p'⟩ : RItem) = ⟨κ, some true, p⟩ :=
        eq_of_head_legs r.program nm hTnd hTL hgT hfT (head_legs_ne _ _ _ (hTw _ hgT).2)
          (head_legs_ne _ _ _ (hTw _ hfT).2)
      have hpp : p = p' := by have := congrArg RItem.node hpe; simp at this; exact this.symm
      subst hpp
      refine ⟨by rw [hc]; simp [readingLegs, RItem.legs, RItem.sideCode, length_crossWord], ?_⟩
      -- the orientation of the crossing of `P` in the record
      have hknd := (List.nodup_flatMap.mp hS.keysNodup).1 w₀.2 hw₀r
      have hinv : w₀.2.invOf κ = some inv := by
        rw [hw2] at hknd ⊢
        have hbody' : body.invOf κ = some inv := by
          rcases hbody with rfl | rfl <;> simp [RTree.invOf, RForest.invOf, hArE]
        cases hρ : r.mgRoot i vis with
        | none => simpa [wrapRoot, hρ] using hbody'
        | some x =>
          rw [hρ] at hknd
          simp only [wrapRoot, RTree.keys, List.nodup_cons] at hknd
          have hx : x.1 ≠ κ := fun hx => hknd.1 (hx ▸ keys_chain hbody hArE)
          simp [wrapRoot, RTree.invOf, hx, hbody']
      rw [itemWord_far_of_tree hS.keysNodup hw₀r hinv]
      have hlet := trees_letters hD hu hS w₀.2 hw₀r
      rw [hw2] at hlet
      have hAr' : Ar.Letters st.ltr r.program nm := by
        cases hρ : r.mgRoot i vis <;> rw [hρ] at hlet <;>
          rcases hbody with rfl | rfl <;> simp_all [wrapRoot, RTree.Letters, RForest.Letters]
      rw [hArE] at hAr'
      rw [hSg]
      exact hAr'.2.1.symm
    · exfalso
      have hHas : r.mgHasP i vis = true := by unfold Record.mgHasP; rw [hPK]; rfl
      rw [hsh.s_iff.mp h] at hHas
      exact absurd hHas (by decide)
  · refine ⟨fun κ' p' hS' => ?_, fun _ => ⟨hc, hSg⟩⟩
    exfalso
    have hPK : r.mgPKey i vis = none := by
      unfold Record.mgPKey
      rw [hTX, hw2, pKey_wrapRoot]
      exact (bodyChainKey_chain hbody).2 hArE
    obtain ⟨κ'', p'', hPK', -, -⟩ := hsh.far _ hS'
    rw [hPK] at hPK'
    cases hPK'

end SideData

section HVal

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

theorem itemsString_length_legs_mg (r : Record) (nm : Naming) (l : List RItem) :
    (itemsString r.program (l.map r.itemPair)).length = (readingLegs r.program nm l).length := by
  rw [itemsString_itemPair, length_flatMap_itemWord_legs]

include inv dat in
/-- **The content of the face beyond after the merge, on legs** (the `hval` of `merge_beyond_inner`). -/
theorem merge_hval (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (vis : Bool)
    (hsh : MergeContentShape r (e pl.d).val vis)
    (hdiskP : ∀ κ p, r.mgS (e pl.d).val vis = [⟨κ, some true, p⟩] →
      Record.faceReading (r.mgFD (e pl.d).val) = rootItems (r.mgRoot (e pl.d).val vis) ++ [⟨κ, some false, p⟩] ∧
        r.mgDiskPre (e pl.d).val vis = rootItems (r.mgRoot (e pl.d).val vis))
    (hdiskB : r.mgS (e pl.d).val vis = [] →
      Record.faceReading (r.mgFD (e pl.d).val) = rootItems (r.mgRoot (e pl.d).val vis))
    (hshape : MergeShape r nm (e pl.d).val (r.mgRoot (e pl.d).val vis) pl.W pl.a pl.b) :
    (readingLegs r.program nm (r.mgU (e pl.d).val) ++ stackSecond pl.ps ++
      readingLegs r.program nm (r.mgV (e pl.d).val vis) ++ pl.a).Nodup →
    ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs r.program nm (r.mgU (e pl.d).val) ++ pl.a ++
        readingLegs r.program nm (r.mgV (e pl.d).val vis), ℓ n < K.A.dim (st.ltr n).1) →
      contentMap K (r.mergeOp (e pl.d).val vis ops)
          ((r.mgContent (e pl.d).val vis ops).contentOf (r.faceIdx (r.graph.mgKz (e pl.d).val)))
          ((readingLegs r.program nm (r.mgU (e pl.d).val) ++ pl.a ++
            readingLegs r.program nm (r.mgV (e pl.d).val vis)).map ℓ) =
        sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps) (fun ℓ₁ =>
          pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            contentMap K r (r.mgFB (e pl.d).val).2.2
              ((readingLegs r.program nm (r.mgU (e pl.d).val) ++ stackSecond pl.ps ++
                readingLegs r.program nm (r.mgV (e pl.d).val vis)).map ℓ₁)) ℓ := by
  intro hnd ℓ hℓ
  set i := (e pl.d).val with hi
  set LU := readingLegs r.program nm (r.mgU i) with hLU
  set LV := readingLegs r.program nm (r.mgV i vis) with hLV
  set Sg := stackSecond pl.ps with hSgdef
  have hu₀ : UInv Kt letters decs PM st.strip := OState.uinv_strip inv hsup hp
  have huc : UInv Kt letters decs PM (st.strip.canonU Kt) := uinv_canonU hu₀ hp
  -- the tree of the vertex of `d`
  have hX : ∃ w ∈ r.vertexTrees, w.1 = i := by
    have hm : cleanV (st.mgX pl) ∈ (st.strip.canonU Kt).verts := by
      rw [canonU_strip_verts, dat.verts]; exact List.mem_cons_self
    obtain ⟨w, hw, hw1⟩ := List.mem_map.mp (mg_root_mem hD hm)
    exact ⟨w, hw, hw1⟩
  have hch := merge_chain_state inv dat hD hshape.root
  obtain ⟨hSl, hρl, hρn⟩ := merge_side_legs hD huc hS pl.d vis hsh hshape hshape.root hX
    (fun w hw hw1 body Ar rest hw2 hbody hAr => by
      rcases hch w hw hw1 body Ar rest hw2 hbody hAr with ⟨κ, p, inv', hA, -, h⟩ | ⟨hA, -, h⟩
      · exact Or.inl ⟨κ, p, inv', hA, h⟩
      · exact Or.inr ⟨hA, h⟩)
  obtain ⟨hPd, hBd0⟩ := merge_side_data hD huc hS pl.d vis hsh hshape hX hch
  obtain ⟨h1, h2, -⟩ := Record.mergeOp_content hK hdim PL ops M hbl hS hF hsh
  -- the old contents
  have hfB : r.mgFB i ∈ r.faces := by
    unfold Record.mgFB; rw [List.getD_eq_getElem _ _ hsh.fB_lt]; exact List.getElem_mem _
  have hfD : r.mgFD i ∈ r.faces := by
    unfold Record.mgFD; rw [List.getD_eq_getElem _ _ hsh.fD_lt]; exact List.getElem_mem _
  have hJ : r.mgJ i < (r.mgFB i).2.1.length := by
    rw [hS.facesNodup.2.2 _ hfB]; exact List.idxOf_lt_length_iff.mpr hsh.kz_mem
  have hvB : (nodeValue K r (r.mgFB i).2.2).tgt =
      (r.mgU i ++ r.mgS i vis ++ r.mgV i vis).flatMap r.itemWord := by
    rw [hS.contentWord _ hfB, Record.reading_mgFB r i vis hJ]
  have hvD : (nodeValue K r (r.mgFD i).2.2).tgt = (Record.faceReading (r.mgFD i)).flatMap r.itemWord :=
    hS.contentWord _ hfD
  have hkU : (itemsString r.program ((r.mgU i).map r.itemPair)).length = LU.length :=
    itemsString_length_legs_mg r nm _
  have hkV : (itemsString r.program ((r.mgV i vis).map r.itemPair)).length = LV.length :=
    itemsString_length_legs_mg r nm _
  have hkS : (itemsString r.program ((r.mgS i vis).map r.itemPair)).length = Sg.length := by
    rw [itemsString_length_legs_mg r nm, hSl]
  have hkUS : (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length = LU.length + Sg.length := by
    rw [itemsString_length_legs_mg r nm, readingLegs_append_mg, List.length_append, hSl]
  have hlB : (nodeValue K r (r.mgFB i).2.2).tgt.length = LU.length + Sg.length + LV.length := by
    rw [hvB, List.flatMap_append, List.flatMap_append, List.length_append, List.length_append,
      length_flatMap_itemWord_legs r nm, length_flatMap_itemWord_legs r nm, length_flatMap_itemWord_legs r nm, hSl]
  -- the new content is the composite
  have hO : (r.mgFB i).2.2 = r.contentOf (r.faceIdx (r.graph.mgKz i)) := rfl
  have hOD : (r.mgFD i).2.2 = r.contentOf (r.faceIdx i) := rfl
  have hacd := (dat.acd_ok inv).1
  have hac : (pl.a ++ stackFirst pl.ps).Nodup := hacd.sublist (by simp [MergePlan.acd])
  have hca : ∀ n ∈ pl.a, n ∉ stackFirst pl.ps := fun n hn hc =>
    (List.nodup_append.mp hac).2.2 n hn n hc rfl
  have hread := dat.readX inv
  show (nodeValue K (r.mergeOp i vis ops) _).f _ [] = _
  rw [h1]
  -- the two cases of the deleted `P`
  by_cases hS0 : r.mgS i vis = []
  · -- `P` is bare: nothing is closed
    obtain ⟨hc0, hSg0'⟩ := hBd0 hS0
    have hSg0 : Sg = [] := hSg0'
    have hHas : r.mgHasP i vis = false := hsh.s_iff.mp hS0
    have hPK : r.mgPKey i vis = none := by
      unfold Record.mgHasP at hHas; cases h : r.mgPKey i vis <;> simp_all
    have hDP : r.mgDiskPre i vis = [] := by unfold Record.mgDiskPre; rw [hPK]
    have hfd := hdiskB hS0
    have hLfd : readingLegs r.program nm (Record.faceReading (r.mgFD i)) = pl.a ++ stackFirst pl.ps := by
      rw [hfd, hρl, hc0, List.append_nil]
    have hlD : (nodeValue K r (r.contentOf (r.faceIdx i))).tgt.length = pl.a.length := by
      rw [← hOD, hvD, length_flatMap_itemWord_legs r nm, hLfd, hc0, List.append_nil]
    rw [h2 _ (by
      rw [← hO, hlB, hlD, hkS, hSg0]; simp; omega)]
    rw [hkV, hkU, hkS, hkUS, hDP]
    simp only [List.map_nil, itemsString, List.flatMap_nil, List.length_nil]
    rw [hSg0] at hlB ⊢
    simp only [List.length_nil, Nat.add_zero] at hlB ⊢
    rw [merge_close_value_bare K.A.dim _ _ LU LV pl.a (by rw [← hO]; exact hlB) hlD ℓ]
    simp only [sumVars, List.map_nil, List.reverse_nil, List.append_nil, MergePlan.O, List.reverse_reverse]
    have hdv := merge_disk_value inv dat hsup hp hD hS hsh.fD_lt hLfd ℓ (by
      rw [hc0, List.append_nil]
      intro n hn; exact hℓ n (by simp [hn]))
    rw [hc0, List.append_nil] at hdv
    unfold contentMap at hdv ⊢
    rw [← hOD, hdv, ← hO]
  · -- `P` has its crossing: `S` is closed against its near side
    obtain ⟨it, hit⟩ : ∃ it, r.mgS i vis = [it] := by
      have hle : (r.mgS i vis).length ≤ 1 := by unfold Record.mgS; split <;> simp
      match h : r.mgS i vis, hS0, hle with
      | [it], _, _ => exact ⟨it, rfl⟩
    obtain ⟨κ, p, hPK, rfl, -⟩ := hsh.far it hit
    obtain ⟨hnear, hword⟩ := hPd κ p hit
    obtain ⟨hfd, hDP⟩ := hdiskP κ p hit
    have hLfd : readingLegs r.program nm (Record.faceReading (r.mgFD i)) = pl.a ++ stackFirst pl.ps := by
      rw [hfd, readingLegs_append_mg, hρl, hnear]
    have hcS : (stackFirst pl.ps).length = Sg.length := by
      rw [← hnear, hSgdef, ← hSl, hit]
      simp [readingLegs, RItem.legs, length_names]
    have hlD : (nodeValue K r (r.contentOf (r.faceIdx i))).tgt.length = pl.a.length + Sg.length := by
      rw [← hOD, hvD, length_flatMap_itemWord_legs r nm, hLfd, List.length_append, hcS]
    have hkD : (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length = pl.a.length := by
      rw [hDP, itemsString_length_legs_mg r nm, hρl]
    rw [h2 _ (by rw [← hO, hlB, hlD, hkS]; simp; omega)]
    rw [hkV, hkU, hkS, hkUS, hkD]
    -- the letters of `S`
    have hBd : (((nodeValue K r (r.mgFB i).2.2).tgt.drop LU.length).take Sg.length).map (fun a => K.A.dim a.1) =
        Sg.map fun n => K.A.dim (st.ltr n).1 := by
      rw [hvB, List.flatMap_append, List.flatMap_append, hit]
      have hUl : ((r.mgU i).flatMap r.itemWord).length = LU.length := length_flatMap_itemWord_legs r nm _
      rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
        List.nil_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hword, List.take_append_of_le_length (by simp [hSgdef]), List.take_of_length_le (by simp [hSgdef]),
        List.map_map]
      rfl
    rw [merge_close_value_disk K.A.dim st.ltr _ _ _ LU Sg LV pl.a pl.disk hnd (by rw [← hO]; exact hlB)
      (by rw [← hO]; exact hBd) hlD (fun ℓ' => rfl) ?_ ℓ (fun n hn => hℓ n (by simp [hn]))]
    · rw [hdim]
      refine sumVars_congr _ _ _ _ _ fun ℓ₁ => ?_
      simp only [MergePlan.O, List.reverse_reverse, List.map_append, List.map_reverse, contentMap]
      rfl
    · -- the disk reads its old map
      intro ℓ₁ hℓ₁
      set ℓ' := assign ℓ₁ (stackFirst pl.ps) ((Sg.map ℓ₁).reverse) with hℓ'
      have hcnd : (stackFirst pl.ps).Nodup := hacd.sublist (by simp [MergePlan.acd])
      have hmap : (pl.a ++ stackFirst pl.ps).map ℓ' = (pl.a ++ Sg.reverse).map ℓ₁ := by
        rw [List.map_append, List.map_append, map_assign_off _ _ _ pl.a hca,
          map_assign _ _ _ hcnd (by simp [hcS]), List.map_reverse]
      have hvalid : ∀ n ∈ pl.a ++ stackFirst pl.ps, ℓ' n < K.A.dim (st.ltr n).1 := by
        rw [← valid_map_iff K.A.dim st.ltr ℓ' _, hmap]
        refine valid_of_dims ?_ ((valid_map_iff K.A.dim st.ltr ℓ₁ _).mpr fun n hn => hℓ₁ n (by
          simp only [List.mem_append, List.mem_reverse] at hn ⊢; exact hn))
        simp only [List.map_append, List.map_map, List.map_reverse]
        congr 1
        have := stack_dims_rev (fun m => K.A.dim m) hread.2.2
        simpa [Function.comp_def] using this.symm
      have hdv := merge_disk_value inv dat hsup hp hD hS hsh.fD_lt hLfd ℓ' hvalid
      rw [hmap] at hdv
      unfold contentMap at hdv
      rw [← hOD, hdv]

end HVal

end SymPlGH.Paper.Section14Record
