module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDeadItems
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageReads

/-!
# The unshaded bigon on records: the record after the merge with the dead root closed (Theorem 14.10)

When the tree of `x` keeps no leaf below the root crossing `ρ` after the merge, the record with the dead root closed
(`Record.mergeCloseRoot`) is the record after the merge with the two items of `ρ` removed from every face, the
merged face closed at them, and the tree of `x` the empty equality tensor; the items of the other faces read no side
of `ρ` (`merge_close_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem RItem.legs_append_program (ws more : WordProgram) (nm : Naming) {it : RItem} (h : it.node < ws.length) :
    it.legs (ws ++ more) nm = it.legs ws nm := by
  unfold RItem.legs
  rw [WordProgram.word_append ws more h]

theorem readingLegs_append_program (ws more : WordProgram) (nm : Naming) :
    ∀ {its : List RItem}, (∀ it ∈ its, it.node < ws.length) →
      readingLegs (ws ++ more) nm its = readingLegs ws nm its
  | [], _ => rfl
  | it :: its, h => by
      simp only [readingLegs, List.flatMap_cons] at *
      rw [RItem.legs_append_program ws more nm (h it List.mem_cons_self)]
      congr 1
      exact readingLegs_append_program ws more nm fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Items in two different members of a list whose flattening has distinct images have distinct images. -/
theorem flatMap_map_ne {α β γ : Type} {L : List α} {g : α → List β} {h : β → γ} (hnd : ((L.flatMap g).map h).Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) {x y : β} (hx : x ∈ g (L[i]'hi))
    (hy : y ∈ g (L[j]'hj)) : h x ≠ h y := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a L ih =>
      rw [List.flatMap_cons, List.map_append, List.nodup_append] at hnd
      obtain ⟨h₁, h₂, h₃⟩ := hnd
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl hij
          | succ j =>
              simp only [List.getElem_cons_zero] at hx
              simp only [List.getElem_cons_succ] at hy
              exact h₃ _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hy⟩))
      | succ i =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_succ] at hx
              simp only [List.getElem_cons_zero] at hy
              exact fun e => h₃ _ (List.mem_map_of_mem hy) _
                (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hx⟩)) e.symm
          | succ j =>
              simp only [List.getElem_cons_succ] at hx hy
              exact ih h₂ (by simpa using hi) (by simpa using hj) (fun e => hij (by rw [e])) hx hy

section Close

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

set_option maxHeartbeats 1000000 in
/-- **The record with the dead root closed**, against the record after the merge (proof of Theorem 14.10). -/
theorem merge_close_record (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ)
    (hd : ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0)
    {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    {Dt : Type} [Fintype Dt] [DecidableEq Dt] {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    {W : Word} {a b : List ℕ} (hshape : MergeShape r nm i (r.mgRoot i vis) W a b)
    (hdiskN : (⟨ρ.1, some false, ρ.2.1⟩ : RItem) ∈ Record.faceReading (r.mgFD i)) :
    ∃ (hjB : shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)) < (r.mergeOp i vis ops).faces.length)
      (V : List RItem),
      (r.mergeCloseRoot ops i vis).graph = (r.mergeOp i vis ops).graph ∧
      (r.mergeCloseRoot ops i vis).stretches = (r.mergeOp i vis ops).stretches ∧
      (r.mergeCloseRoot ops i vis).vertexTrees = (r.mergeOp i vis ops).vertexTrees.map (fun w =>
        if w.1 = rankBelow (ubKeep r.graph i) (r.graph.mgKz i) then (w.1, .equality .nil) else w) ∧
      (∀ t ∈ (r.mergeOp i vis ops).rtrees,
        t.toCTree (r.mergeCloseRoot ops i vis).program nm = t.toCTree (r.mergeOp i vis ops).program nm) ∧
      (∀ t ∈ (r.mergeOp i vis ops).rtrees, ∀ o ∈ t.readoutLeaves,
        (r.mergeCloseRoot ops i vis).program.word o.2.2.1 = (r.mergeOp i vis ops).program.word o.2.2.1) ∧
      (r.mergeCloseRoot ops i vis).faces =
        ((r.mergeOp i vis ops).faces.modify (shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)))
          (fun f => (f.1, f.2.1, (r.mergeOp i vis ops).exprs.length + 1))).map
          (fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ ρ.1)), f.2.2)) ∧
      (∀ f ∈ (r.mergeOp i vis ops).faces, ∀ its ∈ f.2.1,
        readingLegs (r.mergeCloseRoot ops i vis).program nm (its.filter fun it => decide (it.key ≠ ρ.1)) =
          (readingLegs (r.mergeOp i vis ops).program nm its).filter (fun n => !decide (n ∈ a ++ b))) ∧
      Record.faceReading ((r.mergeOp i vis ops).faces[shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))]'hjB) =
        r.mgU i ++ ⟨ρ.1, some false, ρ.2.1⟩ :: ⟨ρ.1, some true, ρ.2.1⟩ :: V ∧
      readingLegs (r.mergeOp i vis ops).program nm [⟨ρ.1, some false, ρ.2.1⟩] = a ∧
      readingLegs (r.mergeOp i vis ops).program nm [⟨ρ.1, some true, ρ.2.1⟩] = b ∧
      (∀ k (hk : k < (r.mergeOp i vis ops).faces.length), k ≠ shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i)) →
        ∀ n ∈ readingLegs (r.mergeOp i vis ops).program nm
          (Record.faceReading ((r.mergeOp i vis ops).faces[k]'hk)), n ∉ a ++ b) ∧
      (∀ f ∈ (r.mergeOp i vis ops).faces, ∀ l,
        contentMap K (r.mergeCloseRoot ops i vis) f.2.2 l = contentMap K (r.mergeOp i vis ops) f.2.2 l) ∧
      nodeValue K (r.mergeCloseRoot ops i vis) ((r.mergeOp i vis ops).exprs.length + 1) =
        NVal.closeOut K.A.dim (readingLegs (r.mergeOp i vis ops).program nm (r.mgU i)).length W.length
          (nodeValue K (r.mergeOp i vis ops)
            ((r.mergeOp i vis ops).faces[shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))]'hjB).2.2) ∧
      ((((nodeValue K (r.mergeOp i vis ops)
            ((r.mergeOp i vis ops).faces[shiftIdx (r.faceIdx i) (r.faceIdx (r.graph.mgKz i))]'hjB).2.2).tgt.drop
          (readingLegs (r.mergeOp i vis ops).program nm (r.mgU i)).length).take W.length).map
          (fun a => K.A.dim a.1)) = (WordNode.dualWord W).map (fun a => K.A.dim a.1) ∧
      ¬ (W = [] ∧ a = [] ∧ b = []) := by
  set r₁ := r.mergeOp i vis ops with hr₁
  set r₂ := r.mergeCloseRoot ops i vis with hr₂
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  set jB := shiftIdx fD fB with hjBdef
  set near : RItem := ⟨ρ.1, some false, ρ.2.1⟩ with hnear
  set far : RItem := ⟨ρ.1, some true, ρ.2.1⟩ with hfar
  -- the record facts
  obtain ⟨fmC, moreC, esC, hpC, _, _, _, _, hnC, _, htgtC, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨hcv, -, fm, more, es, hfrM, hfmn, hr₂eq, -, -, hkeepN, -, -, -, -⟩ :=
    Record.mergeCloseRoot_content hK hdim PL ops M hbl hS hF hsh ht hρ hd
  have hjB : jB < r₁.faces.length := hfrM.face
  have hshape' : MergeShape r nm i (some ρ) W a b := hρ ▸ hshape
  obtain ⟨hWc, ha, hb, hWAB⟩ := hshape'.root
  have hX : ∃ w ∈ r.vertexTrees, w.1 = i := by
    obtain ⟨w, hw, h⟩ := List.mem_map.mp ht.mem_i; exact ⟨w, hw, h⟩
  obtain ⟨hnT, hfT, honly, hdisj⟩ := merge_root_items hD hu hS hshape' hX
  have hlenW : (r.program.word ρ.2.1).length = W.length := by rw [← hWc, length_crossWord]
  have hnearL : near.legs r.program nm = a := by
    unfold RItem.legs; rw [← ha, hlenW]; rfl
  have hfarL : far.legs r.program nm = b := by
    unfold RItem.legs; rw [← hb, hlenW]; rfl
  -- the programs
  have hp₁ : r₁.program = r.program ++ moreC := hpC
  have hp₂ : r₂.program = r₁.program ++ more := by rw [hr₂, hr₂eq]
  have hp₂' : r₂.program = r.program ++ (moreC ++ more) := by rw [hp₂, hp₁, List.append_assoc]
  -- the items of the faces after the merge are items of the trees before it
  obtain ⟨cL, hperm, -⟩ := Record.mergeOp_allItems_perm hK hdim PL ops M hbl hS hF hsh
  have hitem : ∀ f ∈ r₁.faces, ∀ its ∈ f.2.1, ∀ it ∈ its, it ∈ r.allItems := by
    intro f hf its hits it hit
    refine hperm.subset (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩
  have hnode : ∀ it ∈ r.allItems, it.node < r.program.length := allItems_node_lt_mg hS
  have htree : ∀ it ∈ r.allItems, it ∈ r.treeItems := fun it h => hS.itemsOfTrees it h
  have hlegs₁ : ∀ f ∈ r₁.faces, ∀ its ∈ f.2.1, readingLegs r₁.program nm its = readingLegs r.program nm its :=
    fun f hf its hits => by
      rw [hp₁]; exact readingLegs_append_program _ _ _ fun it hit => hnode it (hitem f hf its hits it hit)
  have hlegs₂ : ∀ f ∈ r₁.faces, ∀ its ∈ f.2.1, ∀ its' : List RItem, its'.Sublist its →
      readingLegs r₂.program nm its' = readingLegs r.program nm its' :=
    fun f hf its hits its' hs => by
      rw [hp₂']; exact readingLegs_append_program _ _ _ fun it hit => hnode it (hitem f hf its hits it (hs.subset hit))
  -- the items of one entry
  have hcorner : ∀ f ∈ r₁.faces, ∀ its ∈ f.2.1,
      readingLegs r₂.program nm (its.filter fun it => decide (it.key ≠ ρ.1)) =
        (readingLegs r₁.program nm its).filter (fun n => !decide (n ∈ a ++ b)) := by
    intro f hf its hits
    rw [hlegs₂ f hf its hits _ (List.filter_sublist), hlegs₁ f hf its hits]
    have key : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) →
        readingLegs r.program nm (l.filter fun it => decide (it.key ≠ ρ.1)) =
          (readingLegs r.program nm l).filter (fun n => !decide (n ∈ a ++ b)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons it l ih =>
          have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
          have hit := hl it List.mem_cons_self
          have hR : readingLegs r.program nm (it :: l) = it.legs r.program nm ++ readingLegs r.program nm l := by
            simp [readingLegs]
          rw [hR, List.filter_append, List.filter_cons]
          by_cases hk : it.key = ρ.1
          · have hz : (it.legs r.program nm).filter (fun n => !decide (n ∈ a ++ b)) = [] := by
              refine List.filter_eq_nil_iff.mpr fun n hn => ?_
              rcases honly it (htree it hit) hk with rfl | rfl
              · rw [hnearL] at hn; simp [hn]
              · rw [hfarL] at hn; simp [hn]
            simp only [hk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
            rw [ih', hz, List.nil_append]
          · have hz : (it.legs r.program nm).filter (fun n => !decide (n ∈ a ++ b)) = it.legs r.program nm := by
              refine List.filter_eq_self.mpr fun n hn => ?_
              have := hdisj it (htree it hit) hk n hn
              rw [hnearL, hfarL] at this
              simp [this]
            simp only [hk, ne_eq, not_false_eq_true, decide_true, if_true]
            have hR' : readingLegs r.program nm (it :: l.filter fun it => decide (it.key ≠ ρ.1)) =
                it.legs r.program nm ++ readingLegs r.program nm (l.filter fun it => decide (it.key ≠ ρ.1)) := by
              simp [readingLegs]
            rw [hR', ih', hz]
    exact key its fun it hit => hitem f hf its hits it hit
  -- the faces after the merge
  have hface := fun (j : ℕ) (hj : j < r₁.faces.length) => Record.mergeOp_face_at hK hdim PL ops M hbl hS hF hsh hj
  have hreadB := (hface jB hjB).1 rfl
  rw [hρ] at hreadB
  have hVh := (ht.dead ρ hρ hd).2
  obtain ⟨V, hV⟩ : ∃ V, r.mgV i vis = far :: V := by
    cases h : r.mgV i vis with
    | nil => rw [h] at hVh; simp at hVh
    | cons x V => rw [h] at hVh; simp only [List.head?_cons, Option.some.injEq] at hVh; exact ⟨V, by rw [hVh]⟩
  have hread : Record.faceReading (r₁.faces[jB]'hjB) = r.mgU i ++ near :: far :: V := by
    rw [hreadB, hV]; simp [rootItems, hnear]
  -- the two items of `ρ` in the faces before the merge
  have hfDlt : fD < r.faces.length := hsh.fD_lt
  have hfBlt : fB < r.faces.length := hsh.fB_lt
  have hmem_read : ∀ (f : List ℕ × List (List RItem) × ℕ) (it : RItem),
      it ∈ Record.faceReading f ↔ it ∈ f.2.1.flatten := fun f it => by
    unfold Record.faceReading; simp [List.mem_flatten]
  have hnearD : near ∈ (r.faces[fD]'hfDlt).2.1.flatten := by
    have h := hdiskN
    unfold Record.mgFD at h
    rw [List.getD_eq_getElem _ _ hfDlt] at h
    exact (hmem_read _ _).mp h
  have hfBm : r.mgFB i ∈ r.faces := by
    unfold Record.mgFB; rw [List.getD_eq_getElem _ _ hfBlt]; exact List.getElem_mem _
  have hJ : r.mgJ i < (r.mgFB i).2.1.length := by
    rw [hS.facesNodup.2.2 _ hfBm]; exact List.idxOf_lt_length_iff.mpr hsh.kz_mem
  have hfarB : far ∈ (r.faces[fB]'hfBlt).2.1.flatten := by
    have h := Record.reading_mgFB r i vis hJ
    have hm : far ∈ Record.faceReading (r.mgFB i) := by rw [h, hV]; simp
    unfold Record.mgFB at hm
    rw [List.getD_eq_getElem _ _ hfBlt] at hm
    exact (hmem_read _ _).mp hm
  have hks : ((r.faces.flatMap fun f => f.2.1.flatten).map fun x => (x.key, x.side)).Nodup := hS.keyed.1
  have hnearA : near ∈ r.allItems := List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hnearD⟩
  have hfarA : far ∈ r.allItems := List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hfarB⟩
  have hnear₁ : readingLegs r₁.program nm [near] = a := by
    rw [hp₁, readingLegs_append_program _ _ _ (fun it hit => by
      rw [List.mem_singleton] at hit; subst hit; exact hnode _ hnearA)]
    simp [readingLegs, hnearL]
  have hfar₁ : readingLegs r₁.program nm [far] = b := by
    rw [hp₁, readingLegs_append_program _ _ _ (fun it hit => by
      rw [List.mem_singleton] at hit; subst hit; exact hnode _ hfarA)]
    simp [readingLegs, hfarL]
  -- the other faces read neither side
  have hfree : ∀ k (hk : k < r₁.faces.length), k ≠ jB →
      ∀ n ∈ readingLegs r₁.program nm (Record.faceReading (r₁.faces[k]'hk)), n ∉ a ++ b := by
    intro k hk hkj n hn hnG
    obtain ⟨j', hj', hjB', hjD', hc, -⟩ := (hface k hk).2 hkj
    obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
    have hit' : it ∈ (r.faces[j']'hj').2.1.flatten := by
      rw [← hc]; exact (hmem_read _ _).mp hit
    have hitA : it ∈ r.allItems := List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hit'⟩
    have hnit' : n ∈ it.legs r.program nm := by
      rw [hp₁, RItem.legs_append_program _ _ _ (hnode it hitA)] at hnit; exact hnit
    by_cases hk' : it.key = ρ.1
    · rcases honly it (htree it hitA) hk' with rfl | rfl
      · exact flatMap_map_ne hks hj' hfDlt hjD' hit' hnearD rfl
      · exact flatMap_map_ne hks hj' hfBlt hjB' hit' hfarB rfl
    · have := hdisj it (htree it hitA) hk' n hnit'
      rw [hnearL, hfarL] at this
      exact this hnG
  -- the contents of the faces kept
  have hF₁ := Record.mergeOp_formsSound hK hdim PL ops M hbl hS hF hsh
  have hold : ∀ f ∈ r₁.faces, ∀ l, contentMap K r₂ f.2.2 l = contentMap K r₁ f.2.2 l := by
    intro f hf l
    obtain ⟨g, hg, hgn⟩ := hF₁.2 f hf
    have hlt : f.2.2 < r₁.exprs.length := by rw [← hgn]; exact (hF₁.1 g hg).1
    unfold contentMap
    rw [hkeepN _ hlt]
  -- the node of the merged face
  have hnodeB : (r₁.faces[jB]'hjB).2.2 = (r.mgContent i vis ops).contentOf fB := by
    have h := hfrM.form
    unfold Record.formOfNode at h
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [← hfmn, this]
    show _ = (r₁.faces.getD jB ([], [], 0)).2.2
    rw [List.getD_eq_getElem _ _ hjB]
  have hUlegs : readingLegs r₁.program nm (r.mgU i) = readingLegs r.program nm (r.mgU i) := by
    rw [hp₁]
    refine readingLegs_append_program _ _ _ fun it hit => hnode it ?_
    have hm : it ∈ r.mgU i ++ near :: far :: V := List.mem_append_left _ hit
    rw [← hread] at hm
    obtain ⟨its, hits, hit'⟩ := List.mem_flatten.mp ((hmem_read _ _).mp hm)
    exact hitem _ (List.getElem_mem _) its hits it hit'
  obtain ⟨w, hw, hw1⟩ := hX
  obtain ⟨body, -, -, hw2, -, -⟩ := hshape'.treeX w hw hw1
  replace hw2 : w.2 = .crossing ρ.1 ρ.2.1 ρ.2.2 body := hw2
  have hfarW : r.itemWord far = W := by
    rw [← hWc]
    refine itemWord_far_of_tree hS.keysNodup (List.mem_append_left _ (List.mem_map_of_mem hw)) ?_
    rw [hw2]; simp [RTree.invOf]
  have hnearW : r.itemWord near = WordNode.dualWord W := by
    rw [← hfarW]; rfl
  refine ⟨hjB, V, ?_, ?_, ?_, ?_, ?_, ?_, hcorner, hread, hnear₁, hfar₁, hfree, hold, ?_, ?_, hWAB⟩
  · rw [hr₂, hr₂eq]
  · rw [hr₂, hr₂eq]
  · rw [hr₂, hr₂eq]
  · intro t htt
    rw [hp₂]
    exact RTree.toCTree_append r₁.program more hfrM.backward nm nm t
      ((Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hF hsh ht).1 t htt) fun _ _ _ _ => rfl
  · intro t htt o ho
    rw [hp₂]
    exact WordProgram.word_append r₁.program more
      (RTree.readout_below_mg t ((Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hF hsh ht).1 t htt) o ho)
  · rw [hr₂, hr₂eq]; rfl
  · rw [hcv, hnodeB, Record.mergeOp_nodeValue, hUlegs, itemsString_length_legs_mg r nm, length_crossWord, hlenW]
  · rw [hnodeB, Record.mergeOp_nodeValue, ← hnC, htgtC, hρ, hV, hUlegs]
    simp only [rootItems, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← length_flatMap_itemWord_legs r nm (r.mgU i), List.drop_left, hnearW]
    rw [List.take_left' (by rw [length_dualWord'])]

end Close

end SymPlGH.Paper.Section14Record
