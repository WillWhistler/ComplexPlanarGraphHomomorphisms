module

public import SymPlGH.Paper.Section14RecordNodesShadedBigonMove
public import SymPlGH.Paper.Section14RecordNodesNormNear

/-!
# The normal forms of the shaded bigon write every node for consecutive items (Lemma 14.39 (b))

From the record after the merge (`Record.sbPostMerge`), the steps of the two normal forms without their removals
write every node for items consecutive in a round of that record (`Record.sbPost_nodes`): every item of the readings
after the merge stands for a node of the program of the strings (`Record.sbPostMergeFaces_node_lt`), and the near
side of every crossing of the state stands in an entry (the hypothesis `NearCov`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

namespace Record

variable {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

theorem sbReading₀_node_lt_sLL (hFS : SBFaceShape r d) :
    ∀ x ∈ r.sbReading₀ d, x.node < (r.sbParts d).sLL.2.length := by
  obtain ⟨⟨more, hmore⟩, -, ⟨mI, hmI⟩, ⟨mL, hmL⟩⟩ := Record.sb_sLL_spec hI d
  have hrl : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmore, List.length_append]; omega
  have hIl : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sLL.2.length := by rw [hmI, List.length_append]; omega
  have hLl : (r.sbParts d).sL.2.length ≤ (r.sbParts d).sLL.2.length := by rw [hmL, List.length_append]; omega
  obtain ⟨-, -, hIP⟩ := Record.sb_sI_spec hI d
  have h₁ : r.sbF₁ d ∈ r.faces := sbF₁_mem hFS
  have h₂ : r.sbF₂ d ∈ r.faces := sbF₂_mem hFS
  have hall : ∀ f ∈ r.faces, ∀ x ∈ f.2.1.flatten, x ∈ r.allItems := fun f hf x hx =>
    List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have hsub : ∀ (E : List (List RItem)) (i n : ℕ) x, (x ∈ (E.take i).reverse.flatten ∨
      x ∈ (E.drop (i + 1)).reverse.flatten ∨ x ∈ (E.getD i []).drop n) → x ∈ E.flatten := by
    intro E i n x hx
    have hj : ∀ y, y ∈ E.getD i [] → y ∈ E.flatten := fun y hy => by
      by_cases hlt : i < E.length
      · rw [List.getD_eq_getElem _ _ hlt] at hy
        exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, hy⟩
      · rw [List.getD_eq_default _ _ (by omega)] at hy; simp at hy
    rcases hx with hx | hx | hx
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_take (List.mem_reverse.mp hl), hx⟩
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hx⟩
    · exact hj x (List.mem_of_mem_drop hx)
  have old : ∀ y, y ∈ r.allItems → (r.sbRR d y).node < (r.sbParts d).sLL.2.length := fun y hy => by
    rw [sbRR_node]; have := Record.item_node_lt hI hy; omega
  have tree : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ y ∈ f.2.ritems, y.node < (r.sbParts d).sLL.2.length :=
    fun f hf y hy => by have := (RTree.mem_ritems f.2 (Record.sb_JI_fine hI d f hf).1 y hy).2; omega
  have ghost : ∀ y, y ∈ (r.sbParts d).yg.ritems ∨ y ∈ (r.sbParts d).xg.ritems →
      (r.sbRR d y).node < (r.sbParts d).sLL.2.length := by
    intro y hy
    rw [sbRR_node]
    rcases hy with hy | hy
    · rcases ygR_node _ _ _ y hy with ⟨f, hf, hyf⟩ | hn
      · exact tree f hf y hyf
      · obtain ⟨-, -, hL⟩ := Record.sb_sL_spec hI d
        have := hL _ hn
        omega
    · rw [sb_xg_ritems] at hy
      unfold sbSide2b at hy
      cases hs : (r.sbParts d).sI.1 with
      | none =>
        rw [hs] at hy; simp only [List.nil_append, List.append_nil] at hy
        unfold sbLeftItems at hy
        obtain ⟨f, hf, hyf⟩ := List.mem_flatMap.mp hy
        exact tree f (List.mem_filter.mp hf).1 y hyf
      | some p =>
        rw [hs] at hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with (rfl | hy) | rfl
        · exact (by have := hIP p hs; show p < _; omega)
        · unfold sbLeftItems at hy
          obtain ⟨f, hf, hyf⟩ := List.mem_flatMap.mp hy
          exact tree f (List.mem_filter.mp hf).1 y hyf
        · exact (by have := hIP p hs; show p < _; omega)
  intro x hx
  rw [sbReading₀_split hI d hFS] at hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · refine old y (hall _ h₂ y ?_)
    unfold sbZ₂ sbRotO₂ at hy
    rcases hy with hy | hy
    · exact hsub _ _ 0 y (.inl hy)
    · exact hsub _ _ 0 y (.inr (.inl hy))
  · exact ghost y (.inl hy)
  · refine old y (hall _ h₁ y ?_)
    unfold sbY₁ sbRotO₁ at hy
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hsub _ _ _ y (.inr (.inr hy))
    · exact hsub _ _ 0 y (.inl hy)
    · exact hsub _ _ 0 y (.inr (.inl hy))
  · exact ghost y (.inr hy)
  · exact old y (hall _ h₂ y (hsub _ _ _ y (.inr (.inr hy))))


omit hI in
theorem sbPostMergeFaces_node_lt' {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d) :
    ∀ f ∈ r.sbPostMergeFaces d ops, ∀ e ∈ f.2.1, ∀ it ∈ e, it.node < (r.sbParts d).sLL.2.length := by
  obtain ⟨⟨more, hmore⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hrl : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmore, List.length_append]; omega
  intro f hf e he it hit
  rcases Record.mem_sbPostMergeFaces ops hf with rfl | hf'
  · simp only [Record.sbPostFace, List.mem_singleton] at he
    subst he
    rw [stubsFilter_eq] at hit
    have hit' := (List.mem_filter.mp hit).1
    rw [Record.sbMergedRot_eq hI d h hFS] at hit'
    exact sbReading₀_node_lt_sLL hI d hFS it hit'
  · unfold Record.sbPreFaces at hf'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hit
    rw [sbRR_node]
    have hy' : y ∈ r.allItems := by
      by_cases hlt : i < r.faces.length
      · rw [List.getD_eq_getElem _ _ hlt] at hl
        exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hlt, List.mem_flatten.mpr ⟨l, hl, hy⟩⟩
      · rw [List.getD_eq_default _ _ (by omega)] at hl; simp at hl
    have := Record.item_node_lt hI hy'
    omega

end Record

section Fold

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The normal forms after the merge write every node for consecutive items** (Lemma 14.39 (b)): items
consecutive in a round of the record after the merge, when the near side of every crossing of the state stands in an
entry. -/
theorem Record.sbPost_nodes (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hcov : r.Covered Cat K) (hRB : Backward (r.sbF d ops).program)
    (hpre : PiecesOK (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits (r.sbPreFaces d))
    (hmerged : ∀ l ∈ r.sbMPreE d, ∃ ps : List (List RItem), l.map (r.sbRR d) = ps.flatten ∧
      ∀ g ∈ ps, g ∈ contourRuns (treesState (r.sbPreTrees d) (r.sbS₀ d)).cits)
    (hsu : StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d))
    (hab : Record.AbsentAbove (Cat := Cat) (K := K) (r.sbRX d ops) (r.sbPostMergeFaces d ops)
      (r.sbParts d).sLL.2.length (r.sb d).program.length)
    (hnear : NearCov ((treesState (r.sbPreTrees d) (r.sbS₀ d)).dropKeys (r.sbStubKeysM d))
      (r.sbPostMergeFaces d ops)) :
    NodesFrom (r.sbF d ops).program (r.sbParts d).sLL.2.length (r.sbParts d).sLL.2.length
      (r.sb d).program.length (r.sbPostMerge d ops).ItemsConsecutive := by
  set S := r.sbStubKeysM d with hS
  set σ₀ := treesState (r.sbPreTrees d) (r.sbS₀ d) with hσ₀
  set σe := treesState (r.sb d).rtrees (r.sbParts d).ny.2.1 with hσe
  set tr := r.sbStepsT d with htr
  have hrunD : NRunD tr σ₀ σe := Record.sb_runD h hI
  have W := sbW₀_stepInv hI d ops h hCat hNew hK hF hcov hRB
  have hstubS : ∀ key p inv, TStep.stub key p inv ∈ tr → key ∈ S := by
    intro key p inv hm
    have hm' : (key, p, inv) ∈ NormStep.stubs (r.sbParts d).steps := by
      rw [← Record.sbStepsT_step]
      exact List.mem_filterMap.mpr ⟨NormStep.stub key p inv, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) hm'
  have hSstub : ∀ κ ∈ S, ∃ p inv, TStep.stub κ p inv ∈ tr := by
    intro κ hκ
    obtain ⟨⟨k, p, inv⟩, hm, rfl⟩ := List.mem_map.mp hκ
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hm
    rw [← Record.sbStepsT_step] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases y with
    | stub k' p' i' => simp [TStep.step, NormStep.stubs] at hxe; obtain ⟨rfl, rfl, rfl⟩ := hxe; exact ⟨_, _, hy⟩
    | merge => simp [TStep.step] at hxe
    | absorb => simp [TStep.step] at hxe
  have hSb : ∀ κ ∈ S, κ < σ₀.b := fun κ hκ => by
    obtain ⟨p, inv, hm⟩ := hSstub κ hκ; exact (hsu κ p inv hm).1
  have hScross : ∀ κ ∈ S, ∃ q, q ∈ σ₀.cross ∧ q.1 = κ := fun κ hκ => by
    obtain ⟨p, inv, hm⟩ := hSstub κ hκ; exact NRunD.stub_mem tr σ₀ σe hrunD κ p inv hm (hSb κ hκ)
  have hdisj := List.nodup_append.mp W.keysNd
  have hSr : ∀ c ∈ σ₀.reads, c.1 ∉ S := fun c hc hcS => by
    obtain ⟨q, hq, hqk⟩ := hScross _ hcS
    exact hdisj.2.2 _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hc) hqk
  obtain ⟨hrun, hkeysT⟩ := NRunD.dropStubs S tr σ₀ σe hrunD (fun c hc => (W.crossLt c hc).1) hSb hSr
    (fun κ hκ => .inl (hSstub κ hκ)) hstubS
  -- the invariants at the start
  have hItems : ∀ f ∈ r.sbPostMergeFaces d ops, ∀ its ∈ f.2.1, ∀ it ∈ its, it.key < σ₀.b := by
    intro f hf its hits it hit
    have hf' := Record.mem_sbPostMergeFaces ops hf
    rcases hf' with rfl | hf'
    · simp only [Record.sbPostFace, List.mem_singleton] at hits
      subst hits
      rw [stubsFilter_eq] at hit
      have hit' := (List.mem_filter.mp hit).1
      rw [Record.sbMergedRot_eq hI d h hFS] at hit'
      unfold Record.sbReading₀ at hit'
      simp only [Record.faceReading, List.mem_flatten, List.mem_reverse, List.mem_map] at hit'
      obtain ⟨l', ⟨l, hl, rfl⟩, hit'⟩ := hit'
      obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit'
      exact Record.sbMPreE_keys hI hFS l hl it₀ hit₀
    · exact W.itemsLt f hf' its hits it hit
  have hIB : Record.StepInvB Cat K (r.sbRX d ops) (σ₀.dropKeys S) (r.sbPostMergeFaces d ops) (r.sb d).program.length :=
    { pre := W.pre
      backward := W.backward
      keysNd := W.keysNd.sublist ((List.filter_sublist).map _ |>.append (List.Sublist.refl _))
      crossLt := fun c hc => W.crossLt c (List.mem_filter.mp hc).1
      readLt := W.readLt
      itemsLt := hItems
      absentNew := hab _ (fun c hc => (W.crossLt c (List.mem_filter.mp hc).1).2) (fun c hc => (W.readLt c hc).2)
        (le_refl _) }
  have hcitems : ∀ it, Sum.inl it ∈ σ₀.cits → it.key ∈ S → it.side.isSome := by
    intro it hit hk
    cases hs : it.side with
    | some b => rfl
    | none =>
      exfalso
      obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨t₀, ht₀, ht'⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht'
      rcases ht' with rfl | rfl
      · have hr := RTree.citems_none t it hit hs
        obtain ⟨c, hc, hck⟩ := List.mem_map.mp hr
        exact hSr c (List.mem_flatMap.mpr ⟨t, ht₀, hc⟩) (hck ▸ hk)
      · simp [RTree.citems] at hit
  have hpc : PiecesOK (σ₀.dropKeys S).cits (r.sbPostMergeFaces d ops) := by
    have hruns : contourRuns (σ₀.dropKeys S).cits =
        (contourRuns σ₀.cits).map (List.filter fun it => !(decide (it.key ∈ S) && it.side.isSome)) := by
      show contourRuns (σ₀.cits.filter (keepCit S)) = _
      exact contourRuns_filter _ (keepCit S) (fun _ => rfl) (fun _ => rfl) σ₀.cits
    intro f hf its hits
    have hf' := Record.mem_sbPostMergeFaces ops hf
    rcases hf' with rfl | hf'
    · simp only [Record.sbPostFace, List.mem_singleton] at hits
      subst hits
      obtain ⟨ps, hps, hg⟩ := pieces_flatten (R := fun g => g ∈ contourRuns σ₀.cits)
        ((r.sbMPreE d).map (List.map (r.sbRR d))).reverse (fun l hl => by
          obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
          exact hmerged l₀ hl₀)
      refine ⟨ps.map (List.filter fun it => decide (it.key ∉ S)), ?_, fun g hg' => ?_⟩
      · rw [stubsFilter_eq, Record.sbMergedRot_eq hI d h hFS]
        show (((r.sbMPreE d).map (List.map (r.sbRR d))).reverse.flatten).filter _ = _
        rw [hps, List.filter_flatten]; rfl
      · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
        rw [hruns]
        refine List.mem_map.mpr ⟨g₀, hg g₀ hg₀, ?_⟩
        refine List.filter_congr fun it hit => ?_
        have hc := mem_of_contourRuns σ₀.cits (hg g₀ hg₀) hit
        by_cases hk : it.key ∈ S
        · simp [hk, hcitems it hc hk]
        · simp [hk]
    · obtain ⟨ps, hps, hg⟩ := hpre f hf' its hits
      refine ⟨ps, hps, fun g hg' => ?_⟩
      rw [hruns]
      refine List.mem_map.mpr ⟨g, hg g hg', ?_⟩
      refine List.filter_eq_self.mpr fun it hit => ?_
      have hk : it.key ∉ S := fun hk => by
        obtain ⟨p, inv, hm⟩ := hSstub _ hk
        exact (hsu _ p inv hm).2 f hf' its hits it (by rw [hps]; exact List.mem_flatten.mpr ⟨g, hg', hit⟩) rfl
      simp [hk]
  have he := normExpands_start (W := (r.sbRX d ops).program) (σ := σ₀.dropKeys S)
    (Record.sbPostMergeFaces_node_lt' d ops hI h hFS)
  have hD := normFoldB_nodes' (Cat := Cat) (K := K) (R := r.sbRX d ops) (lo' := (r.sbParts d).sLL.2.length)
    ((σ₀.dropKeys S).itemPair) (r.sbPostMergeFaces d ops) _ (σ₀.dropKeys S) (σe.dropKeys S)
    (r.sbPostMergeFaces d ops) hrun (by obtain ⟨m, hm⟩ := Record.sbRX_pre (r := r) (d := d) ops; exact ⟨m, hm⟩)
    (le_refl _) hab hIB (le_refl _) (le_refl _) hpc hnear he (NodesFrom.empty le_rfl)
  refine hD.mono fun L hL => ?_
  obtain ⟨f, hf, hL⟩ := hL
  refine ⟨f, hf, ?_⟩
  rw [show (r.sbPostMerge d ops).wlpItemPair = (σ₀.dropKeys S).itemPair from
    Record.withState_wlpItemPair _ _ _]
  exact hL

end Fold

end SymPlGH.Paper.Section14Record
