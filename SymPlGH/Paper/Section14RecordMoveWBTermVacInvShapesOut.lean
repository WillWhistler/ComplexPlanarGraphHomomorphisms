module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvShapes

/-!
# The unshaded bigon on records: the stacks and the disk after the vacuum step (Theorem 14.10, `The content`)

With the naming `vacNm r nm i a₁ a₂`, when the form of the disk has the left wire `N` (`M` its letter): the tree of `d`
keeps its stack `psX` (`vacFull_stackX`, also when the record is kept); the tree of `φ d` carries the stack
`psY ++ [([M], [a₁], [a₂])]` (`vacFull_stackY`, `vacFull_visitShape`); and the disk reads the first sides of `psX`,
of `psY` and `a₁`, with the emitted vector on the old target followed by `M^∨` (`vacFull_diskUnrotated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}
  {nm : Naming} {a₁ a₂ : ℕ}

theorem keys_of_crossAt {t : RTree} {k : ℕ} {x : ℕ × ℕ × Bool} (h : t.crossAt k = some x) : x.1 ∈ t.keys :=
  (RTree.keys_perm_split t).mem_iff.mpr (List.mem_append_left _ (RTree.crossAt_key_mem h))

/-- **The record after the vacuum step extends the old one**; it is the old one, or has the trees and entries of
`Record.vacTrees` for the letter of the left wire of the form of the disk. -/
theorem vacFull_cases (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) :
    r.Extends (r.vacFull ops i) ∧ (r.vacFull ops i = r ∨ ∃ N fm,
      r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm ∧ fm.left = some N ∧
      VacSame (r.vacTrees i (K.wire N)) (r.vacFull ops i)) := by
  obtain ⟨-, -, ⟨fm, hfm, -, -⟩, -⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact ⟨Record.Extends.vacRefl r, Or.inl rfl⟩
  · refine ⟨((vacTrees_extends r i (K.wire N)).vacTrans ?_).vacTrans (vacFull_ext_disk ops hfm hL),
      Or.inr ⟨N, fm, hfm, hL, vacSame_full ops hfm hL⟩⟩
    obtain ⟨h₁, h₂, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
    exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

/-- **The stack of `d` is kept.** -/
theorem vacFull_stackX (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hiφ : r.graph.vacPhi i ≠ i) {psX : StripStack}
    (hX : StackShape r nm i kz psX) : StackShape (r.vacFull ops i) (vacNm r nm i a₁ a₂) i kz psX := by
  obtain ⟨hext, hcase⟩ := vacFull_cases ops C hF
  obtain ⟨w, hw, hw1, hk, h0, h1⟩ := hX
  have hw' : w ∈ (r.vacFull ops i).vertexTrees := by
    rcases hcase with h | ⟨N, fm, -, -, hs⟩
    · rw [h]; exact hw
    · rw [hs.vertexTrees]
      obtain ⟨P, Q, o, T, h₀, h₁, hP, hQ, -⟩ := vac_trees_split C (K.wire N)
      rw [h₀] at hw; rw [h₁]
      rcases List.mem_append.mp hw with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd ((congrArg Prod.fst h).symm.trans hw1) hiφ
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hwt : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
  refine ⟨w, hw', hw1, hk, h0, fun hne => ?_⟩
  obtain ⟨κ, p, inv, hc, hcw, hA, hB⟩ := h1 hne
  have hp : p < r.program.length := RTree.crossAt_lt (C.stage.treesBelow _ hwt) hc
  have hκ := vac_fresh (nm := nm) (i := i) (a₁ := a₁) (a₂ := a₂) w.2 hwt κ (keys_of_crossAt hc)
  obtain ⟨more, hmore⟩ := hext.program
  refine ⟨κ, p, inv, hc, by rw [hmore, crossWord_append_vi _ _ hp, hcw], ?_, ?_⟩
  · rw [names_congr _ _ _ _ _ _ fun j => hκ _ j, hA]
  · rw [names_congr _ _ _ _ _ _ fun j => hκ _ j, hB]

/-- The node of the joined crossing reads `M` followed by the word of the old crossing. -/
theorem vacFull_word_node (C : VacCtx K letters r i kb kz ps) {r' : Record} (M : Letter)
    (hext : (r.vacTrees i M).Extends r') :
    r'.program.word (vacNode r.program.length (r.vacCross i)) =
      [M] ++ ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2) := by
  have hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length := fun x hx =>
    RTree.crossAt_lt (C.stage.treesBelow _ (wbTreeAt_mem_trees C.root C.roots)) hx
  have hlt : vacNode r.program.length (r.vacCross i) < (r.vacTrees i M).program.length := by
    rw [vacTrees_program, List.length_append]; exact vacNode_lt _ M _
  rw [hext.word _ hlt]
  have h := word_vacNode r.program M (r.vacCross i) hcr
  rw [vacTrees_program]
  simp only [crossWord, Bool.false_eq_true, ↓reduceIte] at h ⊢
  exact h

section SomeN

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {N : ℕ} {fm : BVForm}

theorem vacFull_ext_trees (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N) : (r.vacTrees i (K.wire N)).Extends (r.vacFull ops i) := by
  obtain ⟨h₁, h₂, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
  exact (show (r.vacTrees i (K.wire N)).Extends _ from ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩).vacTrans (vacFull_ext_disk ops hfm hL)

/-- **The tree of `φ d` after the vacuum step**, with the joined crossing above `kb`. -/
theorem vacFull_treeY (C : VacCtx K letters r i kb kz ps)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N) :
    ∃ o T, (r.vacFull ops i).wbTreeAt (r.graph.vacPhi i) =
        vacWrap o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb) ∧
      (r.graph.vacPhi i, vacWrap o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb)) ∈
        (r.vacFull ops i).vertexTrees ∧ (∀ rest ∈ o, kb ∉ rest.cornerNames) ∧
      r.wbTreeAt (r.graph.vacPhi i) = vacWrap o T ∧ StackTop r kb ps T ∧
      (T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb)) ∧ r.vacCross i = T.crossAt kb := by
  obtain ⟨P, Q, o, T, h₀, h₁, hP, hQ, hw, ho, hST, hT, hc⟩ := vac_trees_split C (K.wire N)
  have hv := (vacSame_full ops hfm hL).vertexTrees
  have hmem : (r.graph.vacPhi i, vacWrap o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb)) ∈
      (r.vacFull ops i).vertexTrees := by rw [hv, h₁]; simp
  refine ⟨o, T, ?_, hmem, ho, hw, hST, hT, hc⟩
  have hnd : ((r.vacFull ops i).vertexTrees.map Prod.fst).Nodup := by
    rw [hv, h₁]; have := C.roots; rw [h₀] at this; simpa using this
  exact Record.wbTreeAt_eq hnd hmem

/-- **The stack of `φ d` after the vacuum step.** -/
theorem vacFull_stackY (C : VacCtx K letters r i kb kz ps)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    {psY : StripStack} (hY : StackShape r nm (r.graph.vacPhi i) kb psY) :
    StackShape (r.vacFull ops i) (vacNm r nm i a₁ a₂) (r.graph.vacPhi i) kb (psY ++ [([K.wire N], [a₁], [a₂])]) := by
  obtain ⟨o, T, hw', hmem, ho, hw, -, hT, hc⟩ := vacFull_treeY ops C hfm hL
  have hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length := fun x hx =>
    RTree.crossAt_lt (C.stage.treesBelow _ (wbTreeAt_mem_trees C.root C.roots)) hx
  have hcY : (r.wbTreeAt (r.graph.vacPhi i)).crossAt kb = r.vacCross i := by
    rw [Record.vacCross, C.kb_eq]
  obtain ⟨w, hwm, hw1, -, h0, h1⟩ := hY
  have hww : w.2 = r.wbTreeAt (r.graph.vacPhi i) := by rw [← hw1, Record.wbTreeAt_eq C.roots hwm]
  have hword := vacFull_word_node C (K.wire N) (vacFull_ext_trees ops hfm hL)
  refine ⟨_, hmem, rfl, ?_, fun h => absurd h (by rw [stackWord_snoc]; simp), fun _ => ⟨r.vacFreshKey, vacNode r.program.length (r.vacCross i),
    false, ?_, ?_, ?_, ?_⟩⟩
  · rcases o with _ | rest <;> simp [vacWrap, vacTop, RTree.cornerNames, RForest.cornerNames]
  · dsimp only
    rw [crossAt_wrap o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb) kb
      (Or.inr ⟨_, _, rfl⟩) ho]; simp [vacTop, RTree.crossAt, RTree.cornerName?]
  · simp only [crossWord, Bool.false_eq_true, ↓reduceIte]
    rw [hword, stackWord_snoc]
    by_cases hps : stackWord psY = []
    · have : r.vacCross i = none := by rw [← hcY, ← hww]; exact (h0 hps).1
      rw [this, hps]; rfl
    · obtain ⟨κ, p, inv, hcp, hcw, -, -⟩ := h1 hps
      rw [hww, hcY] at hcp
      rw [hcp]; simp [Option.elim, hcw]
  · rw [stackA_snoc]
    by_cases hps : stackWord psY = []
    · obtain ⟨hn₀, hA₀, -⟩ := h0 hps
      have hn : r.vacCross i = none := by rw [← hcY, ← hww]; exact hn₀
      have e : vacNm r nm i a₁ a₂ = vacNaming nm r.vacFreshKey 0 0 a₁ a₂ := by simp [vacNm, hn, vacKey, vacLen]
      rw [e, stackWord_snoc, hps, hA₀]
      have := names_vacNaming_near nm r.vacFreshKey 0 0 a₁ a₂
      simpa [stackWord, stackA, names] using this
    · obtain ⟨κ, p, inv, hcp, hcw, hA, -⟩ := h1 hps
      rw [hww, hcY] at hcp
      have e : vacNm r nm i a₁ a₂ = vacNaming nm r.vacFreshKey κ (stackWord psY).length a₁ a₂ := by
        simp [vacNm, hcp, vacKey, vacLen, hcw]
      rw [e, stackWord_snoc, List.length_append, List.length_singleton, Nat.add_comm, names_vacNaming_near, hA]
  · rw [stackB_snoc]
    by_cases hps : stackWord psY = []
    · obtain ⟨hn₀, -, hB₀⟩ := h0 hps
      have hn : r.vacCross i = none := by rw [← hcY, ← hww]; exact hn₀
      have e : vacNm r nm i a₁ a₂ = vacNaming nm r.vacFreshKey 0 0 a₁ a₂ := by simp [vacNm, hn, vacKey, vacLen]
      rw [e, stackWord_snoc, hps, hB₀]
      have := names_vacNaming_far nm r.vacFreshKey 0 0 a₁ a₂
      simpa [stackWord, stackB, names] using this
    · obtain ⟨κ, p, inv, hcp, hcw, -, hB⟩ := h1 hps
      rw [hww, hcY] at hcp
      have e : vacNm r nm i a₁ a₂ = vacNaming nm r.vacFreshKey κ (stackWord psY).length a₁ a₂ := by
        simp [vacNm, hcp, vacKey, vacLen, hcw]
      rw [e, stackWord_snoc, List.length_append, List.length_singleton, Nat.add_comm, names_vacNaming_far, hB]

/-- **The trees of the two vertices of the bigon after the vacuum step.** -/
theorem vacFull_visitShape (C : VacCtx K letters r i kb kz ps)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hiφ : r.graph.vacPhi i ≠ i) :
    VisitShape (r.vacFull ops i) i (r.graph.vacPhi i) kb kz (ps ++ [([K.wire N], [a₁], [a₂])]) := by
  obtain ⟨o, T, hw', -, ho, hw, hST, hT, hc⟩ := vacFull_treeY ops C hfm hL
  have hword := vacFull_word_node C (K.wire N) (vacFull_ext_trees ops hfm hL)
  refine ⟨⟨vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb, ?_,
    fun h => absurd h (by rw [stackWord_snoc]; simp),
    fun _ => ⟨_, _, rfl, ?_⟩⟩, ?_⟩
  · rcases o with _ | rest
    · exact Or.inl hw'
    · exact Or.inr ⟨rest, hw'⟩
  · rw [hword, stackWord_snoc]
    by_cases hps : stackWord ps = []
    · have : T = .corner kb := hST.1 hps
      subst this
      rw [hc, hps]; rfl
    · obtain ⟨κ, p, hT', hpw⟩ := hST.2 hps
      subst hT'
      rw [hc]; simp [RTree.crossAt, RTree.cornerName?, Option.elim, crossWord, hpw]
  · obtain ⟨A, hA, hA'⟩ := C.shape.2
    refine ⟨A, ?_, hA'⟩
    have e := vacFull_wbTreeAt_other C (K.wire N) (vacSame_full ops hfm hL).vertexTrees (Ne.symm hiφ)
    unfold RootShape at hA ⊢
    rw [e]; exact hA

/-- **The emitted vector is a vector**: the content of the disk after the vacuum step has the empty source. -/
theorem vacFull_disk_src (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N) : (nodeValue K (r.vacFull ops i) (vacDiskNode r.exprs.length fm.right)).src = [] := by
  obtain ⟨-, h₂, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
  obtain ⟨more, hmore⟩ := (vacFull_ext_disk ops hfm hL).exprs
  rw [h₂] at hmore
  have he : (r.vacTrees i (K.wire N)).exprs = r.exprs := rfl
  rw [he] at hmore
  set n := r.exprs.length with hn
  have get : ∀ k, k < (if fm.right.isSome then 8 else 6) → (r.vacFull ops i).exprs[n + k]? = (vacDiskNodes ops ops.unitTag n fm.map r.program.length
      (r.vacTrees i (K.wire N)).program.length ((r.vacTrees i (K.wire N)).program.length + 1) fm.right)[k]? := by
    intro k hk
    rw [hmore, List.append_assoc, List.getElem?_append_right (by omega)]
    simp only [show n + k - r.exprs.length = k by omega]
    have h : k < (vacDiskNodes ops ops.unitTag n fm.map r.program.length
        (r.vacTrees i (K.wire N)).program.length ((r.vacTrees i (K.wire N)).program.length + 1) fm.right).length := by
      rcases hR : fm.right with _ | b <;> simp [vacDiskNodes, hR] at hk ⊢ <;> omega
    rw [List.getElem?_append_left h]
  rcases hR : fm.right with _ | b
  · have e₅ := get 5 (by simp [hR])
    have e₄ := get 4 (by simp [hR])
    simp only [vacDiskNodes, hR, List.getElem?_cons_succ, List.getElem?_cons_zero] at e₅ e₄
    obtain ⟨h₅, e₅⟩ := List.getElem?_eq_some_iff.mp e₅
    obtain ⟨h₄, e₄⟩ := List.getElem?_eq_some_iff.mp e₄
    simp only [vacDiskNode]
    rw [nodeValue_eq K _ _ h₅, e₅]
    simp only [ENode.value, NVal.comp, show n + 4 < n + 5 by omega, ↓reduceIte]
    rw [nodeValue_eq K _ _ h₄, e₄]
    simp [ENode.value, legWord]
  · have e₇ := get 7 (by simp [hR])
    have e₆ := get 6 (by simp [hR])
    simp only [vacDiskNodes, hR, List.getElem?_cons_succ, List.getElem?_cons_zero] at e₇ e₆
    obtain ⟨h₇, e₇⟩ := List.getElem?_eq_some_iff.mp e₇
    obtain ⟨h₆, e₆⟩ := List.getElem?_eq_some_iff.mp e₆
    simp only [vacDiskNode]
    rw [nodeValue_eq K _ _ h₇, e₇]
    simp only [ENode.value, NVal.comp, show n + 6 < n + 7 by omega, ↓reduceIte]
    rw [nodeValue_eq K _ _ h₆, e₆]
    simp [ENode.value, legWord]

end SomeN

end SymPlGH.Paper.Section14Record
