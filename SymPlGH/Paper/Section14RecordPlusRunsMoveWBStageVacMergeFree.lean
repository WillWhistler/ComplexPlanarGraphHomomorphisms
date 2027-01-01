module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacMergeLeaves
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBeyondStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvShape
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesEntries

/-!
# The node of the joined crossing in the expansions after the vacuum step (Theorem 14.10, proof of Lemma 14.23)

When a crossing stands above the leaf of the deleted `Q` (by the passage, `vacCross_false`), the vacuum step writes
the leaf of `M` at `n` and the concatenation of the joined crossing at `n + 1` (`vacNodes`). The node `n + 1` lies
below no node that the expansions of the contents after the step read: the old nodes of the expressions are renamed
from the record before the step (`vacOld_free`); the nodes of the emitted vector of the disk are of the plain kinds,
on the leaf of `M`, its dual and the letter of the right wire (`vacDisk_free`); the content of the face beyond is
reached by rotations, a juxtaposition with the base vector of `N` on the leaf of `M`, and the old content
(`vacRot_free`, `vacJuxt_free`). So the expansions of the old contents, of the disk and of the face beyond avoid
`n + 1` (`Record.vacFull_free`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The crossing above the leaf of the deleted `Q` is by the passage.** -/
theorem vacCross_false {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {κ p : ℕ}
    {inv : Bool} (hc : r.vacCross i = some (κ, p, inv)) : inv = false := by
  obtain ⟨o, T, hT, ho, -, hTs⟩ := vac_root_shape C.shape C.corners
  have e : r.vacCross i = T.crossAt kb := by
    unfold Record.vacCross; rw [hT, ← C.kb_eq, crossAt_wrap o T kb hTs ho]
  rw [e] at hc
  rcases hTs with rfl | ⟨κ', p', rfl⟩
  · simp [RTree.crossAt] at hc
  · simp [RTree.crossAt, RTree.cornerName?] at hc
    exact hc.2.2

section Free

variable {R : Record} {q : ℕ}

theorem Record.vacFree_plain' (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length) {j : ℕ}
    {e : ENode} (he : R.exprs[j]? = some e)
    (hp : VacPlain (VacGood R.program q) (fun a => R.VacNodeFree Cat K q a ∧ R.VacLegsFree K q a) j e) :
    R.VacNodeFree Cat K q j ∧ R.VacLegsFree K q j := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  exact R.vacFree_plain hB hFR hq hj (hej ▸ hp)

variable {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation keeps a node that avoids `q`.** -/
theorem vacRot_free (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length) (r₀ : Record)
    (Y : List RItem) (rf : Record × BVForm)
    (hext : ∀ (j : ℕ) (e : ENode), (vacRotStep ops r₀ Y rf).1.exprs[j]? = some e → R.exprs[j]? = some e)
    (h : R.VacNodeFree Cat K q rf.2.node ∧ R.VacLegsFree K q rf.2.node) (hlt : rf.2.node < rf.1.exprs.length) :
    (R.VacNodeFree Cat K q (vacRotStep ops r₀ Y rf).2.node ∧ R.VacLegsFree K q (vacRotStep ops r₀ Y rf).2.node) ∧
      (vacRotStep ops r₀ Y rf).2.node < (vacRotStep ops r₀ Y rf).1.exprs.length := by
  by_cases hY : Y = []
  · unfold vacRotStep; simp only [hY, ↓reduceIte]; exact ⟨h, hlt⟩
  rw [vacRotStep_eq ops r₀ hY rf] at hext ⊢
  set s := rf.1.vacPushWords (dualChain r₀ rf.1.program.length Y).1 with hs
  have hsl : s.exprs.length = rf.1.exprs.length := rfl
  have hrot : (s.pushExprs (rotateNodes ops s rf.2 (dualChain r₀ rf.1.program.length Y).2 (itemsLetters' r₀ Y))).exprs[
      s.exprs.length + 4]? = some (.rotate rf.2.node (itemsLetters' r₀ Y)) := by
    rw [Record.pushExprs_exprs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
  have hnode : (rotateForm ops s rf.2 (dualChain r₀ rf.1.program.length Y).2).node = s.exprs.length + 4 := rfl
  refine ⟨?_, ?_⟩
  · rw [hnode]
    exact Record.vacFree_plain' hB hFR hq (hext _ _ hrot) ⟨by omega, h⟩
  · rw [hnode, Record.pushExprs_exprs, List.length_append]
    simp [rotateNodes]

/-- **The juxtaposition with the base vector of `N` on a node that avoids `q`**: the base vector on the leaf of `M`
and the juxtaposition. -/
theorem vacJuxt_free (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length) (N pA : ℕ)
    (rf : Record × BVForm) (hA : VacGood R.program q pA)
    (hext : ∀ (j : ℕ) (e : ENode), (vacJuxtStep ops N pA rf).1.exprs[j]? = some e → R.exprs[j]? = some e)
    (h : R.VacNodeFree Cat K q rf.2.node ∧ R.VacLegsFree K q rf.2.node) (hlt : rf.2.node < rf.1.exprs.length) :
    (R.VacNodeFree Cat K q (vacJuxtStep ops N pA rf).2.node ∧ R.VacLegsFree K q (vacJuxtStep ops N pA rf).2.node) ∧
      (vacJuxtStep ops N pA rf).2.node < (vacJuxtStep ops N pA rf).1.exprs.length := by
  set m := rf.1.exprs.length with hm
  have g0 : (vacJuxtStep ops N pA rf).1.exprs[m]? = some (.fixed (ops.baseTag N) [] [pA]) := by
    simp [vacJuxtStep, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, hm]
  have g6 : (vacJuxtStep ops N pA rf).1.exprs[m + 6]? = some (.juxt rf.2.node m) := by
    simp [vacJuxtStep, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, juxtNodes, hm]
  have hnode : (vacJuxtStep ops N pA rf).2.node = m + 6 := by
    simp [vacJuxtStep, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, hm]
  have hlen : (vacJuxtStep ops N pA rf).1.exprs.length = m + 7 := by
    simp [vacJuxtStep, Record.pushExprs_exprs, Record.pushExpr, Record.vacPushWords, juxtNodes, hm]
  have hβ := Record.vacFree_plain' (K := K) hB hFR hq (hext _ _ g0) (by
    intro a ha; simp only [List.nil_append, List.mem_singleton] at ha; subst ha; exact hA)
  rw [hnode, hlen]
  exact ⟨Record.vacFree_plain' hB hFR hq (hext _ _ g6) ⟨by omega, by omega, h, hβ⟩, by omega⟩

/-- **The nodes of the emitted vector of the disk are of the plain kinds.** -/
theorem vacDiskNodes_plain (uTag n₀ j pA pAd pB : ℕ) (o : Option ℕ) (G : ℕ → Prop) (hj : j < n₀) (hA : G pA)
    (hAd : G pAd) (hBo : ∀ b, o = some b → G pB) :
    ∀ k (hk : k < (vacDiskNodes ops uTag n₀ j pA pAd pB o).length),
      VacPlain G (fun a => a < n₀ + k) (n₀ + k) (vacDiskNodes ops uTag n₀ j pA pAd pB o)[k] := by
  cases o with
  | none =>
    intro k hk
    simp only [vacDiskNodes, List.length_cons, List.length_nil] at hk
    interval_cases k
    all_goals simp [vacDiskNodes, VacPlain, hA, hAd]
    all_goals omega
  | some b =>
    have hB := hBo b rfl
    intro k hk
    simp only [vacDiskNodes, List.length_cons, List.length_nil] at hk
    interval_cases k
    all_goals simp [vacDiskNodes, VacPlain, hA, hAd, hB]
    all_goals omega

end Free

section Record

variable {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The node of the joined crossing occurs in no expansion of a content after the vacuum step**: on a record with
the program and the expressions of the record after the step, the old nodes of the expressions, the emitted vector
of the disk and the content of the face beyond avoid the node `n + 1` of the joined crossing. -/
theorem Record.vacFull_free (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hFR : Cat.FlatReach)
    (hcov : Record.Covered Cat K r) {fm fm₂ : BVForm} {N : ℕ}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    {κ p : ℕ} {inv : Bool} (hc : r.vacCross i = some (κ, p, inv)) {R : Record}
    (hRp : R.program = (r.vacFull ops i).program) (hRe : R.exprs = (r.vacFull ops i).exprs)
    (hB : Backward R.program) :
    (∀ c < r.exprs.length, R.VacNodeFree Cat K (r.program.length + 1) c) ∧
      R.VacNodeFree Cat K (r.program.length + 1) (vacDiskNode r.exprs.length fm.right) ∧
      R.VacNodeFree Cat K (r.program.length + 1)
        (vacRotStep ops r (r.vacSplit i (K.wire N)).2 (vacJuxtStep ops N r.program.length
          (vacRotStep ops r (r.vacSplit i (K.wire N)).1
            (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N)), fm₂)))).2.node := by
  have hS := C.stage
  have hinv := vacCross_false C hc
  subst hinv
  set n := r.program.length with hn
  set n₀ := r.exprs.length with hn₀
  set q := n + 1 with hq
  set M := K.wire N with hM
  set r₁ := r.vacTrees i M with hr₁
  set r₂ := vacDiskStep ops ops.unitTag n (r.vacFaceIdx i) fm r₁ with hr₂
  set Y₁ := (r.vacSplit i M).1 with hY₁
  set Y₂ := (r.vacSplit i M).2 with hY₂
  set rot₁ := vacRotStep ops r Y₁ (r₂, fm₂) with hrot₁
  set J := vacJuxtStep ops N n rot₁ with hJ
  set rf := vacRotStep ops r Y₂ J with hrf
  have hfr : r.vacFull ops i = vacBeyondStep ops r N n (r.vacFaceIdx (r.graph.vacKb i)) fm₂ Y₁ Y₂ r₂ :=
    vacFull_eq ops hfm hL hfm₂
  -- the records along the step extend to `R`
  have eRF : rf.1.Extends R := by
    obtain ⟨a, ha⟩ := ((vacExt_setContent rf.1 (r.vacFaceIdx (r.graph.vacKb i)) rf.2.node).vacTrans
      (vacExt_setForm _ fm₂.node rf.2)).program
    obtain ⟨b, hb⟩ := ((vacExt_setContent rf.1 (r.vacFaceIdx (r.graph.vacKb i)) rf.2.node).vacTrans
      (vacExt_setForm _ fm₂.node rf.2)).exprs
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · rw [hRp, hfr]; exact ha
    · rw [hRe, hfr]; exact hb
  have eJ : J.1.Extends R := (vacExt_rotStep ops r Y₂ J).vacTrans eRF
  have e₁ : rot₁.1.Extends R := (vacExt_juxtStep ops N n rot₁).vacTrans eJ
  have e₂ : r₂.Extends R := (vacExt_rotStep ops r Y₁ (r₂, fm₂)).vacTrans e₁
  have get : ∀ {X : Record}, X.Extends R → ∀ (j : ℕ) (e : ENode), X.exprs[j]? = some e → R.exprs[j]? = some e := by
    intro X hX j e he
    obtain ⟨new, hnew⟩ := hX.exprs
    rw [hnew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]; exact he
  -- the program of `R`
  obtain ⟨hp₂, he₂, -⟩ := vacDiskStep_parts ops ops.unitTag n (r.vacFaceIdx i) fm r₁
  have hp₁ : r₁.program = r.program ++ [.letter M.1 M.2, .cat n p] := by
    rw [hr₁, vacTrees_program, hc]; rfl
  have e₁₂ : r₁.Extends r₂ := ⟨⟨_, hp₂⟩, ⟨_, he₂⟩⟩
  have eR : r.Extends R := ((vacTrees_extends r i M).vacTrans e₁₂).vacTrans e₂
  obtain ⟨more, hmore⟩ := e₂.program
  have hW : R.program = r.program ++ ([.letter M.1 M.2, .cat n p] ++
      ([.dual n] ++ fm.right.toList.map fun b => .letter (K.wire b).1 (K.wire b).2) ++ more) := by
    rw [hmore, hp₂, hp₁]; simp
  have hl₁ : r₁.program.length = n + 2 := by rw [hp₁]; simp [hn]
  have hWl : n + 3 ≤ R.program.length := by rw [hW]; simp [hn]
  have gA : R.program.getD n .empty = .letter M.1 M.2 := by
    rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn, Nat.sub_self]; rfl
  have gP : R.program.getD (n + 1) .empty = .cat n p := by
    rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn, Nat.add_sub_cancel_left]; rfl
  have gAd : R.program.getD (n + 2) .empty = .dual n := by
    rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn, Nat.add_sub_cancel_left]; rfl
  have hqW : q < R.program.length := by omega
  have goodA : VacGood R.program q n := ⟨by omega, fun h => by
    rw [progReach_leaf_iff (fun a b h' => by rw [gA] at h'; cases h') (fun a h' => by rw [gA] at h'; cases h')] at h
    omega⟩
  have goodAd : VacGood R.program q (n + 2) := ⟨by omega, fun h => by
    rcases (progReach_dual_iff gAd).mp h with h | h
    · omega
    · exact goodA.2 h⟩
  have goodB : ∀ b, fm.right = some b → VacGood R.program q (n + 3) := by
    intro b hb
    have hl : n + 3 < R.program.length := by
      rw [hW, hb]; simp [hn]
    have gB : R.program.getD (n + 3) .empty = .letter (K.wire b).1 (K.wire b).2 := by
      rw [hW, hb, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn, Nat.add_sub_cancel_left]; rfl
    refine ⟨hl, fun h => ?_⟩
    rw [progReach_leaf_iff (fun a b h' => by rw [gB] at h'; cases h') (fun a h' => by rw [gB] at h'; cases h')] at h
    omega
  -- the old nodes
  have hon := itemsOn_of_wellTyped hS.typed
  obtain ⟨moreR, hmoreR⟩ := eR.program
  have hG : Record.ProgGrow r ({ r with program := R.program } : Record) := ⟨⟨moreR, hmoreR⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r ({ r with program := R.program } : Record) := ⟨hCat, hNew, hK, hS.growInv, hcov, hG⟩
  have old : ∀ c < n₀, R.VacNodeFree Cat K q c ∧ R.VacLegsFree K q c := by
    intro c hc'
    refine ⟨fun x hx => ?_, fun x hx j b hjb => ?_⟩
    · have e := plusFrom_extendOf (Cat := Cat) (K := K) hCat hK hS.backward hS.typed hS.exprsBelow hS.exprBackward
        hcov eR hc'
      unfold Record.plusAt at hx
      rw [e] at hx
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact vacLeavesFree_rename (q := q) E (by omega) (by show q < R.program.length; omega) y
    · rw [exprLegs_extend hK eR hS.backward hS.exprsBelow hon c hc'] at hx
      have hj : j < n := hon c x hx _ hjb
      refine ⟨by omega, fun h => ?_⟩
      have := progReach_le hB h (by omega)
      omega
  -- the emitted vector of the disk
  set D := vacDiskNodes ops ops.unitTag n₀ fm.map n (n + 2) (n + 3) fm.right with hD
  have he₂' : r₂.exprs = r.exprs ++ D := by rw [he₂, hl₁]; rfl
  have hDe : ∀ k (hk : k < D.length), R.exprs[n₀ + k]? = some D[k] := by
    intro k hk
    refine get e₂ _ _ ?_
    rw [he₂', List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem hk
  have hmap : fm.map < n₀ := by
    obtain ⟨hmem, -⟩ := vac_formOfNode_mem hfm
    exact (vac_formParts hS hF hmem).1.2.1
  have hpl := vacDiskNodes_plain ops ops.unitTag n₀ fm.map n (n + 2) (n + 3) fm.right (VacGood R.program q) hmap goodA
    goodAd goodB
  have disk : ∀ k < D.length, R.VacNodeFree Cat K q (n₀ + k) ∧ R.VacLegsFree K q (n₀ + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      refine Record.vacFree_plain' hB hFR hqW (hDe k hk) ((hpl k hk).mono fun a ha => ?_)
      by_cases ha₀ : a < n₀
      · exact old a ha₀
      · obtain ⟨k', rfl⟩ : ∃ k', a = n₀ + k' := ⟨a - n₀, by omega⟩
        exact ih k' (by omega) (by omega)
  have hdisk : ∃ k < D.length, vacDiskNode n₀ fm.right = n₀ + k := by
    refine ⟨D.length - 1, ?_, ?_⟩
    · cases h : fm.right <;> simp [hD, h, vacDiskNodes]
    · cases h : fm.right <;> simp [hD, h, vacDiskNodes, vacDiskNode]
  -- the face beyond
  have hlen₂ : r₂.exprs.length = n₀ + D.length := by rw [he₂', List.length_append]
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  have hfm₂lt : fm₂.node < n₀ := (vac_formParts hS hF hmem₂).1.1
  obtain ⟨F₁, lt₁⟩ := vacRot_free ops hB hFR hqW r Y₁ (r₂, fm₂) (get e₁) (old _ hfm₂lt) (by
    show fm₂.node < r₂.exprs.length; omega)
  obtain ⟨FJ, ltJ⟩ := vacJuxt_free ops hB hFR hqW N n rot₁ goodA (get eJ) F₁ lt₁
  obtain ⟨Frf, -⟩ := vacRot_free ops hB hFR hqW r Y₂ J (get eRF) FJ ltJ
  refine ⟨fun c hc' => (old c hc').1, ?_, Frf.1⟩
  obtain ⟨k, hk, e⟩ := hdisk
  rw [e]; exact (disk k hk).1

end Record

end SymPlGH.Paper.Section14Record
