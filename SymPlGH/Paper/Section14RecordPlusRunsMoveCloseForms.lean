module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseTransfer
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns

/-!
# The runs of the stored forms after the closing against the crossing `K₀` (proof of Lemma 14.8)

The runs of a stored form are kept when its map and its node are renamed into a grown program, the new nodes
occurring in neither (`formRunsE_ren`). After the closing the forms of the other contents are the old ones, renamed;
the form of the closed content has the map and the node of the old form, each with the same identities and pairing
placed after it, whose runs follow by `formRunsE_comp`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem occLetter_renameP_absent {n : ℕ} {S : CouponSignature n} {A A' : WordProgram} {σ : ℕ → ℕ}
    (hR : ProgRename A A' σ) {Q : ℕ} (hQ : ∀ a, σ a ≠ Q) (c : CExpr S) (p : ℕ) (x : ℕ × ℕ) :
    ¬ OccLetter A' (renameP σ c) Q p x := by
  intro h
  obtain ⟨-, B, hB, -⟩ := (occLetter_iff _ _ _ _ _).mp h
  exact occAt_renameP_absent hR hQ c B hB

/-- **The runs of a stored form, renamed into a grown program**: when the map and the node of the form expand to
their old expansions renamed, the new nodes lying outside the renamed addresses, with the same marker leaves,
starts, auxiliary flags and shared old leaves, and the markers of the other contents old ones renamed, the maps of
the old runs are maps of the new ones. -/
theorem formRunsE_ren {r r' : Record} {fm fm' : BVForm} {σ : ℕ → ℕ} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (hR : ProgRename (Cat.plusProgram r.program) (Cat.plusProgram r'.program) σ)
    (hA : ∀ q < r.program.length, Cat.flatAddr r'.program q = σ (Cat.flatAddr r.program q))
    (hNewA : ∀ q, r.program.length ≤ q → q < r'.program.length → ∀ a, σ a ≠ Cat.flatAddr r'.program q)
    (hleaf : ∀ q, IsProgLeaf r'.program q → IsProgLeaf r.program q)
    (hTm : Record.nodeTagged Cat K r' fm'.map = renameP σ (Record.nodeTagged Cat K r fm.map))
    (hTn : Record.nodeTagged Cat K r' fm'.node = renameP σ (Record.nodeTagged Cat K r fm.node))
    (hml : Record.markerLeaf Cat r' = Record.markerLeaf Cat r)
    (hrs : Record.runStarts Cat K r' = Record.runStarts Cat K r)
    (hma : Record.markerAux Cat K r' = Record.markerAux Cat K r)
    (hsh : ∀ q < r.program.length, (Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q))
    (hcodes : ∀ f < r'.faces.length, Record.faceContent r' f ≠ fm'.node → ∃ f₀ < r.faces.length,
      Record.faceContent r f₀ ≠ fm.node ∧ ∀ e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)),
        ∃ e₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f₀)), e₀.2.1 = e'.2.1)
    (H : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC) :
    Record.FormRunsE Cat K r' fm' back fwd bBack bFwd NewM NewC := by
  have eL : ∀ c : CExpr P.R.signature, ExprLinked (Cat.plusProgram r'.program) (renameP σ c) =
      ExprLinked (Cat.plusProgram r.program) c := fun c => runLinked_progRename hR c
  have eS : ∀ (c : CExpr P.R.signature) x, ExprSrc (Cat.plusProgram r'.program) (renameP σ c) x ↔
      ExprSrc (Cat.plusProgram r.program) c x := by
    intro c x; unfold ExprSrc; rw [runSrc_progRename hR]
  have eE : ∀ (c : CExpr P.R.signature) x, ExprEnd (renameP σ c) x ↔ ExprEnd c x := by
    intro c x; unfold ExprEnd; rw [markers_progRename hR]
    simp only [List.mem_map, exists_exists_and_eq_and]
  have eV : ∀ (c : CExpr P.R.signature) (p : RunEndPt), RunEndPt.Valid (Cat.plusProgram r'.program) (renameP σ c) p ↔
      RunEndPt.Valid (Cat.plusProgram r.program) c p := by
    intro c p
    rcases p with o | k
    · simp only [RunEndPt.Valid, markers_progRename hR, List.mem_map]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, rfl⟩
      · rintro ⟨e, he, rfl⟩; exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · simp only [RunEndPt.Valid, runSrc_progRename hR]
  have eLt : ∀ (c : CExpr P.R.signature) (p : RunEndPt), RunEndPt.letter (Cat.plusProgram r'.program) (renameP σ c) p =
      RunEndPt.letter (Cat.plusProgram r.program) c p := by
    intro c p
    rcases p with o | k
    · rfl
    · simp only [RunEndPt.letter, runSrc_progRename hR]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
    h22, h23⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [hTm, hTn, eL, eS, eE, eV, eLt, runTgt_progRename hR, runSrc_progRename hR,
    runLetter_progRename hR, runJoins_progRename hR, markers_progRename hR, hml, hrs,
    hma, List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, markerLeaf_ports, markerAux_ports]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · simpa only [SrcStart, runLinked_progRename hR, runSrc_progRename hR, List.mem_map,
      exists_exists_and_eq_and, markers_progRename hR, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, hrs] using h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · simpa only [List.map_map] using h12
  · exact h13
  · simpa only [List.mem_map, exists_exists_and_eq_and] using h14
  · simpa only [List.mem_map, exists_exists_and_eq_and] using h15
  · intro q p x hl hsh' hx
    have hl₀ := hleaf q hl
    rw [hA q hl₀.1, occLetter_progRename hR] at hx
    obtain ⟨hn, y, hy, hly⟩ := h16 q p x hl₀ (by rwa [hsh q hl₀.1] at hsh') hx
    exact ⟨hn, y, by rw [hA q hl₀.1, occLetter_progRename hR]; exact hy, hly⟩
  · intro q p x hsh' hx
    have hq' : q < r'.program.length := by
      by_contra hn
      obtain ⟨⟨c, o, e, -⟩, -⟩ := hsh'
      rw [List.getD_eq_default _ _ (by omega)] at e; cases e
    by_cases hq : q < r.program.length
    · rw [hA q hq, occLetter_progRename hR] at hx
      exact h17 q p x (by rwa [hsh q hq] at hsh') hx
    · exact occLetter_renameP_absent hR (fun a => hNewA q (not_lt.mp hq) hq' a) _ p x hx
  · intro q hq' hsh' B hB
    by_cases hq : q < r.program.length
    · rw [hA q hq, occAt_progRename hR] at hB ⊢
      exact h18 q hq (by rwa [hsh q hq] at hsh') B hB
    · exact absurd hB (occAt_renameP_absent hR (fun a => hNewA q (not_lt.mp hq) hq' a) _ B)
  · intro q hq' hsh' B B' hB hB' hs
    by_cases hq : q < r.program.length
    · rw [hA q hq, occAt_progRename hR] at hB hB'
      rw [hA q hq, chainStep_progRename hR] at hs
      rw [hA q hq, chainLinked_progRename_iff hR]
      exact h19 q hq (by rwa [hsh q hq] at hsh') B B' hB hB' hs
    · exact absurd hB (occAt_renameP_absent hR (fun a => hNewA q (not_lt.mp hq) hq' a) _ B)
  · intro q hq' hsh' B hB
    by_cases hq : q < r.program.length
    · rw [hA q hq, occAt_progRename hR] at hB
      rw [hA q hq, chainLinked_progRename_iff hR]
      exact h20 q hq (by rwa [hsh q hq] at hsh') B hB
    · exact absurd hB (occAt_renameP_absent hR (fun a => hNewA q (not_lt.mp hq) hq' a) _ B)
  · intro a ha b hb hab
    rw [h21 a ha b hb hab]
  · intro a ha f hf hne e' he'
    obtain ⟨f₀, hf₀, hne₀, hm⟩ := hcodes f hf hne
    obtain ⟨e₀, he₀, hc⟩ := hm e' he'
    rw [← hc]
    exact h22 a ha f₀ hf₀ hne₀ e₀ he₀
  · intro q hq' hsh' B ks hB hj
    by_cases hq : q < r.program.length
    · rw [hA q hq, occAt_progRename hR] at hB
      rw [hA q hq, word_progRename hR] at hj
      simp only [blockLetter_progRename hR] at hj
      obtain ⟨D, hD, hDj, hDl⟩ := h23 q hq (by rwa [hsh q hq] at hsh') B ks hB hj
      refine ⟨D, ?_, ?_, ?_⟩
      · rw [hA q hq, occAt_progRename hR]; exact hD
      · rw [hA q hq, word_progRename hR]
        simpa only [blockLetter_progRename hR] using hDj
      · rw [hA q hq, chainLinked_progRename_iff hR]; exact hDl
    · exact absurd hB (occAt_renameP_absent hR (fun a => hNewA q (not_lt.mp hq) hq' a) _ B)

theorem compPairs_idPortsC (ws W : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    compPairs W (Cat.idPorts ws ps) o = []
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by
      simp only [PlusCatalogue.idPorts, compPairs, List.nil_append]
      exact compPairs_idPortsC ws W (q :: ps) _

theorem compPairs_capStepM (ws W : WordProgram) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))
    (o : ℕ) : compPairs W (Cat.capStepM ws A y B) o = [] := by
  simp [PlusCatalogue.capStepM, PlusCatalogue.capPorts, compPairs, compPairs_idPortsC]

/-- **The expansion of the closing of the map of the form of `top`**: the old expansion of the map, renamed, with
the identities and the pairing of the closing at the same cut of its target. -/
theorem nodeTagged_closeMap {r : Record} (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hB : Backward r.program) (hT : r.WellTyped K) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hEB : r.ExprsBackward) (hcov : Record.Covered Cat K r) {top pos y : ℕ}
    (ha : ((r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map < r.exprs.length)
    {src T : List Item}
    (hT₀ : r.exprLegs K ((r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map = some (src, T))
    {c e : List Item × List Item}
    (hc : splitItems r.program pos T = some c)
    (he : splitItems r.program (2 * (r.program.word y).length) c.2 = some e)
    (hsome : ∃ x, (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD
      ((r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map none = some x) :
    Record.nodeTagged Cat K (m2CloseStage true top pos y r) r.exprs.length =
      .comp (renameP (extRen Cat r (m2CloseStage true top pos y r))
          (Record.nodeTagged Cat K r ((r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map))
        (Cat.capStepM (m2CloseStage true top pos y r).program
          (Cat.ports (m2CloseStage true top pos y r).program c.1)
          (Cat.flatAddr (m2CloseStage true top pos y r).program r.program.length, true)
          (Cat.ports (m2CloseStage true top pos y r).program e.2)) := by
  set a := ((r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map with ha_def
  set r' := m2CloseStage true top pos y r with hr'
  have hX : r.Extends r' := m2CloseStage_extends top pos y r
  have hon := itemsOn_of_wellTyped hT
  have hlegs : r'.exprLegs K a = some (src, T) := by
    rw [exprLegs_extend hK hX hB hbelow hon a ha, hT₀]
  have hTon : ∀ it ∈ T, it.InProgram r.program := fun it hit => hon a _ hT₀ it (by simp [hit])
  have hprog : r'.program = r.program ++ [.dual y] := rfl
  have hexprs : r'.exprs = r.exprs ++ [.close a pos r.program.length, .close top pos r.program.length] := rfl
  have hc' : splitItems r'.program pos T = some c := by rw [hprog, splitItems_append' _ _ _ _ hTon]; exact hc
  obtain ⟨hcT, -⟩ := splitItems_spec' _ _ _ _ hc
  have hc2on : ∀ it ∈ c.2, it.InProgram r.program := fun it hit => hTon it (by rw [hcT]; simp [hit])
  have hwy : (r'.program.word r.program.length).length = (r.program.word y).length := by
    rw [hprog, word_dual_snoc]; simp [WordNode.dualWord]
  have he' : splitItems r'.program (2 * (r'.program.word r.program.length).length) c.2 = some e := by
    rw [hwy, hprog, splitItems_append' _ _ _ _ hc2on]; exact he
  have hi : r.exprs.length < r'.exprs.length := by rw [hexprs]; simp
  have hget : r'.exprs[r.exprs.length] = .close a pos r.program.length := by
    simp [hexprs]
  have key := PlusCatalogue.plusFrom_close (Cat := Cat) (ws := r'.program) (Cat.legTag r'.program) K
    (r'.exprLegs K) r'.exprs hi hget (by omega)
  unfold Record.nodeTagged
  rw [key]
  obtain ⟨x, hx⟩ := hsome
  have htop_t : (Cat.plusFrom r'.program (Cat.legTag r'.program) K (r'.exprLegs K) 0 [] r'.exprs).getD a none =
      some (renameP (extRen Cat r r') (Record.nodeTagged Cat K r a)) := by
    rw [plusFrom_extendOf hCat hK hB hT hbelow hEB hcov hX ha, hx]
    unfold Record.nodeTagged; rw [hx]; rfl
  rw [htop_t, hlegs]
  simp only [Option.bind_some, hc', he', Option.map_some, Option.getD_some]
  unfold Record.nodeTagged
  rw [hx]

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ : ℕ} (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)

/-- The record after the closing with the faces before it: the old contents. -/
abbrev rOldFaces (_ : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) : Record := { m2CloseStage true top c₀ y r₁ with faces := r₁.faces }

include H

theorem rOldFaces_tagged : Record.nodeTagged Cat K H.rOldFaces = Record.nodeTagged Cat K H.r' := nodeTagged_congr rfl rfl

theorem rM_content (f : ℕ) : Record.faceContent H.rOldFaces f = Record.faceContent r₀ f := H.stub.content f

theorem rM_markerLeaf : Record.markerLeaf Cat H.rOldFaces = Record.markerLeaf Cat H.r' := rfl

theorem rM_runStarts : Record.runStarts Cat K H.rOldFaces = Record.runStarts Cat K H.r' := rfl

theorem rM_markerAux : Record.markerAux Cat K H.rOldFaces = Record.markerAux Cat K H.r' := rfl

theorem rM_shared (q : ℕ) : Record.SharedLeaf K H.rOldFaces q ↔ Record.SharedLeaf K H.r' q := by
  have h : H.rOldFaces.allItems = H.r'.allItems := by
    show r₁.allItems = _; rw [m2CloseStage_allItems_true]
  unfold Record.SharedLeaf Record.itemNodes
  rw [h]
  exact Iff.rfl

theorem leafBack (q : ℕ) (h : IsProgLeaf H.r'.program q) : IsProgLeaf r₀.program q := (H.progLeaf_iff q).mp h.2

theorem newA (hNew : Cat.FlatNew) (q : ℕ) (h₁ : r₀.program.length ≤ q) (h₂ : q < H.r'.program.length) (a : ℕ) :
    extRen Cat r₁ H.r' a ≠ Cat.flatAddr H.r'.program q := by
  have hq : q = r₁.program.length := by
    rw [H.prog0, List.length_append, List.length_singleton] at h₂; rw [H.len0]; omega
  rw [hq]; exact H.sigma_new hNew a

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee) (hF : Cat.FlatCat) (hNew : Cat.FlatNew)
include H C U hsome hRI hS hF hNew

/-- **The runs of the stored forms after the closing**, given an expansion of the map of the form of the closed
content. -/
theorem formsRun_of_map (hr : PlusRunInvW Cat K r₀) (hfr : Record.FormsRun Cat K r₀)
    (hmap : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD
      ((r₁.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map none = some x) :
    Record.FormsRun Cat K H.r' := by
  have hruns := H.plusRunInvW C U hsome hRI hS hF hNew hr
  have hnC : ∀ f < r₀.faces.length, Record.faceContent r₀ f < r₁.exprs.length := fun f hf => by
    rw [← H.stub.content f]; exact content_lt_core H.core (by rw [H.stub.facesLen]; exact hf)
  intro g' hg' f hf hcf
  rw [H.facesLenC] at hf
  have hforms : H.r'.forms = r₁.forms.map fun g => if g.node = top then
      ⟨r₁.exprs.length + 1, ((r₁.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).right,
        ((r₁.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).left, r₁.exprs.length⟩ else g := rfl
  rw [hforms] at hg'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
  have hg0 : g ∈ r₀.forms := by rw [← H.stub.forms]; exact hg
  by_cases htop : g.node = top
  · rw [if_pos htop] at hcf ⊢
    have hff : f = f₀ := by
      by_contra hne
      rw [H.content_old C hf hne] at hcf
      have := hnC f hf; simp only at hcf; omega
    subst f
    -- the form of the closed content
    set fm := (r₁.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩ with hfm_def
    have hfind : (r₁.forms.find? fun fm => fm.node == top).isSome := by
      rw [List.find?_isSome]; exact ⟨g, hg, by simp [htop]⟩
    obtain ⟨g₀, hg₀⟩ := Option.isSome_iff_exists.mp hfind
    have hfm : fm = g₀ := by rw [hfm_def, hg₀]; rfl
    have hfmm : fm ∈ r₁.forms := by rw [hfm]; exact List.mem_of_find?_eq_some hg₀
    have hfmn : fm.node = top := by
      have := List.find?_some hg₀; rw [hfm]; simpa using this
    obtain ⟨src, tgt, hln, hlm⟩ := H.core.formItems fm hfmm
    have hmap_lt : fm.map < r₁.exprs.length := lt_of_exprLegs_some hlm
    have htgt : tgt = T := by rw [hfmn, U.legs] at hln; cases hln; rfl
    rw [htgt] at hlm
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, Hf⟩ :=
      hfr fm (by rw [← H.stub.forms]; exact hfmm) f₀ C.ok (by rw [C.isTop, hfmn])
    have HM := formRunsE_ren (r := r₀) (r' := H.rOldFaces) H.ren₀ (fun q hq => H.flat_ren hq) (H.newA hNew)
      H.leafBack (by rw [H.rOldFaces_tagged]; exact H.taggedOld hmap_lt)
      (by rw [H.rOldFaces_tagged, hfmn]; exact H.taggedOld (H.top_lt C))
      (H.rM_markerLeaf.trans H.markerLeaf_eq) (H.rM_runStarts.trans H.runStarts_close)
      (H.rM_markerAux.trans H.markerAux_eq) (fun q _ => (H.rM_shared q).trans (H.shared_iff q))
      (fun f' hf' hne => ⟨f', by rwa [H.stub.facesLen] at hf', by rwa [H.rM_content] at hne, fun e' he' => by
        rw [H.rOldFaces_tagged, H.rM_content, H.taggedOld (hnC f' (by rwa [H.stub.facesLen] at hf')),
          markers_progRename H.ren₀] at he'
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
        exact ⟨e₀, he₀, rfl⟩⟩) Hf
    refine formRunsE_comp (r := H.rOldFaces) (r' := H.r') (fm := fm) (H.Qc cc ee) HM rfl ?_ ?_
      (fun o x y φ => PlusCatalogue.runJoins_capStepM _ _ _ _ o x y φ) H.Qc_noTable
      (fun o => compPairs_capStepM _ _ _ _ _ o) H.rM_markerLeaf.symm H.rM_runStarts.symm H.rM_markerAux.symm
      (fun q => (H.rM_shared q).symm) ?_ ?_
    · show Record.nodeTagged Cat K H.r' r₁.exprs.length = _
      rw [H.rOldFaces_tagged, H.taggedOld hmap_lt, H.tagged0]
      exact nodeTagged_closeMap H.cat H.kit H.core.backward H.core.typed H.core.exprsBelow H.core.exprBackward
        H.cov hmap_lt hlm U.cut₁ U.cut₂ hmap
    · show Record.nodeTagged Cat K H.r' (r₁.exprs.length + 1) = _
      rw [H.rOldFaces_tagged, hfmn, H.taggedOld (H.top_lt C)]
      exact H.tagged_top U hsome (H.top_lt C)
    · intro q hq p x hx
      have hsr := (H.rM_shared q).mp hq
      have hql : q < H.r'.program.length := by
        by_contra hn
        obtain ⟨⟨c', o, e, -⟩, -⟩ := hsr
        rw [List.getD_eq_default _ _ (by omega)] at e; cases e
      obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
      refine hruns.sharedNoOcc q hql hsr p (.content f₀ (B.leaf + leafCount H.Xr, B.port +
        if B.rev then B.off + ((Cat.plusProgram H.r'.program).word (Cat.flatAddr H.r'.program q)).length - 1 - p
        else B.off + p)) ⟨by rw [H.facesLenC]; exact C.ok, ?_⟩
      rw [H.tag' C U hsome hRI hS]
      refine (occLetter_iff _ _ _ _ _).mpr ⟨hp, { B with leaf := B.leaf + leafCount H.Xr }, ?_, rfl⟩
      refine (occAt_comp0 _ _ _ _ _).mpr (Or.inr ⟨by simp, ?_⟩)
      simpa using hB
    · intro f' hf' hne
      rw [H.facesLenC] at hf'
      have hf'0 : f' ≠ f₀ := by rintro rfl; exact hne (H.content_f₀ C)
      refine ⟨f', by rw [H.stub.facesLen]; exact hf', ?_, ?_⟩
      · rw [H.rM_content, hfmn]; exact fun h => hf'0 (C.uniq f' hf' h)
      · rw [H.rOldFaces_tagged, H.rM_content, H.content_old C hf' hf'0]
  · rw [if_neg htop] at hcf ⊢
    obtain ⟨src, tgt, hln, hlm⟩ := H.core.formItems g hg
    have hgn : g.node < r₁.exprs.length := lt_of_exprLegs_some hln
    have hgm : g.map < r₁.exprs.length := lt_of_exprLegs_some hlm
    have hff : f ≠ f₀ := by
      rintro rfl; rw [H.content_f₀ C] at hcf; omega
    rw [H.content_old C hf hff] at hcf
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, Hf⟩ := hfr g hg0 f hf hcf
    refine ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_ren H.ren₀ (fun q hq => H.flat_ren hq) (H.newA hNew)
      H.leafBack (H.taggedOld hgm) (H.taggedOld hgn) H.markerLeaf_eq H.runStarts_close H.markerAux_eq
      (fun q _ => H.shared_iff q) (fun f' hf' hne => ?_) Hf⟩
    rw [H.facesLenC] at hf'
    refine ⟨f', hf', ?_, fun e' he' => ?_⟩
    · by_cases h0 : f' = f₀
      · rw [h0, C.isTop]; exact fun h => htop h.symm
      · rwa [H.content_old C hf' h0] at hne
    · obtain ⟨e₀, he₀, -, h2⟩ := H.mem_markers C U hsome hRI hS hf' he'
      exact ⟨e₀, he₀, h2.symm⟩

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
