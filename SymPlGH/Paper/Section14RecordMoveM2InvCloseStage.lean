module

public import SymPlGH.Paper.Section14RecordMoveM2InvRotStage
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvNodes

/-!
# The closing of the cups against the old interval (Lemma 14.8 on records, proof of Lemma 14.23)

When the tree of `x` is a leg that ends nowhere, after the cups of the contraction the content of the face of `ra`
reads `A Y Y^∨ B` at the cut `A | B`, and `B` starts with the old interval, which spells `Y` (`hclose`). The closing
(`m2CloseStage`) writes a node of the program for `Y^∨` and closes the map and then the content of the face against
it (`formSound_close`): the record keeps the invariants of the run but those of the contents, and its forms are sound
(`m2CloseStage_runInvCore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r : Record}

theorem m2CloseStage_of_not (top pos y : ℕ) (r : Record) : m2CloseStage false top pos y r = r := rfl

theorem word_dual_snoc (ws : WordProgram) (y : ℕ) :
    (ws ++ [WordNode.dual y]).word ws.length = WordNode.dualWord (ws.word y) := by
  rw [word_snoc_read]; rfl

set_option maxHeartbeats 1600000 in
/-- **The record after the closing keeps the invariants of the run but those of the contents**, and its forms are
sound, when the content `top` of a face has, at the letter `pos`, a cut followed by items spelling `Y^∨ Y` for the
string `Y` of the node `y` (`hclose`). -/
theorem m2CloseStage_runInvCore {Kt : OpenKit} {letters : List ℕ} (dead : Bool) (top pos y : ℕ)
    (hI : RunInvCore K r) (hFS : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hy : dead = true → y < r.program.length) (htop : dead = true → ∃ f ∈ r.faces, f.2.2 = top)
    (hon : ∀ p < (m2CloseStage dead top pos y r).program.length,
      MagicBlocks.OnWord letters ((m2CloseStage dead top pos y r).program.word p))
    (hclose : dead = true → ∀ T, r.exprLegs K top = some ([], T) → ∃ c e,
      splitItems r.program pos T = some c ∧ splitItems r.program (2 * (r.program.word y).length) c.2 = some e ∧
      itemsWord r.program e.1 = WordNode.dualWord (r.program.word y) ++ r.program.word y) :
    RunInvCore K (m2CloseStage dead top pos y r) ∧ (m2CloseStage dead top pos y r).FormsSound K Kt := by
  cases dead
  · exact ⟨hI, hFS⟩
  replace hy := hy rfl
  replace htop := htop rfl
  set n := r.exprs.length with hn
  set P := r.program with hP
  set pd := P.length with hpd
  have hFSr := (formsSound_iff K Kt r).mp hFS
  obtain ⟨W, hW, hWc⟩ := htop
  obtain ⟨fm₀, hfm₀, hfn₀⟩ := hFSr.2 W hW
  set fm := (r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩ with hfmdef
  have hfmm : fm ∈ r.forms ∧ fm.node = top := by
    have hsm : (r.forms.find? fun fm => fm.node == top).isSome := by
      rw [List.find?_isSome]; exact ⟨fm₀, hfm₀, by simp [hfn₀, hWc]⟩
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hsm
    have e : fm = g := by simp only [fm, hg, Option.getD_some]
    rw [e]
    exact ⟨List.mem_of_find?_eq_some hg, by simpa using List.find?_some hg⟩
  obtain ⟨hfm, hfn⟩ := hfmm
  obtain ⟨hfnl, hfml⟩ := form_lt hI hfm
  set fm' : BVForm := ⟨n + 1, fm.right, fm.left, n⟩ with hfm'
  set E : List ENode := [.close fm.map pos pd, .close top pos pd] with hE
  set r'' := m2CloseStage true top pos y r with hr''
  have hprog'' : r''.program = P ++ [.dual y] := rfl
  have hex'' : r''.exprs = r.exprs ++ E := rfl
  have hfaces'' : r''.faces = r.faces.map fun f => if f.2.2 = fm.node then (f.1, f.2.1, fm'.node) else f := by
    show r.faces.map _ = _; rw [hfn]
  have hforms'' : r''.forms = r.forms.map fun g => if g.node = fm.node then fm' else g := by
    show r.forms.map _ = _; rw [hfn]
  have hlen'' : r''.exprs.length = n + 2 := by rw [hex'', List.length_append]; rfl
  have hE'' : r.Extends r'' := ⟨⟨[.dual y], hprog''⟩, ⟨E, hex''⟩⟩
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hB'' : Backward r''.program := by
    rw [hprog'']; exact backwardS_snoc hI.backward (fun _ _ e => by cases e) (fun x e => by cases e; exact hy)
  have hwpd : r''.program.word pd = WordNode.dualWord (P.word y) := by rw [hprog'']; exact word_dual_snoc P y
  have hne'' : ∀ p < r''.program.length, r''.program.word p ≠ [] := by
    rw [hprog'']
    exact words_ne_snoc hI.wordsNonempty (by
      show WordNode.dualWord (P.word y) ≠ []
      simpa [WordNode.dualWord] using hI.wordsNonempty y hy)
  have hpdlt : pd < r''.program.length := by rw [hprog'']; simp [hpd]
  -- the items of the content and of the map
  obtain ⟨S, T, hlT, hlS⟩ := hI.formItems fm hfm
  rw [hfn] at hlT
  obtain ⟨c, e, hc, hce, hwe⟩ := hclose rfl T hlT
  have honT : ∀ it ∈ T, it.InProgram P := fun it hit =>
    itemsOn_of_wellTyped hI.typed _ _ hlT it (by simpa using hit)
  have honS : ∀ it ∈ S ++ T, it.InProgram P := fun it hit => itemsOn_of_wellTyped hI.typed _ _ hlS it hit
  obtain ⟨hcut, hclen⟩ := splitItems_spec' P pos T c hc
  obtain ⟨hcut', helen⟩ := splitItems_spec' P _ c.2 e hce
  have honc2 : ∀ it ∈ c.2, it.InProgram P := fun it hit => honT it (by rw [hcut]; exact List.mem_append_right _ hit)
  have hone1 : ∀ it ∈ e.1, it.InProgram P := fun it hit => honc2 it (by rw [hcut']; exact List.mem_append_left _ hit)
  have hc'' : splitItems r''.program pos T = some c := by rw [hprog'', splitItems_append' P _ _ T honT]; exact hc
  have hce'' : splitItems r''.program (2 * (r''.program.word pd).length) c.2 = some e := by
    rw [hwpd, length_dualWord', hprog'', splitItems_append' P _ _ _ honc2]; exact hce
  have hwe'' : itemsWord r''.program e.1 = r''.program.word pd ++ WordNode.dualWord (r''.program.word pd) := by
    rw [hwpd, dualWord_dualWord, hprog'', itemsWord_append_prog _ _ _ hone1, hwe]
  -- the old nodes in the new record
  have hval : ∀ j < n, nodeValue K r'' j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK hE'' hI.backward hI.exprsBelow j hj
  have hlegs : ∀ j < n, r''.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hE'' hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) j hj
  have hLold : ∀ a < n, ∀ src tgt, r.exprLegs K a = some (src, tgt) → r''.LegsAt K a src tgt := by
    intro a ha src tgt hl
    obtain ⟨src', tgt', he, hs, ht, hon'⟩ := hI.typed a ha
    rw [hl] at he; cases he
    refine ⟨by rw [hlegs a ha, hl], ?_, ?_, ?_⟩
    · rw [hval a ha, hprog'', itemsWord_append_prog _ _ _ fun it hit => hon' it (List.mem_append_left _ hit), hs]
    · rw [hval a ha, hprog'', itemsWord_append_prog _ _ _ fun it hit => hon' it (List.mem_append_right _ hit), ht]
    · intro it hit; rw [hprog'']; exact (hon' it hit).append _
  have hget0 : r''.exprs[n]'(by omega) = .close fm.map pos pd := by
    rw [List.getElem_of_eq hex'' (by omega), List.getElem_append_right (by omega)]; simp [hE, hn]
  have hget1 : r''.exprs[n + 1]'(by omega) = .close top pos pd := by
    rw [List.getElem_of_eq hex'' (by omega), List.getElem_append_right (by omega)]; simp [hE, hn]
  have hLtop : r''.LegsAt K top [] T := by
    rw [← hfn]; exact hLold _ hfnl _ _ (by rw [hfn]; exact hlT)
  have hL0 := legsAt_close (r := r'') (by omega) hget0 (by omega) (hLold _ hfml _ _ hlS) hc'' hce'' hwe''
  have hL1 := legsAt_close (r := r'') (by omega) hget1 (by rw [← hfn]; omega) hLtop hc'' hce'' hwe''
  have htyped : r''.WellTyped K := wellTyped_extend hO hE'' fun i h₁ h₂ => by
    have : i = n ∨ i = n + 1 := by omega
    rcases this with rfl | rfl
    · obtain ⟨a1, a2, a3, a4⟩ := hL0; exact ⟨_, _, a1, a2, a3, a4⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hL1; exact ⟨_, _, a1, a2, a3, a4⟩
  have hET : r''.ExprTyped K := exprTyped_extend_of hO hE'' hI.exprTyped hI.exprBackward fun i hi hold => by
    have : i = n ∨ i = n + 1 := by omega
    rcases this with rfl | rfl
    · rw [hget0]; trivial
    · rw [hget1]; trivial
  -- the values of the closed nodes
  have hY₁ : (itemsWord P c.1).length = pos := hclen
  have htc : (nodeValue K r fm.node).tgt = itemsWord P c.1 ++
      ((r''.program.word pd ++ WordNode.dualWord (r''.program.word pd)) ++ itemsWord P e.2) := by
    obtain ⟨src', tgt', he, -, ht, -⟩ := hI.typed fm.node hfnl
    rw [hfn, hlT] at he; cases he
    rw [← ht, hcut, hcut', ← hwe'', hprog'', itemsWord_append_prog _ _ _ hone1]
    (simp [itemsWord, List.flatMap_append]) <;> rfl
  have htm : (nodeValue K r fm.map).tgt = (nodeValue K r fm.node).tgt := by
    obtain ⟨src', tgt', he, -, ht, -⟩ := hI.typed fm.map hfml
    rw [hlS] at he; cases he
    obtain ⟨src'', tgt'', he', -, ht', -⟩ := hI.typed fm.node hfnl
    rw [hfn, hlT] at he'; cases he'
    rw [← ht, ← ht']
  have hpon : MagicBlocks.OnWord letters (r''.program.word pd) := hon pd hpdlt
  set rp : Record := r.pushWord (.dual y) with hrp
  have hfsp : rp.FormSoundAt K Kt fm :=
    Record.FormSoundAt.pushWord hK hI.backward hI.exprsBelow _ (hFSr.1 fm hfm)
  have hvp : ∀ j < n, nodeValue K rp j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK ⟨⟨[.dual y], rfl⟩, ⟨[], by simp [hrp, Record.pushWord]⟩⟩ hI.backward hI.exprsBelow j hj
  have hrpw : rp.program.word pd = r''.program.word pd := rfl
  have hsoundp := formSound_close hdim PL hfsp (Y₁ := itemsWord P c.1) (Y₂ := itemsWord P e.2) pd
    (by rw [hrpw]; exact hpon) (by rw [hvp _ hfnl, hrpw]; exact htc)
    (by rw [hvp _ hfnl, hvp _ hfml]; exact htm)
  rw [hY₁] at hsoundp
  have hsound' : r''.FormSoundAt K Kt fm' := by
    refine hsoundp.of_eq rfl ?_
    show r.exprs ++ E = (r.exprs ++ [ENode.close fm.map pos pd]) ++ [ENode.close fm.node pos pd]
    rw [hfn, hE, List.append_assoc]; rfl
  have hgen' : K.gen (nodeValue K r'' fm'.map).src (nodeValue K r'' fm'.map).tgt (nodeValue K r'' fm'.map).f := by
    have hv : nodeValue K r'' n = NVal.closeOut K.A.dim pos (r''.program.word pd).length (nodeValue K r fm.map) := by
      rw [nodeValue_eq K r'' n (by omega), hget0]
      simp only [ENode.value, show fm.map < n from hfml, ite_true]
      rw [hval _ hfml]
    show K.gen (nodeValue K r'' n).src (nodeValue K r'' n).tgt (nodeValue K r'' n).f
    rw [hv, ← hY₁]
    exact MC.close hpon (htm.trans htc) (hI.formsGen fm hfm)
  refine runInvCore_replace (new := E) (fm := fm) (fm' := fm') hI hFS hK hfm ⟨W, hW, hWc.trans hfn.symm⟩
    ⟨[.dual y], hprog''⟩ hB'' hne'' hex'' rfl rfl rfl hfaces'' hforms'' ?_ ?_ ?_ ?_ rfl ?_
    (Nat.le_add_right _ _) (le_refl _) (Nat.succ_ne_self _) ?_ ?_ ?_ htyped hET
    ⟨_, _, hL1.1, hL0.1⟩ hsound' (hI.formsInBanks fm hfm) hgen'
  · intro e he
    simp only [hE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact hpdlt
  · intro i hi x hx
    have : i = 0 ∨ i = 1 := by simp [hE] at hi; omega
    rcases this with rfl | rfl
    · simp [hE, ENode.refs] at hx; omega
    · simp [hE, ENode.refs] at hx; omega
  · have hmn : fm.map ≠ top := fun h => (hI.mapsFree fm hfm).2.2 W hW (h.trans hWc.symm)
    simp [hE, ENode.argRefs, ENode.refs, hmn]
  · intro x hx hlt
    simp [hE, ENode.argRefs, ENode.refs] at hx
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl hfn.symm
  · intro e he
    simp only [hE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · show n + 1 ∉ _
    simp [hE, ENode.refs]; omega
  · show n ∉ _
    simp [hE, ENode.argRefs, ENode.refs]; omega
  · refine ⟨[n + 1], [n], ?_, ?_, by simp, by simp, by simp [hn], by simp [hn], by simp⟩
    · rw [hlen'']
      show r''.below (n + 2 + 1) (n + 1) = _
      rw [Record.below.eq_2, List.getD_eq_getElem _ _ (by omega), hget1]
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [below_stable r'' (exprsBackward_extend hE'' hI.exprBackward fun i hi hold c hc => by
          have : i = n ∨ i = n + 1 := by omega
          rcases this with rfl | rfl
          · rw [hget0] at hc; simp [ENode.refs] at hc; omega
          · rw [hget1] at hc; simp [ENode.refs] at hc; omega) top (n + 2) (n + 1) (by omega) (by omega),
        below_extend_eq hex'' hI.exprBackward _ top (hfn ▸ hfnl), hfn]; rfl
    · rw [hlen'']
      show r''.below (n + 2 + 1) n = _
      rw [Record.below.eq_2, List.getD_eq_getElem _ _ (by omega), hget0]
      simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [below_stable r'' (exprsBackward_extend hE'' hI.exprBackward fun i hi hold c hc => by
          have : i = n ∨ i = n + 1 := by omega
          rcases this with rfl | rfl
          · rw [hget0] at hc; simp [ENode.refs] at hc; omega
          · rw [hget1] at hc; simp [ENode.refs] at hc; omega) fm.map (n + 2) (n + 1) (by omega) (by omega),
        below_extend_eq hex'' hI.exprBackward _ fm.map hfml]; rfl

end SymPlGH.Paper.Section14Record
