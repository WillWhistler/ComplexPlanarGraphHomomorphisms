module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvWords

/-!
# The unshaded bigon on records: the contents read their faces after the vacuum step (Theorem 14.10, `The content`)

After the vacuum step the content of every face has the strings of its reading as its target (`vacFull_contentWord`):
the old faces keep content and reading; the emitted vector on the disk reads the old target followed by `M^∨`, which
is the reading with the near side of the joined crossing in place of the old near side; the content of the face beyond
reads `Y₁ M Y₂`, which is the reading with the far side of the joined crossing in place of the old far side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

section Items

variable (C : VacCtx K letters r i kb kz ps) (M : Letter) {r' : Record} (hs : VacSame (r.vacTrees i M) r')
  (hext : (r.vacTrees i M).Extends r')

include C hs hext in
theorem vacFull_itemWord_old {it : RItem} (ha : r.VacAway i it) (hn : it.node < r.program.length) :
    r'.itemWord it = r.itemWord it := by
  have hext' : r.Extends r' := (vacTrees_extends r i M).vacTrans hext
  obtain ⟨more, hm⟩ := hext'.program
  rw [itemWord_eq_headInv, itemWord_eq_headInv, (vac_headInv C M hs).1 _ ha.1 ha.2, hm,
    crossWord_append_vi _ _ hn, WordProgram.word_append _ _ hn]

include C hext in
theorem vacFull_word_pQ :
    r'.program.word (vacNode r.program.length (r.vacCross i)) =
      [M] ++ ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2) :=
  vacFull_word_node C M hext

include C hs hext in
theorem vacFull_itemWord_near :
    r'.itemWord (r.vacNear i) =
      WordNode.dualWord ([M] ++ ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2)) := by
  rw [itemWord_eq_headInv]
  simp only [Record.vacNear]
  rw [(vac_headInv C M hs).2.1]
  rw [show ∀ (ws : WordProgram) (p : ℕ), crossWord ws p false = ws.word p from fun _ _ => rfl,
    vacFull_word_pQ C M hext]

include C hs hext in
theorem vacFull_itemWord_far :
    r'.itemWord (r.vacFar i) = [M] ++ ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2) := by
  rw [itemWord_eq_headInv]
  simp only [Record.vacFar]
  rw [(vac_headInv C M hs).2.1]
  rw [show ∀ (ws : WordProgram) (p : ℕ), crossWord ws p false = ws.word p from fun _ _ => rfl,
    vacFull_word_pQ C M hext]

include C in
theorem vac_oldNear_words :
    (r.vacOldNear i).flatMap r.itemWord =
      WordNode.dualWord ((r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2) := by
  rcases hc : r.vacCross i with _ | ⟨κ, p, inv⟩
  · simp [Record.vacOldNear, hc, WordNode.dualWord]
  · obtain ⟨h₁, h₂⟩ := (vac_headInv C ((0 : ℕ), false) (VacSame.vrefl _)).2.2 (κ, p, inv) hc
    simp only at h₁ h₂
    subst h₂
    simp [Record.vacOldNear, hc, itemWord_eq_headInv, h₁]

include C in
theorem vac_oldFar_words :
    (r.vacOldFar i).flatMap r.itemWord = (r.vacCross i).elim [] fun x => crossWord r.program x.2.1 x.2.2 := by
  rcases hc : r.vacCross i with _ | ⟨κ, p, inv⟩
  · simp [Record.vacOldFar, hc]
  · obtain ⟨h₁, h₂⟩ := (vac_headInv C ((0 : ℕ), false) (VacSame.vrefl _)).2.2 (κ, p, inv) hc
    simp only at h₁ h₂
    subst h₂
    simp [Record.vacOldFar, hc, itemWord_eq_headInv, h₁]

end Items

/-- **The contents read their faces after the vacuum step.** -/
theorem vacFull_contentWord (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) :
    ∀ f ∈ (r.vacFull ops i).faces, (nodeValue K (r.vacFull ops i) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.vacFull ops i).itemWord := by
  have hS := C.stage
  obtain ⟨hP, hcr, ⟨fm, hfm, hmem, hnode⟩, ⟨fm₂, hfm₂, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact hS.contentWord
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨dV, dM, bV, fb, hfaces, -, -, -, -, -, -, -, -, -, -, -, -, keep, -, hdVt, -, -, hbVt, -, -, -⟩ :=
    vacFull_facts hK hdim PL ops M hbl hvac hP hcr hfm hL hfm₂ hf hR hN hg hf₂ hR₂ hL₂ hg₂ hYn hon₁ hon₂ hv₂ hJ₂
  have hs := vacSame_full ops hfm hL
  have hext := vacFull_ext_trees ops hfm hL
  obtain ⟨hlen', hface'⟩ := vac_face_full C (K.wire N) hfaces
  obtain ⟨-, hparts, hoth, ⟨A, hA₀, hA₁, hAw⟩, ⟨B, hB₂, hB₀, hB₁, hBw⟩⟩ := vac_readings C (K.wire N)
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  have hne := C.site.ne
  have memF : ∀ k (hk : k < r.faces.length), r.faces.getD k ([], [], 0) ∈ r.faces := fun k hk => by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  have nodeLt : ∀ k (hk : k < r.faces.length), ∀ it ∈ Record.faceReading (r.faces.getD k ([], [], 0)),
      it.node < r.program.length := fun k hk it hit => vac_item_node_lt hS (vac_mem_allItems_of_face (memF k hk) hit)
  have oldW : ∀ (Y : List RItem), (∀ it ∈ Y, r.VacAway i it) → (∀ it ∈ Y, it.node < r.program.length) →
      Y.flatMap (r.vacFull ops i).itemWord = Y.flatMap r.itemWord := fun Y ha hn =>
    List.flatMap_congr fun it hit => vacFull_itemWord_old C (K.wire N) hs hext (ha it hit) (hn it hit)
  intro f hf
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  have hk' : k < r.faces.length := by rw [← hlen']; exact hk
  obtain ⟨e₁, e₂, e₃⟩ := hface' k hk'
  rw [List.getD_eq_getElem _ _ hk] at e₁ e₂ e₃
  have hrd : Record.faceReading (r.vacFull ops i).faces[k] =
      Record.faceReading ((r.vacTrees i (K.wire N)).faces.getD k ([], [], 0)) := by
    unfold Record.faceReading; rw [e₂]
  rw [e₃, hrd]
  by_cases hj : k = r.vacFaceIdx (r.graph.vacKb i)
  · subst hj
    rw [if_pos rfl, hbVt, hB₁, List.flatMap_append, List.flatMap_cons]
    have hY₁ : ∀ it ∈ (r.vacSplit i (K.wire N)).1, r.VacAway i it ∧ it.node < r.program.length := fun it hit =>
      ⟨hBw it (List.mem_append_left _ hit), nodeLt _ hfj it (by rw [hB₀]; simp [hit])⟩
    have hBB : ∀ it ∈ B, r.VacAway i it ∧ it.node < r.program.length := fun it hit =>
      ⟨hBw it (List.mem_append_right _ hit), nodeLt _ hfj it (by rw [hB₀]; simp [hit])⟩
    rw [oldW _ (fun it h => (hY₁ it h).1) (fun it h => (hY₁ it h).2), oldW _ (fun it h => (hBB it h).1)
      (fun it h => (hBB it h).2), vacFull_itemWord_far C (K.wire N) hs hext, hB₂, List.flatMap_append,
      vac_oldFar_words C]
    simp
  · rw [if_neg hj]
    by_cases hi : k = r.vacFaceIdx i
    · subst hi
      rw [if_pos rfl, hdVt, vac_mapTgt hS hF hmem, hnode, hS.contentWord _ (memF _ hfi), hA₀, hA₁,
        List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
      have hAA : ∀ it ∈ A, r.VacAway i it ∧ it.node < r.program.length := fun it hit =>
        ⟨hAw it hit, nodeLt _ hfi it (by rw [hA₀]; simp [hit])⟩
      rw [oldW _ (fun it h => (hAA it h).1) (fun it h => (hAA it h).2), vacFull_itemWord_near C (K.wire N) hs hext,
        vac_oldNear_words C, WordNode.dualWord_append, List.append_assoc]
    · rw [if_neg hi]
      obtain ⟨he, ha⟩ := hoth k hk' hi hj
      have hc : (r.faces.getD k ([], [], 0)).2.2 < r.exprs.length := by
        obtain ⟨g, hg', e⟩ := hF.2 _ (memF k hk'); rw [← e]; exact (hF.1 g hg').1
      rw [keep _ hc, he, hS.contentWord _ (memF k hk'), oldW _ ha (nodeLt k hk')]

end SymPlGH.Paper.Section14Record
