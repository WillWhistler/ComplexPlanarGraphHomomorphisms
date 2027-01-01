module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvInputs

/-!
# The unshaded bigon on records: the forms after the vacuum step (Theorem 14.10, `The content`)

The record after the vacuum step has sound forms (`vacFull_formsSound`): the two new forms (of the emitted vector on
the disk and of the content of the face beyond) are sound, the other forms keep their nodes, which keep their values,
and the content of every face has a form: the disk and the face beyond the new ones, any other face its old one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem getD_modify_lt {α : Type} (L : List α) (i k : ℕ) (g : α → α) (d : α) (hk : k < L.length) :
    (L.modify i g).getD k d = if i = k then g (L.getD k d) else L.getD k d := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk, List.getElem_modify]

theorem contents_ne {r : Record} (hnd : (r.faces.map fun f => f.2.2).Nodup) {k l : ℕ} (hk : k < r.faces.length)
    (hl : l < r.faces.length) (hkl : k ≠ l) :
    (r.faces.getD k ([], [], 0)).2.2 ≠ (r.faces.getD l ([], [], 0)).2.2 := by
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl]
  intro he
  have := (List.Nodup.getElem_inj_iff hnd (i := k) (j := l) (hi := by simpa using hk) (hj := by simpa using hl)).mp
    (by simpa using he)
  exact hkl this

/-- A form of a list with two forms replaced, by their nodes. -/
theorem mem_forms_two {fs : List BVForm} {a b : ℕ} {x y g : BVForm}
    (h : g ∈ (fs.map fun h => if h.node = a then x else h).map fun h => if h.node = b then y else h) :
    ∃ g₀ ∈ fs, (g₀.node = a ∧ x.node ≠ b ∧ g = x) ∨ (g₀.node = a ∧ x.node = b ∧ g = y) ∨
      (g₀.node ≠ a ∧ g₀.node = b ∧ g = y) ∨ (g₀.node ≠ a ∧ g₀.node ≠ b ∧ g = g₀) := by
  obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.mp h
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg₁
  refine ⟨g₀, hg₀, ?_⟩
  by_cases ha : g₀.node = a
  · by_cases hb : x.node = b
    · exact Or.inr (Or.inl ⟨ha, hb, by rw [if_pos ha, if_pos hb]⟩)
    · exact Or.inl ⟨ha, hb, by rw [if_pos ha, if_neg hb]⟩
  · by_cases hb : g₀.node = b
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, by rw [if_neg ha, if_pos hb]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, by rw [if_neg ha, if_neg hb]⟩))

theorem mem_forms_two_of {fs : List BVForm} {a b : ℕ} {x y g₀ : BVForm} (hg₀ : g₀ ∈ fs) :
    (if (if g₀.node = a then x else g₀).node = b then y else (if g₀.node = a then x else g₀)) ∈
      (fs.map fun h => if h.node = a then x else h).map fun h => if h.node = b then y else h :=
  List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨g₀, hg₀, rfl⟩, rfl⟩

theorem formSoundAt_keep {K : RecordKit} {Kt : OpenKit} {r r' : Record}
    (hkeep : ∀ j < r.exprs.length, nodeValue K r' j = nodeValue K r j) (hext : r.Extends r') {g : BVForm}
    (hg : r.FormSoundAt K Kt g) : r'.FormSoundAt K Kt g := by
  obtain ⟨hn, hm, hb, hf⟩ := hg
  refine ⟨lt_of_lt_of_le hn hext.length_le, lt_of_lt_of_le hm hext.length_le, ?_⟩
  rw [hkeep _ hn, hkeep _ hm]
  exact ⟨hb, hf⟩

section Full

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The faces of the record after the vacuum step**: those of `Record.vacTrees` with the contents of the disk
and of the face beyond replaced. -/
theorem vac_face_full {faces' : List (List ℕ × List (List RItem) × ℕ)} (C : VacCtx K letters r i kb kz ps)
    (M : Letter) {dV bV : ℕ}
    (hfaces : faces' = (((r.vacTrees i M).faces.modify (r.vacFaceIdx i)
        (fun f => (f.1, f.2.1, dV))).modify (r.vacFaceIdx (r.graph.vacKb i)) (fun f => (f.1, f.2.1, bV)))) :
    faces'.length = r.faces.length ∧ ∀ k < r.faces.length,
      (faces'.getD k ([], [], 0)).1 = ((r.vacTrees i M).faces.getD k ([], [], 0)).1 ∧
      (faces'.getD k ([], [], 0)).2.1 = ((r.vacTrees i M).faces.getD k ([], [], 0)).2.1 ∧
      (faces'.getD k ([], [], 0)).2.2 = if k = r.vacFaceIdx (r.graph.vacKb i) then bV else
        if k = r.vacFaceIdx i then dV else (r.faces.getD k ([], [], 0)).2.2 := by
  obtain ⟨hlen, hparts, -⟩ := vac_readings C M
  refine ⟨by rw [hfaces]; simp [hlen], fun k hk => ?_⟩
  have hk₁ : k < (r.vacTrees i M).faces.length := by rw [hlen]; exact hk
  have hk₂ : k < ((r.vacTrees i M).faces.modify (r.vacFaceIdx i) (fun f => (f.1, f.2.1, dV))).length := by
    simpa using hk₁
  rw [hfaces, getD_modify_lt _ _ _ _ _ hk₂, getD_modify_lt _ _ _ _ _ hk₁]
  by_cases hj : r.vacFaceIdx (r.graph.vacKb i) = k
  · subst hj
    simp only [↓reduceIte]
    split <;> simp
  · by_cases hi : r.vacFaceIdx i = k
    · subst hi
      simp [hj, Ne.symm hj]
    · simp only [hj, hi, ↓reduceIte, Ne.symm hj, Ne.symm hi, true_and]
      exact (hparts k).2.1

end Full

section Sound

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The record after the vacuum step has sound forms.** -/
theorem vacFull_formsSound (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) :
    (r.vacFull ops i).FormsSound K Kt := by
  have hS := C.stage
  obtain ⟨hP, hcr, ⟨fm, hfm, hmem, hnode⟩, ⟨fm₂, hfm₂, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact hF
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨dV, dM, bV, fb, hfaces, hforms, hfb, hdV, hdVb, hsd, hsb, -, -, -, -, hext, -, hkeep, -⟩ :=
    vacFull_facts hK hdim PL ops M hbl hvac hP hcr hfm hL hfm₂ hf hR hN hg hf₂ hR₂ hL₂ hg₂ hYn hon₁ hon₂ hv₂ hJ₂
  have hfi := C.site.fi_lt
  have hfj := C.site.fj_lt
  have hcne : fm.node ≠ fm₂.node := by
    rw [hnode, hnode₂]; exact contents_ne hS.contentsFree.1 hfi hfj C.site.ne
  have hn₂lt : fm₂.node < r.exprs.length := hf₂.1
  have hdne : dV ≠ fm₂.node := by omega
  have hbne : bV ≠ fm.node := by have := hf.1; omega
  obtain ⟨hlen', hface'⟩ := vac_face_full C (K.wire N) hfaces
  refine (formsSound_iff K Kt _).mpr ⟨fun g hg' => ?_, fun face hface => ?_⟩
  · rw [hforms] at hg'
    obtain ⟨g₀, hg₀, h⟩ := mem_forms_two hg'
    rcases h with ⟨-, -, hgg⟩ | ⟨-, h, -⟩ | ⟨-, -, hgg⟩ | ⟨h₁, h₂, hgg⟩
    · rw [hgg]; exact hsd
    · exact absurd h hdne
    · rw [hgg]; exact hsb
    · rw [hgg]; exact formSoundAt_keep hkeep hext ((formsSound_iff K Kt r).mp hF |>.1 g₀ hg₀)
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hface
    have hk' : k < r.faces.length := by rw [← hlen']; exact hk
    have hc := (hface' k hk').2.2
    rw [List.getD_eq_getElem _ _ hk] at hc
    rw [hc, hforms]
    by_cases hj : k = r.vacFaceIdx (r.graph.vacKb i)
    · rw [if_pos hj]
      refine ⟨fb, ?_, hfb⟩
      have := mem_forms_two_of (a := fm.node) (b := fm₂.node) (x := ⟨dV, fm.right, none, dM⟩) (y := fb) hmem₂
      simpa [Ne.symm hcne] using this
    · by_cases hi : k = r.vacFaceIdx i
      · rw [if_neg hj, if_pos hi]
        refine ⟨⟨dV, fm.right, none, dM⟩, ?_, rfl⟩
        have := mem_forms_two_of (a := fm.node) (b := fm₂.node) (x := ⟨dV, fm.right, none, dM⟩) (y := fb) hmem
        simpa [hdne] using this
      · rw [if_neg hj, if_neg hi]
        have hmemk : r.faces.getD k ([], [], 0) ∈ r.faces := by
          rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
        obtain ⟨g₀, hg₀, hgn⟩ := hF.2 _ hmemk
        refine ⟨g₀, ?_, hgn⟩
        have h₁ : g₀.node ≠ fm.node := by rw [hgn, hnode]; exact contents_ne hS.contentsFree.1 hk' hfi hi
        have h₂ : g₀.node ≠ fm₂.node := by rw [hgn, hnode₂]; exact contents_ne hS.contentsFree.1 hk' hfj hj
        have := mem_forms_two_of (a := fm.node) (b := fm₂.node) (x := ⟨dV, fm.right, none, dM⟩) (y := fb) hg₀
        simpa [h₁, h₂] using this

end Sound

end SymPlGH.Paper.Section14Record
