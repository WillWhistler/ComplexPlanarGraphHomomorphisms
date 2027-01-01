module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvForms

/-!
# The base-vector forms after the pass, with one face without a form (proof of Theorem 14.10, `Clearing`)

The forms after the pass of a deleted corner (`passRec_formsSound_off`, `passRec_formsGen_off`) when the forms of the
record are sound and every face but those holding the content node `c` has a form (`Record.FormsSoundOff`), the face
of `k` not among them: the faces holding `c` keep their content and still have no form required.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The forms of a record are sound, and every face whose content is not `c` has one.** -/
def Record.FormsSoundOff (K : RecordKit) (Kt : OpenKit) (r : Record) (c : ℕ) : Prop :=
  (∀ f ∈ r.forms, r.FormSoundAt K Kt f) ∧ ∀ face ∈ r.faces, face.2.2 ≠ c → ∃ f ∈ r.forms, f.node = face.2.2

theorem Record.FormsSound.off {K : RecordKit} {Kt : OpenKit} {r : Record} (h : r.FormsSound K Kt) (c : ℕ) :
    r.FormsSoundOff K Kt c :=
  ⟨((formsSound_iff K Kt r).mp h).1, fun face hface _ => ((formsSound_iff K Kt r).mp h).2 face hface⟩

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Forms

variable {c : ℕ} (hS : StageInv K letters r) (hs : PassSpot r k) (hF : r.FormsSoundOff K Kt c)
  (hc : (r.passCupFace k).2.2 ≠ c) (hK : K.DetachedLocal)

/-- The content of the face of `k` has a form. -/
theorem pass_hform_off (hF : r.FormsSoundOff K Kt c) (hs : PassSpot r k) (hc : (r.passCupFace k).2.2 ≠ c) :
    ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2 :=
  hF.2 _ (passCupFace_mem hs.face_k).1 hc

include hS hs hF hc hK in
/-- **The new form after the pass**: the last cups give a form of the last cup on the content, the map keeps its
source, and it is generated when the old map is. -/
theorem pass_new_form_off (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (Gen : NVal → Prop)
    (M : MapClosure K.A.dim letters Gen) :
    let L := (r.passPn k).length
    FormOf K.A.dim Kt (nodeValue K (r.passRec k) (r.exprs.length + (L - 1)))
        (K.baseOf (r.passForm k).right (r.passForm k).left)
        (nodeValue K (r.passRec k) (r.exprs.length + L + (L - 1))) ∧
      (nodeValue K (r.passRec k) (r.exprs.length + L + (L - 1))).src =
        (K.baseOf (r.passForm k).right (r.passForm k).left).tgt ∧
      (Gen (nodeValue K r (r.passForm k).map) → Gen (nodeValue K (r.passRec k) (r.exprs.length + L + (L - 1)))) := by
  intro L
  have hform := pass_hform_off hF hs hc
  have hE := passRec_extends hS hs
  have hpn := passPn_ne hs
  have hL : 0 < L := List.length_pos_iff.mpr hpn
  obtain ⟨hfm, hfn⟩ := passForm_mem hform
  obtain ⟨hc, -⟩ := pass_content_facts hS hs
  obtain ⟨hmap, -, -⟩ := pass_map_facts hS hform
  obtain ⟨-, -, hsrc, hfo⟩ := hF.1 _ hfm
  have hval : ∀ i < r.exprs.length, nodeValue K (r.passRec k) i = nodeValue K r i := fun i hi =>
    nodeValue_extend hK hE hS.backward hS.exprsBelow i hi
  rw [hfn] at hfo
  obtain ⟨srcm, tgt, s, hlc, hlm, hsplit, -, -⟩ := pass_chains_typed hS hs hform hK
  have hpos : r.passPos k ≤ (nodeValue K (r.passRec k) (r.passCupFace k).2.2).tgt.length := by
    obtain ⟨-, -, ht, hon⟩ := old_typed ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ hE hc hlc
    obtain ⟨hcut, hlen⟩ := splitItems_spec' (r.passRec k).program (r.passPos k) tgt s
      (by rw [passRec_program hs.fz_ne]; exact hsplit)
    rw [← ht, hcut]
    simp only [itemsWord, List.flatMap_append, List.length_append] at hlen ⊢
    omega
  have hTm : (nodeValue K (r.passRec k) (r.passForm k).map).tgt =
      (nodeValue K (r.passRec k) (r.passCupFace k).2.2).tgt := by
    obtain ⟨-, -, ht₁, -⟩ := old_typed ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ hE hc hlc
    obtain ⟨-, -, ht₂, -⟩ := old_typed ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ hE hmap hlm
    rw [← ht₁, ← ht₂]
  have hon : ∀ p ∈ r.passPn k, MagicBlocks.OnWord letters ((r.passRec k).program.word p) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [passRec_program hs.fz_ne]
    exact (passWs_facts hS hs).2.2.2.2.1 _ ((passPn_facts hS hs).2 j hj).1
  have hch := chain_formOf hdim PL (r.passRec k) (r.passPn k) (r.passCupFace k).2.2 (r.passForm k).map
    r.exprs.length (r.exprs.length + L) (r.passPos k) hc (by omega)
    (fun j hj => by obtain ⟨hi, he⟩ := passRec_getElem_first hs j hj; exact ⟨hi, by rw [he]; rfl⟩)
    (fun j hj => by obtain ⟨hi, he⟩ := passRec_getElem_second hs j hj; exact ⟨hi, by rw [he]; rfl⟩)
    hon (by rw [hval _ hc, hval _ hmap]; exact hfo) hTm hpos Gen M L le_rfl
  have e₀ : chainBase (r.passCupFace k).2.2 r.exprs.length L = r.exprs.length + (L - 1) := by
    simp [chainBase, Nat.pos_iff_ne_zero.mp hL]; omega
  have e₁ : chainBase (r.passForm k).map (r.exprs.length + L) L = r.exprs.length + L + (L - 1) := by
    simp [chainBase, Nat.pos_iff_ne_zero.mp hL]; omega
  rw [e₀, e₁] at hch
  obtain ⟨h1, -, -, h4, h5⟩ := hch
  refine ⟨h1, by rw [h4, hval _ hmap]; exact hsrc, fun hg => h5 (by rw [hval _ hmap]; exact hg)⟩

include hS hs hF hc hK in
/-- **The forms after the pass are sound.** -/
theorem passRec_formsSound_off (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) :
    (r.passRec k).FormsSoundOff K Kt c := by
  have hform := pass_hform_off hF hs hc
  have hE := passRec_extends hS hs
  have hpn := passPn_ne hs
  have hL : 0 < (r.passPn k).length := List.length_pos_iff.mpr hpn
  have hlen := length_passRec_exprs hs
  obtain ⟨hc0, hk0⟩ := passCupFace_mem hs.face_k
  obtain ⟨hfm0, hfn0⟩ := passForm_mem hform
  refine ⟨fun fm hfm => ?_, fun face hface hne => ?_⟩
  · rcases passRec_mem_forms hs fm hfm with ⟨h1, -⟩ | rfl
    · obtain ⟨n1, n2, hsrc, hfo⟩ := hF.1 fm h1
      refine ⟨by omega, by omega, ?_⟩
      rw [nodeValue_extend hK hE hS.backward hS.exprsBelow _ n1, nodeValue_extend hK hE hS.backward hS.exprsBelow _ n2]
      exact ⟨hsrc, hfo⟩
    · obtain ⟨h1, h2, -⟩ := pass_new_form_off hS hs hF hc hK hdim PL (fun _ => True)
        (by constructor <;> intros <;> trivial)
      exact ⟨by dsimp only; omega, by dsimp only; omega, h2, h1⟩
  · rw [passRec_faces hs.fz_ne] at hface
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hface
    by_cases hk : k ∈ f.1
    · refine ⟨_, by rw [passRec_forms hs.fz_ne]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      have hfc := passCupFace_eq hS hs hf hk
      simp only [hk, ite_true, hfc]
    · obtain ⟨fm, hfm, hn⟩ := hF.2 f hf (by simpa [hk] using hne)
      refine ⟨fm, ?_, by simp only [hk, ite_false]; exact hn⟩
      rw [passRec_forms hs.fz_ne]
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨hfm, ?_⟩)
      have hne : f ≠ r.passCupFace k := fun e => hk (e ▸ hk0)
      simp only [decide_eq_true_eq, ne_eq]
      intro e
      apply hne
      have hnd := hS.contentsFree.1
      exact List.inj_on_of_nodup_map hnd hf hc0 (hn.symm.trans e)

include hS hs hF hc hK in
/-- **The maps of the forms after the pass are generated.** -/
theorem passRec_formsGen_off (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) :
    ∀ fm ∈ (r.passRec k).forms, K.gen (nodeValue K (r.passRec k) fm.map).src (nodeValue K (r.passRec k) fm.map).tgt
      (nodeValue K (r.passRec k) fm.map).f := by
  have hform := pass_hform_off hF hs hc
  have hE := passRec_extends hS hs
  obtain ⟨hfm0, -⟩ := passForm_mem hform
  intro fm hfm
  rcases passRec_mem_forms hs fm hfm with ⟨h1, -⟩ | rfl
  · rw [nodeValue_extend hK hE hS.backward hS.exprsBelow _ (form_lt' hS h1).2]
    exact hS.formsGen fm h1
  · exact (pass_new_form_off hS hs hF hc hK hdim PL _ M).2.2 (hS.formsGen _ hfm0)

end Forms

end SymPlGH.Paper.Section14Record
