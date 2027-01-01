module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvContents
public import SymPlGH.Paper.Section14RecordFormsNodes
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupValue

/-!
# The base-vector forms after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

The pass places the same cups, at the same letters, on the content of the face of `k` and on the map of its form
(proof of Lemma 14.23, `Boxes`, placing a cup): along the two chains each new content is the new map applied to the
base vectors of the form (`chain_formOf`, from `FormOf.placeCup`), and each new map is generated when the old one is,
in every class of maps closed under the operations of the rules (`MapClosure.cup`). So the forms after the pass are
sound (`passRec_formsSound`) and their maps generated (`passRec_formsGen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The forms along two chains of cups**: when the nodes from `n₀` and from `n₁` place the cups of the nodes `ps`
at the same letters on the node `c` and on the map `m`, and the map gives a form of the node, every pair of nodes of
the two chains does, the maps keep their source, and the maps stay in every class closed under the operations of the
rules. -/
theorem chain_formOf {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (r' : Record) (ps : List ℕ) (c m n₀ n₁ pos : ℕ) (hc : c < n₀) (hm : m < n₁)
    (h₀ : ∀ j (hj : j < ps.length), ∃ hi : n₀ + j < r'.exprs.length, r'.exprs[n₀ + j] =
      .placeCup ps[j] (chainBase c n₀ j) (pos + nodesLetters r'.program (ps.take j)))
    (h₁ : ∀ j (hj : j < ps.length), ∃ hi : n₁ + j < r'.exprs.length, r'.exprs[n₁ + j] =
      .placeCup ps[j] (chainBase m n₁ j) (pos + nodesLetters r'.program (ps.take j)))
    (hon : ∀ p ∈ ps, MagicBlocks.OnWord letters (r'.program.word p))
    {base : NVal} (hf : FormOf K.A.dim Kt (nodeValue K r' c) base (nodeValue K r' m))
    (ht : (nodeValue K r' m).tgt = (nodeValue K r' c).tgt) (hpos : pos ≤ (nodeValue K r' c).tgt.length)
    (Gen : NVal → Prop) (M : MapClosure K.A.dim letters Gen) :
    ∀ j ≤ ps.length, FormOf K.A.dim Kt (nodeValue K r' (chainBase c n₀ j)) base (nodeValue K r' (chainBase m n₁ j)) ∧
      (nodeValue K r' (chainBase m n₁ j)).tgt = (nodeValue K r' (chainBase c n₀ j)).tgt ∧
      pos + nodesLetters r'.program (ps.take j) ≤ (nodeValue K r' (chainBase c n₀ j)).tgt.length ∧
      (nodeValue K r' (chainBase m n₁ j)).src = (nodeValue K r' m).src ∧
      (Gen (nodeValue K r' m) → Gen (nodeValue K r' (chainBase m n₁ j))) := by
  intro j
  induction j with
  | zero =>
    intro _
    have e1 : chainBase c n₀ 0 = c := rfl
    have e2 : chainBase m n₁ 0 = m := rfl
    rw [e1, e2]
    simp only [List.take_zero, nodesLetters, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hf, ht, hpos, trivial, id⟩
  | succ j ih =>
    intro hj
    have hj' : j < ps.length := hj
    obtain ⟨f₁, t₁, l₁, s₁, g₁⟩ := ih (by omega)
    obtain ⟨hi₀, he₀⟩ := h₀ j hj'
    obtain ⟨hi₁, he₁⟩ := h₁ j hj'
    have hb₀ : chainBase c n₀ j < n₀ + j := by unfold chainBase; split <;> omega
    have hb₁ : chainBase m n₁ j < n₁ + j := by unfold chainBase; split <;> omega
    have hn₀ : chainBase c n₀ (j + 1) = n₀ + j := by simp [chainBase]
    have hn₁ : chainBase m n₁ (j + 1) = n₁ + j := by simp [chainBase]
    rw [hn₀, hn₁, nodeValue_placeCup_at hi₀ he₀ hb₀, nodeValue_placeCup_at hi₁ he₁ hb₁]
    set v := nodeValue K r' (chainBase c n₀ j)
    set J := nodeValue K r' (chainBase m n₁ j)
    set n := pos + nodesLetters r'.program (ps.take j)
    set Y := r'.program.word ps[j]
    have hY : MagicBlocks.OnWord letters Y := hon _ (List.getElem_mem hj')
    have hv : v.tgt = v.tgt.take n ++ v.tgt.drop n := (List.take_append_drop _ _).symm
    have hlen : (v.tgt.take n).length = n := by rw [List.length_take]; omega
    have hF := FormOf.placeCup hdim PL f₁ hY hv t₁
    rw [hlen] at hF
    refine ⟨hF, ?_, ?_, s₁, fun hg => ?_⟩
    · show J.tgt.take n ++ (NVal.cupOf Y).tgt ++ J.tgt.drop n = v.tgt.take n ++ (NVal.cupOf Y).tgt ++ v.tgt.drop n
      rw [t₁]
    · show pos + nodesLetters r'.program (ps.take (j + 1)) ≤
        (v.tgt.take n ++ (NVal.cupOf Y).tgt ++ v.tgt.drop n).length
      have hlenv : (v.tgt.take n ++ (NVal.cupOf Y).tgt ++ v.tgt.drop n).length = v.tgt.length + 2 * Y.length := by
        simp only [List.length_append, List.length_take, List.length_drop, NVal.cupOf, WordNode.dualWord,
          List.length_map, List.length_reverse]
        omega
      rw [nodesLetters_take_succ _ _ _ hj', hlenv]
      have e : (r'.program.word ps[j]).length = Y.length := rfl
      omega
    · have hJ : J.tgt = J.tgt.take n ++ J.tgt.drop n := (List.take_append_drop _ _).symm
      have hg' := M.cup (Y₁ := J.tgt.take n) (Y₂ := J.tgt.drop n) hY hJ (g₁ hg)
      have hlen' : (J.tgt.take n).length = n := by rw [List.length_take, t₁]; omega
      rw [hlen'] at hg'
      exact hg'

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Forms

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)

/-- The content of the face of `k` has a form. -/
theorem pass_hform (hF : r.FormsSound K Kt) (hs : PassSpot r k) :
    ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2 :=
  hF.2 _ (passCupFace_mem hs.face_k).1

include hS hs hF hK in
/-- **The new form after the pass**: the last cups give a form of the last cup on the content, the map keeps its
source, and it is generated when the old map is. -/
theorem pass_new_form (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (Gen : NVal → Prop)
    (M : MapClosure K.A.dim letters Gen) :
    let L := (r.passPn k).length
    FormOf K.A.dim Kt (nodeValue K (r.passRec k) (r.exprs.length + (L - 1)))
        (K.baseOf (r.passForm k).right (r.passForm k).left)
        (nodeValue K (r.passRec k) (r.exprs.length + L + (L - 1))) ∧
      (nodeValue K (r.passRec k) (r.exprs.length + L + (L - 1))).src =
        (K.baseOf (r.passForm k).right (r.passForm k).left).tgt ∧
      (Gen (nodeValue K r (r.passForm k).map) → Gen (nodeValue K (r.passRec k) (r.exprs.length + L + (L - 1)))) := by
  intro L
  have hform := pass_hform hF hs
  have hE := passRec_extends hS hs
  have hpn := passPn_ne hs
  have hL : 0 < L := List.length_pos_iff.mpr hpn
  obtain ⟨hfm, hfn⟩ := passForm_mem hform
  obtain ⟨hc, -⟩ := pass_content_facts hS hs
  obtain ⟨hmap, -, -⟩ := pass_map_facts hS hform
  obtain ⟨-, -, hsrc, hfo⟩ := (formsSound_iff K Kt r).mp hF |>.1 _ hfm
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

include hS hs hF hK in
/-- **The forms after the pass are sound.** -/
theorem passRec_formsSound (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) :
    (r.passRec k).FormsSound K Kt := by
  have hform := pass_hform hF hs
  have hE := passRec_extends hS hs
  have hpn := passPn_ne hs
  have hL : 0 < (r.passPn k).length := List.length_pos_iff.mpr hpn
  have hlen := length_passRec_exprs hs
  obtain ⟨hc0, hk0⟩ := passCupFace_mem hs.face_k
  obtain ⟨hfm0, hfn0⟩ := passForm_mem hform
  rw [formsSound_iff]
  refine ⟨fun fm hfm => ?_, fun face hface => ?_⟩
  · rcases passRec_mem_forms hs fm hfm with ⟨h1, -⟩ | rfl
    · obtain ⟨n1, n2, hsrc, hfo⟩ := (formsSound_iff K Kt r).mp hF |>.1 fm h1
      refine ⟨by omega, by omega, ?_⟩
      rw [nodeValue_extend hK hE hS.backward hS.exprsBelow _ n1, nodeValue_extend hK hE hS.backward hS.exprsBelow _ n2]
      exact ⟨hsrc, hfo⟩
    · obtain ⟨h1, h2, -⟩ := pass_new_form hS hs hF hK hdim PL (fun _ => True)
        (by constructor <;> intros <;> trivial)
      exact ⟨by dsimp only; omega, by dsimp only; omega, h2, h1⟩
  · rw [passRec_faces hs.fz_ne] at hface
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hface
    by_cases hk : k ∈ f.1
    · refine ⟨_, by rw [passRec_forms hs.fz_ne]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      have hfc := passCupFace_eq hS hs hf hk
      simp only [hk, ite_true, hfc]
    · obtain ⟨fm, hfm, hn⟩ := hF.2 f hf
      refine ⟨fm, ?_, by simp only [hk, ite_false]; exact hn⟩
      rw [passRec_forms hs.fz_ne]
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨hfm, ?_⟩)
      have hne : f ≠ r.passCupFace k := fun e => hk (e ▸ hk0)
      simp only [decide_eq_true_eq, ne_eq]
      intro e
      apply hne
      have hnd := hS.contentsFree.1
      exact List.inj_on_of_nodup_map hnd hf hc0 (hn.symm.trans e)

include hS hs hF hK in
/-- **The maps of the forms after the pass are generated.** -/
theorem passRec_formsGen (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) :
    ∀ fm ∈ (r.passRec k).forms, K.gen (nodeValue K (r.passRec k) fm.map).src (nodeValue K (r.passRec k) fm.map).tgt
      (nodeValue K (r.passRec k) fm.map).f := by
  have hform := pass_hform hF hs
  have hE := passRec_extends hS hs
  obtain ⟨hfm0, -⟩ := passForm_mem hform
  intro fm hfm
  rcases passRec_mem_forms hs fm hfm with ⟨h1, -⟩ | rfl
  · rw [nodeValue_extend hK hE hS.backward hS.exprsBelow _ (form_lt' hS h1).2]
    exact hS.formsGen fm h1
  · exact (pass_new_form hS hs hF hK hdim PL _ M).2.2 (hS.formsGen _ hfm0)

end Forms

end SymPlGH.Paper.Section14Record
