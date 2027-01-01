module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunForms
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupValue
public import SymPlGH.Paper.Section14RecordFormsNodes
public import SymPlGH.Paper.Section14RecordMoveM2InvRunScalars

/-!
# The base-vector forms after the contraction are sound (Lemma 14.8 on records, proof of Lemma 14.23, `Boxes`)

The two chains of cups place the same cups at the same letters on the content of the face of `ra` and on the map of
its form. Placing a cup keeps a form (`FormOf.placeCup`), so along the chains the last cup on the content has the form
with the last cup on the map and the old base vectors (`chains_formOf`); the maps placed cups on stay generated
(`MapClosure.cup`). So the forms after the move are sound (`m2Core_formsSound`) and their maps generated
(`m2Core_formsGen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r' : Record} {d : ℕ}

theorem insertOut_tgt (i : ℕ) (c x : NVal) : (NVal.insertOut i c x).tgt = x.tgt.take i ++ c.tgt ++ x.tgt.drop i := rfl

theorem insertOut_src (i : ℕ) (c x : NVal) : (NVal.insertOut i c x).src = x.src := rfl

/-- **Two chains of cups keep a form**: when the chain on the node `c` and the chain on the map `m` place the same
cups at the same letters, the `k`-th nodes of the chains have a form with the old base vectors, the same strings, the
input of `m`, and the map is generated when `m` is. -/
theorem chains_formOf {Kt : OpenKit} {letters : List ℕ} (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    {Gen : NVal → Prop} (MC : MapClosure K.A.dim letters Gen) (R : Record) (ps : List ℕ) (c m n₀ n₁ i : ℕ)
    (hc : c < n₀) (hm : m < n₁)
    (h₁ : ∀ k (hk : k < ps.length), ∃ hi : n₀ + k < R.exprs.length, R.exprs[n₀ + k] =
      .placeCup ps[k] (chainBase c n₀ k) (i + nodesLetters R.program (ps.take k)))
    (h₂ : ∀ k (hk : k < ps.length), ∃ hi : n₁ + k < R.exprs.length, R.exprs[n₁ + k] =
      .placeCup ps[k] (chainBase m n₁ k) (i + nodesLetters R.program (ps.take k)))
    (hon : ∀ p ∈ ps, MagicBlocks.OnWord letters (R.program.word p)) {base : NVal}
    (h0 : FormOf K.A.dim Kt (nodeValue K R c) base (nodeValue K R m))
    (ht : (nodeValue K R m).tgt = (nodeValue K R c).tgt) (hi : i ≤ (nodeValue K R c).tgt.length)
    (hg : Gen (nodeValue K R m)) :
    ∀ k ≤ ps.length, FormOf K.A.dim Kt (nodeValue K R (chainBase c n₀ k)) base (nodeValue K R (chainBase m n₁ k)) ∧
      (nodeValue K R (chainBase m n₁ k)).tgt = (nodeValue K R (chainBase c n₀ k)).tgt ∧
      i + nodesLetters R.program (ps.take k) ≤ (nodeValue K R (chainBase c n₀ k)).tgt.length ∧
      (nodeValue K R (chainBase m n₁ k)).src = (nodeValue K R m).src ∧ Gen (nodeValue K R (chainBase m n₁ k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [chainBase, ↓reduceIte, List.take_zero, nodesLetters, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨h0, ht, hi, by simp, hg⟩
  | succ k ih =>
    intro hk
    obtain ⟨f₀, t₀, l₀, s₀, g₀⟩ := ih (by omega)
    obtain ⟨hi₁, he₁⟩ := h₁ k (by omega)
    obtain ⟨hi₂, he₂⟩ := h₂ k (by omega)
    have b₁ : chainBase c n₀ k < n₀ + k := by unfold chainBase; split <;> omega
    have b₂ : chainBase m n₁ k < n₁ + k := by unfold chainBase; split <;> omega
    have nb₁ : chainBase c n₀ (k + 1) = n₀ + k := by simp [chainBase]
    have nb₂ : chainBase m n₁ (k + 1) = n₁ + k := by simp [chainBase]
    rw [nb₁, nb₂, nodeValue_placeCup_at hi₁ he₁ b₁, nodeValue_placeCup_at hi₂ he₂ b₂]
    set v := nodeValue K R (chainBase c n₀ k)
    set J := nodeValue K R (chainBase m n₁ k)
    set j := i + nodesLetters R.program (ps.take k)
    set Y := R.program.word ps[k]
    have hY : MagicBlocks.OnWord letters Y := hon _ (List.getElem_mem _)
    have hlen : (v.tgt.take j).length = j := by simp; omega
    have hv : v.tgt = v.tgt.take j ++ v.tgt.drop j := (List.take_append_drop j v.tgt).symm
    have F := FormOf.placeCup hdim PL f₀ hY hv t₀
    rw [hlen] at F
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · rw [insertOut_tgt, insertOut_tgt, t₀]
    · have e : (NVal.insertOut j (NVal.cupOf Y) v).tgt.length = v.tgt.length + 2 * Y.length := by
        rw [insertOut_tgt]
        have : (WordNode.dualWord Y).length = Y.length := length_dualWord' Y
        simp only [List.length_append, List.length_take, List.length_drop, NVal.cupOf, this]
        omega
      have hs : nodesLetters R.program (ps.take (k + 1)) = nodesLetters R.program (ps.take k) + Y.length :=
        nodesLetters_take_succ _ _ _ (by omega)
      rw [e, hs]
      have : j = i + nodesLetters R.program (ps.take k) := rfl
      omega
    · rw [insertOut_src]; exact s₀
    · have g := MC.cup (Y₁ := J.tgt.take j) (Y₂ := J.tgt.drop j) hY (List.take_append_drop j J.tgt).symm g₀
      have hlenJ : (J.tgt.take j).length = j := by rw [t₀]; exact hlen
      rwa [hlenJ] at g

/-! ## The forms after the contraction -/

/-- **A sound form stays sound** after the contraction, for a node and a map of the old expressions. -/
theorem formSoundAt_m2 {Kt : OpenKit} (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    {f : BVForm} (hf : r.FormSoundAt K Kt f) : r'.FormSoundAt K Kt f := by
  obtain ⟨hn, hm, hs, hF⟩ := hf
  have hE := m2Core_extends h
  rw [Record.FormSoundAt, nodeValue_extend hK hE hI.backward hI.exprsBelow _ hn,
    nodeValue_extend hK hE hI.backward hI.exprsBelow _ hm]
  exact ⟨lt_of_lt_of_le hn hE.length_le, lt_of_lt_of_le hm hE.length_le, hs, hF⟩

variable {Kt : OpenKit} {letters : List ℕ}
  (hI : RunInvCore K r) (h : m2Core r d = some r') (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
  (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
    ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)

include hI h hface hform hcut in
/-- **The last cups of the two chains have a form** with the base vectors of the old form, and the map is generated
when the old one is. -/
theorem m2_chain_form (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) {Gen : NVal → Prop}
    (MC : MapClosure K.A.dim letters Gen) (hK : K.DetachedLocal) (hFS : r.FormsSound K Kt)
    (hon : ∀ p ∈ r.m2Pn d, MagicBlocks.OnWord letters (r'.program.word p)) (hg : Gen (nodeValue K r (r.m2Form d).map)) :
    FormOf K.A.dim Kt (nodeValue K r' (chainBase (r.m2CupFace d).2.2 r.exprs.length (r.m2Pn d).length))
      (K.baseOf (r.m2Form d).right (r.m2Form d).left)
      (nodeValue K r' (chainBase (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length) (r.m2Pn d).length)) ∧
    (nodeValue K r' (chainBase (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length) (r.m2Pn d).length)).src =
      (K.baseOf (r.m2Form d).right (r.m2Form d).left).tgt ∧
    Gen (nodeValue K r' (chainBase (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length) (r.m2Pn d).length)) := by
  have hE := m2Core_extends h
  obtain ⟨hfm, hfn⟩ := m2Form_mem hform
  obtain ⟨hc, -⟩ := m2_content_facts hI hface
  obtain ⟨hm, -, -⟩ := m2_map_facts hI hface hform
  have hval : ∀ j < r.exprs.length, nodeValue K r' j = nodeValue K r j :=
    fun j hj => nodeValue_extend hK hE hI.backward hI.exprsBelow j hj
  obtain ⟨-, -, hs, hF⟩ := hFS.1 _ hfm
  rw [hfn] at hF
  obtain ⟨src, tgt, hlc, hlm⟩ := hI.formItems _ hfm
  rw [hfn] at hlc
  obtain ⟨s, hsplit⟩ := hcut tgt hlc
  obtain ⟨_, _, ec, -, tc, -⟩ := hI.typed _ hc
  rw [hlc] at ec; cases ec
  obtain ⟨_, _, em, -, tm, -⟩ := hI.typed _ hm
  rw [hlm] at em; cases em
  have ht : (nodeValue K r' (r.m2Form d).map).tgt = (nodeValue K r' (r.m2CupFace d).2.2).tgt := by
    rw [hval _ hm, hval _ hc, ← tc, ← tm]
  have hi : r.m2Pos d ≤ (nodeValue K r' (r.m2CupFace d).2.2).tgt.length := by
    obtain ⟨hcut', hlen⟩ := splitItems_spec' r.program _ tgt s hsplit
    rw [hval _ hc, ← tc, hcut']
    simp only [itemsWord, List.flatMap_append, List.length_append] at hlen ⊢
    omega
  have h₁ : ∀ k (hk : k < (r.m2Pn d).length), ∃ hi : r.exprs.length + k < r'.exprs.length,
      r'.exprs[r.exprs.length + k] = .placeCup (r.m2Pn d)[k] (chainBase (r.m2CupFace d).2.2 r.exprs.length k)
        (r.m2Pos d + nodesLetters r'.program ((r.m2Pn d).take k)) := by
    intro k hk
    obtain ⟨hi, he⟩ := m2Core_getElem_first h k hk
    exact ⟨hi, by rw [he]; rfl⟩
  have h₂ : ∀ k (hk : k < (r.m2Pn d).length), ∃ hi : r.exprs.length + (r.m2Pn d).length + k < r'.exprs.length,
      r'.exprs[r.exprs.length + (r.m2Pn d).length + k] = .placeCup (r.m2Pn d)[k]
        (chainBase (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length) k)
        (r.m2Pos d + nodesLetters r'.program ((r.m2Pn d).take k)) := by
    intro k hk
    obtain ⟨hi, he⟩ := m2Core_getElem_second h k hk
    exact ⟨hi, by rw [he]; rfl⟩
  obtain ⟨F, -, -, S, G⟩ := chains_formOf hdim PL MC r' (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Form d).map
    r.exprs.length (r.exprs.length + (r.m2Pn d).length) (r.m2Pos d) hc (by omega) h₁ h₂ hon
    (by rw [hval _ hc, hval _ hm]; exact hF) ht hi (by rw [hval _ hm]; exact hg) _ le_rfl
  exact ⟨F, by rw [S, hval _ hm]; exact hs, G⟩

include hI h hface hform hcut in
/-- **The forms after the contraction are sound.** -/
theorem m2Core_formsSound (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (hK : K.DetachedLocal)
    (hFS : r.FormsSound K Kt) (hon : ∀ p ∈ r.m2Pn d, MagicBlocks.OnWord letters (r'.program.word p)) :
    r'.FormsSound K Kt := by
  have MC : MapClosure K.A.dim letters (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial,
      fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  obtain ⟨F, S, -⟩ := m2_chain_form hI h hface hform hcut hdim PL MC hK hFS hon trivial
  obtain ⟨hc0, hra0⟩ := m2CupFace_mem hface
  have hone := filter_mem_length_le r.faces Prod.fst (r.m2Ra d) hI.facesNodup.1
  have hcont := m2Core_contents h
  refine ⟨fun f hf => ?_, fun face hface' => ?_⟩
  · by_cases hpn : r.m2Pn d = []
    · rw [m2Core_forms h, ite_eq_left_of_eq_true _ _ (eq_true hpn)] at hf
      exact formSoundAt_m2 hK hI h (hFS.1 f hf)
    · rw [m2Core_forms h, ite_eq_right_of_eq_false _ _ (eq_false hpn)] at hf
      rcases List.mem_append.mp hf with hf | hf
      · exact formSoundAt_m2 hK hI h (hFS.1 f (List.mem_of_mem_filter hf))
      · rw [List.mem_singleton] at hf
        subst hf
        have hlen := length_m2Op_exprs h
        have hL : 0 < (r.m2Pn d).length := List.length_pos_iff.mpr hpn
        refine ⟨?_, ?_, ?_⟩
        · simp only [cupChainTop, hpn, ↓reduceIte]; omega
        · simp only [cupChainTop, hpn, ↓reduceIte]; omega
        · rw [cupChainTop_eq_chainBase, cupChainTop_eq_chainBase]
          exact ⟨S, F⟩
  · have hmem : face.2.2 ∈ r'.faces.map (fun f => f.2.2) := List.mem_map_of_mem hface'
    rw [hcont, List.mem_map] at hmem
    obtain ⟨f, hf, he⟩ := hmem
    obtain ⟨fm, hfm, hfmn⟩ := hFS.2 f hf
    by_cases hpn : r.m2Pn d = []
    · rw [m2Core_forms h, ite_eq_left_of_eq_true _ _ (eq_true hpn)]
      refine ⟨fm, hfm, ?_⟩
      rw [← he, hfmn]
      split <;> simp [cupChainTop, hpn]
    · rw [m2Core_forms h, ite_eq_right_of_eq_false _ _ (eq_false hpn)]
      by_cases hra : r.m2Ra d ∈ f.1
      · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        rw [← he, ite_eq_left_of_eq_true _ _ (eq_true hra)]
        have hfc : f = r.m2CupFace d :=
          eq_of_filter_length_le hone hf hc0 (by simpa using hra) (by simpa using hra0)
        rw [hfc]
      · refine ⟨fm, List.mem_append_left _ (List.mem_filter.mpr ⟨hfm, ?_⟩), ?_⟩
        · have hne : f.2.2 ≠ (r.m2CupFace d).2.2 := by
            intro e
            have := List.inj_on_of_nodup_map hI.contentsFree.1 hf hc0 e
            exact hra (this ▸ hra0)
          simpa [hfmn] using hne
        · rw [← he, ite_eq_right_of_eq_false _ _ (eq_false hra), hfmn]

include hI h hface hform hcut in
/-- **The maps of the forms after the contraction are generated.** -/
theorem m2Core_formsGen (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (hK : K.DetachedLocal)
    (hFS : r.FormsSound K Kt) (hon : ∀ p ∈ r.m2Pn d, MagicBlocks.OnWord letters (r'.program.word p))
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f)) :
    ∀ fm ∈ r'.forms, K.gen (nodeValue K r' fm.map).src (nodeValue K r' fm.map).tgt (nodeValue K r' fm.map).f := by
  have hE := m2Core_extends h
  have old : ∀ fm ∈ r.forms, K.gen (nodeValue K r' fm.map).src (nodeValue K r' fm.map).tgt
      (nodeValue K r' fm.map).f := by
    intro fm hfm
    rw [nodeValue_extend hK hE hI.backward hI.exprsBelow _ (form_lt hI hfm).2]
    exact hI.formsGen fm hfm
  obtain ⟨hfm0, -⟩ := m2Form_mem hform
  intro fm hfm
  by_cases hpn : r.m2Pn d = []
  · rw [m2Core_forms h, ite_eq_left_of_eq_true _ _ (eq_true hpn)] at hfm
    exact old fm hfm
  · rw [m2Core_forms h, ite_eq_right_of_eq_false _ _ (eq_false hpn)] at hfm
    rcases List.mem_append.mp hfm with hfm | hfm
    · exact old fm (List.mem_of_mem_filter hfm)
    · rw [List.mem_singleton] at hfm
      subst hfm
      obtain ⟨-, -, G⟩ := m2_chain_form hI h hface hform hcut hdim PL MC hK hFS hon (hI.formsGen _ hfm0)
      simpa only [cupChainTop_eq_chainBase] using G

end SymPlGH.Paper.Section14Record
