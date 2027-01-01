module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedGraft

/-!
# The entries of the merged face before the normal forms (Lemma 14.9(b), proof of Lemma 14.23)

Each surviving dart of `W`, with the dart before it after the shaded doubled leaf, reads after the black leaf petal
with the marks stripped the legs that the corresponding entry of the merged face of the record before the normal
forms reads under the naming after the move (`SlAt.pre_pairs`): an entry away from the first is an old entry of `W`;
the first entry reads the old entry of the first dart, the graft at the hub and the old white corner of the hub.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem getElem_rotate_pred_sl {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) :
    (l.rotate (l.length - 1))[i]'(by simpa using hi) =
      if h0 : i = 0 then l[l.length - 1]'(by omega) else l[i - 1]'(by omega) := by
  rw [List.getElem_rotate]
  split_ifs with h0
  · subst h0
    congr 1
    simp only [zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · congr 1
    rw [show i + (l.length - 1) = (i - 1) + l.length by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem itemLegs_entry_sl {E : Type} [Fintype E] [DecidableEq E] (t : OState E) (u u' : E) :
    itemLegs (t.frame.dc.entry u u') = t.deco.fringeLegs (t.S.right u) ++ itemLegs (t.seg (t.S.right u')) := by
  show itemLegs ((t.deco.fringeLegs (t.S.right u)).map Sum.inl ++ t.seg (t.S.right u')) = _
  rw [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl]

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- The inputs of the grafts of the bigon of the case. -/
theorem slGraftIn (h : SlAt Kt K letters decs PM r d nm e st ds c y k) :
    SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl) := by
  have hd0 := h.dart
  subst hd0
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv h.applies
  obtain ⟨hb, hne⟩ := sl_e₁_facts h.den h.uinv h.applies he1
  have sh := h.slShape
  obtain ⟨hS, -⟩ := SLCase.Valid.base h.valid
  have hfr := SymPlGH.Paper.Section14Record.SLCase.Valid.fringes_eq h.valid
  have fresh := SymPlGH.Paper.Section14Record.SLCase.Valid.fresh h.valid
  have e₁ : k.S₀.bbJ k.pl = st.fringes (SymPlGH.Decision.Even.Open.facePerm st.S k.pl.e₁) := by
    show k.S₀.fringes (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁) = _; rw [hfr, hS]
  have e₂ : k.S₀.bbI k.pl = st.fringes k.pl.e₁ := by show k.S₀.fringes k.pl.e₁ = _; rw [hfr]
  have l₁ := fresh.len_px; have l₂ := fresh.len_py; have l₃ := fresh.len_Lx; have l₄ := fresh.len_Ly
  rw [e₂] at l₁ l₂
  rw [e₁, e₂] at l₃ l₄
  rw [e₁, e₂]
  exact sbGraftIn_of_denotes h.den h.uinv h.run he1 hb hne sh.hangFree sh.hangNormal l₁ l₂ l₃ l₄

/-- **The graft at the hub reads the legs of the library's graft at the hub**, on the program of the normal forms and
under the naming after the move. -/
theorem gh_legs (h : SlAt Kt K letters decs PM r d nm e st ds c y k) :
    readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        ((r.slGh d).ritems.map (r.slRR d)) = itemLegs (k.S₀.blGh k.pl Kt k.s).items := by
  have H := h.slGraftIn
  have hrun := h.run
  have hd0 := h.dart
  obtain ⟨-, hside⟩ := SLCase.Valid.hub_root h.valid h.den h.uinv (hd0 ▸ h.applies)
  rw [hd0] at hside
  unfold Record.slGh
  cases hs : k.s
  · rw [hs] at hside
    rw [if_neg (by rw [hside]; decide)]
    exact Record.sl_yg_legs hrun d H
  · rw [hs] at hside
    rw [if_pos hside]
    exact Record.sl_xg_legs hrun d H

/-- **The merged face after the black leaf petal, the marks stripped, entry by entry**: each surviving dart of `W`
with the dart before it after the move reads the legs that the corresponding entry of the merged face of the record
before the normal forms reads under the naming after the move. -/
theorem pre_pairs (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false)
    {w : D} {L : List D} {f : List ℕ × List (List RItem) × ℕ} {ds₀ : List D} {R₀ : List ℕ → ℂ}
    {rd₀ : List SymPlGH.Decision.Even.Open.Item} (hfm : f ∈ r.faces)
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀)
    (hrot : ∃ j, st.S.right y :: st.S.left y :: w :: L = ds₀.rotate j)
    (cyc : IsCycleList (SymPlGH.Decision.Even.Open.facePerm k.S₀.S)
      (k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L))
    (hrU : k.S₀.S.right (k.S₀.blU k.pl k.s) = st.S.right y) (hrR : k.S₀.blR k.pl k.s = st.S.left y) :
    List.Forall₂ (fun (uu : D × D) (E : List RItem) => ∀ z z' : k.Dart, (k.move₁.cut k.S₀.C).flag z = uu.1 →
        (k.move₁.cut k.S₀.C).flag z' = uu.2 →
        itemLegs ((k.next Kt).strip.deco.entry z z') =
          readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) E)
      ((w :: L).zip ((w :: L).rotate ((w :: L).length - 1))) (r.slMents₀ d) := by
  have hrun := h.run
  have hs := h.stageInv
  have hS₀ := h.slShape
  have hFS := slFaceShape_of_denotes h.den h.uinv hrun h.applies hf
  obtain ⟨hRRc, hFc⟩ := sb_RR_of_denotes (K := K) h.den
  have hdc : d < r.graph.count := h.applies.1
  have hFd : r.graph.F d < r.graph.count := hFc d hdc
  obtain ⟨hS, -, -, -, hU⟩ := SLCase.Valid.base h.valid
  have hk0 := SLCase.Valid.S₀_eq h.valid
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  obtain ⟨hLd, hWf, hD, hent, hDarts, hnd⟩ := h.W_endAt hfm hm hrot
  set rU := st.S.right y with hrUdef
  set rR := st.S.left y with hrRdef
  set M := w :: L with hM
  set n := M.length with hn
  have hn0 : 0 < n := by simp [hn, hM]
  set M' := M ++ [rU, rR] with hM'
  have hM'l : M'.length = n + 2 := by simp [hM', hn]
  set nm' := slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  have hEn : r.slEn d = (endAt r.program (r.slW d) (r.graph.L d)).2.1 := rfl
  have hEl : (r.slEn d).length = n + 2 := by
    rw [hEn, ← hent.length_eq, List.length_zip, List.length_rotate, min_self]; exact hM'l
  have hent' := List.forall₂_iff_get.mp hent
  -- the cycle of `W` in the state
  have cycS : IsCycleList (SymPlGH.Decision.Even.Open.facePerm st.S) M' := by
    have := cyc.rotate 2
    rw [hrU, hrR, hS] at this
    simpa [hM', hM] using this
  have hpred := cycle_pairs_pred_sb cycS
  have hRy : r.graph.R d = (e rU).val := by rw [← h.dart]; exact (h.den.2.1.2.1 y).symm
  -- the corners of the bigon are `rU`, `rR`
  have hRe : (k.S₀.bbRe₁ k.pl = rU ∧ k.S₀.bbRe₂ k.pl = rR) ∨ (k.S₀.bbRe₁ k.pl = rR ∧ k.S₀.bbRe₂ k.pl = rU) := by
    cases hsk : k.s
    · have h₁ : k.S₀.bbRe₁ k.pl = rU := by
        rw [← hrU]; simp only [OState.blU, hsk, Bool.false_eq_true, ↓reduceIte]; rfl
      have h₂ : k.S₀.bbRe₂ k.pl = rR := by
        rw [← hrR]; simp only [OState.blR, hsk, Bool.false_eq_true, ↓reduceIte]
      exact .inl ⟨h₁, h₂⟩
    · have h₁ : k.S₀.bbRe₂ k.pl = rU := by
        rw [← hrU]; simp only [OState.blU, hsk, ↓reduceIte]; rfl
      have h₂ : k.S₀.bbRe₁ k.pl = rR := by
        rw [← hrR]; simp only [OState.blR, hsk, ↓reduceIte]
      exact .inr ⟨h₂, h₁⟩
  have hUR : rU ≠ rR := fun e₁ => (leaf_darts_distinct (st := st) h.move.1).2.2.2.1 e₁.symm
  have hH₁₂ : k.S₀.bbH₁ k.pl ≠ k.S₀.bbH₂ k.pl := by
    intro e₁
    have e₂ : k.S₀.bbRe₁ k.pl = k.S₀.bbRe₂ k.pl := by
      have := congrArg k.S₀.S.left e₁
      simpa [OState.bbH₁, OState.bbH₂] using this
    rcases hRe with ⟨a, b⟩ | ⟨a, b⟩
    · exact hUR (by rw [← a, ← b, e₂])
    · exact hUR (by rw [← a, ← b, e₂])
  -- the listing of `W` read by the record
  have hwhite : ∀ x ∈ ds₀, st.C.faceColour x = false := by
    obtain ⟨-, j₀, -, hds, -⟩ := hm
    obtain ⟨L₀, -, hmem, hwh⟩ := face_white_of_denotes h.den h.uinv hfm
    intro x hx
    rw [hds, List.mem_rotate] at hx
    exact hwh x ((hmem x).mpr (mem_face_of_dartsOf e hx))
  have hfW : r.slW d ∈ r.faces := by rw [hWf]; exact hfm
  have hmW : FaceMatch K r nm e st.frame.dc.entry st.ltr (r.slW d) ds₀ R₀ rd₀ := by rw [hWf]; exact hm
  have hEl' : (endAt r.program (r.slW d) (r.graph.L d)).2.1.length = n + 2 := hEl
  have hdart : ∀ i (hi : i < n + 2), (endAt r.program (r.slW d) (r.graph.L d)).1[i]'(by
      rw [hD]; simp [hM'l, hi]) = (e (M'[i]'(by rw [hM'l]; exact hi))).val := by
    intro i hi; simp only [hD, List.getElem_map]
  have avoid := fun i (hi : i < n + 2) =>
    sl_endAt_avoid h.den h.uinv hrun hs hS₀ hFS hdc hFd hRRc hfW hmW hwhite r.program (r.graph.L d)
      (i := i) (by rw [hEl']; exact hi)
  -- old items re-keyed read their old legs
  have hallE : ∀ i (hi : i < n + 2), ∀ it ∈ (r.slEn d)[i]'(by rw [hEl]; exact hi), it ∈ r.allItems := by
    intro i hi it hit
    exact mem_allItems_of_endAt hfW r.program _ (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hit⟩)
  have old : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) →
      (∀ n ∈ readingLegs r.program nm l, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) →
      readingLegs (r.slProgram d) nm' (l.map (r.slRR d)) = readingLegs r.program nm l := fun l hl hσ =>
    Record.sl_old_legs hrun d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy ⟨[], by simp⟩ l hl hσ
  have hneD : ∀ i (hi : i < n), (e (M'[i]'(by rw [hM'l]; omega))).val ≠ r.graph.R d ∧
      (e (M'[i]'(by rw [hM'l]; omega))).val ≠ r.graph.L d := by
    intro i hi
    have hmi : M'[i]'(by rw [hM'l]; omega) ∈ M := by
      simp only [hM', List.getElem_append_left (show i < M.length by omega)]; exact List.getElem_mem _
    refine ⟨fun e₁ => ?_, fun e₁ => ?_⟩
    · rw [hRy] at e₁
      have := e.injective (Fin.ext e₁)
      exact (List.nodup_append.mp hnd).2.2 _ hmi rU (by simp) this
    · rw [hLd] at e₁
      have := e.injective (Fin.ext e₁)
      exact (List.nodup_append.mp hnd).2.2 _ hmi rR (by simp) this
  have hlegsE : ∀ i (hi : i < n), readingLegs (r.slProgram d) nm' (((r.slEn d)[i]'(by rw [hEl]; omega)).map (r.slRR d)) =
      readingLegs r.program nm ((r.slEn d)[i]'(by rw [hEl]; omega)) := by
    intro i hi
    refine old _ (hallE i (by omega)) ?_
    have := (avoid i (by omega)).2
    rw [hdart i (by omega)] at this
    exact this (hneD i hi).1 (hneD i hi).2
  -- the entries of the state along the listing
  have hQ : ∀ i (hi : i < n), st.frame.dc.entry (M[i]'hi)
      (if i = 0 then rR else M[i - 1]'(by omega)) =
        (readingLegs r.program nm ((r.slEn d)[i]'(by rw [hEl]; omega))).map Sum.inl := by
    intro i hi
    have h1 : i < (M'.zip (M'.rotate (M'.length - 1))).length := by simp [hM'l]; omega
    have h2 : i < (r.slEn d).length := by rw [hEl]; omega
    have := hent'.2 i h1 h2
    simp only [List.get_eq_getElem, List.getElem_zip] at this
    rw [getElem_rotate_pred_sl M' i (by rw [hM'l]; omega)] at this
    have hMi : M'[i]'(by rw [hM'l]; omega) = M[i] := List.getElem_append_left _
    rw [hMi] at this
    split_ifs at this ⊢ with h0
    · subst h0
      have hlast : M'[M'.length - 1]'(by rw [hM'l]; omega) = rR := by simp [hM']
      rwa [hlast] at this
    · have hMi' : M'[i - 1]'(by rw [hM'l]; omega) = M[i - 1]'(by omega) := List.getElem_append_left _
      rw [hMi'] at this
      exact this
  -- the walk of the faces along the listing
  have hstep : ∀ i (hi : i < n + 1), SymPlGH.Decision.Even.Open.facePerm st.S (M'[i]'(by rw [hM'l]; omega)) =
      M'[i + 1]'(by rw [hM'l]; omega) := by
    intro i hi
    have h1 : i + 1 < (M'.zip (M'.rotate (M'.length - 1))).length := by simp [hM'l]; omega
    have hp := hpred _ (List.getElem_mem h1)
    simp only [List.getElem_zip] at hp
    rw [getElem_rotate_pred_sl M' (i + 1) (by rw [hM'l]; omega)] at hp
    simpa using hp
  have hR' : ∀ x, st.S.right x = st.S.left⁻¹ (SymPlGH.Decision.Even.Open.facePerm st.S x) := by
    intro x; show _ = st.S.left⁻¹ (st.S.left (st.S.right x)); simp
  have hMM : ∀ i (hi : i < n), M'[i]'(by rw [hM'l]; omega) = M[i]'hi := fun i hi => List.getElem_append_left _
  have hsegL : ∀ x, itemLegs (k.S₀.seg x) = itemLegs (st.seg x) := by
    intro x; rw [hk0]; exact itemLegs_liftSeg st c x
  -- the white corner of the hub
  obtain ⟨-, -, -, p3, -⟩ := sl_W_core h.den hrun hs hS hU (fun z => by
      rw [SymPlGH.Paper.Section14Record.SLCase.Valid.fringes_eq h.valid]) hsegL (fun p M₀ => by
      rw [hk0]; exact itemLegs_chain_withSeg st.deco c M₀ p) cyc hfm hm (by
      obtain ⟨j, hj⟩ := hrot; exact ⟨j, by rw [hrU, hrR]; exact hj⟩)
  rw [h.dart] at p3
  -- the entries of the merged reading before the normal forms
  have hmid : ∀ i (hi : 0 < i) (hin : i < n), (((r.slEn d).drop 1).dropLast.dropLast)[i - 1]'(by
      simp only [List.length_dropLast, List.length_drop, hEl]; omega) = (r.slEn d)[i]'(by rw [hEl]; omega) := by
    intro i hi hin
    simp only [List.getElem_dropLast, List.getElem_drop]
    congr 1; omega
  rw [List.forall₂_iff_get]
  refine ⟨by simp [Record.slMents₀, hEl, hn]; omega, fun i h1 h2 => ?_⟩
  have hi : i < n := by simpa using h1
  simp only [List.get_eq_getElem, List.getElem_zip]
  rw [getElem_rotate_pred_sl M i hi]
  intro z z' hz hz'
  rw [SymPlGH.Paper.Section14Record.SLCase.Valid.strip_entry_legs h.valid, hz, hz']
  have hment : (r.slMents₀ d)[i]'h2 = (if h0 : i = 0 then r.slE₁ d else
      (((r.slEn d).drop 1).dropLast.dropLast)[i - 1]'(by
        simp only [List.length_dropLast, List.length_drop, hEl]; omega)).map (r.slRR d) := by
    cases i with
    | zero => simp [Record.slMents₀]
    | succ j => simp [Record.slMents₀]
  rw [hment]
  split_ifs with h0
  · -- the first entry: the old entry, the graft at the hub, the white corner of the hub
    subst h0
    have hlastM : st.S.right (M[n - 1]'(by omega)) = k.S₀.blH k.pl k.s := by
      have h₁ := hstep (n - 1) (by omega)
      rw [hMM (n - 1) (by omega)] at h₁
      have h₂ : M'[n - 1 + 1]'(by rw [hM'l]; omega) = rU := by
        simp [hM', show n - 1 + 1 = M.length by omega]
      rw [h₂] at h₁
      rw [hR', h₁]
      show _ = k.S₀.S.left⁻¹ (k.S₀.S.right (k.S₀.blU k.pl k.s))
      rw [hrU, hS]
    rw [hlastM, bbSeg_blH k.S₀ k.pl k.s hH₁₂, SymPlGH.Decision.Even.Open.itemLegs_append,
      SymPlGH.Decision.Even.Open.itemLegs_append, hsegL, hsegL]
    have hE₁ : r.slE₁ d = (r.slEn d)[0]'(by rw [hEl]; omega) ++ (r.slGh d).ritems ++ r.slSegR d := by
      unfold Record.slE₁
      rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hEl]; omega)]
      rfl
    rw [hE₁, List.map_append, List.map_append, readingLegs_append, readingLegs_append, hlegsE 0 hn0, h.gh_legs]
    have hq0 := congrArg itemLegs (hQ 0 hn0)
    simp only [↓reduceIte, itemLegs_map_inl] at hq0
    rw [← hq0, itemLegs_entry_sl]
    -- the white corner of the hub
    have hseg : readingLegs (r.slProgram d) nm' ((r.slSegR d).map (r.slRR d)) =
        itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) := by
      rw [← p3]
      refine old _ ?_ ?_
      · intro it hit
        have hin : n < (r.slEn d).length := by rw [hEl]; omega
        have hgd : (r.slEn d).getD ((r.slEn d).length - 2) [] = (r.slEn d)[n]'hin := by
          rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
        unfold Record.slSegR at hit
        rw [hgd] at hit
        exact hallE n (by omega) it (List.mem_of_mem_drop hit)
      · have ha := (avoid n (by omega)).1
        rw [hdart n (by omega)] at ha
        have hMn : M'[n]'(by rw [hM'l]; omega) = rU := by simp [hM', hn]
        have hRd : r.graph.R (e rU).val = d := by
          have h₁ := (h.den.2.1.2.1 rU).symm
          show r.graph.right.getD (e rU).val 0 = d
          rw [h₁]
          show (e (st.S.right (st.S.right y))).val = d
          rw [hpair, h.dart]
        have hgd : (r.slEn d).getD ((r.slEn d).length - 2) [] = (r.slEn d)[n]'(by rw [hEl]; omega) := by
          rw [List.getD_eq_getElem _ _ (by omega)]; congr 1; omega
        intro m hm'
        refine ha m ?_
        simp only [hMn, hRd]
        unfold Record.slSegR Record.slBs at hm'
        rw [hgd] at hm'
        exact hm'
    rw [hseg]
    simp only [hrR, hS, List.append_assoc, hsegL]
  · -- a middle entry: an old entry of `W`
    have hi1 : 0 < i := Nat.pos_of_ne_zero h0
    rw [hmid i hi1 hi, hlegsE i hi]
    have hRne : st.S.right (M[i - 1]'(by omega)) ≠ k.S₀.bbH₁ k.pl ∧
        st.S.right (M[i - 1]'(by omega)) ≠ k.S₀.bbH₂ k.pl := by
      have h₁ : SymPlGH.Decision.Even.Open.facePerm st.S (M[i - 1]'(by omega)) = M[i]'hi := by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have := hstep j (by omega)
        rw [hMM j (by omega)] at this
        simpa [Nat.add_sub_cancel, hMM (j + 1) hi] using this
      have hmi : M[i]'hi ∈ M := List.getElem_mem _
      have hnot : ∀ x, x = rU ∨ x = rR → M[i]'hi ≠ x := by
        rintro x (rfl | rfl) e₁
        · exact (List.nodup_append.mp hnd).2.2 _ hmi rU (by simp) e₁
        · exact (List.nodup_append.mp hnd).2.2 _ hmi rR (by simp) e₁
      have hH : ∀ x, k.S₀.S.left⁻¹ x = st.S.left⁻¹ x := fun x => by rw [hS]
      refine ⟨fun e₁ => ?_, fun e₁ => ?_⟩
      · rw [hR', h₁] at e₁
        have e₂ : M[i]'hi = k.S₀.bbRe₁ k.pl := by
          have := congrArg st.S.left e₁
          simpa [OState.bbH₁, hH] using this
        rcases hRe with ⟨a, -⟩ | ⟨a, -⟩
        · exact hnot rU (.inl rfl) (e₂.trans a)
        · exact hnot rR (.inr rfl) (e₂.trans a)
      · rw [hR', h₁] at e₁
        have e₂ : M[i]'hi = k.S₀.bbRe₂ k.pl := by
          have := congrArg st.S.left e₁
          simpa [OState.bbH₂, hH] using this
        rcases hRe with ⟨-, b⟩ | ⟨-, b⟩
        · exact hnot rR (.inr rfl) (e₂.trans b)
        · exact hnot rU (.inl rfl) (e₂.trans b)
    rw [bbSeg_off' k.S₀ k.pl hRne.1 hRne.2, hsegL]
    have hqi := congrArg itemLegs (hQ i hi)
    simp only [h0, ↓reduceIte, itemLegs_map_inl] at hqi
    rw [← hqi, itemLegs_entry_sl]

end SlAt

end SymPlGH.Paper.Section14Record
