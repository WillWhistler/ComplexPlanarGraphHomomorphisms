module

public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensNf
public import SymPlGH.Paper.Section14RecordProgramOpsM2Cups

/-!
# The numbers written by the contraction with its cups (proof of Lemma 14.23)

On a record of numbers at most `Y`, with `T` nodes of trees and a program of at most `Lr` nodes, the contraction with
its cups (`m2Core`) writes a record of numbers at most `m2CoreBound`, when the new trees have at most `Tn` nodes, its
lists of items at most `Ib` items and the letter of the moved interval is at most `Pb` (`m2Core_allLe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The bound of the numbers after the contraction with its cups.** -/
def m2CoreBound (Y T Lr Tn Ib Pb : ℕ) : ℕ :=
  10 * Y + 2 * m2Q₁ Y T + 2 * m2NP Y T Lr + 5 * Tn + Ib + Pb + (9 * T + 5) * 2 ^ m2Lf T Lr + 100 * T + 200

theorem rankBelow_le (keep : ℕ → Bool) (i : ℕ) : rankBelow keep i ≤ i := by
  unfold rankBelow
  have := List.length_filter_le keep (List.range i)
  simpa using this

/-- The contraction with its cups, its fields named. -/
theorem m2Core_eq (r : Record) (d : ℕ) : m2Core r d = some
    { graph := r.graph.m2Code (r.m2z d)
      vertexTrees := (rankBelow (r.graph.m2Keep (r.m2z d)) (r.m2Ra d), (r.m2Nf d).1) ::
        (r.vertexTrees.filter fun v => !(r.atVertex v.1 (r.graph.R (r.m2z d)) || v.1 == r.m2z d ||
          r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))))).map fun v => (rankBelow (r.graph.m2Keep (r.m2z d)) v.1, v.2)
      stretches := ((List.range r.graph.count).filter fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i).map
        fun i => (rankBelow (r.graph.m2Keep (r.m2z d)) i,
          r.stretchOf i ++ if i = r.graph.R (r.m2Ra d) then r.m2Fz d else [])
      faces := r.faces.map (m2FaceOf r d)
      program := (r.m2Nf d).2.1.1
      exprs := r.exprs ++ cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length ++
        cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d) (r.exprs.length + (r.m2Pn d).length)
      forms := if r.m2Pn d = [] then r.forms else
        r.forms.filter (fun fm => fm.node ≠ (r.m2CupFace d).2.2) ++
          [⟨cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length, (r.m2Form d).right, (r.m2Form d).left,
            cupChainTop (r.m2Pn d) (r.m2Form d).map (r.exprs.length + (r.m2Pn d).length)⟩]
      q := r.q } := rfl

theorem m2FaceOf_items (r : Record) (d : ℕ) (f : M2Face) :
    (m2FaceOf r d f).2.1 = (f.1.filter (r.graph.m2Keep (r.m2z d))).map (M2.m2ItemsOf r d f) := rfl

namespace Record.Old

variable {Y : ℕ} {r : Record} (h : r.Old Y) {T Lr : ℕ} (hT : r.treeNodes ≤ T) (hLr : r.program.length ≤ Lr)
include h hT hLr

/-- **The items after the contraction**: keys and nodes below the bounds of the normal form. -/
theorem m2Items_bounds (d : ℕ) (f : M2Face) (hf : f ∈ r.faces) (i : ℕ) :
    ∀ it ∈ M2.m2ItemsOf r d f i, it.key ≤ 2 * Y + 2 + m2NP Y T Lr + 2 ^ m2Lf T Lr ∧
      it.node ≤ Y + m2Q₁ Y T + m2NP Y T Lr + 2 ^ m2Lf T Lr := by
  have hB := h.keyBound_le
  obtain ⟨-, hy, -⟩ := h.m2Wy_bounds hT d
  obtain ⟨-, hst, -, -⟩ := h.m2Nf_bounds hT hLr d
  generalize 2 ^ m2Lf T Lr = E at hst ⊢
  have hold : ∀ j, ∀ it ∈ (faceItems f j).map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)),
      it.key ≤ 2 * Y + 1 ∧ it.node ≤ Y := by
    intro j it hit
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.1 hit
    have hi : it₀.key ≤ Y ∧ it₀.node ≤ Y := by
      unfold faceItems at hit₀
      rw [List.getD_eq_getElem?_getD] at hit₀
      rcases e : f.2.1[f.1.idxOf j]? with _ | l
      · rw [e] at hit₀; simp at hit₀
      · rw [e, Option.getD_some] at hit₀
        exact ((h.face f hf).2.2.2.1 l (List.mem_of_getElem? e)).2 it₀ hit₀
    unfold relabel
    split_ifs
    · exact ⟨by simp only; omega, by simp only; omega⟩
    · exact ⟨by omega, hi.2⟩
  intro it hit
  unfold M2.m2ItemsOf at hit
  rcases fuseSteps_mem _ _ it hit with hit | ⟨x, hx, hk, hn⟩
  · rcases m2Entry_mem _ _ _ _ _ _ _ _ _ i it hit with hit | hit | hit | hit | ⟨hk, hn⟩
    · have := hold i it hit; constructor <;> omega
    · have := hold _ it hit; constructor <;> omega
    · have := hold _ it hit; constructor <;> omega
    · obtain ⟨g, hg, hit'⟩ := List.mem_flatMap.1 hit
      have := ritems_payload g.2 (payload_of_code _ ((h.m2Interval_trees (r.m2z d)).2 g hg)) it hit'
      constructor <;> omega
    · rw [hk, hn]; constructor <;> omega
  · have hgen : ∀ st ∈ (r.m2Nf d).2.2, it.key ∈ st.fields.2 → it.node ∈ st.fields.2 →
        it.key ≤ 2 * Y + 2 + m2NP Y T Lr + E ∧ it.node ≤ Y + m2Q₁ Y T + m2NP Y T Lr + E := by
      intro st hs hk hn
      have a := hst st hs _ hk
      have b := hst st hs _ hn
      constructor <;> omega
    unfold Record.m2St m2Steps at hx
    split_ifs at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp only [NormStep.fields, List.mem_cons, List.not_mem_nil, or_false, Bool.toNat_false] at hk hn
        have : 2 * Y + 2 ≤ m2Q₁ Y T := by unfold m2Q₁; omega
        constructor <;> omega
      · exact hgen x hx hk hn
    · exact hgen x hx hk hn


omit hT hLr in
theorem Lpre_le (i : ℕ) (hi : i ≤ Y) : r.graph.Lpre i ≤ Y := by
  unfold DartCode.Lpre
  rcases e : (List.range r.graph.count).find? (fun j => decide (r.graph.L j = i)) with _ | j
  · simpa using hi
  · simp only [Option.getD_some]
    have := List.mem_range.1 (List.mem_of_find?_eq_some e)
    have := h.count; omega

omit hT hLr in
theorem m2Ra_le (d : ℕ) : r.m2Ra d ≤ Y := h.Lpre_le _ (h.R_le _)

omit hT hLr in
theorem cupFace_le (d : ℕ) : (r.m2CupFace d).2.2 ≤ Y := by
  unfold Record.m2CupFace
  rcases e : r.faces.find? (fun f => decide (r.m2Ra d ∈ f.1)) with _ | f
  · simp only [e, Option.getD_none]; omega
  · simp only [e, Option.getD_some]
    exact (h.face f (List.mem_of_find?_eq_some e)).2.2.2.2

omit hT hLr in
theorem m2Form_le (d : ℕ) : (r.m2Form d).node ≤ Y ∧ (∀ N ∈ (r.m2Form d).right, N ≤ Y) ∧
    (∀ N ∈ (r.m2Form d).left, N ≤ Y) ∧ (r.m2Form d).map ≤ Y := by
  have hc := h.cupFace_le d
  unfold Record.m2Form
  rcases e : r.forms.find? (fun fm => fm.node == (r.m2CupFace d).2.2) with _ | fm
  · simp only [e, Option.getD_none]
    exact ⟨hc, by simp, by simp, hc⟩
  · simp only [e, Option.getD_some]
    exact bvform_of_allLe (h.form fm (List.mem_of_find?_eq_some e))

omit hT hLr in
theorem m2Code_allLe (z : ℕ) (hY : 1 ≤ Y) : AllLe Y (r.graph.m2Code z).code := by
  simp only [DartCode.code, DartCode.m2Code, DartCode.restrict, allLe_pairCode, allLe_natCode]
  have hk : ((List.range r.graph.count).filter (r.graph.m2Keep z)).length ≤ Y :=
    (List.length_filter_le _ _).trans (by simpa using h.count)
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [allLe_listCode_nat]
    refine ⟨by simpa using hk, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    refine (rankBelow_le _ _).trans ?_
    unfold DartCode.m2Left; split_ifs <;> exact h.L_le _
  · rw [allLe_listCode_nat]
    refine ⟨by simpa using hk, fun x hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact (rankBelow_le _ _).trans (h.R_le _)
  · rw [allLe_listCode]
    exact ⟨by simpa using hk, fun b _ => allLe_boolCode hY b⟩
  · rw [allLe_listCode]
    exact ⟨by simpa using hk, fun b _ => allLe_boolCode hY b⟩
  · rw [allLe_listCode_nat]
    refine ⟨by simpa using hk, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact h.name_le i
    · exact h.name_le _

omit h hT hLr in
theorem word_le_of_length {ws : WordProgram} {L : ℕ} (hl : ws.length ≤ L) (p : ℕ) : (ws.word p).length ≤ 2 ^ L := by
  rw [SymPlGH.Record.Direct.CoreProg.word_length]
  exact (wordLens_le ws p).trans (Nat.pow_le_pow_right (by norm_num) hl)

/-- **The contraction with its cups writes numbers at most `m2CoreBound`.** -/
theorem m2Core_allLe (hY : 4 ≤ Y) (d : ℕ) {Tn Ib Pb : ℕ} {r' : Record} (hc : m2Core r d = some r')
    (hTn : r'.treeNodes ≤ Tn) (hIb : ∀ f ∈ r'.faces, ∀ l ∈ f.2.1, l.length ≤ Ib) (hPb : r.m2Pos d ≤ Pb) :
    AllLe (m2CoreBound Y T Lr Tn Ib Pb) r'.tokens := by
  rw [m2Core_eq, Option.some.injEq] at hc
  subst hc
  have hB := h.keyBound_le
  obtain ⟨hps, hpl⟩ := h.m2Pieces_bounds hT d
  obtain ⟨-, hy, -⟩ := h.m2Wy_bounds hT d
  obtain ⟨hnf, -, hprog, hplen⟩ := h.m2Nf_bounds hT hLr d
  have hpn : ∀ v ∈ r.m2Pn d, v ≤ 2 * Y + 18 * T + 7 := by
    intro v hv
    have := pieceNodes_le (P := Y) r.program _ hps v hv
    have := h.plen; omega
  have hpnl : (r.m2Pn d).length ≤ 9 * T + 3 := by
    unfold Record.m2Pn; rw [length_pieceNodes_counts]; exact hpl
  have hwl : ∀ p, ((r.m2Nf d).2.1.1.word p).length ≤ 2 ^ m2Lf T Lr := fun p => word_le_of_length hplen p
  have hFz := h.m2Interval_trees (r.m2z d)
  have hRa := h.m2Ra_le d
  have hcf := h.cupFace_le d
  obtain ⟨fn, fR, fL, fM⟩ := h.m2Form_le d
  have hQ : m2Q₁ Y T = 2 * Y + 18 * T + 10 := rfl
  have hX1 : 10 * Y + 2 * m2Q₁ Y T + 2 * m2NP Y T Lr + 5 * Tn + Ib + Pb + (9 * T + 5) * 2 ^ m2Lf T Lr + 100 * T + 200 =
    m2CoreBound Y T Lr Tn Ib Pb := rfl
  have hLf : m2Lf T Lr < 2 ^ m2Lf T Lr := Nat.lt_two_pow_self
  have hItemsAll := fun f hf => h.m2Items_bounds hT hLr d f hf
  generalize 2 ^ m2Lf T Lr = E at hwl hLf hX1 hItemsAll
  generalize m2CoreBound Y T Lr Tn Ib Pb = X at hX1 ⊢
  have hXa : 10 * Y + 2 * m2Q₁ Y T + 2 * m2NP Y T Lr + 5 * Tn + Ib + Pb + 5 * E + 100 * T + 200 ≤ X := by
    rw [← hX1]; nlinarith
  have hEp : Pb + (9 * T + 3) * E + 200 ≤ X := by rw [← hX1]; nlinarith
  rw [tokens_allLe_iff]
  dsimp only
  refine ⟨(h.m2Code_allLe _ (by omega)).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the vertex trees
    rw [allLe_listCode]
    refine ⟨?_, fun v hv => ?_⟩
    · have := List.length_filter_le (fun v : ℕ × RTree => !(r.atVertex v.1 (r.graph.R (r.m2z d)) ||
        v.1 == r.m2z d || r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))))) r.vertexTrees
      have := h.vlen
      simp only [List.length_cons, List.length_map]; omega
    · simp only [List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | ⟨v₀, hv₀, rfl⟩
      · simp only [allLe_pairCode, allLe_natCode]
        refine ⟨(rankBelow_le _ _).trans (by omega), ?_⟩
        have hn : (r.m2Nf d).1.nodes ≤ Tn := by
          refine le_trans ?_ hTn
          simp only [Record.treeNodes, List.map_cons, List.sum_cons]; omega
        exact (allLe_code_of_payload hnf).mono (by omega)
      · have hv₁ := h.vtree v₀ (List.mem_filter.1 hv₀).1
        simp only [allLe_pairCode, allLe_natCode]
        exact ⟨(rankBelow_le _ _).trans (by omega), hv₁.2.mono (by omega)⟩
  · -- the stretches
    rw [allLe_listCode]
    refine ⟨?_, fun s hs => ?_⟩
    · have hfl := List.length_filter_le (fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i)
        (List.range r.graph.count)
      have hcn := h.count
      simp only [List.length_map, List.length_range] at hfl ⊢; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
      have hic : i < r.graph.count := List.mem_range.1 (List.mem_filter.1 hi).1
      obtain ⟨hs1, hs2⟩ := h.stretchOf_old i
      have := h.count
      simp only [allLe_pairCode, allLe_natCode]
      refine ⟨(rankBelow_le _ _).trans (by omega), ?_⟩
      rw [allLe_listCode]
      refine ⟨?_, fun t ht => ?_⟩
      · simp only [List.length_append]
        split_ifs
        · unfold Record.m2Fz; omega
        · simp; omega
      · simp only [allLe_pairCode]
        refine ⟨allLe_boolCode (by omega) _, ?_⟩
        rcases List.mem_append.1 ht with ht | ht
        · exact (hs2 t ht).mono (by omega)
        · split_ifs at ht
          · exact (hFz.2 t ht).mono (by omega)
          · simp at ht
  · -- the faces
    rw [allLe_listCode]
    refine ⟨by have := h.flen; simp; omega, fun f' hf' => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    have hfo := h.face f hf
    have hItems := hItemsAll f hf
    have hIf := hIb _ (List.mem_map_of_mem hf)
    have hdl : (f.1.filter (r.graph.m2Keep (r.m2z d))).length ≤ Y := (List.length_filter_le _ _).trans hfo.1
    simp only [allLe_pairCode, allLe_natCode]
    refine ⟨?_, ?_, ?_⟩
    · show AllLe X (listCode natCode ((f.1.filter (r.graph.m2Keep (r.m2z d))).map _))
      rw [allLe_listCode_nat]
      refine ⟨by simp; omega, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (rankBelow_le _ _).trans (by have := hfo.2.1 i (List.mem_filter.1 hi).1; omega)
    · rw [m2FaceOf_items, allLe_listCode]
      refine ⟨by simp; omega, fun l hl => ?_⟩
      have hll := hIf l (by rw [m2FaceOf_items]; exact hl)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
      rw [allLe_listCode]
      refine ⟨by omega, fun it hit => ?_⟩
      obtain ⟨k1, k2⟩ := hItems i it hit
      exact ritem_allLe (by omega) it (by omega) (by omega)
    · show (if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2) ≤ X
      have := hfo.2.2.2.2
      have := h.elen
      unfold cupChainTop
      split_ifs <;> omega
  · -- the program
    rw [allLe_listCode]
    exact ⟨by omega, fun w hw => (hprog w hw).mono (by omega)⟩
  · -- the expressions
    rw [allLe_listCode]
    have hchain : ∀ (a n : ℕ), a ≤ Y + 18 * T + 6 → n ≤ Y + 9 * T + 3 →
        ∀ e ∈ cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) a (r.m2Pos d) n, AllLe X e.code := by
      intro a n ha hn e he
      rw [cupChain_eq] at he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      have hj' : j < (r.m2Pn d).length := List.mem_range.1 hj
      have hp : (r.m2Pn d).getD j 0 ≤ 2 * Y + 18 * T + 7 := by
        rw [List.getD_eq_getElem _ _ hj']; exact hpn _ (List.getElem_mem _)
      have hsum : (((r.m2Pn d).take j).map fun p => ((r.m2Nf d).2.1.1.word p).length).sum ≤ (9 * T + 3) * E := by
        calc _ ≤ (((r.m2Pn d).take j).map fun _ => E).sum := List.sum_le_sum fun p _ => hwl p
          _ = ((r.m2Pn d).take j).length * E := by simp
          _ ≤ (9 * T + 3) * E := Nat.mul_le_mul_right _ (by simp; omega)
      refine (enode_allLe (X := X - 15) (by omega) _ ?_ (by simp [ENode.fields]) rfl rfl rfl
        (by simp [ENode.fields])).mono (by omega)
      simp only [ENode.fields, allLe_cons, allLe_nil, and_true]
      refine ⟨by omega, by split_ifs <;> omega, by omega⟩
    refine ⟨by simp only [List.length_append, length_cupChain_counts]; have := h.elen; omega, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact (h.expr e he).mono (by omega)
      · exact hchain _ _ (by omega) (by have := h.elen; omega) e he
    · exact hchain _ _ (by omega) (by have := h.elen; omega) e he
  · -- the forms
    rw [allLe_listCode]
    split_ifs
    · exact ⟨by have := h.blen; omega, fun fm hfm => (h.form fm hfm).mono (by omega)⟩
    · have hbl := h.blen
      have hfl := List.length_filter_le (fun fm : BVForm => decide (fm.node ≠ (r.m2CupFace d).2.2)) r.forms
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun fm hfm => ?_⟩
      rcases List.mem_append.1 hfm with hfm | hfm
      · exact (h.form fm (List.mem_filter.1 hfm).1).mono (by omega)
      · simp only [List.mem_singleton] at hfm
        subst hfm
        have := h.elen
        exact bvform_allLe (by omega) _ (by simp only [cupChainTop]; split_ifs <;> omega)
          (fun N hN => by have := fR N hN; omega) (fun N hN => by have := fL N hN; omega)
          (by simp only [cupChainTop]; split_ifs <;> omega)
  · show r.q ≤ X
    have := h.q; omega

end Record.Old

end SymPlGH.Paper.Section14Record
