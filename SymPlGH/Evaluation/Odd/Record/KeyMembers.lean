module

public import SymPlGH.Evaluation.Odd.Record.KeyTests

/-!
# The keys of all members of a family at a node

Lemmas 15.17 and 15.24 (a juxtaposition reads its second factor at
the member reached at the right end of the first), Lemma 15.24.

At a join read at the member `i`, the right child is read at the member `j` reached at the right end of the left
child, while the schemes of the node split the keys of `i`. The keys of a node are therefore the keys of every member,
block after block in a numbering `ι ≃ Fin M` of the members (`allKeysOf`), and the schemes of a join are those of one
member shifted into each block (`allSchOf`): the codes of a member have the same number `codeCount n` at every member,
and all terms of the schemes index codes below it (`schOf_lt`), so `SchemeSplits` holds block by block
(`allKeys_schemeSplits`). The test keys of a node read at the member `i` are the test codes shifted into the block of
`i` (`testsAt`, `allKeys_tests_complete`, `allKeys_tests_sound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

namespace VerificationData
open VerShared (idxTest length_word_node mem_testCodesOf)
open VerShared (opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The number of codes and the range of the schemes -/

variable (V) in
/-- **The number of codes of a node of `n` positions.** -/
def codeCount (n : ℕ) : ℕ := 1 + (lineR R).prod + (V.testR n).prod + (V.tlR n).prod + (V.rmR n).prod

/-- The key list of a tree has `codeCount` entries for the length of its word. -/
theorem length_keysOf_codeCount (t : ITree V.pieces) : (V.keysOf t).length = V.codeCount t.word.length :=
  length_keysOf t

/-- The index of a line pair is below the code count. -/
theorem idxLine_lt {s s' : ℕ} (hs : s < Fintype.card R.Reg) (hs' : s' < Fintype.card R.Reg) (n : ℕ) :
    idxLine R s s' < V.codeCount n := by
  have := boxIdx_lt (lineR R) [s, s'] ⟨hs, hs', trivial⟩
  unfold idxLine codeCount
  omega

/-- The index of a tail with indices in their box is below the code count. -/
theorem idxTL_lt {n : ℕ} {S : Sel3} {o a m : ℕ} (hin : InBox (V.tlR n) [S.p₁, S.p₂, S.p₃, S.k, o, a, m]) :
    V.idxTL n S o a m < V.codeCount n := by
  have := boxIdx_lt _ _ hin
  unfold idxTL codeCount
  omega

/-- The index of a removal with indices in their box is below the code count. -/
theorem idxRM_lt {n g b : ℕ} {S : Sel3} {w a mi mo : ℕ}
    (hin : InBox (V.rmR n) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a, mi, mo]) :
    V.idxRM n g b S w a mi mo < V.codeCount n := by
  have := boxIdx_lt _ _ hin
  unfold idxRM codeCount
  omega

/-- The index of a test with indices in their box is below the code count. -/
theorem idxTest_lt {n p₁ p₂ p₃ o a : ℕ} (hin : InBox (V.testR n) [p₁, p₂, p₃, o, a]) :
    V.idxTest n p₁ p₂ p₃ o a < V.codeCount n := by
  have := boxIdx_lt _ _ hin
  unfold idxTest codeCount
  omega

/-- Every range term has the form `(i₁ m, s, s', i₂ m s s')` with `m < M` and `s, s'` regular indices. -/
theorem mem_rangeTerms {M : ℕ} {i₁ : ℕ → ℕ} {i₂ : ℕ → ℕ → ℕ → ℕ} {e : Term} (he : e ∈ rangeTerms R M i₁ i₂) :
    ∃ m < M, ∃ s < Fintype.card R.Reg, ∃ s' < Fintype.card R.Reg, e = (i₁ m, s, s', i₂ m s s') := by
  simp only [rangeTerms, List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨m, hm, s, hs, s', hs', rfl⟩ := he
  exact ⟨m, hm, s, hs, s', hs', rfl⟩

/-- The index `1 + u c + u'` of a pair of indices below `c` is below `1 + c c`. -/
theorem pairIdx_lt {c u u' : ℕ} (hu : u < c) (hu' : u' < c) : 1 + u * c + u' < 1 + c * c := by
  have h1 : (u + 1) * c ≤ c * c := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hu)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- The terms of a list index codes of the halves below their numbers of codes. -/
def TermsInRange (nl nr : ℕ) (terms : List Term) : Prop :=
  ∀ e ∈ terms, e.1 < V.codeCount nl ∧ e.2.2.2 < V.codeCount nr

/-- **All terms of the schemes of a join index codes of the halves below their numbers of codes.** -/
theorem schOf_lt (nl nr o : ℕ) : V.TermsInRange nl nr ((V.schOf nl nr).getD o []) := by
  have h := rel_getD_blocks (M := ℕ) (fun _ terms => V.TermsInRange nl nr terms) (lineR R) (V.testR (nl + nr))
    (V.tlR (nl + nr)) (V.rmR (nl + nr)) 0 (gramTerms R) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (lineTermsD R) (V.testTermsD nl nr) (V.tlTermsD nl nr) (V.rmTermsD nl nr) ?_ ?_ ?_ ?_ ?_ ?_ o
  · exact h
  · intro e he
    obtain ⟨m, hm, s, hs, s', hs', rfl⟩ := mem_rangeTerms he
    exact ⟨by unfold codeCount; omega, idxLine_lt hs hs' nr⟩
  · intro xs hxs e he
    match xs, hxs with
    | [s, s'], ⟨h1, h2, _⟩ =>
      obtain ⟨m, hm, u, hu, u', hu', rfl⟩ := mem_rangeTerms he
      exact ⟨idxLine_lt h1 h2 nl, idxLine_lt hu hu' nr⟩
  · intro xs hxs e he
    match xs, hxs with
    | [p₁, p₂, p₃, o, a], ⟨_, _, _, ho, ha, _⟩ =>
      simp only [testTermsD, List.getD_cons_zero, List.getD_cons_succ] at he
      split_ifs at he with hv
      · obtain ⟨i, hi, u, hu, u', hu', rfl⟩ := mem_rangeTerms he
        have hS' : (Sel3.mk 3 p₁ p₂ p₃).Canon (nl + nr) := canon_sel3_three hv
        have hbL := canon_inBox (Sel3.canon_splitL (nl := nl) hS')
        have hbR := canon_inBox (Sel3.canon_splitR (nl := nl) (nr := nr) hS')
        have hW : 0 < V.winBound := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hi; omega
        have hq : i / V.winBound < Fintype.card R.Reg := (Nat.div_lt_iff_lt_mul hW).mpr hi
        have h0 := winSize_le_winBound (V := V) ⟨a, ha⟩ (k := 0) (by omega)
        have hc : i / V.winBound * Fintype.card R.Reg + i / V.winBound < V.winSize 0 ⟨a, ha⟩ := by
          simp only [winSize, pow_zero, mul_one]
          nlinarith
        have hg : 1 + u * Fintype.card R.Reg + u' < 1 + Fintype.card R.Reg * Fintype.card R.Reg := pairIdx_lt hu hu'
        exact ⟨idxTL_lt ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, Nat.mod_lt i hW, trivial⟩,
          idxRM_lt ⟨hbR.1, hbR.2.1, hbR.2.2.1, hg, by omega, hbR.2.2.2, by omega, ha, Nat.mod_lt i hW,
            lt_of_lt_of_le hc h0, trivial⟩⟩
      · exact absurd he List.not_mem_nil
  · intro xs hxs e he
    match xs, hxs with
    | [p₁, p₂, p₃, k, o, a, m], ⟨_, _, _, _, ho, ha, hm, _⟩ =>
      simp only [tlTermsD, selD, List.getD_cons_zero, List.getD_cons_succ] at he
      split_ifs at he with hv
      · obtain ⟨m', hm', u, hu, u', hu', rfl⟩ := mem_rangeTerms he
        have hbL := canon_inBox (Sel3.canon_splitL (nl := nl) hv)
        have hbR := canon_inBox (Sel3.canon_splitR (nl := nl) (nr := nr) hv)
        have hk3 := Sel3.canon_k_le hv
        have hg : 1 + u * Fintype.card R.Reg + u' < 1 + Fintype.card R.Reg * Fintype.card R.Reg := pairIdx_lt hu hu'
        exact ⟨idxTL_lt ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, hm', trivial⟩,
          idxRM_lt ⟨hbR.1, hbR.2.1, hbR.2.2.1, hg, by omega, hbR.2.2.2, by simp only at hk3 ⊢; omega, ha, hm', hm,
            trivial⟩⟩
      · exact absurd he List.not_mem_nil
  · intro xs hxs e he
    match xs, hxs with
    | [p₁, p₂, p₃, g, b, k, w, a, mi, mo], ⟨_, _, _, hg, hb, _, hw, ha, hmi, hmo, _⟩ =>
      simp only [rmTermsD, selD, List.getD_cons_zero, List.getD_cons_succ] at he
      split_ifs at he with hv
      · obtain ⟨m', hm', u, hu, u', hu', rfl⟩ := mem_rangeTerms he
        have hbL := canon_inBox (Sel3.canon_splitL (nl := nl) hv.1)
        have hbR := canon_inBox (Sel3.canon_splitR (nl := nl) (nr := nr) hv.1)
        have hkk := Sel3.kL_add_kR (nl := nl) hv.1
        have hk' : (Sel3.mk k p₁ p₂ p₃).k = k := rfl
        have hg' : 1 + u * Fintype.card R.Reg + u' < 1 + Fintype.card R.Reg * Fintype.card R.Reg :=
          pairIdx_lt hu hu'
        exact ⟨idxRM_lt ⟨hbL.1, hbL.2.1, hbL.2.2.1, hg, by omega, hbL.2.2.2, by omega, ha, hmi, hm', trivial⟩,
          idxRM_lt ⟨hbR.1, hbR.2.1, hbR.2.2.1, hg', hb, hbR.2.2.2, hw, ha, hm', hmo, trivial⟩⟩
      · exact absurd he List.not_mem_nil
  · intro e he
    exact absurd he List.not_mem_nil

/-! ## The keys of all members -/

section Members

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)

/-- **The shift of a term** into the blocks of a member: `a` added to the code of the first half, `b` to that of the
second. -/
def shiftTerm (a b : ℕ) (e : Term) : Term := (a + e.1, e.2.1, e.2.2.1, b + e.2.2.2)

variable (V) in
/-- **The keys of every member at a node**, block after block in the numbering of the members. -/
def allKeysOf (t : ITree V.pieces) :
    List (Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K) :=
  (List.range M).flatMap fun m =>
    if h : m < M then (V.memberOf Fam (eι.symm ⟨m, h⟩)).keysOf t else List.replicate (V.codeCount t.word.length) 0

variable (V) in
/-- **The schemes of a join for every member**: those of one member shifted into each block. -/
def allSchOf (M nl nr : ℕ) : List (List Term) :=
  (List.range M).flatMap fun m => (V.schOf nl nr).map fun terms =>
    terms.map (shiftTerm (m * V.codeCount nl) (m * V.codeCount nr))

/-- The code count of a member of the family is the code count of the datum. -/
theorem codeCount_memberOf (i : Fam.ι) (n : ℕ) : (V.memberOf Fam i).codeCount n = V.codeCount n := rfl

/-- The schemes of a member of the family are the schemes of the datum. -/
theorem schOf_memberOf (i : Fam.ι) (nl nr : ℕ) : (V.memberOf Fam i).schOf nl nr = V.schOf nl nr := rfl

/-- The test codes of a member of the family are the test codes of the datum. -/
theorem testCodesOf_memberOf (i : Fam.ι) (ws cs : List ℕ) :
    (V.memberOf Fam i).testCodesOf ws cs = V.testCodesOf ws cs := rfl

/-- The key list of a tree at a member has `codeCount` entries. -/
theorem length_memberKeys (i : Fam.ι) (t : ITree V.pieces) :
    ((V.memberOf Fam i).keysOf t).length = V.codeCount t.word.length :=
  (length_keysOf (V := V.memberOf Fam i) t).trans (codeCount_memberOf Fam i _)

/-- The key list of a tree at all `M` members has `M` times `codeCount` entries. -/
theorem length_allKeysOf (t : ITree V.pieces) : (V.allKeysOf Fam eι t).length = M * V.codeCount t.word.length := by
  unfold allKeysOf
  rw [length_flatMap_range_const _ _ (fun m => by
    split_ifs
    · exact length_memberKeys Fam _ t
    · exact List.length_replicate)]

/-- The scheme list of a node has `codeCount` entries for the combined length. -/
theorem length_schOf (nl nr : ℕ) : (V.schOf nl nr).length = V.codeCount (nl + nr) := by
  simp only [schOf, List.length_append, List.length_singleton, length_boxList, codeCount]

/-- The scheme list at all `M` members has `M` times `codeCount` entries. -/
theorem length_allSchOf (M nl nr : ℕ) : (V.allSchOf M nl nr).length = M * V.codeCount (nl + nr) := by
  unfold allSchOf
  rw [length_flatMap_range_const _ _ (fun m => by rw [List.length_map, length_schOf])]

/-- The key of all members at the block of member `i` and offset `c` is the key `c` of member `i`. -/
theorem allKeysOf_getD (t : ITree V.pieces) (i : Fam.ι) {c : ℕ} (hc : c < V.codeCount t.word.length) :
    (V.allKeysOf Fam eι t).getD ((eι i).val * V.codeCount t.word.length + c) 0 =
      ((V.memberOf Fam i).keysOf t).getD c 0 := by
  unfold allKeysOf
  rw [getD_flatMap_range 0 _ _ (fun m => by
    split_ifs
    · exact length_memberKeys Fam _ t
    · exact List.length_replicate) M _ _ (eι i).isLt hc, dite_eq_left (eι i).isLt]
  rw [show (⟨(eι i).val, (eι i).isLt⟩ : Fin M) = eι i from Fin.eta _ _, Equiv.symm_apply_apply]

/-- The code count is positive. -/
theorem codeCount_pos (n : ℕ) : 0 < V.codeCount n := by
  unfold codeCount
  omega

/-- **The schemes of all members split the keys of all members at every join** (Section 15), block by block. -/
theorem allKeys_schemeSplits (l r : ITree V.pieces) :
    V.SchemeSplits l.word r.word (V.allKeysOf Fam eι (.node l r)) (V.allKeysOf Fam eι l) (V.allKeysOf Fam eι r)
      (V.allSchOf M l.word.length r.word.length) := by
  refine ⟨?_, fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  · have h := length_allKeysOf Fam eι (.node l r)
    rw [length_word_node] at h
    rw [length_allSchOf]
    exact h.symm
  · set N := V.codeCount (l.word.length + r.word.length) with hN
    have hNp : 0 < N := codeCount_pos _
    by_cases ho : o < M * N
    · have hm : o / N < M := (Nat.div_lt_iff_lt_mul hNp).mpr ho
      have hmod : o % N < N := Nat.mod_lt _ hNp
      set i := eι.symm ⟨o / N, hm⟩ with hi
      have hei : (eι i).val = o / N := by rw [hi, Equiv.apply_symm_apply]
      have hdec : o = (eι i).val * N + o % N := by rw [hei]; exact (Nat.div_add_mod' o N).symm
      have hNN : V.codeCount (ITree.node l r).word.length = N := by rw [length_word_node]
      have hkey : @List.getD (Matrix (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base))
          (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base)) L.K) (V.allKeysOf Fam eι (.node l r)) o 0 =
          ((V.memberOf Fam i).keysOf (.node l r)).getD (o % N) 0 := by
        have h := allKeysOf_getD Fam eι (.node l r) i (c := o % N) (by rw [hNN]; exact hmod)
        rw [hNN] at h
        conv_lhs => rw [hdec]
        exact h
      have hsch : (V.allSchOf M l.word.length r.word.length).getD o [] =
          ((V.schOf l.word.length r.word.length).getD (o % N) []).map
            (shiftTerm ((eι i).val * V.codeCount l.word.length) ((eι i).val * V.codeCount r.word.length)) := by
        conv_lhs => rw [hdec]
        unfold allSchOf
        rw [getD_flatMap_range [] N _ (fun m => by rw [List.length_map, length_schOf]) M _ _ (eι i).isLt hmod]
        exact List.getD_map _ [] (fun terms : List Term => terms.map
          (shiftTerm ((eι i).val * V.codeCount l.word.length) ((eι i).val * V.codeCount r.word.length)))
      have hcl := ((V.memberOf Fam i).keysOf_schemeSplits l r).2 (o % N) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
      rw [schOf_memberOf] at hcl
      have hr := schOf_lt (V := V) l.word.length r.word.length (o % N)
      rw [hkey]
      refine hcl.trans ?_
      rw [hsch, List.map_map]
      congr 1
      refine List.map_congr_left fun e he => ?_
      obtain ⟨h1, h2⟩ := hr e he
      simp only [Function.comp_apply, shiftTerm]
      rw [allKeysOf_getD Fam eι l i h1, allKeysOf_getD Fam eι r i h2]
    · have h1 : @List.getD (Matrix (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base))
          (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base)) L.K) (V.allKeysOf Fam eι (.node l r)) o 0 = 0 :=
        List.getD_eq_default _ _ (by
          have h := length_allKeysOf Fam eι (.node l r)
          rw [length_word_node, ← hN] at h
          exact (Nat.le_of_eq h).trans (by omega))
      have h2 : (V.allSchOf M l.word.length r.word.length).getD o [] = [] :=
        List.getD_eq_default _ _ (by rw [length_allSchOf, ← hN]; omega)
      rw [h1, h2]
      simp only [linePair_zero_key, List.map_nil, List.sum_nil]

/-! ## The test keys of a member -/

variable (V) in
/-- **The test keys of a node read at the member `i`**: its test codes in the block of `i`. -/
def testsAt (i : Fam.ι) (ws cs : List ℕ) : List ℕ :=
  (V.testCodesOf ws cs).map fun c => (eι i).val * V.codeCount ws.length + c

/-- Every test code of a tree is below the code count. -/
theorem testCodesOf_lt (t : ITree V.pieces) (cs : List ℕ) {c : ℕ} (hc : c ∈ V.testCodesOf (t.word.map Fin.val) cs) :
    c < V.codeCount t.word.length := by
  obtain ⟨p₁, p₂, p₃, o, a, ho, ha, h1, h2, h3, -, -, -, rfl⟩ := (mem_testCodesOf _ _ _).mp hc
  simp only [List.length_map] at h3 ⊢
  exact idxTest_lt ⟨by omega, by omega, by omega, ho, ha, trivial⟩

variable {C : Type}

/-- **Every class three-cycle state at the member `i` is the key of a test of `i`** (`hW1`). -/
theorem allKeys_tests_complete (t : ITree V.pieces) (i : Fam.ι) (cls : Fin t.word.length → C) (code : C → ℕ)
    (hcls : ∀ a b, cls a = cls b → t.word.get a = t.word.get b) (g : Perm (Fin t.word.length))
    (hg : g ∈ classThreeCycles cls) (S : (V.memberOf Fam i).NMor [] t.word)
    (hS : S.ω = opCoords (V := (V.memberOf Fam i).toShared) t.word ((V.memberOf Fam i).permOp t.word g)) :
    ∃ q ∈ V.testsAt Fam eι i (t.word.map Fin.val) (classCodes cls code),
      (V.memberOf Fam i).stateMat t.word S = (V.allKeysOf Fam eι t).getD q 0 := by
  obtain ⟨c, hc, hst⟩ := (V.memberOf Fam i).tests_complete t cls code hcls g hg S hS
  rw [testCodesOf_memberOf] at hc
  refine ⟨(eι i).val * V.codeCount (t.word.map Fin.val).length + c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  rw [hst, List.length_map, allKeysOf_getD Fam eι t i (testCodesOf_lt t _ hc)]

/-- **Every test of the member `i` is the key of a class three-cycle state at `i`** when the word is live at `i`
(`hW2`). -/
theorem allKeys_tests_sound (t : ITree V.pieces) (i : Fam.ι) (cls : Fin t.word.length → C) (code : C → ℕ)
    (hcode : Function.Injective code) (hcls : ∀ a b, cls a = cls b → t.word.get a = t.word.get b)
    (ht : (Fam.F i).LiveWord t.word) (q : ℕ)
    (hq : q ∈ V.testsAt Fam eι i (t.word.map Fin.val) (classCodes cls code)) :
    ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i).NMor [] t.word,
      S.ω = opCoords (V := (V.memberOf Fam i).toShared) t.word ((V.memberOf Fam i).permOp t.word g) ∧
        (V.memberOf Fam i).stateMat t.word S = (V.allKeysOf Fam eι t).getD q 0 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  obtain ⟨g, hg, S, hS, hst⟩ := (V.memberOf Fam i).tests_sound t cls code hcode hcls ht c
    (by rw [testCodesOf_memberOf]; exact hc)
  refine ⟨g, hg, S, hS, ?_⟩
  rw [hst, List.length_map, allKeysOf_getD Fam eι t i (testCodesOf_lt t _ hc)]

end Members

end VerificationData

end SymPlGH.Evaluation.Odd.Record
