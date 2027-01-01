module

public import SymPlGH.Evaluation.Odd.Record.KeyTestsAt
public import SymPlGH.Evaluation.Odd.Record.KeyMembers
public import SymPlGH.Evaluation.Odd.Record.CombStaticKeys

/-!
# The static keys of the combs over words at the members of a family

The proof of Lemma 15.24 (for each interval of a tree of intervals a basis of `D_I T_I` is kept),
Lemma 15.24 (the keys and the schemes of a join; a left-associated tree adds one letter on the right),
Lemma 15.17 (a juxtaposition reads its second factor at the member reached at the right end of the
first).

The keys of a node at a member have the same number `codeCount n` at every member and at every node of `n` positions
(`length_keysAt_codeCount`), and the terms of the schemes of a join index codes of its halves below these numbers
(`schOf_lt`, `schOf_terms_lt`). The keys of the comb of a word at the member `i` are the keys of its comb tree at `i`,
on the word (`combKeysAt`). At the join of a prefix reaching `j` from `i` with a letter, the schemes split the keys of
the join against those of the prefix at `i` and of the letter at `j` (`combKeysAt_schemeSplits`). On a word read at
`i` and reaching a member from it, for a class map refining the letters, the test codes index the keys of the class
three-cycle states, and the first key is the Gram key `1` (`combKeysAt_tests`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The number of codes and the range of the schemes -/

namespace PhaseAction

open VerificationData (Sel3 selD lineR idxLine gramTerms lineTermsD mem_rangeTerms canon_inBox canon_sel3_three
  rel_getD_blocks)

variable {V : VerShared R laws} (A : PhaseAction V)

/-- **The number of codes of a node of `n` positions** at every member: the Gram key, the `R`-line matrix units, the
three-cycle tests, the carried three-cycle states and the routings. -/
def codeCount (n : ℕ) : ℕ := 1 + (lineR R).prod + (V.testR n).prod + (A.tlR n).prod + (A.rmR n).prod

/-- The terms of a list index codes of the halves below their numbers of codes. -/
def TermsInRange (nl nr : ℕ) (terms : List Term) : Prop :=
  ∀ e ∈ terms, e.1 < A.codeCount nl ∧ e.2.2.2 < A.codeCount nr

variable {A}

/-- The code count is positive. -/
theorem codeCount_pos (n : ℕ) : 0 < A.codeCount n := by
  unfold codeCount
  omega

/-- **The keys of a word of `n` positions number `O((n + 1)³)`.** -/
theorem codeCount_le (n : ℕ) :
    A.codeCount n ≤ (1 + Fintype.card R.Reg * Fintype.card R.Reg + (2 * V.pieces + 8 * V.pieces * A.winBound +
      32 * (1 + Fintype.card R.Reg * Fintype.card R.Reg) * V.pieces * A.winBound * A.winBound)) * (n + 1) ^ 3 := by
  have hX : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have e : A.codeCount n = 1 + Fintype.card R.Reg * Fintype.card R.Reg + (2 * V.pieces + 8 * V.pieces * A.winBound +
      32 * (1 + Fintype.card R.Reg * Fintype.card R.Reg) * V.pieces * A.winBound * A.winBound) * (n + 1) ^ 3 := by
    simp only [codeCount, lineR, VerShared.testR, tlR, rmR, List.prod_cons, List.prod_nil]
    ring
  rw [e]
  have h1 : 1 + Fintype.card R.Reg * Fintype.card R.Reg ≤
      (1 + Fintype.card R.Reg * Fintype.card R.Reg) * (n + 1) ^ 3 := Nat.le_mul_of_pos_right _ hX
  nlinarith [h1]

/-- The line index is in range. -/
theorem idxLine_lt {s s' : ℕ} (hs : s < Fintype.card R.Reg) (hs' : s' < Fintype.card R.Reg) (n : ℕ) :
    idxLine R s s' < A.codeCount n := by
  have := boxIdx_lt (lineR R) [s, s'] ⟨hs, hs', trivial⟩
  unfold idxLine codeCount
  omega

/-- The top-left index is in range. -/
theorem idxTL_lt {n : ℕ} {S : Sel3} {o a m : ℕ} (hin : InBox (A.tlR n) [S.p₁, S.p₂, S.p₃, S.k, o, a, m]) :
    A.idxTL n S o a m < A.codeCount n := by
  have := boxIdx_lt _ _ hin
  unfold idxTL codeCount
  omega

/-- The right-middle index is in range. -/
theorem idxRM_lt {n g b : ℕ} {S : Sel3} {w a mi mo : ℕ}
    (hin : InBox (A.rmR n) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a, mi, mo]) :
    A.idxRM n g b S w a mi mo < A.codeCount n := by
  have := boxIdx_lt _ _ hin
  unfold idxRM codeCount
  omega

/-- **All terms of the schemes of a join index codes of the halves below their numbers of codes.** -/
theorem schOf_lt (nl nr o : ℕ) : A.TermsInRange nl nr ((A.schOf nl nr).getD o []) := by
  have h := rel_getD_blocks (M := ℕ) (fun _ terms => A.TermsInRange nl nr terms) (lineR R) (V.testR (nl + nr))
    (A.tlR (nl + nr)) (A.rmR (nl + nr)) 0 (gramTerms R) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (lineTermsD R) (A.testTermsD nl nr) (A.tlTermsD nl nr) (A.rmTermsD nl nr) ?_ ?_ ?_ ?_ ?_ ?_ o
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
        have hW : 0 < A.winBound := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hi; omega
        have hq : i / A.winBound < Fintype.card R.Reg := (Nat.div_lt_iff_lt_mul hW).mpr hi
        have h0 := A.winSize_le_winBound ⟨a, ha⟩ (k := 0) (by omega)
        have hc : i / A.winBound * Fintype.card R.Reg + i / A.winBound < A.winSize 0 ⟨a, ha⟩ := by
          simp only [winSize, pow_zero, mul_one]
          nlinarith
        have hg : 1 + u * Fintype.card R.Reg + u' < 1 + Fintype.card R.Reg * Fintype.card R.Reg :=
          VerificationData.pairIdx_lt hu hu'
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
        have hg : 1 + u * Fintype.card R.Reg + u' < 1 + Fintype.card R.Reg * Fintype.card R.Reg :=
          VerificationData.pairIdx_lt hu hu'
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
          VerificationData.pairIdx_lt hu hu'
        exact ⟨idxRM_lt ⟨hbL.1, hbL.2.1, hbL.2.2.1, hg, by omega, hbL.2.2.2, by omega, ha, hmi, hm', trivial⟩,
          idxRM_lt ⟨hbR.1, hbR.2.1, hbR.2.2.1, hg', hb, hbR.2.2.2, hw, ha, hm', hmo, trivial⟩⟩
      · exact absurd he List.not_mem_nil
  · intro e he
    exact absurd he List.not_mem_nil

/-- **The terms of the schemes of a join index codes of the halves below their numbers of codes**, by membership. -/
theorem schOf_terms_lt (nl nr : ℕ) :
    ∀ s ∈ A.schOf nl nr, ∀ e ∈ s, e.1 < A.codeCount nl ∧ e.2.2.2 < A.codeCount nr := by
  intro s hs e he
  obtain ⟨o, ho, rfl⟩ := List.getElem_of_mem hs
  exact schOf_lt nl nr o e (by rw [List.getD_eq_getElem _ _ ho]; exact he)

end PhaseAction

/-! ## Transport of keys along an equality of words -/

namespace VerShared

variable {V : VerShared R laws}

/-- **Schemes splitting the keys of a join split them on equal words.** -/
theorem schemeSplits_castOps_of {l r : ITree V.pieces} {W₁ W₂ : List (Fin V.pieces)} (hl : l.word = W₁)
    (hr : r.word = W₂) (h : (ITree.node l r).word = W₁ ++ W₂)
    {K : List (Matrix (R.Reg × WordIdx R.letterDim ((ITree.node l r).word.map V.base))
      (R.Reg × WordIdx R.letterDim ((ITree.node l r).word.map V.base)) L.K)}
    {K₁ : List (Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base))
      (R.Reg × WordIdx R.letterDim (l.word.map V.base)) L.K)}
    {K₂ : List (Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base))
      (R.Reg × WordIdx R.letterDim (r.word.map V.base)) L.K)}
    {sch : List (List Term)} (hs : V.SchemeSplits l.word r.word K K₁ K₂ sch) :
    V.SchemeSplits W₁ W₂ (V.castOps h K) (V.castOps hl K₁) (V.castOps hr K₂) sch := by
  subst hl hr
  exact hs

end VerShared

/-! ## The keys of the combs -/

namespace PhaseWire

open VerificationData (finsOf finsOf_val classCodes classThreeCycles)
open VerShared (testCodesOf)
open VerShared (opCoords permOp)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A)

/-- **The keys of the comb of a word at the member `i`**: the keys of its comb tree at `i`, on the word. -/
def combKeysAt (i : F.ι) (W : List (Fin V.pieces)) :
    List (Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K) :=
  V.castOps (ITree.word_combTree W) (Wa.keysAt F i (ITree.combTree W))

variable {Wa F}

/-- The number of keys at a member of a tree is the code count of the length of its word. -/
theorem length_keysAt_codeCount (i : F.ι) (t : ITree V.pieces) :
    (Wa.keysAt F i t).length = A.codeCount t.word.length := by
  rw [length_keysAt]
  rfl

/-- The number of keys of the comb at a member is the code count of the length of the word. -/
theorem length_combKeysAt (i : F.ι) (W : List (Fin V.pieces)) :
    (Wa.combKeysAt F i W).length = A.codeCount W.length := by
  rw [combKeysAt, V.length_castOps, length_keysAt_codeCount, ITree.word_combTree]

/-- The keys at a member are invariant under casting along an equality of trees. -/
theorem castOps_keysAt_congr (i : F.ι) {t t' : ITree V.pieces} (ht : t = t') {w : List (Fin V.pieces)}
    (h : t.word = w) (h' : t'.word = w) : V.castOps h (Wa.keysAt F i t) = V.castOps h' (Wa.keysAt F i t') := by
  subst ht
  rfl

/-- **The schemes split the keys of the comb of a word extended by a letter** (Section 15): for a prefix
reaching `j` from `i`, the keys of the comb at `i` split into those of the comb of the prefix at `i` and those of the
letter at `j`. -/
theorem combKeysAt_schemeSplits (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (W : List (Fin V.pieces)) (b : Fin V.pieces) (htr : F.trm i W = some j) :
    V.SchemeSplits W [b] (Wa.combKeysAt F i (W ++ [b])) (Wa.combKeysAt F i W) (Wa.keysAt F j (.leaf [b]))
      (A.schOf W.length 1) := by
  have hw : (ITree.node (ITree.combTree W) (.leaf [b])).word = W ++ [b] := by
    rw [ITree.word_node, ITree.word_combTree, ITree.word_leaf]
  have e : Wa.combKeysAt F i (W ++ [b]) = V.castOps hw (Wa.keysAt F i (.node (ITree.combTree W) (.leaf [b]))) :=
    castOps_keysAt_congr i (ITree.combTree_append_single W b) _ _
  have hs := Wa.keysAt_schemeSplits hA hF hW hC (ITree.combTree W) (.leaf [b])
    (by rw [ITree.word_combTree]; exact htr)
  have hs' := V.schemeSplits_castOps_of (ITree.word_combTree W) (rfl : (ITree.leaf [b]).word = [b]) hw hs
  have e2 : A.schOf (ITree.combTree W).word.length (ITree.leaf [b]).word.length = A.schOf W.length 1 := by
    rw [ITree.word_combTree]
    rfl
  rw [e2] at hs'
  rw [e]
  exact hs'

/-- **The terms of the schemes of the comb index the keys of the prefix and of the letter.** -/
theorem combKeysAt_sch_lt (i j : F.ι) (W : List (Fin V.pieces)) (b : Fin V.pieces) :
    ∀ s ∈ A.schOf W.length 1, ∀ e ∈ s,
      e.1 < (Wa.combKeysAt F i W).length ∧ e.2.2.2 < (Wa.keysAt F j (.leaf [b])).length := by
  intro s hs e he
  obtain ⟨h1, h2⟩ := PhaseAction.schOf_terms_lt (A := A) W.length 1 s hs e he
  rw [length_combKeysAt, length_keysAt_codeCount]
  exact ⟨h1, h2⟩

variable {Cl : Type}

/-- **The test keys of a node at a member** (Section 15): on a word read at the member `i` and reaching a member from
it, for a class map refining the letters, the test codes for the class codes of the positions index the keys of the
class three-cycle states, and the first key is the Gram key `1`. -/
theorem keysAt_tests (hA : A.Laws) (hF : F.Laws) (hlive : F.LivePropagates) (i : F.ι) (t : ITree V.pieces)
    (hsome : (F.trm i t.word).isSome) (hlw : (F.F i).LiveWord t.word) (cls : Fin t.word.length → Cl)
    (code : Cl → ℕ) (hcode : Function.Injective code) (hcls : ∀ x y, cls x = cls y → t.word.get x = t.word.get y) :
    ∃ (ts : List (Fin (Wa.keysAt F i t).length)) (gm : Fin (Wa.keysAt F i t).length),
      ts.map Fin.val = V.testCodesOf (t.word.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (Wa.keysAt F i t).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : (F.F i).NMor [] t.word,
        S.ω = opCoords t.word (V.permOp t.word g) →
          ∃ q, PhaseComp.stateMat t.word S = (Wa.keysAt F i t).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i).NMor [] t.word,
        S.ω = opCoords t.word (V.permOp t.word g) ∧
          PhaseComp.stateMat t.word S = (Wa.keysAt F i t).get (ts.get q)) := by
  have hlt : ∀ q ∈ V.testCodesOf (t.word.map Fin.val) (classCodes cls code), q < (Wa.keysAt F i t).length :=
    fun q hq => testCodesOf_lt_keysAt i t _ hq
  have hpos : 0 < (Wa.keysAt F i t).length := by
    rw [length_keysAt_codeCount]
    exact PhaseAction.codeCount_pos _
  refine ⟨finsOf (Wa.keysAt F i t) _ hlt, ⟨0, hpos⟩, finsOf_val _ _ hlt, rfl, keysAt_get_zero i t hpos, ?_, ?_⟩
  · intro g hg S hS
    obtain ⟨q, hq, hst⟩ := keysAt_tests_complete (Wa := Wa) hA hF hlive i t hsome hlw cls code hcls g hg S hS
    rw [← finsOf_val (Wa.keysAt F i t) _ hlt] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := List.get_of_mem hx
    refine ⟨n, hst.trans ?_⟩
    rw [hn, List.get_eq_getElem, List.getD_eq_getElem _ _ x.isLt]
  · intro n
    obtain ⟨q, hqd⟩ : ∃ q, q = ((finsOf (Wa.keysAt F i t) _ hlt).get n).val := ⟨_, rfl⟩
    have hmem : q ∈ V.testCodesOf (t.word.map Fin.val) (classCodes cls code) := by
      have h := List.mem_map_of_mem (f := Fin.val) (List.get_mem (finsOf (Wa.keysAt F i t) _ hlt) n)
      rw [finsOf_val] at h
      rw [hqd]
      exact h
    obtain ⟨g, hg, S, hS, hst⟩ := keysAt_tests_sound (Wa := Wa) hA hF hlive i t hsome hlw cls code hcode hcls q hmem
    refine ⟨g, hg, S, hS, hst.trans ?_⟩
    rw [hqd, List.getD_eq_getElem _ _ ((finsOf (Wa.keysAt F i t) _ hlt).get n).isLt]
    rfl

/-- The tests on the cast operations. -/
theorem tests_castOps (hA : A.Laws) (hF : F.Laws) (hlive : F.LivePropagates) (i : F.ι) {t : ITree V.pieces}
    {w : List (Fin V.pieces)} (h : t.word = w) (hsome : (F.trm i w).isSome) (hlw : (F.F i).LiveWord w)
    (cls : Fin w.length → Cl) (code : Cl → ℕ) (hcode : Function.Injective code)
    (hcls : ∀ x y, cls x = cls y → w.get x = w.get y) :
    ∃ (ts : List (Fin (V.castOps h (Wa.keysAt F i t)).length)) (gm : Fin (V.castOps h (Wa.keysAt F i t)).length),
      ts.map Fin.val = V.testCodesOf (w.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (V.castOps h (Wa.keysAt F i t)).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : (F.F i).NMor [] w,
        S.ω = opCoords w (V.permOp w g) →
          ∃ q, PhaseComp.stateMat w S = (V.castOps h (Wa.keysAt F i t)).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i).NMor [] w,
        S.ω = opCoords w (V.permOp w g) ∧
          PhaseComp.stateMat w S = (V.castOps h (Wa.keysAt F i t)).get (ts.get q)) := by
  subst h
  exact keysAt_tests hA hF hlive i t hsome hlw cls code hcode hcls

/-- **The test keys of the comb of a word at a member** (Section 15): on a word read at the member `i` and reaching a
member from it, for a class map refining the letters, the test codes for the class codes of the positions index the
keys of the class three-cycle states, and the first key is the Gram key `1`. -/
theorem combKeysAt_tests (hA : A.Laws) (hF : F.Laws) (hlive : F.LivePropagates) (i : F.ι)
    (W : List (Fin V.pieces)) (hsome : (F.trm i W).isSome) (hlw : (F.F i).LiveWord W) (cls : Fin W.length → Cl)
    (code : Cl → ℕ) (hcode : Function.Injective code) (hcls : ∀ x y, cls x = cls y → W.get x = W.get y) :
    ∃ (ts : List (Fin (Wa.combKeysAt F i W).length)) (gm : Fin (Wa.combKeysAt F i W).length),
      ts.map Fin.val = V.testCodesOf (W.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (Wa.combKeysAt F i W).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : (F.F i).NMor [] W,
        S.ω = opCoords W (V.permOp W g) →
          ∃ q, PhaseComp.stateMat W S = (Wa.combKeysAt F i W).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i).NMor [] W,
        S.ω = opCoords W (V.permOp W g) ∧
          PhaseComp.stateMat W S = (Wa.combKeysAt F i W).get (ts.get q)) :=
  tests_castOps hA hF hlive i (ITree.word_combTree W) hsome hlw cls code hcode hcls

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
