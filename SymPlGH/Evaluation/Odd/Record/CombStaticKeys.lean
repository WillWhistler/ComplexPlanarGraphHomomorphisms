module

public import SymPlGH.Evaluation.Odd.Record.CombElem
public import SymPlGH.Evaluation.Odd.Record.FoldTreeU

/-!
# The static keys of the combs over words

The proof of Lemma 15.24 (for each interval of a tree of intervals a basis of `D_I T_I` is kept),
Lemma 15.24 (the keys and the schemes of a join; a left-associated tree adds one letter on the right).

The comb of a word (`ITree.combTree`) is the empty leaf followed by the letters of the word joined one at a time on
the right. Its keys are the keys of all members (`allKeysOf`), transported to the word (`combKeys`). At the join of a
prefix with a letter the schemes of all members split the keys of the join against those of the prefix and of the
letter (`combKeys_schemeSplits`), and for a class map refining the letters the test keys of a member for the class
codes of the positions are the keys of the class three-cycle states, with the Gram key first (`combKeys_tests`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

namespace ITree

variable {p : ℕ}

/-- **The comb of a word**: the empty leaf, then the letters of the word joined one at a time on the right. -/
def combTree (A : List (Fin p)) : ITree p := A.foldl (fun t y => .node t (.leaf [y])) (.leaf [])

/-- Folding the letters of `A` onto a tree as a comb appends `A` to its word. -/
theorem word_foldl_comb : ∀ (A : List (Fin p)) (t : ITree p),
    (A.foldl (fun t y => .node t (.leaf [y])) t).word = t.word ++ A
  | [], t => (List.append_nil _).symm
  | y :: A, t => by
    rw [List.foldl_cons, word_foldl_comb A, word_node, word_leaf, List.append_assoc]
    rfl

/-- The word of the comb tree of `A` is `A`. -/
theorem word_combTree (A : List (Fin p)) : (combTree A).word = A := by
  rw [combTree, word_foldl_comb]
  rfl

/-- The comb tree of `A ++ [b]` is a node over the comb tree of `A` and the leaf `b`. -/
theorem combTree_append_single (A : List (Fin p)) (b : Fin p) :
    combTree (A ++ [b]) = .node (combTree A) (.leaf [b]) := by
  rw [combTree, List.foldl_append]
  rfl

/-- Folding a comb keeps small leaves. -/
theorem smallLeaves_foldl_comb : ∀ (A : List (Fin p)) (t : ITree p), t.SmallLeaves →
    (A.foldl (fun t y => .node t (.leaf [y])) t).SmallLeaves
  | [], _, h => h
  | _ :: A, _, h => smallLeaves_foldl_comb A _ ⟨h, by simp [SmallLeaves]⟩

/-- The leaves of the comb of a word have at most one piece. -/
theorem smallLeaves_combTree (A : List (Fin p)) : (combTree A).SmallLeaves :=
  smallLeaves_foldl_comb A _ (by simp [SmallLeaves])

end ITree

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- A list of operators on a word, transported along an equality of words. -/
def castOps {w w' : List (Fin V.pieces)} (h : w = w')
    (l : List (Matrix (R.Reg × WordIdx R.letterDim (w.map V.base)) (R.Reg × WordIdx R.letterDim (w.map V.base)) L.K)) :
    List (Matrix (R.Reg × WordIdx R.letterDim (w'.map V.base)) (R.Reg × WordIdx R.letterDim (w'.map V.base)) L.K) :=
  h ▸ l

/-- Casting the operations keeps their number. -/
theorem length_castOps {w w' : List (Fin V.pieces)} (h : w = w')
    (l : List (Matrix (R.Reg × WordIdx R.letterDim (w.map V.base)) (R.Reg × WordIdx R.letterDim (w.map V.base)) L.K)) :
    (V.castOps h l).length = l.length := by
  subst h
  rfl

end VerShared

namespace VerificationData
open VerShared (length_castOps)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)

/-- **The keys of the comb of a word**: the keys of all members at the comb, on the word. -/
def combKeys (A : List (Fin V.pieces)) :
    List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K) :=
  V.castOps (ITree.word_combTree A) (V.allKeysOf Fam eι (ITree.combTree A))

/-- The comb over `A` has `M` times the code count of `|A|` keys. -/
theorem length_combKeys (A : List (Fin V.pieces)) :
    (V.combKeys Fam eι A).length = M * V.codeCount A.length := by
  rw [combKeys, length_castOps, length_allKeysOf, ITree.word_combTree]

/-- All keys are invariant under casting along an equality of trees. -/
theorem castOps_allKeysOf_congr {t t' : ITree V.pieces} (ht : t = t') {w : List (Fin V.pieces)} (h : t.word = w)
    (h' : t'.word = w) : V.castOps h (V.allKeysOf Fam eι t) = V.castOps h' (V.allKeysOf Fam eι t') := by
  subst ht
  rfl

/-- The scheme splits on the cast operations. -/
theorem schemeSplits_castOps {l r : ITree V.pieces} {A B : List (Fin V.pieces)} (hl : l.word = A) (hr : r.word = B)
    (h : (ITree.node l r).word = A ++ B) :
    V.SchemeSplits A B (V.castOps h (V.allKeysOf Fam eι (.node l r))) (V.castOps hl (V.allKeysOf Fam eι l))
      (V.castOps hr (V.allKeysOf Fam eι r)) (V.allSchOf M A.length B.length) := by
  subst hl hr
  exact V.allKeys_schemeSplits Fam eι l r

/-- **The schemes of all members split the keys of the comb of a word extended by a letter** (Section 15). -/
theorem combKeys_schemeSplits (A : List (Fin V.pieces)) (b : Fin V.pieces) :
    V.SchemeSplits A [b] (V.combKeys Fam eι (A ++ [b])) (V.combKeys Fam eι A) (V.allKeysOf Fam eι (.leaf [b]))
      (V.allSchOf M A.length 1) := by
  have hw : (ITree.node (ITree.combTree A) (.leaf [b])).word = A ++ [b] := by
    rw [ITree.word_node, ITree.word_combTree, ITree.word_leaf]
  have e : V.combKeys Fam eι (A ++ [b]) = V.castOps hw (V.allKeysOf Fam eι (.node (ITree.combTree A) (.leaf [b]))) :=
    V.castOps_allKeysOf_congr Fam eι (ITree.combTree_append_single A b) _ _
  rw [e]
  exact V.schemeSplits_castOps Fam eι (ITree.word_combTree A) rfl hw

variable {C : Type}

/-- **The test keys of all members at a tree** (Section 15): for a class map refining the letters, the test keys of the
member `i` index the keys of the class three-cycle states, and the first key is the Gram key `1`. -/
theorem allKeys_tests (hM0 : 0 < M) (t : ITree V.pieces) (i : Fam.ι) (cls : Fin t.word.length → C) (code : C → ℕ)
    (hcode : Function.Injective code) (hcls : ∀ x y, cls x = cls y → t.word.get x = t.word.get y)
    (ht : (Fam.F i).LiveWord t.word) :
    ∃ (ts : List (Fin (V.allKeysOf Fam eι t).length)) (gm : Fin (V.allKeysOf Fam eι t).length),
      ts.map Fin.val = V.testsAt Fam eι i (t.word.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (V.allKeysOf Fam eι t).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i).NMor [] t.word,
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) t.word ((V.memberOf Fam i).permOp t.word g) →
          ∃ q, (V.memberOf Fam i).stateMat t.word S = (V.allKeysOf Fam eι t).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i).NMor [] t.word,
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) t.word ((V.memberOf Fam i).permOp t.word g) ∧
          (V.memberOf Fam i).stateMat t.word S = (V.allKeysOf Fam eι t).get (ts.get q)) := by
  have hlt := testsAt_lt Fam eι t i (classCodes cls code)
  have hpos : 0 < (V.allKeysOf Fam eι t).length := by
    rw [length_allKeysOf]
    exact Nat.mul_pos hM0 (codeCount_pos _)
  refine ⟨finsOf (V.allKeysOf Fam eι t) _ hlt, ⟨0, hpos⟩, finsOf_val _ _ hlt, rfl,
    allKeysOf_get_zero Fam eι hM0 t hpos, ?_, ?_⟩
  · intro g hg S hS
    obtain ⟨q, hq, hst⟩ := allKeys_tests_complete Fam eι t i cls code hcls g hg S hS
    rw [← finsOf_val (V.allKeysOf Fam eι t) _ hlt] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := List.get_of_mem hx
    refine ⟨n, hst.trans ?_⟩
    rw [hn, List.get_eq_getElem, List.getD_eq_getElem _ _ x.isLt]
  · intro n
    obtain ⟨q, hqd⟩ : ∃ q, q = ((finsOf (V.allKeysOf Fam eι t) _ hlt).get n).val := ⟨_, rfl⟩
    have hmem : q ∈ V.testsAt Fam eι i (t.word.map Fin.val) (classCodes cls code) := by
      have h := List.mem_map_of_mem (f := Fin.val) (List.get_mem (finsOf (V.allKeysOf Fam eι t) _ hlt) n)
      rw [finsOf_val] at h
      rw [hqd]
      exact h
    obtain ⟨g, hg, S, hS, hst⟩ := allKeys_tests_sound Fam eι t i cls code hcode hcls ht q hmem
    refine ⟨g, hg, S, hS, hst.trans ?_⟩
    rw [hqd, List.getD_eq_getElem _ _ ((finsOf (V.allKeysOf Fam eι t) _ hlt).get n).isLt]
    rfl

/-- The tests on the cast operations. -/
theorem tests_castOps {t : ITree V.pieces} {w : List (Fin V.pieces)} (h : t.word = w) (hM0 : 0 < M) (i : Fam.ι)
    (cls : Fin w.length → C) (code : C → ℕ) (hcode : Function.Injective code)
    (hcls : ∀ x y, cls x = cls y → w.get x = w.get y) (hw : (Fam.F i).LiveWord w) :
    ∃ (ts : List (Fin (V.castOps h (V.allKeysOf Fam eι t)).length))
      (gm : Fin (V.castOps h (V.allKeysOf Fam eι t)).length),
      ts.map Fin.val = V.testsAt Fam eι i (w.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (V.castOps h (V.allKeysOf Fam eι t)).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i).NMor [] w,
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) w ((V.memberOf Fam i).permOp w g) →
          ∃ q, (V.memberOf Fam i).stateMat w S = (V.castOps h (V.allKeysOf Fam eι t)).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i).NMor [] w,
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) w ((V.memberOf Fam i).permOp w g) ∧
          (V.memberOf Fam i).stateMat w S = (V.castOps h (V.allKeysOf Fam eι t)).get (ts.get q)) := by
  subst h
  exact V.allKeys_tests Fam eι hM0 t i cls code hcode hcls hw

/-- **The test keys of the comb of a word** (Section 15): for a class map refining the letters, the test keys of the
member `i` for the class codes of the positions index the keys of the class three-cycle states, and the first key is
the Gram key `1`. -/
theorem combKeys_tests (hM0 : 0 < M) (i : Fam.ι) (A : List (Fin V.pieces)) (cls : Fin A.length → C) (code : C → ℕ)
    (hcode : Function.Injective code) (hcls : ∀ x y, cls x = cls y → A.get x = A.get y)
    (hA : (Fam.F i).LiveWord A) :
    ∃ (ts : List (Fin (V.combKeys Fam eι A).length)) (gm : Fin (V.combKeys Fam eι A).length),
      ts.map Fin.val = V.testsAt Fam eι i (A.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (V.combKeys Fam eι A).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i).NMor [] A,
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).permOp A g) →
          ∃ q, (V.memberOf Fam i).stateMat A S = (V.combKeys Fam eι A).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i).NMor [] A,
        S.ω = opCoords (V := (V.memberOf Fam i).toShared) A ((V.memberOf Fam i).permOp A g) ∧
          (V.memberOf Fam i).stateMat A S = (V.combKeys Fam eι A).get (ts.get q)) :=
  V.tests_castOps Fam eι (ITree.word_combTree A) hM0 i cls code hcode hcls hA

end VerificationData

end SymPlGH.Evaluation.Odd.Record
