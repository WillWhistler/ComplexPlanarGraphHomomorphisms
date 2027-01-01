module

public import SymPlGH.Evaluation.Odd.Record.NeutralKeyTestsAt
public import SymPlGH.Evaluation.Odd.Record.CombStaticKeysAt

/-!
# The keys of the two actions on the neutral words of the combs at a member

Lemma 15.24 (for each interval of a tree of intervals a basis of `D_I T_I` is kept; the compressed neutral
objects `C_I = D_I H_I D_I`; the keys and the schemes of a join on a neutral list; right multiplication uses the
reversed direction and the other order of multiplication; a left-associated tree adds one letter on the right).

The keys of the comb of a word on its neutral word are the keys of its comb tree (`NeutralWire.combKeys`); the
schemes `schOf` split the keys of the comb of a word extended by a letter into those of the comb of the word and those
of the letter (`NeutralWire.combKeys_schemeSplits`), and the test codes index the keys of the class three-cycle states
(`NeutralWire.combKeys_tests`). The compressed objects carry both actions: the keys of the left multiplications
followed by those of the right multiplications (`NeutralWire.combKeysLR`, `NeutralWire.leafKeysLR`), split by the
schemes of the two blocks, the second block with the codes of the halves shifted past the first
(`PhaseAction.schOfLR`, `NeutralWire.nschemeSplits_append`, `NeutralWire.combKeysLR_schemeSplits`); the test codes of
the two blocks index the keys of the class three-cycle states acting on either side (`NeutralWire.combKeysLR_tests`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseAction

variable {V : VerShared R laws} (A : PhaseAction V)

/-- A list of operators on a neutral word, transported along an equality of words. -/
def ncastOps {U W : List (Fin V.pieces)} (h : U = W)
    (l : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × WordIdx R.letterDim (A.nw U)) L.K)) :
    List (Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × WordIdx R.letterDim (A.nw W)) L.K) :=
  h ▸ l

variable {A}

/-- Casting a list of operators along an equality of words keeps its length. -/
theorem length_ncastOps {U W : List (Fin V.pieces)} (h : U = W)
    (l : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × WordIdx R.letterDim (A.nw U)) L.K)) :
    (A.ncastOps h l).length = l.length := by
  subst h
  rfl


variable (A) in
/-- **The schemes of the keys of the two actions of a join**: the schemes of the keys of the left multiplications,
then the same schemes for the keys of the right multiplications, the codes of the halves shifted past their first
blocks. -/
def schOfLR (nl nr : ℕ) : List (List Term) :=
  A.schOf nl nr ++ (A.schOf nl nr).map fun s => s.map (VerificationData.shiftTerm (A.codeCount nl) (A.codeCount nr))

/-- **The terms of the schemes of the two actions index the codes of the two blocks of the halves.** -/
theorem schOfLR_terms_lt (nl nr : ℕ) :
    ∀ s ∈ A.schOfLR nl nr, ∀ e ∈ s, e.1 < 2 * A.codeCount nl ∧ e.2.2.2 < 2 * A.codeCount nr := by
  intro s hs e he
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨h1, h2⟩ := schOf_terms_lt (A := A) nl nr s hs e he
    omega
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2⟩ := schOf_terms_lt (A := A) nl nr s' hs' e' he'
    simp only [VerificationData.shiftTerm]
    omega

variable (A) in
/-- **The test codes of the keys of the two actions**: those of the left multiplications, then those of the right
multiplications shifted past the first block. -/
def testCodesLR (W : List (Fin V.pieces)) (cs : List ℕ) : List ℕ :=
  V.testCodesOf (W.map Fin.val) cs ++ (V.testCodesOf (W.map Fin.val) cs).map (· + A.codeCount W.length)

end PhaseAction

namespace PhaseComp

namespace NeutralWire

open VerificationData (finsOf finsOf_val classCodes classThreeCycles)
open VerShared (testCodesOf)
open VerShared (opCoords permOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The keys of the neutral combs -/

/-- **Schemes splitting the neutral keys of a join split them on equal words.** -/
theorem nschemeSplits_ncastOps_of {l r : ITree V.pieces} {W₁ W₂ : List (Fin V.pieces)} (hl : l.word = W₁)
    (hr : r.word = W₂) (h : (ITree.node l r).word = W₁ ++ W₂)
    {K : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw (ITree.node l r).word))
      (R.Reg × WordIdx R.letterDim (A.nw (ITree.node l r).word)) L.K)}
    {K₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × WordIdx R.letterDim (A.nw l.word)) L.K)}
    {K₂ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × WordIdx R.letterDim (A.nw r.word)) L.K)}
    {sch : List (List Term)} (hs : NSchemeSplits A l.word r.word K K₁ K₂ sch) :
    NSchemeSplits A W₁ W₂ (A.ncastOps h K) (A.ncastOps hl K₁) (A.ncastOps hr K₂) sch := by
  subst hl hr
  exact hs

variable (N : C.NeutralWire)

/-- **The keys of the comb of a word** on its neutral word: the keys of its comb tree. -/
def combKeys (W : List (Fin V.pieces)) :
    List (Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × WordIdx R.letterDim (A.nw W)) L.K) :=
  A.ncastOps (ITree.word_combTree W) (N.keysAt (ITree.combTree W))

variable {N}

/-- The key list of the comb over a word has the code count of its length. -/
theorem length_combKeys (W : List (Fin V.pieces)) : (N.combKeys W).length = A.codeCount W.length := by
  rw [combKeys, PhaseAction.length_ncastOps, length_keysAt, ITree.word_combTree]

/-- Casting the key lists of equal trees along equalities with the same word gives the same list. -/
theorem ncastOps_keysAt_congr {t t' : ITree V.pieces} (ht : t = t') {w : List (Fin V.pieces)} (h : t.word = w)
    (h' : t'.word = w) : A.ncastOps h (N.keysAt t) = A.ncastOps h' (N.keysAt t') := by
  subst ht
  rfl

/-- **The schemes split the keys of the comb of a word extended by a letter** (Section 15): the keys of the comb
split into those of the comb of the word and those of the letter, at the one member. -/
theorem combKeys_schemeSplits (hA : A.Laws) (hN : N.CutLaw) (W : List (Fin V.pieces)) (b : Fin V.pieces) :
    NSchemeSplits A W [b] (N.combKeys (W ++ [b])) (N.combKeys W) (N.keysAt (.leaf [b])) (A.schOf W.length 1) := by
  have hw : (ITree.node (ITree.combTree W) (.leaf [b])).word = W ++ [b] := by
    rw [ITree.word_node, ITree.word_combTree, ITree.word_leaf]
  have e : N.combKeys (W ++ [b]) = A.ncastOps hw (N.keysAt (.node (ITree.combTree W) (.leaf [b]))) :=
    ncastOps_keysAt_congr (ITree.combTree_append_single W b) _ _
  have hs := keysAt_schemeSplits hA hN (ITree.combTree W) (.leaf [b])
  have hs' := nschemeSplits_ncastOps_of (ITree.word_combTree W) (rfl : (ITree.leaf [b]).word = [b]) hw hs
  have e2 : A.schOf (ITree.combTree W).word.length (ITree.leaf [b]).word.length = A.schOf W.length 1 := by
    rw [ITree.word_combTree]
    rfl
  rw [e2] at hs'
  rw [e]
  exact hs'

/-- **The terms of the schemes of the comb index the keys of the word and of the letter.** -/
theorem combKeys_sch_lt (W : List (Fin V.pieces)) (b : Fin V.pieces) :
    ∀ s ∈ A.schOf W.length 1, ∀ e ∈ s, e.1 < (N.combKeys W).length ∧ e.2.2.2 < (N.keysAt (.leaf [b])).length := by
  intro s hs e he
  obtain ⟨h1, h2⟩ := PhaseAction.schOf_terms_lt (A := A) W.length 1 s hs e he
  rw [length_combKeys, length_keysAt]
  exact ⟨h1, h2⟩

/-! ## The test keys of the neutral combs -/

variable {Cl : Type}

/-- **The test keys of a node** on its neutral word (Lemma 15.24): on a word read at the member, for a class map
refining the letters, the test codes for the class codes of the positions index the keys of the class three-cycle
states, and the first key is the Gram key `1`. -/
theorem keysAt_tests (hA : A.Laws) (t : ITree V.pieces) (hlw : C.LiveWord t.word) (cls : Fin t.word.length → Cl)
    (code : Cl → ℕ) (hcode : Function.Injective code) (hcls : ∀ x y, cls x = cls y → t.word.get x = t.word.get y) :
    ∃ (ts : List (Fin (N.keysAt t).length)) (gm : Fin (N.keysAt t).length),
      ts.map Fin.val = V.testCodesOf (t.word.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (N.keysAt t).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] t.word,
        S.ω = opCoords t.word (V.permOp t.word g) →
          ∃ q, atUnit (R.regAlgebra laws) (N.nrep t.word S.1) = (N.keysAt t).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] t.word,
        S.ω = opCoords t.word (V.permOp t.word g) ∧
          atUnit (R.regAlgebra laws) (N.nrep t.word S.1) = (N.keysAt t).get (ts.get q)) := by
  have hlt : ∀ q ∈ V.testCodesOf (t.word.map Fin.val) (classCodes cls code), q < (N.keysAt t).length :=
    fun q hq => testCodesOf_lt_keysAt (N := N) t _ hq
  have hpos : 0 < (N.keysAt t).length := by
    rw [length_keysAt]
    exact PhaseAction.codeCount_pos _
  refine ⟨finsOf (N.keysAt t) _ hlt, ⟨0, hpos⟩, finsOf_val _ _ hlt, rfl, keysAt_get_zero t hpos, ?_, ?_⟩
  · intro g hg S hS
    obtain ⟨q, hq, hst⟩ := keysAt_tests_complete (N := N) hA t hlw cls code hcls g hg S hS
    rw [← finsOf_val (N.keysAt t) _ hlt] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := List.get_of_mem hx
    refine ⟨n, hst.trans ?_⟩
    rw [hn, List.get_eq_getElem, List.getD_eq_getElem _ _ x.isLt]
  · intro n
    obtain ⟨q, hqd⟩ : ∃ q, q = ((finsOf (N.keysAt t) _ hlt).get n).val := ⟨_, rfl⟩
    have hmem : q ∈ V.testCodesOf (t.word.map Fin.val) (classCodes cls code) := by
      have h := List.mem_map_of_mem (f := Fin.val) (List.get_mem (finsOf (N.keysAt t) _ hlt) n)
      rw [finsOf_val] at h
      rw [hqd]
      exact h
    obtain ⟨g, hg, S, hS, hst⟩ := keysAt_tests_sound (N := N) hA t hlw cls code hcode hcls q hmem
    refine ⟨g, hg, S, hS, hst.trans ?_⟩
    rw [hqd, List.getD_eq_getElem _ _ ((finsOf (N.keysAt t) _ hlt).get n).isLt]
    rfl

/-- Each test of the cast key list of a tree over a live word is the neutral representation of a
state whose coordinates are those of a permutation operator. -/
theorem tests_ncastOps (hA : A.Laws) {t : ITree V.pieces} {w : List (Fin V.pieces)} (h : t.word = w)
    (hlw : C.LiveWord w) (cls : Fin w.length → Cl) (code : Cl → ℕ) (hcode : Function.Injective code)
    (hcls : ∀ x y, cls x = cls y → w.get x = w.get y) :
    ∃ (ts : List (Fin (A.ncastOps h (N.keysAt t)).length)) (gm : Fin (A.ncastOps h (N.keysAt t)).length),
      ts.map Fin.val = V.testCodesOf (w.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (A.ncastOps h (N.keysAt t)).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] w,
        S.ω = opCoords w (V.permOp w g) →
          ∃ q, atUnit (R.regAlgebra laws) (N.nrep w S.1) = (A.ncastOps h (N.keysAt t)).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] w,
        S.ω = opCoords w (V.permOp w g) ∧
          atUnit (R.regAlgebra laws) (N.nrep w S.1) = (A.ncastOps h (N.keysAt t)).get (ts.get q)) := by
  subst h
  exact keysAt_tests hA t hlw cls code hcode hcls

/-- **The test keys of the comb of a word** on its neutral word (Lemma 15.24): on a word read at the member, for a
class map refining the letters, the test codes for the class codes of the positions index the keys of the class
three-cycle states, and the first key is the Gram key `1`. -/
theorem combKeys_tests (hA : A.Laws) (W : List (Fin V.pieces)) (hlw : C.LiveWord W) (cls : Fin W.length → Cl)
    (code : Cl → ℕ) (hcode : Function.Injective code) (hcls : ∀ x y, cls x = cls y → W.get x = W.get y) :
    ∃ (ts : List (Fin (N.combKeys W).length)) (gm : Fin (N.combKeys W).length),
      ts.map Fin.val = V.testCodesOf (W.map Fin.val) (classCodes cls code) ∧ gm.val = 0 ∧
      (N.combKeys W).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] W,
        S.ω = opCoords W (V.permOp W g) →
          ∃ q, atUnit (R.regAlgebra laws) (N.nrep W S.1) = (N.combKeys W).get (ts.get q)) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] W,
        S.ω = opCoords W (V.permOp W g) ∧
          atUnit (R.regAlgebra laws) (N.nrep W S.1) = (N.combKeys W).get (ts.get q)) :=
  tests_ncastOps hA (ITree.word_combTree W) hlw cls code hcode hcls

/-! ## The keys of the two actions -/

/-- **Schemes splitting two blocks of keys split their concatenation** (Section 15): the schemes of
the first block, with
terms in the first blocks of the halves, then those of the second block with the codes of the halves shifted past the
first blocks. -/
theorem nschemeSplits_append {K₁ K₂ : List (Fin V.pieces)}
    {ops ops' : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂)))
      (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) L.K)}
    {ops₁ ops₁' : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × WordIdx R.letterDim (A.nw K₁)) L.K)}
    {ops₂ ops₂' : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × WordIdx R.letterDim (A.nw K₂)) L.K)}
    {sch sch' : List (List Term)} {n₁ n₂ : ℕ} (hs : NSchemeSplits A K₁ K₂ ops ops₁ ops₂ sch)
    (hs' : NSchemeSplits A K₁ K₂ ops' ops₁' ops₂' sch') (hn₁ : ops₁.length = n₁) (hn₂ : ops₂.length = n₂)
    (hr : ∀ s ∈ sch, ∀ e ∈ s, e.1 < ops₁.length ∧ e.2.2.2 < ops₂.length) :
    NSchemeSplits A K₁ K₂ (ops ++ ops') (ops₁ ++ ops₁') (ops₂ ++ ops₂')
      (sch ++ sch'.map fun s => s.map (VerificationData.shiftTerm n₁ n₂)) := by
  subst hn₁ hn₂
  refine ⟨?_, fun o X₁ X₁' X₂ X₂' h1 h2 t t' => ?_⟩
  · rw [List.length_append, List.length_append, List.length_map, hs.1, hs'.1]
  · by_cases ho : o < sch.length
    · have hol : o < ops.length := hs.1 ▸ ho
      rw [List.getD_append _ _ _ _ hol, List.getD_append _ _ _ _ ho, hs.2 o X₁ X₁' X₂ X₂' h1 h2 t t']
      congr 1
      refine List.map_congr_left fun e he => ?_
      have hmem : sch.getD o [] ∈ sch := by
        rw [List.getD_eq_getElem _ _ ho]
        exact List.getElem_mem ho
      obtain ⟨he₁, he₂⟩ := hr _ hmem e he
      rw [List.getD_append _ _ _ _ he₁, List.getD_append _ _ _ _ he₂]
    · have hlen : sch.length = ops.length := hs.1
      have ho' : sch.length ≤ o := Nat.le_of_not_lt ho
      have hol : ops.length ≤ o := hlen ▸ ho'
      rw [List.getD_append_right _ _ _ _ hol, List.getD_append_right _ _ _ _ ho', hlen]
      have hmap : ∀ m, (sch'.map fun s => s.map (VerificationData.shiftTerm ops₁.length ops₂.length)).getD m [] =
          (sch'.getD m []).map (VerificationData.shiftTerm ops₁.length ops₂.length) := fun m =>
        List.getD_map (l := sch') (d := []) (n := m)
          (fun s : List Term => s.map (VerificationData.shiftTerm ops₁.length ops₂.length))
      rw [hmap, hs'.2 (o - ops.length) X₁ X₁' X₂ X₂' h1 h2 t t', List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp, VerificationData.shiftTerm]
      rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

variable (N NR : C.NeutralWire)

/-- **The keys of the two actions of the comb of a word** on its neutral word: the keys of the left multiplications,
then those of the right multiplications. -/
def combKeysLR (W : List (Fin V.pieces)) :
    List (Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × WordIdx R.letterDim (A.nw W)) L.K) :=
  N.combKeys W ++ NR.combKeys W

/-- **The keys of the two actions of a letter** on its neutral word. -/
def leafKeysLR (b : Fin V.pieces) :
    List (Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × WordIdx R.letterDim (A.nw [b])) L.K) :=
  N.keysAt (.leaf [b]) ++ NR.keysAt (.leaf [b])

variable {N NR}

/-- The left-and-right key list of the comb over a word has twice the code count of its length. -/
theorem length_combKeysLR (W : List (Fin V.pieces)) : (combKeysLR N NR W).length = 2 * A.codeCount W.length := by
  rw [combKeysLR, List.length_append, length_combKeys, length_combKeys]
  ring

/-- The left-and-right key list of a leaf has twice the code count of a one-letter word. -/
theorem length_leafKeysLR (b : Fin V.pieces) : (leafKeysLR N NR b).length = 2 * A.codeCount 1 := by
  have h1 : (N.keysAt (.leaf [b])).length = A.codeCount 1 := length_keysAt _
  have h2 : (NR.keysAt (.leaf [b])).length = A.codeCount 1 := length_keysAt _
  have h := List.length_append (as := N.keysAt (.leaf [b])) (bs := NR.keysAt (.leaf [b]))
  rw [h1, h2] at h
  exact h.trans (two_mul _).symm

/-- **The schemes of the two actions split the keys of the two actions of the comb of a word extended by a letter**
(Section 15): each block of keys of the comb splits into the same block of the comb of the word and of the letter. -/
theorem combKeysLR_schemeSplits (hA : A.Laws) (hN : N.CutLaw) (hNR : NR.CutLaw) (W : List (Fin V.pieces))
    (b : Fin V.pieces) :
    NSchemeSplits A W [b] (combKeysLR N NR (W ++ [b])) (combKeysLR N NR W) (leafKeysLR N NR b)
      (A.schOfLR W.length 1) :=
  nschemeSplits_append (combKeys_schemeSplits hA hN W b) (combKeys_schemeSplits hA hNR W b) (length_combKeys W)
    (length_keysAt (.leaf [b])) (combKeys_sch_lt W b)

/-- **The terms of the schemes of the two actions index the keys of the two actions of the word and of the letter.** -/
theorem combKeysLR_sch_lt (W : List (Fin V.pieces)) (b : Fin V.pieces) :
    ∀ s ∈ A.schOfLR W.length 1, ∀ e ∈ s,
      e.1 < (combKeysLR N NR W).length ∧ e.2.2.2 < (leafKeysLR N NR b).length := by
  intro s hs e he
  obtain ⟨h1, h2⟩ := PhaseAction.schOfLR_terms_lt (A := A) W.length 1 s hs e he
  rw [length_combKeysLR, length_leafKeysLR]
  exact ⟨h1, h2⟩

/-- **The test keys of the two actions of the comb of a word** (Section 15): on a word read at the member, for a class
map refining the letters, the test codes of the two blocks index the keys of the class three-cycle states acting on
the left and on the right, and the first key is the Gram key `1`. -/
theorem combKeysLR_tests (hA : A.Laws) (W : List (Fin V.pieces)) (hlw : C.LiveWord W) (cls : Fin W.length → Cl)
    (code : Cl → ℕ) (hcode : Function.Injective code) (hcls : ∀ x y, cls x = cls y → W.get x = W.get y) :
    ∃ (ts : List (Fin (combKeysLR N NR W).length)) (gm : Fin (combKeysLR N NR W).length),
      ts.map Fin.val = A.testCodesLR W (classCodes cls code) ∧ gm.val = 0 ∧ (combKeysLR N NR W).get gm = 1 ∧
      (∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] W, S.ω = opCoords W (V.permOp W g) →
        (∃ q, atUnit (R.regAlgebra laws) (N.nrep W S.1) = (combKeysLR N NR W).get (ts.get q)) ∧
        (∃ q, atUnit (R.regAlgebra laws) (NR.nrep W S.1) = (combKeysLR N NR W).get (ts.get q))) ∧
      (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] W,
        S.ω = opCoords W (V.permOp W g) ∧
          (atUnit (R.regAlgebra laws) (N.nrep W S.1) = (combKeysLR N NR W).get (ts.get q) ∨
            atUnit (R.regAlgebra laws) (NR.nrep W S.1) = (combKeysLR N NR W).get (ts.get q))) := by
  obtain ⟨tsL, gmL, hL1, hL2, hL3, hL4, hL5⟩ := combKeys_tests (N := N) hA W hlw cls code hcode hcls
  obtain ⟨tsR, -, hR1, -, -, hR4, hR5⟩ := combKeys_tests (N := NR) hA W hlw cls code hcode hcls
  have hlenLR : (combKeysLR N NR W).length = (N.combKeys W).length + (NR.combKeys W).length := by
    rw [combKeysLR, List.length_append]
  let eL : Fin (N.combKeys W).length → Fin (combKeysLR N NR W).length := fun i => ⟨i.val, by omega⟩
  let eR : Fin (NR.combKeys W).length → Fin (combKeysLR N NR W).length :=
    fun i => ⟨i.val + (N.combKeys W).length, by omega⟩
  have geL : ∀ i, (combKeysLR N NR W).get (eL i) = (N.combKeys W).get i := fun i =>
    List.getElem_append_left i.isLt
  have geR : ∀ i, (combKeysLR N NR W).get (eR i) = (NR.combKeys W).get i := fun i =>
    (List.getElem_append_right' (N.combKeys W) i.isLt).symm
  have hmemL : ∀ i ∈ tsL, eL i ∈ tsL.map eL ++ tsR.map eR := fun i hi =>
    List.mem_append_left _ (List.mem_map_of_mem hi)
  have hmemR : ∀ i ∈ tsR, eR i ∈ tsL.map eL ++ tsR.map eR := fun i hi =>
    List.mem_append_right _ (List.mem_map_of_mem hi)
  have hcodes : (tsL.map eL ++ tsR.map eR).map Fin.val =
      tsL.map Fin.val ++ (tsR.map Fin.val).map (· + (N.combKeys W).length) := by
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    rfl
  refine ⟨tsL.map eL ++ tsR.map eR, eL gmL, ?_, hL2, (geL gmL).trans hL3, fun g hg S hS => ⟨?_, ?_⟩, fun q => ?_⟩
  · rw [hcodes, hL1, hR1, length_combKeys]
    rfl
  · obtain ⟨q, hq⟩ := hL4 g hg S hS
    obtain ⟨n, hn⟩ := List.get_of_mem (hmemL _ (List.get_mem tsL q))
    exact ⟨n, by rw [hn, geL]; exact hq⟩
  · obtain ⟨q, hq⟩ := hR4 g hg S hS
    obtain ⟨n, hn⟩ := List.get_of_mem (hmemR _ (List.get_mem tsR q))
    exact ⟨n, by rw [hn, geR]; exact hq⟩
  · rcases List.mem_append.mp (List.get_mem (tsL.map eL ++ tsR.map eR) q) with h | h
    · obtain ⟨i, hi, hie⟩ := List.mem_map.mp h
      obtain ⟨n, hn⟩ := List.get_of_mem hi
      obtain ⟨g, hg, S, hS, hst⟩ := hL5 n
      refine ⟨g, hg, S, hS, Or.inl ?_⟩
      rw [← hie, geL, ← hn]
      exact hst
    · obtain ⟨i, hi, hie⟩ := List.mem_map.mp h
      obtain ⟨n, hn⟩ := List.get_of_mem hi
      obtain ⟨g, hg, S, hS, hst⟩ := hR5 n
      refine ⟨g, hg, S, hS, Or.inr ?_⟩
      rw [← hie, geR, ← hn]
      exact hst

end NeutralWire

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
