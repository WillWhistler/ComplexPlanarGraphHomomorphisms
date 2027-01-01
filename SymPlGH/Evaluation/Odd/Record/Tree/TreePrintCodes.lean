module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintFlat

/-!
# The flat words of distributed trees in numbers

Lemma 15.24 (the two trees are printed in polynomial time).

A flat token is a number: a leaf of type `o` is `2 ocode(o)`, a node `ν` is `2 dcode(ν) + 1`
(`tokCode`). Replacing a leaf token, twisting the first leaves and the position of a letter or of a
gap are read on these numbers (`replLeafN`, `twistFTN`, `letterPosN`, `afterLetterN`), and commute
with the coding (`map_replLeaf`, `map_twistFT`, `letterPosN_map`, `afterLetterN_map`). The step of
a tree at one position (`substFTN`) is the flat word of `growAt`, `insertAt` and `growAtGap`
(`flatOf_substTwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open DTree

/-! ## Words of numbers -/

/-- Replace the leaf token `p` (an even number) of a word of numbers. -/
def replLeafN (p : ℕ) (S : List ℕ) : List ℕ → List ℕ
  | [] => []
  | t :: l => if t % 2 = 0 then (if p = 0 then S ++ l else t :: replLeafN (p - 1) S l)
      else t :: replLeafN p S l

/-- The position of the letter `n` in a word of position types (`0` is a multiplier). -/
def letterPosN : ℕ → List ℕ → ℕ
  | _, [] => 0
  | n, t :: ts => if t = 0 then letterPosN n ts + 1 else
      match n with
      | 0 => 0
      | n + 1 => letterPosN n ts + 1

/-- The position of the gap after `n` letters. -/
def afterLetterN : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | n + 1, ts => letterPosN n ts + 1

/-- The position types of the canonical slot word of a word of letters. -/
def canonN (V : List ℕ) : List ℕ := 0 :: V.flatMap fun a => [a + 1, 0]

/-- **Twist the leaf tokens `n, n + 1, …`** with the twist code `tw o` of their types `os`. -/
def twistFTN (tw : ℕ → ℕ) (ts : List ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], l => l
  | n, o :: os, l => twistFTN tw ts (n + 1) os (replLeafN n [2 * tw o + 1, 2 * ts.getD n 0] l)

/-- **The step at one position**: the leaf `p` becomes the node `ν` with the leaves `N`, and the
leaves before it are twisted. -/
def substFTN (tw : ℕ → ℕ) (p ν : ℕ) (N : List ℕ) (A : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (twistFTN tw (A.2.take p ++ N ++ A.2.drop (p + 1)) 0 (A.2.take p)
      (replLeafN p ((2 * ν + 1) :: N.map (2 * ·)) A.1),
    A.2.take p ++ N ++ A.2.drop (p + 1))

/-- The letter position is the numeric letter position of the coded slots. -/
theorem letterPos_eq_letterPosN {α : Type} (c : Option α → ℕ) (hc : ∀ o, c o = 0 ↔ o = none) :
    ∀ (n : ℕ) (ts : List (Option α)), letterPos n ts = letterPosN n (ts.map c)
  | _, [] => rfl
  | n, none :: ts => by
    simp only [letterPos, List.map_cons, letterPosN, (hc none).2 rfl, ite_true]
    rw [letterPos_eq_letterPosN c hc n ts]
  | 0, some a :: ts => by
    have : c (some a) ≠ 0 := fun h => by simpa using (hc _).1 h
    simp [letterPos, letterPosN, this]
  | n + 1, some a :: ts => by
    have : c (some a) ≠ 0 := fun h => by simpa using (hc _).1 h
    simp only [letterPos, List.map_cons, letterPosN, this, ite_false]
    rw [letterPos_eq_letterPosN c hc n ts]

/-- The position after a letter is the numeric one of the coded slots. -/
theorem afterLetter_eq_afterLetterN {α : Type} (c : Option α → ℕ) (hc : ∀ o, c o = 0 ↔ o = none)
    (n : ℕ) (ts : List (Option α)) : RecordDatum.afterLetter n ts = afterLetterN n (ts.map c) := by
  cases n with
  | zero => rfl
  | succ n => simp [RecordDatum.afterLetter, afterLetterN, letterPos_eq_letterPosN c hc]

/-- The coded twist does not depend on how leaves are coded, as long as leaves are even. -/
theorem map_replLeaf {β γ : Type} (tc : β ⊕ γ → ℕ) (hl : ∀ b, tc (Sum.inl b) % 2 = 0)
    (hr : ∀ k, tc (Sum.inr k) % 2 = 1) (S : List (β ⊕ γ)) :
    ∀ (p : ℕ) (l : List (β ⊕ γ)), (replLeaf p S l).map tc = replLeafN p (S.map tc) (l.map tc)
  | _, [] => rfl
  | p, Sum.inl b :: l => by
    simp only [replLeaf, List.map_cons, replLeafN, hl b, ite_true]
    split_ifs
    · simp
    · rw [List.map_cons, map_replLeaf tc hl hr S (p - 1) l]
  | p, Sum.inr k :: l => by
    simp only [replLeaf, List.map_cons, replLeafN, hr k, show (1 : ℕ) ≠ 0 by omega, ite_false]
    rw [map_replLeaf tc hl hr S p l]

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
  {d : ℕ} (pc : R.Perms → Fin d)

/-- **The number of a flat token.** -/
def tokCode : Option (Fin R.letters) ⊕ DNode R → ℕ :=
  Sum.elim (fun o => 2 * R.ocode o) (fun ν => 2 * R.dcode pc ν + 1)

/-- Slot token codes are even. -/
theorem tokCode_inl (o : Option (Fin R.letters)) : R.tokCode pc (Sum.inl o) % 2 = 0 := by
  simp [tokCode]

/-- Node token codes are odd. -/
theorem tokCode_inr (ν : DNode R) : R.tokCode pc (Sum.inr ν) % 2 = 1 := by
  simp [tokCode, Nat.add_mod]

/-- The code of an optional letter is zero exactly for the empty slot. -/
theorem ocode_eq_zero (o : Option (Fin R.letters)) : R.ocode o = 0 ↔ o = none := by
  cases o <;> simp [ocode]

/-- The twist code of a type: the number of the twist node. -/
def twistCode (h : R.Perms) (o : ℕ) : ℕ := 6 + 8 * (o + (R.letters + 1) * (pc h).val)

/-- The code of a twist node is the twist code of its letter code. -/
theorem dcode_twist (o : Option (Fin R.letters)) (h : R.Perms) :
    R.dcode pc (.twist o h) = R.twistCode pc h (R.ocode o) := rfl

/-- Coding commutes with twisting the flat tokens. -/
theorem map_twistFT (h : R.Perms) (ts : List (Option (Fin R.letters))) :
    ∀ (n : ℕ) (os : List (Option (Fin R.letters))) (l : List (Option (Fin R.letters) ⊕ DNode R)),
      (R.twistFT h ts n os l).map (R.tokCode pc) =
        twistFTN (R.twistCode pc h) (ts.map R.ocode) n (os.map R.ocode) (l.map (R.tokCode pc))
  | _, [], _ => rfl
  | n, o :: os, l => by
    simp only [twistFT, List.map_cons, twistFTN]
    rw [map_twistFT h ts (n + 1) os, map_replLeaf _ (R.tokCode_inl pc) (R.tokCode_inr pc)]
    congr 2
    simp [tokCode, dcode_twist]
    cases ts[n]? <;> rfl

/-- The numeric canonical list of `V` is the coded slot types of its canonical slot word. -/
theorem canonN_eq (V : List (Fin R.letters)) :
    canonN (V.map Fin.val) = (R.slotTypes (canon V)).map R.ocode := by
  unfold canonN canon
  simp only [slotTypes, List.map_cons, ocode]
  congr 1
  induction V with
  | nil => rfl
  | cons a V ih => simp [plain, slotTypes, ocode, ih]

/-- **The step of a tree at one position, in numbers** (the flat word of `growAt`, `insertAt` and
`growAtGap`). -/
theorem flatOf_substTwist (h : R.Perms) (ν : DNode R) (T : DTree (DNode R))
    (ts N : List (Option (Fin R.letters))) (p : ℕ) (hp : p < T.leaves) (hts : ts.length = T.leaves)
    (hN : N.length = (R.dOutputs ν).length) :
    (flatOf (R.twistFrom laws h 0 (ts.take p) (DTree.subst p (DTree.star (R.distAlphabet laws) ν) T))
        (ts.take p ++ N ++ ts.drop (p + 1))).map (R.tokCode pc) =
      (substFTN (R.twistCode pc h) p (R.dcode pc ν) (N.map R.ocode)
        ((flatOf T ts).map (R.tokCode pc), ts.map R.ocode)).1 := by
  have hS : (DTree.star (R.distAlphabet laws) ν).leaves = N.length := by
    rw [DTree.leaves_star, hN]
  have hlv := DTree.leaves_subst p (DTree.star (R.distAlphabet laws) ν) T hp
  rw [R.flatOf_twistFrom laws h _ 0 _ _ (by simp; omega) (by simp; omega),
    flatOf_subst _ N hS.symm T ts p hp hts, R.flatOf_star laws ν N hN, R.map_twistFT pc,
    map_replLeaf _ (R.tokCode_inl pc) (R.tokCode_inr pc)]
  simp [substFTN, tokCode, List.map_take, List.map_drop, Function.comp_def]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
