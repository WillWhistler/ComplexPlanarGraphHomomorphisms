module

public import SymPlGH.Evaluation.Odd.Record.RawTreeParse
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintSpecEq
public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyRead

/-!
# The word of pieces read from the compressed cup tree

Lemma 15.24 (`v′ = P_U v`, the cup state compressed by the piece projections of
the word of pieces of the tree state), Lemma 15.17 (the piece selected on a letter is read at
the slot of its selecting reader), Lemma 15.23 (every perimeter letter has its own selected slot piece).

The compressed cup tree `vPrimeTree` adds, at every position of the word, a reader node at the selecting slot of the
position (`readOne`). In the flat preorder of the tree (`flatOf`) these reader nodes come in the order of the
positions: the cup tree has no reader nodes (`allNodes_cupTreeOf`, `flatPicks_cupTreeOf`), and every reader step
replaces the token of the leaf of its letter by the reader and its three leaves, after which no reader token follows
the leaf of the next letter (`ReadsBefore`, `readStep_flatPicks`). So the reader nodes of the compressed cup tree of
a shaped input read at every position are, in preorder, the letters of its word with their selecting slots
(`flatPicks_vPrime`), and the pieces at these slots, read from the preorder word of the second tree of its tree
input, are its word of pieces (`rawPieces_raw`, `rawPieces_pieceWord`; the programs `rawPiecesProgram`,
`rawPiecesInputProgram`).

* `DTree.AllNodes`, `DTree.flatPicks`, `DTree.ReadsBefore`.
* `RecordDatum.readSel`, `RecordDatum.flatPicks_vPrime`, `RecordDatum.pieceSel`, `RecordDatum.rawPieces`.
* `RecordDatum.rawPieces_raw`, `RecordDatum.rawPieces_pieceWord`, `RecordDatum.rawPiecesProgram`,
  `RecordDatum.rawPiecesInputProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PTree PhysTreeInput physTreeInputBits)

local notation "NL" => listBitEncoding natBitEncoding

namespace DTree

variable {ν α : Type}

mutual
/-- **Trees all of whose nodes satisfy a predicate.** -/
def AllNodes (P : ν → Prop) : DTree ν → Prop
  | leaf => True
  | node k cs => P k ∧ AllNodesL P cs
/-- Lists of trees all of whose nodes satisfy a predicate. -/
def AllNodesL (P : ν → Prop) : List (DTree ν) → Prop
  | [] => True
  | c :: cs => AllNodes P c ∧ AllNodesL P cs
end

mutual
/-- Substituting a tree whose nodes satisfy `P` into one whose nodes satisfy `P` keeps that
property. -/
theorem allNodes_subst (P : ν → Prop) {S : DTree ν} (hS : AllNodes P S) (p : ℕ) :
    ∀ T : DTree ν, AllNodes P T → AllNodes P (subst p S T)
  | leaf, _ => by
    simp only [subst]
    split_ifs
    · exact hS
    · trivial
  | node k cs, ⟨h1, h2⟩ => ⟨h1, allNodesL_substL P hS p cs h2⟩
/-- Substituting into a list of trees whose nodes satisfy `P` keeps that property. -/
theorem allNodesL_substL (P : ν → Prop) {S : DTree ν} (hS : AllNodes P S) (p : ℕ) :
    ∀ cs : List (DTree ν), AllNodesL P cs → AllNodesL P (substL p S cs)
  | [], _ => trivial
  | c :: cs, ⟨h1, h2⟩ => by
    simp only [substL]
    split_ifs
    · exact ⟨allNodes_subst P hS p c h1, h2⟩
    · exact ⟨h1, allNodesL_substL P hS (p - c.leaves) cs h2⟩
end

/-- A list of leaves has all nodes satisfying any predicate. -/
theorem allNodesL_replicate (P : ν → Prop) : ∀ m : ℕ, AllNodesL P (List.replicate m (leaf : DTree ν))
  | 0 => trivial
  | m + 1 => ⟨trivial, allNodesL_replicate P m⟩

/-- **The selected node tokens of a flat word**, in order. -/
def flatPicks {β γ δ : Type} (sel : γ → Option δ) (l : List (β ⊕ γ)) : List δ :=
  l.filterMap (Sum.elim (fun _ => none) sel)

/-- The flat picks of a concatenation are the concatenation of the flat picks. -/
theorem flatPicks_append {β γ δ : Type} (sel : γ → Option δ) (A B : List (β ⊕ γ)) :
    flatPicks sel (A ++ B) = flatPicks sel A ++ flatPicks sel B := List.filterMap_append

/-- A left entry contributes no flat pick. -/
theorem flatPicks_inl {β γ δ : Type} (sel : γ → Option δ) (b : β) (l : List (β ⊕ γ)) :
    flatPicks sel (Sum.inl b :: l) = flatPicks sel l := by
  simp only [flatPicks, List.filterMap_cons, Sum.elim_inl]

/-- A right entry contributes its selected pick. -/
theorem flatPicks_inr {β γ δ : Type} (sel : γ → Option δ) (k : γ) (l : List (β ⊕ γ)) :
    flatPicks sel (Sum.inr k :: l) = (sel k).toList ++ flatPicks sel l := by
  cases h : sel k <;> simp [flatPicks, h]

/-- A list of left entries has no flat picks. -/
theorem flatPicks_map_inl {β γ δ : Type} (sel : γ → Option δ) (l : List β) :
    flatPicks sel (l.map Sum.inl : List (β ⊕ γ)) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, flatPicks_inl, ih]

mutual
/-- **A tree with no selected node has no selected token.** -/
theorem flatPicks_eq_nil {δ : Type} (sel : ν → Option δ) :
    ∀ (T : DTree ν) (ts : List (Option α)), AllNodes (fun k => sel k = none) T → flatPicks sel (flatOf T ts) = []
  | leaf, ts, _ => by simp [flatOf, flatPicks]
  | node k cs, ts, ⟨h1, h2⟩ => by
    rw [flatOf, flatPicks_inr, h1, flatPicksL_eq_nil sel cs ts h2]
    rfl
/-- Flat tokens of trees whose nodes select nothing have no flat picks. -/
theorem flatPicksL_eq_nil {δ : Type} (sel : ν → Option δ) :
    ∀ (cs : List (DTree ν)) (ts : List (Option α)), AllNodesL (fun k => sel k = none) cs →
      flatPicks sel (flatOfL cs ts) = []
  | [], _, _ => rfl
  | c :: cs, ts, ⟨h1, h2⟩ => by
    rw [flatOfL, flatPicks_append, flatPicks_eq_nil sel c _ h1, flatPicksL_eq_nil sel cs _ h2]
    rfl
end

/-- **A flat word splits at each of its leaf tokens.** -/
theorem exists_leaf_split {β γ : Type} : ∀ (F : List (β ⊕ γ)) (p : ℕ), p < nLeaves F →
    ∃ (A : List (β ⊕ γ)) (t : β) (B : List (β ⊕ γ)), F = A ++ Sum.inl t :: B ∧ nLeaves A = p
  | [], p, h => by simp [nLeaves_nil] at h
  | Sum.inl b :: F, p, h => by
    rcases p with _ | p
    · exact ⟨[], b, F, rfl, nLeaves_nil⟩
    · rw [nLeaves_cons_inl] at h
      obtain ⟨A, t, B, rfl, hA⟩ := exists_leaf_split F p (by omega)
      exact ⟨Sum.inl b :: A, t, B, rfl, by rw [nLeaves_cons_inl, hA]⟩
  | Sum.inr k :: F, p, h => by
    rw [nLeaves_cons_inr] at h
    obtain ⟨A, t, B, rfl, hA⟩ := exists_leaf_split F p h
    exact ⟨Sum.inr k :: A, t, B, rfl, by rw [nLeaves_cons_inr, hA]⟩

/-- **Replacing the leaf token after a prefix with `p` leaves.** -/
theorem replLeaf_mid {β γ : Type} (S : List (β ⊕ γ)) (A : List (β ⊕ γ)) (t : β) (B : List (β ⊕ γ))
    (p : ℕ) (hA : nLeaves A = p) : replLeaf p S (A ++ Sum.inl t :: B) = A ++ (S ++ B) := by
  rw [replLeaf_append, ite_eq_right (by omega), Nat.sub_eq_zero_of_le (le_of_eq hA.symm)]
  simp [replLeaf]

/-- **All selected tokens of a flat word precede its leaf token `p`.** -/
def ReadsBefore {β γ δ : Type} (sel : γ → Option δ) (p : ℕ) (F : List (β ⊕ γ)) : Prop :=
  ∃ (A : List (β ⊕ γ)) (t : β) (B : List (β ⊕ γ)), F = A ++ Sum.inl t :: B ∧ nLeaves A = p ∧ flatPicks sel B = []

/-- **A flat word with no selected token has them all before each of its leaves.** -/
theorem readsBefore_of_nil {β γ δ : Type} (sel : γ → Option δ) (F : List (β ⊕ γ)) (hF : flatPicks sel F = [])
    (p : ℕ) (hp : p < nLeaves F) : ReadsBefore sel p F := by
  obtain ⟨A, t, B, rfl, hA⟩ := exists_leaf_split F p hp
  refine ⟨A, t, B, rfl, hA, ?_⟩
  rw [flatPicks_append, flatPicks_inl] at hF
  exact (List.append_eq_nil_iff.mp hF).2

/-- **Replacing an earlier leaf token by a node token and one leaf token keeps the selected tokens before a later
leaf.** -/
theorem readsBefore_replLeaf_one {β γ δ : Type} (sel : γ → Option δ) (k : γ) (b : β)
    (n q : ℕ) (hnq : n < q) (F : List (β ⊕ γ)) (hF : ReadsBefore sel q F) :
    ReadsBefore sel q (replLeaf n [Sum.inr k, Sum.inl b] F) := by
  obtain ⟨A, t, B, rfl, hA, hB⟩ := hF
  refine ⟨replLeaf n [Sum.inr k, Sum.inl b] A, t, B, ?_, ?_, hB⟩
  · rw [replLeaf_append, ite_eq_left (by omega)]
  · obtain ⟨A₁, t₁, A₂, rfl, hA₁⟩ := exists_leaf_split A n (by omega)
    rw [replLeaf_mid _ A₁ t₁ A₂ n hA₁]
    simp only [nLeaves_append, nLeaves_cons_inl, nLeaves_cons_inr, List.cons_append,
      List.nil_append] at hA ⊢
    omega

/-- Replacing a leaf by a one-node pattern keeps the flat picks. -/
theorem flatPicks_replLeaf_one {β γ δ : Type} (sel : γ → Option δ) (k : γ) (hk : sel k = none) (b : β)
    (n : ℕ) (F : List (β ⊕ γ)) : flatPicks sel (replLeaf n [Sum.inr k, Sum.inl b] F) = flatPicks sel F := by
  by_cases hn : n < nLeaves F
  · obtain ⟨A, t, B, rfl, hA⟩ := exists_leaf_split F n hn
    have hS : flatPicks sel [Sum.inr k, Sum.inl b] = [] := by
      rw [flatPicks_inr, hk, flatPicks_inl]
      rfl
    rw [replLeaf_mid _ A t B n hA, flatPicks_append, flatPicks_append, hS, flatPicks_append, flatPicks_inl]
    rfl
  · rw [replLeaf_of_le _ F n (by omega)]

/-- **Replacing a leaf token after which there is no selected token** appends the selected tokens of
the replacement. -/
theorem flatPicks_replLeaf {β γ δ : Type} (sel : γ → Option δ) (S : List (β ⊕ γ)) (p : ℕ)
    (F : List (β ⊕ γ)) (hF : ReadsBefore sel p F) :
    flatPicks sel (replLeaf p S F) = flatPicks sel F ++ flatPicks sel S := by
  obtain ⟨A, t, B, rfl, hA, hB⟩ := hF
  rw [replLeaf_mid S A t B p hA]
  simp only [flatPicks_append, flatPicks_inl, hB, List.append_nil]

/-- **A later leaf after a replacement at an earlier leaf**: it moves by the leaves of the
replacement, and no selected token follows it. -/
theorem readsBefore_replLeaf {β γ δ : Type} (sel : γ → Option δ) (S : List (β ⊕ γ)) (p q : ℕ)
    (F : List (β ⊕ γ)) (hF : ReadsBefore sel p F) (hpq : p < q) (hq : q < nLeaves F) :
    ReadsBefore sel (q - 1 + nLeaves S) (replLeaf p S F) := by
  obtain ⟨A, t, B, rfl, hA, hB⟩ := hF
  rw [replLeaf_mid S A t B p hA]
  rw [nLeaves_append, nLeaves_cons_inl] at hq
  obtain ⟨B₁, t', B₂, rfl, hB₁⟩ := exists_leaf_split B (q - p - 1) (by omega)
  refine ⟨A ++ (S ++ B₁), t', B₂, by simp, ?_, ?_⟩
  · simp only [nLeaves_append]
    omega
  · rw [flatPicks_append, flatPicks_inl] at hB
    exact (List.append_eq_nil_iff.mp hB).2

end DTree

namespace RecordDatum

open DTree

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The reader nodes**, with their letters and slots. -/
def readSel : DNode R → Option ((a : Fin R.letters) × Fin (R.readerCount a))
  | .read a i => some ⟨a, i⟩
  | _ => none

/-- Twisting the flat tokens keeps the read picks. -/
theorem flatPicks_twistFT (h : R.Perms) (ts : List (Option (Fin R.letters))) :
    ∀ (n : ℕ) (os : List (Option (Fin R.letters))) (F : List (Option (Fin R.letters) ⊕ DNode R)),
      flatPicks R.readSel (R.twistFT h ts n os F) = flatPicks R.readSel F
  | _, [], _ => rfl
  | n, o :: os, F => by
    rw [twistFT, flatPicks_twistFT h ts (n + 1) os,
      flatPicks_replLeaf_one R.readSel (.twist o h) rfl _ n F]

/-- Twisting the flat tokens preserves the reads-before condition. -/
theorem readsBefore_twistFT (h : R.Perms) (ts : List (Option (Fin R.letters))) (q : ℕ) :
    ∀ (n : ℕ) (os : List (Option (Fin R.letters))) (F : List (Option (Fin R.letters) ⊕ DNode R)),
      n + os.length ≤ q → ReadsBefore R.readSel q F → ReadsBefore R.readSel q (R.twistFT h ts n os F)
  | _, [], _, _, hF => hF
  | n, o :: os, F, hq, hF => by
    rw [List.length_cons] at hq
    rw [twistFT]
    exact readsBefore_twistFT h ts q (n + 1) os _ (by omega)
      (readsBefore_replLeaf_one R.readSel (.twist o h) _ n q (by omega) F hF)

/-! ## The letter positions after a reader step -/

/-- The letter positions increase. -/
theorem letterPos_lt_succ {β : Type} : ∀ (k : ℕ) (ts : List (Option β)), k + 1 < countSome ts →
    letterPos k ts < letterPos (k + 1) ts
  | _, [], h => by simp [countSome] at h
  | k, none :: ts, h => by
    have h' : k + 1 < countSome ts := by simpa [countSome] using h
    have := letterPos_lt_succ k ts h'
    simp only [letterPos]
    omega
  | 0, some _ :: ts, _ => by simp [letterPos]
  | k + 1, some _ :: ts, h => by
    have h' : k + 1 < countSome ts := by simp [countSome] at h ⊢; omega
    have := letterPos_lt_succ k ts h'
    simp only [letterPos]
    omega

/-- **The next letter after the three positions of a reader at a letter** is two positions later. -/
theorem letterPos_succ_insert {β : Type} (b : β) : ∀ (k : ℕ) (ts : List (Option β)), k + 1 < countSome ts →
    letterPos (k + 1) (ts.take (letterPos k ts) ++ [none, some b, none] ++ ts.drop (letterPos k ts + 1)) =
      letterPos (k + 1) ts + 2
  | _, [], h => by simp [countSome] at h
  | k, none :: ts, h => by
    have h' : k + 1 < countSome ts := by simpa [countSome] using h
    have ih := letterPos_succ_insert b k ts h'
    simp only [letterPos, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [ih]
  | 0, some c :: ts, _ => by
    simp [letterPos]
  | k + 1, some c :: ts, h => by
    have h' : k + 1 < countSome ts := by simp [countSome] at h ⊢; omega
    have ih := letterPos_succ_insert b k ts h'
    simp only [letterPos, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [ih]

/-! ## One reader step on the flat word -/

/-- The slot types of the canonical one-letter word are `none, some a, none`. -/
theorem slotTypes_canon_one (a : Fin R.letters) : R.slotTypes (canon [a]) = [none, some a, none] := rfl

/-- **A reader step at the letter `k`** appends its reader to the reader tokens of the flat word, and
no reader token follows the leaf of the next letter. -/
theorem readStep_flatPicks (T : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (hlv : T.leaves = ts.length) (k : ℕ) (hk : k < countSome ts) (a : Fin R.letters)
    (i : Fin (R.readerCount a)) (hR : ReadsBefore R.readSel (letterPos k ts) (flatOf T ts)) :
    flatPicks R.readSel (flatOf (R.growAt laws (T, ts) k 1 (.read a i) [a]).1
        (R.growAt laws (T, ts) k 1 (.read a i) [a]).2) = flatPicks R.readSel (flatOf T ts) ++ [⟨a, i⟩] ∧
      (k + 1 < countSome ts → ReadsBefore R.readSel
        (letterPos (k + 1) (R.growAt laws (T, ts) k 1 (.read a i) [a]).2)
        (flatOf (R.growAt laws (T, ts) k 1 (.read a i) [a]).1 (R.growAt laws (T, ts) k 1 (.read a i) [a]).2)) := by
  obtain ⟨hp, -⟩ := letterPos_lt k ts hk
  have hN : (R.slotTypes (canon [a])).length = (R.dOutputs (.read a i)).length := R.dOutputs_length_read a i
  have hS : (DTree.star (R.distAlphabet laws) (DNode.read a i)).leaves = (R.slotTypes (canon [a])).length := by
    rw [DTree.leaves_star, hN]
  have hsub := DTree.leaves_subst (letterPos k ts) (DTree.star (R.distAlphabet laws) (DNode.read a i)) T
    (by omega)
  have hflat : flatOf (R.growAt laws (T, ts) k 1 (.read a i) [a]).1 (R.growAt laws (T, ts) k 1 (.read a i) [a]).2 =
      R.twistFT 1 (ts.take (letterPos k ts) ++ R.slotTypes (canon [a]) ++ ts.drop (letterPos k ts + 1)) 0
        (ts.take (letterPos k ts))
        (replLeaf (letterPos k ts) (Sum.inr (DNode.read a i) :: (R.slotTypes (canon [a])).map Sum.inl)
          (flatOf T ts)) := by
    change flatOf (R.twistFrom laws 1 0 (ts.take (letterPos k ts))
      (DTree.subst (letterPos k ts) (DTree.star (R.distAlphabet laws) (.read a i)) T))
      (ts.take (letterPos k ts) ++ R.slotTypes (canon [a]) ++ ts.drop (letterPos k ts + 1)) = _
    rw [R.flatOf_twistFrom laws 1 _ 0 _ _ (by simp; omega) (by simp; omega),
      flatOf_subst _ _ hS.symm T ts _ (by omega) hlv.symm, R.flatOf_star laws _ _ hN]
  have hts' : (R.growAt laws (T, ts) k 1 (.read a i) [a]).2 =
      ts.take (letterPos k ts) ++ R.slotTypes (canon [a]) ++ ts.drop (letterPos k ts + 1) := rfl
  rw [hflat, hts', flatPicks_twistFT]
  refine ⟨?_, fun hk1 => ?_⟩
  · rw [flatPicks_replLeaf R.readSel _ _ _ hR, flatPicks_inr, flatPicks_map_inl]
    rfl
  · obtain ⟨hp1, -⟩ := letterPos_lt (k + 1) ts hk1
    have hlt := letterPos_lt_succ k ts hk1
    have hmid : letterPos (k + 1) (ts.take (letterPos k ts) ++ R.slotTypes (canon [a]) ++
        ts.drop (letterPos k ts + 1)) = letterPos (k + 1) ts - 1 +
          nLeaves (Sum.inr (DNode.read a i) :: (R.slotTypes (canon [a])).map Sum.inl) := by
      rw [slotTypes_canon_one, letterPos_succ_insert a k ts hk1]
      simp only [List.map_cons, List.map_nil, nLeaves_cons_inr, nLeaves_cons_inl, nLeaves_nil]
      omega
    rw [hmid]
    refine R.readsBefore_twistFT 1 _ _ 0 _ _ (by simp; omega) ?_
    exact readsBefore_replLeaf R.readSel _ _ _ _ hR hlt (by rw [nLeaves_flatOf]; omega)

/-! ## The cup tree has no reader node -/

/-- The star of a node satisfying `P` has all nodes satisfying `P`. -/
theorem allNodes_star (P : DNode R → Prop) (k : DNode R) (hk : P k) :
    AllNodes P (DTree.star (R.distAlphabet laws) k) :=
  ⟨hk, allNodesL_replicate P _⟩

/-- Twisting a tree keeps all nodes satisfying `P` when twist nodes satisfy it. -/
theorem allNodes_twistFrom (P : DNode R → Prop) (h : R.Perms) (hP : ∀ o, P (.twist o h)) :
    ∀ (n : ℕ) (os : List (Option (Fin R.letters))) (T : DTree (DNode R)), AllNodes P T →
      AllNodes P (R.twistFrom laws h n os T)
  | _, [], _, hT => hT
  | n, o :: os, T, hT => allNodes_twistFrom P h hP (n + 1) os _
      (allNodes_subst P (R.allNodes_star laws P _ (hP o)) n T hT)

/-- A cup step produces a tree whose nodes satisfy `P` when twist nodes satisfy it. -/
theorem allNodes_cupStep (P : DNode R → Prop) (hP : ∀ o h, P (.twist o h)) (hc : ∀ k g, P (.cup k g))
    (acc : DTree (DNode R) × List (Option (Fin R.letters))) (hacc : AllNodes P acc.1)
    {v w : List (Fin R.letters)} (B : Expr R.signature v w) (ℓ : Expr.Labels R.Perms R.readerCount B)
    (A : DTree (DNode R) × List (Option (Fin R.letters))) (hA : R.cupStep laws acc B ℓ = some A) :
    AllNodes P A.1 := by
  rcases B with _ | _ | _ | ⟨_, _⟩ | ⟨B₁, B₂⟩
  all_goals try cases hA
  rcases B₁ with _ | _ | _ | ⟨_, _⟩ | ⟨B₁₁, B₁₂⟩
  all_goals try cases hA
  rcases B₁₁ with _ | l | _ | ⟨_, _⟩ | ⟨_, _⟩
  all_goals try cases hA
  rcases B₁₂ with k | _ | _ | ⟨_, _⟩ | ⟨_, _⟩
  all_goals try cases hA
  rcases B₂ with _ | r | _ | ⟨_, _⟩ | ⟨_, _⟩
  all_goals try cases hA
  simp only [cupStep] at hA
  split_ifs at hA
  cases hA
  exact R.allNodes_twistFrom laws P _ (fun o => hP o _) 0 _ _
    (allNodes_subst P (R.allNodes_star laws P _ (hc _ _)) _ acc.1 hacc)

/-- **The cup tree of a cap system has only cup, twist and root nodes.** -/
theorem allNodes_cupTreeOf (P : DNode R → Prop) (hP : ∀ o h, P (.twist o h)) (hc : ∀ k g, P (.cup k g))
    (hr : P .cupRoot) : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
      (ℓ : Expr.Labels R.Perms R.readerCount e) (A : DTree (DNode R) × List (Option (Fin R.letters))),
      R.cupTreeOf laws e ℓ = some A → AllNodes P A.1 := by
  intro u v e
  induction e with
  | id w =>
    intro g A h
    simp only [cupTreeOf] at h
    split_ifs at h
    cases h
    exact R.allNodes_star laws P _ hr
  | comp B rest _ ihrest =>
    intro ℓ A h
    simp only [cupTreeOf] at h
    split_ifs at h
    cases hA : R.cupTreeOf laws rest ℓ.2.2 with
    | none =>
      rw [hA] at h
      cases h
    | some A' =>
      rw [hA, Option.bind_some] at h
      exact R.allNodes_cupStep laws P hP hc A' (ihrest _ _ hA) B _ A h
  | coupon k =>
    intro ℓ A h
    simp [cupTreeOf] at h
  | read a =>
    intro ℓ A h
    simp [cupTreeOf] at h
  | tensor f g _ _ =>
    intro ℓ A h
    simp [cupTreeOf] at h

/-- The flat tokens of a cup tree have no read picks. -/
theorem flatPicks_cupTreeOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (A : DTree (DNode R) × List (Option (Fin R.letters)))
    (h : R.cupTreeOf laws e ℓ = some A) : flatPicks R.readSel (flatOf A.1 A.2) = [] :=
  flatPicks_eq_nil R.readSel A.1 A.2
    (R.allNodes_cupTreeOf laws (fun k => R.readSel k = none) (fun _ _ => rfl) (fun _ _ => rfl) rfl e ℓ A h)

/-! ## The reader tokens of the compressed cup tree -/

/-- **The reader tokens of the compressed cup tree**, when every position has a selecting slot: the
letters of the word with these slots, in the order of the positions. -/
theorem flatPicks_vPrimeTree {w : List (Fin R.letters)} (vs : List (TreeVertex R.signature R.Perms))
    (sl : (q : Fin w.length) → Fin (R.readerCount w[q]))
    (hsl : ∀ q : Fin w.length, R.readSlot vs q.val = some (sl q).val) :
    ∀ (m k : ℕ) (acc : DTree (DNode R) × List (Option (Fin R.letters)))
      (V : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K), k + m = w.length →
      R.TreeRep laws V (some acc) →
      (k < w.length → ReadsBefore R.readSel (letterPos k acc.2) (flatOf acc.1 acc.2)) →
      flatPicks R.readSel (flatOf (R.vPrimeTree laws vs ((List.finRange w.length).drop k) acc).1
          (R.vPrimeTree laws vs ((List.finRange w.length).drop k) acc).2) =
        flatPicks R.readSel (flatOf acc.1 acc.2) ++
          ((List.finRange w.length).drop k).map fun q => ⟨w[q], sl q⟩
  | 0, k, acc, V, hk, _, _ => by
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp [vPrimeTree]
  | m + 1, k, acc, V, hk, hV, hR => by
    have hkn : k < w.length := by omega
    have hd : (List.finRange w.length).drop k =
        (⟨k, hkn⟩ : Fin w.length) :: (List.finRange w.length).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    obtain ⟨hlv, hcnt⟩ := R.stepFacts_of_rep laws hV
    have hro : R.readOne laws (w := w) acc ⟨k, hkn⟩ (sl ⟨k, hkn⟩).val =
        R.growAt laws acc k 1 (.read w[(⟨k, hkn⟩ : Fin w.length)] (sl ⟨k, hkn⟩)) [w[(⟨k, hkn⟩ : Fin w.length)]] := by
      unfold readOne
      rw [dite_eq_left (sl ⟨k, hkn⟩).isLt]
    obtain ⟨V', hV', -⟩ := R.rep_readOne laws V V acc hV ⟨k, hkn⟩ (sl ⟨k, hkn⟩).val
    rw [hd, vPrimeTree, hsl ⟨k, hkn⟩]
    obtain ⟨T, ts⟩ := acc
    obtain ⟨h1, h2⟩ := R.readStep_flatPicks laws T ts hlv k (by rw [hcnt]; exact hkn)
      w[(⟨k, hkn⟩ : Fin w.length)] (sl ⟨k, hkn⟩) (hR hkn)
    dsimp only
    rw [flatPicks_vPrimeTree vs sl hsl m (k + 1) _ V' (by omega) hV' (fun hk1 => ?_)]
    · rw [hro, h1, List.map_cons, List.append_assoc]
      rfl
    · rw [hro]
      exact h2 (by rw [hcnt]; exact hk1)

/-- **The reader tokens of the compressed cup tree of a shaped input** whose positions all have a selecting slot:
the letters of its word with these slots, in the order of the positions. -/
theorem flatPicks_vPrime (x : ShapedInput R) (vs : List (TreeVertex R.signature R.Perms))
    (sl : (q : Fin x.word.length) → Fin (R.readerCount x.word[q]))
    (hsl : ∀ q : Fin x.word.length, R.readSlot vs q.val = some (sl q).val)
    (B : DTree (DNode R) × List (Option (Fin R.letters))) (hB : R.cupTreeOf laws x.caps x.capLabels = some B) :
    flatPicks R.readSel (flatOf (R.vPrimeTree laws (w := x.word) vs (List.finRange x.word.length) B).1
        (R.vPrimeTree laws (w := x.word) vs (List.finRange x.word.length) B).2) =
      (List.finRange x.word.length).map fun q => ⟨x.word[q], sl q⟩ := by
  have hv := R.cupRep_treeRep laws _ _ (R.cupTreeOf_rep laws x.isCaps x.capLabels)
  rw [hB] at hv
  obtain ⟨hlv, hcnt⟩ := R.stepFacts_of_rep laws hv
  have h0 := R.flatPicks_cupTreeOf laws x.caps x.capLabels B hB
  have key := R.flatPicks_vPrimeTree laws vs sl hsl x.word.length 0 B _ (by omega) hv (fun hk => ?_)
  · rw [List.drop_zero, h0, List.nil_append] at key
    exact key
  · refine readsBefore_of_nil R.readSel _ h0 _ ?_
    rw [nLeaves_flatOf, hlv]
    exact (letterPos_lt 0 B.2 (by rw [hcnt]; exact hk)).1

/-! ## The word of pieces from the tree input -/

/-- **The piece of a physical node**: the piece at the slot of a reader node, nothing at the other nodes. -/
def pieceSel {p : ℕ} (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p) :
    PNode R → Option ℕ
  | .inner _ (.read a i) => some (pieceAt a (some i)).val
  | _ => none

/-- **The word of pieces read from a preorder word of node codes**: the pieces of its reader nodes, in order. -/
def rawPieces (C : R.PhysCodes) {p : ℕ} (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p)
    (pre : List (Fin C.nodes)) : List ℕ :=
  pre.filterMap fun k => R.pieceSel pieceAt (C.dec k)

/-- Selecting the pieces of the read picks maps them to the pieces at their slots. -/
theorem filterMap_pieceSel {p : ℕ} (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p)
    (s : Bool) (F : List (Option (Fin R.letters) ⊕ DNode R)) :
    (F.map (R.physTok s)).filterMap (R.pieceSel pieceAt) =
      (flatPicks R.readSel F).map fun t => (pieceAt t.1 (some t.2)).val := by
  induction F with
  | nil => rfl
  | cons t F ih =>
    rcases t with o | ν
    · rw [flatPicks_inl, ← ih]
      rfl
    · rw [flatPicks_inr, List.map_append, ← ih]
      cases ν <;> rfl

/-- The preorder of the physical root of a flat tree is the root followed by the physical tokens. -/
theorem preorder_physRootOf_flat (s : Bool) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) :
    (R.physRootOf s T ts).preorder = PNode.root s :: (flatOf T ts).map (R.physTok s) := by
  change PNode.root s :: ((R.physOf s T ts).preorder ++ []) = _
  rw [List.append_nil, R.preorder_physOf]

/-- **The word of pieces of a shaped input read at every position** (Lemmas 15.17 and 15.24), read from the
second tree of its tree input when both trees are actual: the pieces at the reader nodes of the compressed cup tree,
in preorder. -/
theorem rawPieces_raw (P : PhaseRecipe R laws) {d : ℕ} (pc : R.Perms → Fin d) (hpc : Function.Injective pc)
    (x : ShapedInput R) (hx : x.IsRead)
    (ht : (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome)
    {p : ℕ} (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p) :
    R.rawPieces (R.physCodes pc hpc) pieceAt ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1 =
      (treeSel R.slotAct (R.pieceOfTable pieceAt) x.tree x.treeLabels).map Fin.val := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp ht.1
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp ht.2
  obtain ⟨sl, hsl, hsel⟩ := hx.treeSel_eq pieceAt
  have hraw : ((R.recordTreeEncodingV laws P pc hpc R.slotAct).raw x).2.1 =
      PTree.preorder (PTree.map (R.physCodes pc hpc).enc (R.physRootOf true
        (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
          (List.finRange x.word.length) B).1
        (R.vPrimeTree laws (w := x.word) (treeVertices R.slotAct x.tree x.treeLabels)
          (List.finRange x.word.length) B).2)) := by
    simp only [recordTreeEncodingV, rawTreesV, hA, hB]
  have hdec : (fun k => R.pieceSel pieceAt ((R.physCodes pc hpc).dec k)) ∘ (R.physCodes pc hpc).enc =
      R.pieceSel pieceAt := by
    funext n
    simp only [Function.comp_apply, (R.physCodes pc hpc).dec_enc]
  rw [hraw, hsel, rawPieces, PTree.preorder_map, List.filterMap_map, hdec, preorder_physRootOf_flat,
    List.filterMap_cons_none rfl, filterMap_pieceSel, R.flatPicks_vPrime laws x _ sl hsl B hB, List.map_map,
    List.ofFn_eq_map, List.map_map]
  rfl

/-! ## The programs -/

/-- **The program of the word of pieces** on a preorder word of node codes. -/
def rawPiecesProgram (C : R.PhysCodes) {p : ℕ}
    (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p) :
    Program (List (Fin C.nodes)) (List ℕ) (listBitEncoding (finBitEncoding C.nodes)) NL :=
  letI : Inhabited (Fin C.nodes) := ⟨C.enc (.root true)⟩
  (compactOptionFramedList natBitEncoding 0).comp
    (mapFramedList (finiteFunctionProgram (finBitEncoding C.nodes) (optionBitEncoding natBitEncoding)
      fun k => R.pieceSel pieceAt (C.dec k)))

/-- Running `rawPiecesProgram` computes the raw pieces of a preorder. -/
theorem rawPiecesProgram_run (C : R.PhysCodes) {p : ℕ}
    (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p) (pre : List (Fin C.nodes)) :
    (R.rawPiecesProgram C pieceAt).run pre = R.rawPieces C pieceAt pre := by
  simp only [rawPiecesProgram, Program.comp_run, mapFramedList_run, finiteFunctionProgram_run,
    compactOptionFramedList_run, List.filterMap_map, Function.id_comp, rawPieces]

/-- **The program of the word of pieces on the tree input** of the tree format with the compressed cup tree. -/
def rawPiecesInputProgram (P : PhaseRecipe R laws) {d : ℕ} (pc : R.Perms → Fin d) (hpc : Function.Injective pc)
    (act : R.Perms → Fin R.letters → ℕ → ℕ) {p : ℕ}
    (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p) :
    Program (PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc act).frame)
        (R.recordTreeEncodingV laws P pc hpc act).T P.spinors.size) (List ℕ)
      (physTreeInputBits (F := (R.recordTreeEncodingV laws P pc hpc act).frame)
        (R.recordTreeEncodingV laws P pc hpc act).T P.spinors.size) NL :=
  (R.rawPiecesProgram (R.physCodes pc hpc) pieceAt).comp ((projectFirst _ _).comp (projectSecond _ _))

/-- Running `rawPiecesInputProgram` computes the raw pieces of the raw input. -/
theorem rawPiecesInputProgram_run (P : PhaseRecipe R laws) {d : ℕ} (pc : R.Perms → Fin d)
    (hpc : Function.Injective pc) (act : R.Perms → Fin R.letters → ℕ → ℕ) {p : ℕ}
    (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p)
    (raw : PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc act).frame)
      (R.recordTreeEncodingV laws P pc hpc act).T P.spinors.size) :
    (R.rawPiecesInputProgram laws P pc hpc act pieceAt).run raw = R.rawPieces (R.physCodes pc hpc) pieceAt raw.2.1 := by
  simp only [rawPiecesInputProgram, Program.comp_run, rawPiecesProgram_run]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
