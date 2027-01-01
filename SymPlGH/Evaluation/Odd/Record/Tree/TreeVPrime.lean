module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEncodingRecord
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelection

/-!
# The compressed cup tree `v′ = P_U v`

Theorem 15.20 and Lemma 15.24 (the cup state compressed by the piece projections of
the word of pieces of the tree state), Lemma 15.17 (the projection onto the piece
at reader slot `i` is the reader `Θ_i`).

At every position of the word whose recorded reader slots (`treeReaderAt`, transported by
`slotAct`) are not empty, the cup tree gets a reader node for the last slot (`vPrimeTree`). Its value
is `P_U v` for the product `P_U` of these readers at their positions. When every such reader fixes
the tree state (`ReadFixed`), `(P_U v)^* u = v^* u` (`rep_vPrimeTree`), so the coefficient of the trees
`u` and `v′` is the entry at every input of the domain of the phase data (`recordTreeEncodingV_correctAt`;
`recordTreeEncodingV_correct` when every input is in the domain).

* `readSlot`, `readOne`, `vPrimeTree`, `ReadFixed`, `TreeReadFixed`.
* `recordTreeEncodingV`, `recordTreeEncodingV_correctAt`, `recordTreeEncodingV_validAt`,
  `recordTreeEncodingV_correct`, `recordTreeEncodingV_valid`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (PTree physTreeCoefficient PhysTreeValid)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The selecting reader slot at a position: the last recorded slot. -/
def readSlot (vs : List (TreeVertex R.signature R.Perms)) (q : ℕ) : Option ℕ :=
  (treeReaderAt vs q).getLast?

/-- **A reader node for the slot `i` at the letter at position `q`**, when `i` is a slot of it. -/
def readOne {w : List (Fin R.letters)} (acc : DTree (DNode R) × List (Option (Fin R.letters)))
    (q : Fin w.length) (i : ℕ) : DTree (DNode R) × List (Option (Fin R.letters)) :=
  if h : i < R.readerCount w[q] then R.growAt laws acc q.val 1 (.read w[q] ⟨i, h⟩) [w[q]] else acc

/-- **The compressed cup tree**: reader nodes at the positions of `qs` with a selecting slot. -/
def vPrimeTree {w : List (Fin R.letters)} (vs : List (TreeVertex R.signature R.Perms)) :
    List (Fin w.length) → DTree (DNode R) × List (Option (Fin R.letters)) →
      DTree (DNode R) × List (Option (Fin R.letters))
  | [], acc => acc
  | q :: qs, acc =>
      vPrimeTree vs qs (match R.readSlot vs q.val with
        | some i => R.readOne laws (w := w) acc q i
        | none => acc)

/-- **The reader `Θ_i` at the position `q` fixes the map `U`.** -/
def ReadFixed {w : List (Fin R.letters)} (U : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (q i : ℕ) : Prop :=
  ∀ (l : List (Fin R.letters)) (a : Fin R.letters) (r : List (Fin R.letters))
    (h : w = (l ++ [a]) ++ r), l.length = q → ∀ hi : i < R.readerCount a,
      R.growOp laws l r (R.wordReader a ⟨i, hi⟩) *
          (h ▸ U : Matrix (R.Reg × WordIdx R.letterDim ((l ++ [a]) ++ r)) (R.Reg × Unit) L.K) =
        (h ▸ U : Matrix (R.Reg × WordIdx R.letterDim ((l ++ [a]) ++ r)) (R.Reg × Unit) L.K)

include laws in
/-- The word reader of a slot is self-adjoint. -/
theorem adj_wordReader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.adj (R.wordReader a i) = R.wordReader a i := by
  unfold wordReader
  rw [RecordDatum.adj_submatrix, laws.reader_herm]

/-- A word splits at a position into a prefix of that length, the letter there and the rest. -/
theorem exists_split_at {w : List (Fin R.letters)} (q : Fin w.length) :
    ∃ (l : List (Fin R.letters)) (r : List (Fin R.letters)), w = (l ++ [w[q]]) ++ r ∧ l.length = q.val :=
  ⟨w.take q.val, w.drop (q.val + 1), by simp, by simp⟩

/-- The word reader of a slot is right linear for the passage of its letter. -/
theorem rightLin_wordReader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [a])
      (wordPassage (R.refPassage laws) [a]) (R.wordReader a i) := by
  have h := R.term_rightLin laws (Expr.read a) ((1 : R.Perms), i)
  change RightLin _ _ _ (R.termX laws (Expr.read a) ((1 : R.Perms), i)) at h
  rw [R.atUnit_term_read laws, ite_eq_left rfl] at h
  exact h

/-- One reader at a split position, on a representing tree; it keeps the pairing with `U` when it
fixes `U`. -/
theorem rep_readSplit {l r : List (Fin R.letters)} {a : Fin R.letters} (i : Fin (R.readerCount a))
    (U V : Matrix (R.Reg × WordIdx R.letterDim ((l ++ [a]) ++ r)) (R.Reg × Unit) L.K)
    (acc : DTree (DNode R) × List (Option (Fin R.letters))) (hV : R.TreeRep laws V (some acc)) :
    ∃ V' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ [a]) ++ r)) (R.Reg × Unit) L.K,
      R.TreeRep laws V' (some (R.growAt laws acc l.length 1 (.read a i) [a])) ∧
        (R.growOp laws l r (R.wordReader a i) * U = U → R.adj V' * U = R.adj V * U) := by
  refine ⟨(R.growOp laws l r (R.wordReader a i) : Matrix (R.Reg × WordIdx R.letterDim ((l ++ [a]) ++ r))
    (R.Reg × WordIdx R.letterDim ((l ++ [a]) ++ r)) L.K) * V, ?_, fun hfix => ?_⟩
  · exact R.rep_growAt laws rfl _ 1 (R.twisted_wordReader laws _ _) (R.rightLin_wordReader laws a i)
      (.read a i) rfl rfl (fun e js => rfl) V acc hV
  · rw [R.adj_mul, Matrix.mul_assoc, R.adj_growOp laws, R.adj_wordReader laws, hfix]

/-- **One reader at a position**, on a representing tree; it keeps the pairing with `U` when it
fixes `U`. -/
theorem rep_readOne {w : List (Fin R.letters)}
    (U V : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (acc : DTree (DNode R) × List (Option (Fin R.letters))) (hV : R.TreeRep laws V (some acc))
    (q : Fin w.length) (i : ℕ) :
    ∃ V' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K,
      R.TreeRep laws V' (some (R.readOne laws acc q i)) ∧
        (R.ReadFixed laws U q.val i → R.adj V' * U = R.adj V * U) := by
  unfold readOne
  split_ifs with hi
  · obtain ⟨l, r, hw, hl⟩ := R.exists_split_at q
    have key : ∀ (a : Fin R.letters) (hi' : i < R.readerCount a) (w' : List (Fin R.letters))
        (hw' : w' = (l ++ [a]) ++ r) (U' V' : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × Unit) L.K),
        R.TreeRep laws V' (some acc) →
        ∃ V'' : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × Unit) L.K,
          R.TreeRep laws V'' (some (R.growAt laws acc l.length 1 (.read a ⟨i, hi'⟩) [a])) ∧
            (R.ReadFixed laws U' l.length i → R.adj V'' * U' = R.adj V' * U') := by
      intro a hi' w' hw' U' V' hV'
      subst hw'
      obtain ⟨V'', h1, h2⟩ := R.rep_readSplit laws ⟨i, hi'⟩ U' V' acc hV'
      exact ⟨V'', h1, fun hfix' => h2 (hfix' l a r rfl rfl hi')⟩
    have := key w[q] hi w hw U V hV
    rwa [hl] at this
  · exact ⟨V, hV, fun _ => rfl⟩

/-- **The compressed cup tree represents a map**, with the same pairing with `U` when every
selecting reader fixes `U`. -/
theorem rep_vPrimeTree {w : List (Fin R.letters)} (vs : List (TreeVertex R.signature R.Perms))
    (U : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    ∀ (qs : List (Fin w.length)) (acc : DTree (DNode R) × List (Option (Fin R.letters)))
      (V : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K),
      R.TreeRep laws V (some acc) →
      ∃ V' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K,
        R.TreeRep laws V' (some (R.vPrimeTree laws vs qs acc)) ∧
          ((∀ (q : Fin w.length) (i : ℕ), R.readSlot vs q.val = some i → R.ReadFixed laws U q.val i) →
            R.adj V' * U = R.adj V * U)
  | [], acc, V, hV => ⟨V, hV, fun _ => rfl⟩
  | q :: qs, acc, V, hV => by
    simp only [vPrimeTree]
    cases hs : R.readSlot vs q.val with
    | none => exact rep_vPrimeTree vs U qs acc V hV
    | some i =>
      obtain ⟨V₁, h₁, e₁⟩ := R.rep_readOne laws U V acc hV q i
      obtain ⟨V₂, h₂, e₂⟩ := rep_vPrimeTree vs U qs _ V₁ h₁
      exact ⟨V₂, h₂, fun hfix => (e₂ hfix).trans (e₁ (hfix q i hs))⟩

/-- **Every selecting reader of a shaped input fixes its tree state** (`P_U u = u`), for the slot
transport `act`. -/
def TreeReadFixed (act : R.Perms → Fin R.letters → ℕ → ℕ) (x : ShapedInput R) : Prop :=
  ∀ (q : Fin x.word.length) (i : ℕ),
    R.readSlot (treeVertices act x.tree x.treeLabels) q.val = some i →
      R.ReadFixed laws (R.termX laws x.tree x.treeLabels) q.val i

/-- **The two trees `u` and `v′` of a shaped input.** -/
def rawTreesV (act : R.Perms → Fin R.letters → ℕ → ℕ) (x : ShapedInput R) :
    PTree (PNode R) × PTree (PNode R) :=
  match R.treeOf laws x.tree x.treeLabels, R.cupTreeOf laws x.caps x.capLabels with
  | some A, some B =>
      let B' := R.vPrimeTree laws (w := x.word) (treeVertices act x.tree x.treeLabels)
        (List.finRange x.word.length) B
      (R.physRootOf false A.1 A.2, R.physRootOf true B'.1 B'.2)
  | _, _ => (R.zeroRoot false x.word, R.zeroRoot true x.word)

/-- **The tree format of a record with the compressed cup tree** `v′ = P_U v`. -/
def recordTreeEncodingV (P : PhaseRecipe R laws) {d : ℕ} (pc : R.Perms → Fin d)
    (hpc : Function.Injective pc) (act : R.Perms → Fin R.letters → ℕ → ℕ) : TreeEncoding P where
  phys := R.physSites
  rootLine := R.physRoot
  rootLine_dim := by rw [R.spin_physRoot, Fintype.card_fin]
  letterOf := R.physLetter
  letterOf_dim := R.spin_physLetter
  base := R.physLetter ∘ P.siteLetter
  T := R.physAlphabet laws (R.physCodes pc hpc) P.L' (R.treeRing laws P)
  raw x := (PTree.preorder (PTree.map (R.physCodes pc hpc).enc (R.rawTreesV laws act x).1),
    PTree.preorder (PTree.map (R.physCodes pc hpc).enc (R.rawTreesV laws act x).2), P.overlapInput x)
  raw_pair _ := rfl
  reading i j := if h : i < R.rdim ∧ j < R.rdim then
    P.ι (R.reading ⟨j, h.2⟩ * R.unit ⟨i, h.1⟩) else 0

/-- **The tree format with `v′` is correct at an input of the domain** (Theorem 15.20 and Lemma 15.24): at a shaped
input of the domain of the phase data passing the gate whose selecting readers fix the tree state, the
coefficient of the two trees is the entry. -/
theorem recordTreeEncodingV_correctAt (P : PhaseRecipe R laws) {d : ℕ} (pc : R.Perms → Fin d)
    (hpc : Function.Injective pc) (act : R.Perms → Fin R.letters → ℕ → ℕ) (x : ShapedInput R) (hx : P.dom x)
    (hg : x.gate) (hfix : R.TreeReadFixed laws act x) :
    physTreeCoefficient (F := (R.recordTreeEncodingV laws P pc hpc act).frame)
        (R.recordTreeEncodingV laws P pc hpc act).T P.conj' (R.recordTreeEncodingV laws P pc hpc act).reading
        ((R.recordTreeEncodingV laws P pc hpc act).raw x) =
      P.ι (R.recordOf laws x.expr x.labels) := by
  have hr := R.rdim_pos laws
  have hu := (R.treeOf_rep_flat laws x.isTree x.treeLabels).1
  have hv := R.cupRep_treeRep laws _ _ (R.cupTreeOf_rep laws x.isCaps x.capLabels)
  change physTreeCoefficient (F := ⟨R.physSites, R.physRoot, P.sites, R.physLetter ∘ P.siteLetter⟩)
    (R.physAlphabet laws (R.physCodes pc hpc) P.L' (R.treeRing laws P)) P.conj'
    (R.recordTreeEncodingV laws P pc hpc act).reading
    (PTree.preorder (PTree.map (R.physCodes pc hpc).enc (R.rawTreesV laws act x).1),
      PTree.preorder (PTree.map (R.physCodes pc hpc).enc (R.rawTreesV laws act x).2),
      P.overlapInput x) = P.ι (R.recordOf laws (Expr.comp x.tree x.caps)
        (x.rootLabel, x.treeLabels, x.capLabels))
  rw [R.recordOf_shaped laws, ite_eq_left (show x.rootLabel = 1 ∧
    R.topLabel x.caps x.capLabels * R.topLabel x.tree x.treeLabels = 1 from hg)]
  have hzero : ∀ (hz : R.shapedX laws x.tree x.caps x.treeLabels x.capLabels = 0),
      P.ι (∑ i, R.reading i * R.shapedCoeff laws x.tree x.caps x.treeLabels x.capLabels i) = 0 := by
    intro hz
    simp [shapedCoeff, hz]
  cases hA : R.treeOf laws x.tree x.treeLabels with
  | none =>
    rw [hA, R.treeRep_none] at hu
    have hz : R.shapedX laws x.tree x.caps x.treeLabels x.capLabels = 0 := by
      unfold shapedX
      simp only [termX] at hu
      rw [hu, Matrix.mul_zero]
    simp only [rawTreesV, hA]
    rw [R.coefficient_zero laws, hzero hz]
  | some A =>
    cases hB : R.cupTreeOf laws x.caps x.capLabels with
    | none =>
      rw [hB, R.treeRep_none] at hv
      have hc : R.termX laws x.caps x.capLabels = 0 := by
        have := congrArg R.adj hv
        rw [R.adj_adj laws] at this
        rw [this]
        ext p q
        simp [adj]
      have hz : R.shapedX laws x.tree x.caps x.treeLabels x.capLabels = 0 := by
        unfold shapedX
        simp only [termX] at hc
        rw [hc, Matrix.zero_mul]
      simp only [rawTreesV, hA, hB]
      rw [R.coefficient_zero laws, hzero hz]
    | some B =>
      rw [hA] at hu
      rw [hB] at hv
      obtain ⟨V', hV', e⟩ := R.rep_vPrimeTree laws (treeVertices act x.tree x.treeLabels)
        (R.termX laws x.tree x.treeLabels) (List.finRange x.word.length) B _ hv
      have e' := e hfix
      simp only [rawTreesV, hA, hB]
      obtain ⟨T, ts⟩ := A
      rw [R.coefficient_physRoot laws hr (R.physCodes pc hpc) P.L' (R.treeRing laws P)
        (R.physLetter ∘ P.siteLetter) (P.overlapInput x)
        (by rw [← List.map_map, P.overlap_word x hx]) P.conj' (fun z => R.conj'_conj' laws P _)
        _ _ _ T _ ts _ hu hV']
      have hread : ∀ i j : R.Reg, (R.recordTreeEncodingV laws P pc hpc act).reading i.val j.val =
          P.ι (R.reading j * R.unit i) := by
        intro i j
        simp [recordTreeEncodingV, i.isLt, j.isLt]
      have hin : ∀ i j : R.Reg, ∑ r : R.Reg, ∑ y : WordIdx R.letterDim x.word,
          R.conj (V' (r, y) (j, ())) * R.termX laws x.tree x.treeLabels (r, y) (i, ()) =
          R.shapedX laws x.tree x.caps x.treeLabels x.capLabels (j, ()) (i, ()) := by
        intro i j
        have h1 := congrFun (congrFun e' (j, ())) (i, ())
        rw [R.adj_adj laws] at h1
        unfold shapedX
        rw [← h1, Matrix.mul_apply, Fintype.sum_prod_type]
        simp [adj]
      simp only [hread, hin, treeRing, ← map_mul, ← map_sum]
      congr 1
      simp only [shapedCoeff, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The tree input with `v′` of a shaped input of the domain is well formed.** -/
theorem recordTreeEncodingV_validAt (P : PhaseRecipe R laws) {d : ℕ} (pc : R.Perms → Fin d)
    (hpc : Function.Injective pc) (act : R.Perms → Fin R.letters → ℕ → ℕ) (x : ShapedInput R) (hx : P.dom x) :
    PhysTreeValid (F := (R.recordTreeEncodingV laws P pc hpc act).frame) (R.recordTreeEncodingV laws P pc hpc act).T
      P.spinors ((R.recordTreeEncodingV laws P pc hpc act).raw x) := by
  have hu := (R.treeOf_rep_flat laws x.isTree x.treeLabels).1
  have hv := R.cupRep_treeRep laws _ _ (R.cupTreeOf_rep laws x.isCaps x.capLabels)
  refine ⟨?_, ?_, P.overlapValid x⟩
  · change ∃ u, SymPlGH.Evaluation.Odd.Phase.evalTree
      (R.physAlphabet laws (R.physCodes pc hpc) P.L' (R.treeRing laws P))
      (PTree.preorder (PTree.map (R.physCodes pc hpc).enc (R.rawTreesV laws act x).1)) = some u ∧
      u.1 = (R.physCodes pc hpc).encE .root ∧
      u.2.1 = R.physRoot :: (P.overlapInput x).1.map (R.physLetter ∘ P.siteLetter)
    rw [← List.map_map, P.overlap_word x hx]
    unfold rawTreesV
    split
    · rename_i A B hA hB
      rw [hA] at hu
      exact R.physRootOf_valid laws _ _ _ false _ A.1 A.2 hu
    · exact R.zeroRoot_valid laws _ _ _ false x.word
  · change ∃ v, SymPlGH.Evaluation.Odd.Phase.evalTree
      (R.physAlphabet laws (R.physCodes pc hpc) P.L' (R.treeRing laws P))
      (PTree.preorder (PTree.map (R.physCodes pc hpc).enc (R.rawTreesV laws act x).2)) = some v ∧
      v.1 = (R.physCodes pc hpc).encE .root ∧
      v.2.1 = R.physRoot :: (P.overlapInput x).1.map (R.physLetter ∘ P.siteLetter)
    rw [← List.map_map, P.overlap_word x hx]
    unfold rawTreesV
    split
    · rename_i A B hA hB
      rw [hB] at hv
      obtain ⟨V', hV', -⟩ := R.rep_vPrimeTree laws (treeVertices act x.tree x.treeLabels)
        (R.termX laws x.tree x.treeLabels) (List.finRange x.word.length) B _ hv
      exact R.physRootOf_valid laws _ _ _ true _ _ _ hV'
    · exact R.zeroRoot_valid laws _ _ _ true x.word

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
