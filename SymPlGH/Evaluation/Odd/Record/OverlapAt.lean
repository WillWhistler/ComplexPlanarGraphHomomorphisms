module

public import SymPlGH.Evaluation.Odd.Record.TupleProgram
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Relabel

/-!
# The overlap of the pair of a record input is the overlap of Lemma 15.21

Lemma 15.24, with Lemma 15.21 and Theorem 15.22 evaluating the overlap of the two products with their scalar
factors.

`pairOverlap` (the overlap `ψ_Q^* ψ_P` summed over the basis tuples of the word of pieces) is the overlap
`overlapValue` of Lemma 15.21 of the raw pair (summed over the assignments of the word of sites): both are sums
over the valid index lists of the word (`sum_assignment_eq`, `sum_wordIdx_eq`) when the word of pieces is live, and
the coordinate of a product at the index list of an assignment is `productValue` (`listProductValue_lettersOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList Block productValue overlapValue lettersOf
  getD_lettersOf letterAt parityAt sum_assignment_eq)
open scoped BigOperators

variable {L' : ExactFieldPresentation} {S : SiteAlphabet}

/-- **The coordinate of a product at the index list of an assignment** is `productValue`. -/
theorem listProductValue_lettersOf (spinors : SpinorList L' S) {word : List (Fin S.types)}
    (blocks : List (Block spinors.size)) (x : SymPlGH.Evaluation.Odd.Overlap.Assignment (S := S) word) :
    listProductValue spinors word blocks (lettersOf x) = productValue spinors blocks x := by
  unfold listProductValue productValue Overlap.koszulExponent
  have hpar : (fun q => if h : q < word.length then S.parity word[q] ((lettersOf x).getD q 0) else 0) =
      parityAt x := by
    funext q
    unfold parityAt
    by_cases h : q < word.length
    · simp only [h, ↓reduceDIte, getD_lettersOf, letterAt]
    · simp [h]
  have hpq : ∀ q, (if h : q < word.length then S.parity word[q] ((lettersOf x).getD q 0) else 0) =
      parityAt x q := fun q => congrFun hpar q
  simp only [hpq]
  congr 1
  congr 1
  refine List.map_congr_left fun β _ => ?_
  congr 1
  refine List.map_congr_left fun p _ => ?_
  exact getD_lettersOf x p

/-- **Sums over basis tuples are sums over the valid index lists.** -/
theorem sum_wordIdx_eq {K : Type} [AddCommMonoid K] {p : ℕ} (spin : Fin p → ℕ) (U : List (Fin p))
    {word : List (Fin S.types)} (hlen : word.length = U.length)
    (hspin : ∀ q (h1 : q < word.length) (h2 : q < U.length), S.spin word[q] = spin U[q])
    (F : List ℕ → K) :
    ∑ s : WordIdx spin U, F (wordIdxNats s) = ∑ y ∈ Overlap.Factor.validLists word, F y := by
  classical
  refine Finset.sum_bij (fun s _ => wordIdxNats s) (fun s _ => ?_) (fun s _ s' _ h => ?_) (fun y hy => ?_)
    (fun _ _ => rfl)
  · rw [Overlap.Factor.mem_validLists]
    refine ⟨by rw [length_wordIdxNats, hlen], fun j hj ht => ?_⟩
    have hjU : j < U.length := by rw [← hlen]; exact ht
    have := getD_wordIdxNats_lt s j hjU
    rw [List.getD_eq_getElem _ _ hj] at this
    rw [hspin j ht hjU]
    exact this
  · have := congrArg (idxOfNats (spin := spin) U) h
    rw [idxOfNats_wordIdxNats, idxOfNats_wordIdxNats] at this
    exact Option.some.inj this
  · have hm := (Overlap.Factor.mem_validLists word y).mp hy
    obtain ⟨s, hs⟩ := exists_wordIdx_of_list (spin := spin) U y (by rw [hm.1, hlen]) (fun q hq => by
      have hqw : q < word.length := by rw [hlen]; exact hq
      have hqy : q < y.length := by rw [hm.1]; exact hqw
      rw [List.getD_eq_getElem _ _ hqy, ← hspin q hqw hq]
      exact hm.2 q hqy hqw)
    exact ⟨s, Finset.mem_univ _, hs⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The overlap of the pair of a record input is the overlap of Lemma 15.21** of its raw pair, when its word of
pieces is live. -/
theorem pairOverlap_eq_overlapValue (Rl : P.Realizes V E) (x : ShapedInput R) (hl : V.LiveWord (Rl.pieceWord x)) :
    Rl.pairOverlap x = overlapValue P.spinors P.conj' (P.overlapInput x) := by
  have hword : (P.overlapInput x).1 = (Rl.pieceWord x).map Rl.siteOf := Rl.pair_word x
  unfold PhaseRecipe.Realizes.pairOverlap PhaseRecipe.Realizes.treeSpinor PhaseRecipe.Realizes.capSpinor
    overlapValue
  simp only [← listProductValue_lettersOf]
  rw [sum_assignment_eq (P.overlapInput x).1 fun y =>
      P.conj' (listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 y) *
        listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 y]
  refine sum_wordIdx_eq (K := P.L'.K) (word := (P.overlapInput x).1) V.spin (Rl.pieceWord x)
    (by rw [hword, List.length_map]) (fun q h1 h2 => ?_) (fun y =>
      P.conj' (listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 y) *
        listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 y)
  have e : (P.overlapInput x).1[q] = Rl.siteOf (Rl.pieceWord x)[q] := by
    simp only [hword, List.getElem_map]
  rw [e, Rl.spin_eq _ (hl _ (List.getElem_mem _))]

end SymPlGH.Evaluation.Odd.Record
