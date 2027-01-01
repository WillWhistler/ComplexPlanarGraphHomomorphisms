module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyEventsProgram

/-!
# The coordinates of the generator copies as a program with its own cap

Lemma 15.24 (a list of generator states is joined in its given order by the corner tables; the bit
lengths are polynomial).

The program `copiesP` reads the record of the comb and the list of copies, computes the cap of the fold of the events
from the encoded size of its input by a fixed polynomial (`copiesCapPoly`), and returns the coordinates of the copies
(`copiesProgram_run`). Every state of the fold fits the cap for every input (`copiesCap_le`): the number of events, the
lengths of the expansions and of the flags, and the binary sizes of the bounds of the expansions and of the
coordinates of the levels are all at most linear in the encoded size of the input (`length_copyEvents_le`,
`evBd_copyEvents`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open JoinProg
open scoped BigOperators

namespace CChain

/-! ## Sizes of lists -/

/-- A sum bounded by the sizes of the entries is bounded by the list size. -/
theorem sum_succ_le_listSize {α : Type} (E : BitEncoding α) (f : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ E.size x) → (l.map fun x => f x + 1).sum ≤ (listBitEncoding E).size l
  | [], _ => by simp [listBitEncoding_size, listEncodingTokenCount]
  | x :: l, hl => by
    have h1 := hl x List.mem_cons_self
    have h2 := sum_succ_le_listSize E f l fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [listBitEncoding_size] at h2 ⊢
    simp only [List.map_cons, List.sum_cons, listEncodingTokenCount]
    omega

/-- The length of a list is at most its encoding size. -/
theorem length_le_listSize {α : Type} (E : BitEncoding α) (l : List α) : l.length ≤ (listBitEncoding E).size l :=
  SymPlGH.length_le_listBitEncodingSize E l

/-- The size of an entry is at most the size of the list. -/
theorem size_le_listSize_of_mem {α : Type} (E : BitEncoding α) {l : List α} {x : α} (hx : x ∈ l) :
    E.size x ≤ (listBitEncoding E).size l :=
  SymPlGH.elementSize_le_listBitEncodingSize E hx

/-- The bit size of `n` is at most `n`. -/
theorem size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The encoding size of a list is at least `2`. -/
theorem two_le_listSize {α : Type} (E : BitEncoding α) (l : List α) : 2 ≤ (listBitEncoding E).size l := by
  rw [listBitEncoding_size]
  cases l with
  | nil => simp [listEncodingTokenCount]
  | cons x l =>
    simp only [listEncodingTokenCount]
    omega

/-- Reading a list at all its positions gives the mapped list. -/
theorem range_map_getD {α β : Type} (l : List α) (f : α → β) (a : α) :
    (List.range l.length).map (fun i => f (l.getD i a)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h₂)]

variable {dP : ℕ} (P : Presentation dP)

local notation "C" => commonDenominator P.structureValues
local notation "S" => commonNumeratorBound P.structureValues
local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)

/-- The total size of a flattened list is bounded by its encoding size. -/
theorem tsz_flatten_le (L : List (List P.K)) :
    tsz L.flatten ≤ (2 * P.dimension + 8) * (listBitEncoding (listBitEncoding P.bitEncoding)).size L := by
  have e : tsz L.flatten = (L.map (tsz (P := P))).sum := by
    unfold tsz
    rw [List.map_flatten, List.sum_flatten, List.map_map]
    rfl
  rw [e]
  have h1 : (L.map (tsz (P := P))).sum ≤ (L.map fun row => (2 * P.dimension + 8) *
      (listBitEncoding P.bitEncoding).size row).sum := List.sum_le_sum fun row _ => tsz_le_size row
  have h2 := sum_succ_le_listSize (listBitEncoding P.bitEncoding) (listBitEncoding P.bitEncoding).size L
    fun _ _ => le_rfl
  have h3 : (L.map fun row => (2 * P.dimension + 8) * (listBitEncoding P.bitEncoding).size row).sum ≤
      (2 * P.dimension + 8) * (L.map fun row => (listBitEncoding P.bitEncoding).size row + 1).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun row _ => Nat.mul_le_mul_left _ (Nat.le_succ _)
  exact h1.trans (h3.trans (Nat.mul_le_mul_left _ h2))

/-! ## The bounds of the events of an input -/

variable (d : ℕ)

/-- The increment of the binary size of the denominators at an event, for an input of encoded size `s`. -/
def copySD (s : ℕ) : ℕ := (2 * P.dimension + 8) * s + 1 + Nat.size C

/-- The increment of the binary size of the numerator bounds at an event, for an input of encoded size `s`. -/
def copySB (s : ℕ) : ℕ :=
  Nat.size d + (1 + s) + Nat.size (P.dimension * P.dimension * S) + (2 * P.dimension + 8) * s + 1

/-- The binary size budget of the states of the fold, for an input of encoded size `s`. -/
def copyZ (s : ℕ) : ℕ :=
  Nat.size (commonDenominator (P.coordinateValues 1)) + s * copySD P s +
    (Nat.size (commonNumeratorBound (P.coordinateValues 1)) + s * copySB P d s)

/-- A bound on the number of copy events. -/
theorem length_copyEvents_le (hist : List (Entry P.K)) (cs : List (List ℕ × List P.K)) :
    (copyEvents hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2)
      cs.length).length ≤ (listBitEncoding (copyBits P)).size cs := by
  have e : (copyEvents hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2)
      cs.length).length = (cs.map fun c => c.1.length + 1).sum := by
    rw [copyEvents, List.length_flatMap]
    rw [← range_map_getD cs (fun c => c.1.length + 1) ([], [])]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [List.length_cons, List.length_map, List.length_range]
  rw [e]
  refine sum_succ_le_listSize (copyBits P) (fun c => c.1.length) cs fun c _ => ?_
  have h1 := length_le_listSize natBitEncoding c.1
  simp only [prodBitEncoding_size]
  omega

/-- The copy events are bounded. -/
theorem evBd_copyEvents (hist : List (Entry P.K)) (cs : List (List ℕ × List P.K)) {s : ℕ}
    (hs : (copiesInBits P).size (hist, cs) ≤ s) :
    ∀ e ∈ copyEvents hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2) cs.length,
      EvBd d (1 + s) (1 + s) (copySD P s) (copySB P d s) e := by
  have hsize : 2 * (listBitEncoding (recEntryBits P)).size hist + 1 + (listBitEncoding (copyBits P)).size cs ≤ s := by
    simp only [copiesInBits, prodBitEncoding_size] at hs
    exact hs
  have hmulS : ∀ B : ℕ, Nat.size (P.dimension * P.dimension * B * S) ≤
      Nat.size B + Nat.size (P.dimension * P.dimension * S) := by
    intro B
    have e1 : P.dimension * P.dimension * B * S = B * (P.dimension * P.dimension * S) := by ring
    rw [e1]
    exact size_mul_le' _ _
  intro e he
  simp only [copyEvents, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at he
  obtain ⟨i, hi, he⟩ := he
  rcases he with rfl | ⟨j, -, rfl⟩
  · -- the start of the copy `i`
    refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
    dsimp only
    have hmem : cs.getD i ([], []) ∈ cs := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hβ : (listBitEncoding P.bitEncoding).size (cs.getD i ([], [])).2 ≤ s := by
      have h1 := size_le_listSize_of_mem (copyBits P) hmem
      simp only [prodBitEncoding_size] at h1
      omega
    obtain ⟨Dβ, Bβ, hlb, hD, hB⟩ := exists_lbd (cs.getD i ([], [])).2
    have ht := tsz_le_size (cs.getD i ([], [])).2
    have hle : tsz (cs.getD i ([], [])).2 ≤ (2 * P.dimension + 8) * s := ht.trans (Nat.mul_le_mul_left _ hβ)
    refine ⟨Dβ, Bβ, hlb, ?_, ?_, ?_⟩
    · unfold copySD
      omega
    · have := hmulS Bβ
      unfold copySB
      omega
    · have := length_le_listSize P.bitEncoding (cs.getD i ([], [])).2
      omega
  · -- a level of the copy `i`
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    dsimp only
    set en := hist.getD (lvl (fun i => (cs.getD i ([], [])).1.length) 0 i + j) ([], []) with hen
    have hen' : (recEntryBits P).size en ≤ s := by
      rcases Nat.lt_or_ge (lvl (fun i => (cs.getD i ([], [])).1.length) 0 i + j) hist.length with hk | hk
      · have hmem : en ∈ hist := by
          rw [hen, List.getD_eq_getElem _ _ hk]
          exact List.getElem_mem hk
        have := size_le_listSize_of_mem (recEntryBits P) hmem
        omega
      · rw [hen, List.getD_eq_default _ _ hk]
        have h2 := two_le_listSize (recEntryBits P) hist
        have h3 := two_le_listSize (copyBits P) cs
        simp [prodBitEncoding_size, listBitEncoding_size, listEncodingTokenCount]
        omega
    have hΓs : (listBitEncoding (listBitEncoding P.bitEncoding)).size en.2 ≤ s := by
      simp only [prodBitEncoding_size] at hen'
      omega
    have hσs : en.1.length ≤ s := by
      have := length_le_listSize natBitEncoding en.1
      simp only [prodBitEncoding_size] at hen'
      omega
    obtain ⟨DΓ, BΓ, hlb, hD, hB⟩ := exists_lbd en.2.flatten
    have ht := tsz_flatten_le P en.2
    refine ⟨DΓ, BΓ, fun row hrow => ⟨hlb.1, fun x hx => hlb.2 x (List.mem_flatten.mpr ⟨row, hrow, hx⟩)⟩, hlb.1,
      ?_, ?_, by omega⟩
    · unfold copySD
      have := Nat.mul_le_mul_left (2 * P.dimension + 8) hΓs
      omega
    · have h1 : Nat.size (d * ((1 + s) * (P.dimension * P.dimension * BΓ * S))) ≤
          Nat.size d + Nat.size (1 + s) + (Nat.size BΓ + Nat.size (P.dimension * P.dimension * S)) := by
        have := size_mul_le' d ((1 + s) * (P.dimension * P.dimension * BΓ * S))
        have := size_mul_le' (1 + s) (P.dimension * P.dimension * BΓ * S)
        have := hmulS BΓ
        omega
      have h2 := size_le_self (1 + s)
      have := Nat.mul_le_mul_left (2 * P.dimension + 8) hΓs
      unfold copySB
      omega

/-! ## The cap -/

/-- **The polynomial of the cap of the fold of the copies** in the encoded size of the input. -/
def copiesCapPoly : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let c := fun n : ℕ => (Polynomial.C n : Polynomial ℕ)
  let sD := c (2 * P.dimension + 8) * X + c (1 + Nat.size C)
  let sB := c (Nat.size d + 1 + Nat.size (P.dimension * P.dimension * S) + 1) + c (2 * P.dimension + 9) * X
  let z := c (Nat.size (commonDenominator (P.coordinateValues 1))) + X * sD +
    (c (Nat.size (commonNumeratorBound (P.coordinateValues 1))) + X * sB)
  c 2 * ((c 1 + X) * (c 2 * ((c 1 + X) * (c 2 * (c P.dimension * (c 3 * (z + z + c 1) + c 4) + c 1) + c 1) + c 1) +
    c 1) + c 1)

/-- The copies cap polynomial takes the value `copyCap P (1 + s) (1 + s) (copyZ P d s)` at `s`. -/
theorem copiesCapPoly_eval (s : ℕ) :
    (copiesCapPoly P d).eval s = copyCap P (1 + s) (1 + s) (copyZ P d s) := by
  simp only [copiesCapPoly, copyCap, copyZ, copySD, copySB, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- **Every state of the fold of the events of an input fits the cap.** -/
theorem copiesCap_le (hist : List (Entry P.K)) (cs : List (List ℕ × List P.K)) {s : ℕ}
    (hs : (copiesInBits P).size (hist, cs) ≤ s) :
    ∀ m ≤ (copyEvents hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2)
      cs.length).length, (listBitEncoding (listBitEncoding P.bitEncoding)).size
        (((copyEvents hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2)
          cs.length).take m).foldl (fun Y e => evStep d e Y) [[1]]) ≤ (copiesCapPoly P d).eval s := by
  intro m hm
  rw [copiesCapPoly_eval]
  have hlen := length_copyEvents_le P hist cs
  have hcs : (listBitEncoding (copyBits P)).size cs ≤ s := by
    have : 2 * (listBitEncoding (recEntryBits P)).size hist + 1 + (listBitEncoding (copyBits P)).size cs ≤ s := by
      simp only [copiesInBits, prodBitEncoding_size] at hs
      exact hs
    omega
  have hY₀ : YBd (commonDenominator (P.coordinateValues 1)) (commonNumeratorBound (P.coordinateValues 1)) (1 + s)
      ([[1]] : List (List P.K)) := by
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    refine ⟨⟨commonDenominator_pos _, fun x hx => ?_⟩, by simp⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact P.coordinateBound_self 1
  have h1 := Nat.mul_le_mul_right (copySD P s) (hlen.trans hcs)
  have h2 := Nat.mul_le_mul_right (copySB P d s) (hlen.trans hcs)
  refine copyEvents_size_le _ (evBd_copyEvents P d hist cs hs) [[1]] hY₀ (commonDenominator_pos _)
    (by simp) ?_ m hm
  unfold copyZ
  omega

/-! ## The program -/

/-- The encoded size of the input, in unary. -/
def copiesSizeProgram : Program (List (Entry P.K) × List (List ℕ × List P.K)) ℕ (copiesInBits P) unaryNatBitEncoding :=
  (framedListLengthUnary boolBitEncoding).comp (frameBoolList.comp (encodeAsBits (copiesInBits P)))

/-- The copies size program computes the size. -/
theorem copiesSizeProgram_run (x : List (Entry P.K) × List (List ℕ × List P.K)) :
    (copiesSizeProgram P).run x = (copiesInBits P).size x := by
  simp [copiesSizeProgram, BitEncoding.size]

/-- The input of the capped fold: the cap from the encoded size, the start state, the events. -/
def copiesFoldInProgram : Program (List (Entry P.K) × List (List ℕ × List P.K)) ((ℕ × List (List P.K)) × List (CopyEv P.K))
    (copiesInBits P) (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding KLL) (copyEvBits P)) :=
  (((fixedNaturalPolynomialEval (copiesCapPoly P d)).comp (copiesSizeProgram P)).fanout
    (constant (copiesInBits P) KLL [[1]])).fanout (copyEventsProgram P)

/-- The copies fold input program computes the input. -/
theorem copiesFoldInProgram_run (hist : List (Entry P.K)) (cs : List (List ℕ × List P.K)) :
    (copiesFoldInProgram P d).run (hist, cs) = (((copiesCapPoly P d).eval ((copiesInBits P).size (hist, cs)), [[1]]),
      copyEvents hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2) cs.length) := by
  simp only [copiesFoldInProgram, Program.fanout_run, Program.comp_run, fixedNaturalPolynomialEval_run, copiesSizeProgram_run,
    constant_run, copyEventsProgram_run]

/-- The capped fold of the events of the input. -/
def copiesCoreProgram : Program (List (Entry P.K) × List (List ℕ × List P.K)) (ℕ × List (List P.K)) (copiesInBits P)
    (prodBitEncoding unaryNatBitEncoding KLL) :=
  (copiesFoldProgram P d).comp (copiesFoldInProgram P d)

/-- The copies core program computes the coordinates. -/
theorem copiesCoreProgram_run (hist : List (Entry P.K)) (cs : List (List ℕ × List P.K)) :
    (copiesCoreProgram P d).run (hist, cs) = ((copiesCapPoly P d).eval ((copiesInBits P).size (hist, cs)),
      (copyEvents hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2) cs.length).foldl
        (fun Y e => evStep d e Y) [[1]]) := by
  rw [copiesCoreProgram, Program.comp_run, copiesFoldInProgram_run]
  exact copiesFoldProgram_run P d _ _ _ (copiesCap_le P d hist cs le_rfl)

/-- **The coordinates of the generator copies as a program** (Section 15): the record of the comb and the list of
copies (the letters of the word and the expansion of each copy) give the coordinates of the joined copies. -/
def copiesP : Program (List (Entry P.K) × List (List ℕ × List P.K)) (List P.K) (copiesInBits P) KL :=
  (getAt KL []).comp ((constant (copiesInBits P) natBitEncoding 0).fanout
    ((projectSecond unaryNatBitEncoding KLL).comp (copiesCoreProgram P d)))

/-- **The program returns the coordinates of the copies** for every input. -/
theorem copiesProgram_run (hist : List (Entry P.K)) (cs : List (List ℕ × List P.K)) :
    (copiesP P d).run (hist, cs) =
      copiesCoords d hist (fun i => (cs.getD i ([], [])).1.length) (fun i => (cs.getD i ([], [])).2) 0 [1]
        cs.length := by
  rw [copiesP, Program.comp_run, Program.fanout_run, Program.comp_run, copiesCoreProgram_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, ← List.getD_eq_getElem?_getD]
  exact foldl_copyEvents d hist _ _ [1] cs.length

end CChain

end SymPlGH.Evaluation.Odd.Record
