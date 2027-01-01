module

public import SymPlGH.Paper.ProcedureDistance
public import SymPlGH.Paper.ProcedurePurifiedTheorem

/-!
# Steps 4, 5 and 6 on the purified block as constructions

For the table `N` of Step 4:

* *Step 4*: the part of a row is the set of rows with the same row of `N`; its
  representative is its first row (`partRepOf`).
* *Step 5*: the graph joins rows that pass the interval test (`IntervalAdj`);
  the root is the representative of the part of the first row; its neighbours
  are the representatives of the parts joined to the root, in the order of
  the rows; the bit `j` of a row is set when its representative is nearer to
  the `j`th neighbour than to the root (`intervalWord`).
* *Step 6*: a column receives the word of a row in which it holds a largest
  entry of `N` (`matchedWord`).

The constructions are stated for any pair of relations on the rows read by a
word (`readWordOf`). If the rows of `N` are equal exactly for equal bit
vectors, the interval test joins exactly the bit vectors at Hamming distance
one, and every bit vector occurs, the word read is the bit vector with its
bits renamed by a bijection and translated by the bit vector of the root
(`readWordOf_eq`). So on a purified block with a bipartite normal form the
constructed words meet the specifications of Steps 4 to 6
(`intervalWord_iff`, `intervalWord_adj_iff`, `matchedWord_iff`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Paper.Choices
open scoped BigOperators
open Classical

variable {l : ℕ} (P Q : Fin l → Fin l → Prop)

/-! ### Reading words from a partition and an adjacency -/

/-- The rows of the part of `x`. -/
def partClassOf (x : Fin l) : Finset (Fin l) := Finset.univ.filter fun x' => P x' x

/-- The representative of the part of a row: its first row. -/
def partRepOf (x : Fin l) : Fin l :=
  if h : (partClassOf P x).Nonempty then (partClassOf P x).min' h else x

variable [NeZero l]

/-- The root: the representative of the part of the first row. -/
def rootOf : Fin l := partRepOf P 0

/-- The representatives of the parts joined to the root. -/
def nbSetOf : Finset (Fin l) := (Finset.univ.filter fun x => Q (rootOf P) x).image (partRepOf P)

/-- The number of neighbours of the root, the number of bits read. -/
def nbCountOf : ℕ := (nbSetOf P Q).card

/-- The neighbours of the root, in the order of the rows. -/
def nbOf (j : Fin (nbCountOf P Q)) : Fin l := (nbSetOf P Q).orderEmbOfFin rfl j

/-- The word of a row read from the distances in the graph of `Q`. -/
def readWordOf (x : Fin l) : Fin (nbCountOf P Q) → Bool :=
  distanceWord (SimpleGraph.fromRel Q) (partRepOf P) (rootOf P) (nbOf P Q) x

section Read

variable {P Q} {E : Type} [Fintype E] [DecidableEq E] {w : Fin l → E → Bool}
  (hP : ∀ x x', P x x' ↔ w x = w x') (hQ : ∀ x x', Q x x' ↔ hammingDist (w x) (w x') = 1)
  (hw : Function.Surjective w)
include hP

omit [NeZero l] [DecidableEq E] in
theorem partClassOf_nonempty (x : Fin l) : (partClassOf P x).Nonempty :=
  ⟨x, by simp [partClassOf, hP]⟩

omit [NeZero l] [DecidableEq E] in
theorem partRepOf_word (x : Fin l) : w (partRepOf P x) = w x := by
  unfold partRepOf
  rw [dite_eq_left (partClassOf_nonempty hP x)]
  have := Finset.min'_mem _ (partClassOf_nonempty hP x)
  simp only [partClassOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact (hP _ _).mp this

omit [NeZero l] [DecidableEq E] in
theorem partRepOf_eq_iff (x x' : Fin l) : partRepOf P x = partRepOf P x' ↔ w x = w x' := by
  constructor
  · intro h; rw [← partRepOf_word hP x, ← partRepOf_word hP x', h]
  · intro h
    have e : partClassOf P x = partClassOf P x' := by
      ext z; simp only [partClassOf, Finset.mem_filter, Finset.mem_univ, true_and, hP, h]
    unfold partRepOf
    rw [dite_eq_left (partClassOf_nonempty hP x), dite_eq_left (partClassOf_nonempty hP x')]
    congr 1

omit [NeZero l] [DecidableEq E] in
theorem partRepOf_idem (x : Fin l) : partRepOf P (partRepOf P x) = partRepOf P x :=
  (partRepOf_eq_iff hP _ _).mpr (partRepOf_word hP x)

include hQ

omit [NeZero l] [DecidableEq E] hP in
theorem isCubeGraph_fromRel : IsCubeGraph w (SimpleGraph.fromRel Q) := by
  intro x x'
  rw [SimpleGraph.fromRel_adj, hQ, hQ, hammingDist_comm (w x'), or_self]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun e => ?_, h⟩
    rw [e, hammingDist_self] at h
    exact zero_ne_one h

omit [DecidableEq E] in
theorem mem_nbSetOf_iff (z : Fin l) :
    z ∈ nbSetOf P Q ↔ partRepOf P z = z ∧ hammingDist (w (rootOf P)) (w z) = 1 := by
  unfold nbSetOf
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hQ]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨partRepOf_idem hP x, by rw [partRepOf_word hP]; exact hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨z, h2, h1⟩

omit hP hQ in
theorem nbOf_mem (j : Fin (nbCountOf P Q)) : nbOf P Q j ∈ nbSetOf P Q :=
  Finset.orderEmbOfFin_mem _ _ _

omit [DecidableEq E] in
theorem nbOf_rep (j : Fin (nbCountOf P Q)) : partRepOf P (nbOf P Q j) = nbOf P Q j :=
  ((mem_nbSetOf_iff hP hQ _).mp (nbOf_mem j)).1

omit [DecidableEq E] in
theorem nbOf_dist (j : Fin (nbCountOf P Q)) : hammingDist (w (nbOf P Q j)) (w (rootOf P)) = 1 := by
  rw [hammingDist_comm]; exact ((mem_nbSetOf_iff hP hQ _).mp (nbOf_mem j)).2

/-- The bit in which the `j`th neighbour differs from the root. -/
def nbBitOf (j : Fin (nbCountOf P Q)) : E := Classical.choose
    (exists_eq_flipBit (nbOf_dist hP hQ j))

theorem nbOf_word (j : Fin (nbCountOf P Q)) : w (nbOf P Q j) =
    flipBit (w (rootOf P)) (nbBitOf hP hQ j) :=
  Classical.choose_spec (exists_eq_flipBit (nbOf_dist hP hQ j))

omit [Fintype E] hP hQ in
theorem flipBit_inj (s : E → Bool) : Function.Injective (flipBit s) := by
  intro k k' h
  by_contra hne
  have := congrFun h k
  rw [flipBit_self, flipBit_of_ne s hne] at this
  cases hs : s k <;> simp [hs] at this

include hw in
theorem nbBitOf_bijective : Function.Bijective (nbBitOf hP hQ) := by
  constructor
  · intro j j' h
    have e : w (nbOf P Q j) = w (nbOf P Q j') := by rw [nbOf_word hP hQ, nbOf_word hP hQ, h]
    have := (partRepOf_eq_iff hP _ _).mpr e
    rw [nbOf_rep hP hQ, nbOf_rep hP hQ] at this
    exact (Finset.orderEmbOfFin _ rfl).injective this
  · intro k
    obtain ⟨x, hx⟩ := hw (flipBit (w (rootOf P)) k)
    have hmem : partRepOf P x ∈ nbSetOf P Q := by
      rw [mem_nbSetOf_iff hP hQ]
      refine ⟨partRepOf_idem hP x, ?_⟩
      rw [partRepOf_word hP, hx]
      exact hammingDist_flipBit_self _ _
    obtain ⟨j, hj⟩ : ∃ j, nbOf P Q j = partRepOf P x := by
      have hm : partRepOf P x ∈ Set.range ((nbSetOf P Q).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      obtain ⟨j, hj⟩ := hm
      exact ⟨j, hj⟩
    refine ⟨j, flipBit_inj (w (rootOf P)) ?_⟩
    rw [← nbOf_word hP hQ, hj, partRepOf_word hP, hx]

include hw in
/-- **Step 5 reads the words**: the word read from distances is the bit vector,
translated by that of the root, with its bits renamed by `nbBitOf`. -/
theorem readWordOf_eq (x : Fin l) (j : Fin (nbCountOf P Q)) :
    readWordOf P Q x j = xor (w x (nbBitOf hP hQ j)) (w (rootOf P) (nbBitOf hP hQ j)) := by
  apply distanceWord_eq (isCubeGraph_fromRel hQ) hw (partRepOf P) (partRepOf_word hP)
  · intro x' h
    unfold rootOf at h ⊢
    rw [partRepOf_word hP, partRepOf_word hP] at h
    exact (partRepOf_eq_iff hP _ _).mpr h
  · intro x' j' h
    rw [partRepOf_word hP] at h
    exact ((partRepOf_eq_iff hP _ _).mpr h).trans (nbOf_rep hP hQ j')
  · exact nbOf_word hP hQ

include hw in
/-- The word read is a relabelling of the bit vector by a bijection of the bits
and a translation. -/
theorem readWordOf_relabel : ∃ (e : Fin (nbCountOf P Q) ≃ E) (t : Fin (nbCountOf P Q) → Bool),
    ∀ x, readWordOf P Q x = fun j => xor (w x (e j)) (t j) :=
  ⟨Equiv.ofBijective _ (nbBitOf_bijective hP hQ hw), fun j => w (rootOf P) (nbBitOf hP hQ j),
    fun x => funext fun j => readWordOf_eq hP hQ hw x j⟩

end Read

theorem hammingDist_translate {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (e : Fin n ≃ E)
    (t : Fin n → Bool) (a b : E → Bool) :
    hammingDist (fun j => xor (a (e j)) (t j)) (fun j => xor (b (e j)) (t j)) =
      hammingDist a b := by
  unfold hammingDist
  refine Finset.card_equiv e fun j => ?_
  simp

/-! ### Steps 5 and 6 on the table `N` -/

section Table

variable {r : ℕ} (N : Fin l → Fin r → ℝ)

/-- **Step 5 as a construction**: the words read from the interval test. -/
def intervalWord (x : Fin l) : Fin (nbCountOf (SameTableRows N) (IntervalAdj N)) → Bool :=
  readWordOf (SameTableRows N) (IntervalAdj N) x

/-- **Step 6 as a construction**: a column receives the word of a row in which
it holds a largest entry of `N`. -/
def matchedWord (y : Fin r) : Fin (nbCountOf (SameTableRows N) (IntervalAdj N)) → Bool :=
  if h : ∃ x, RowMax N x y then intervalWord N h.choose else intervalWord N 0

variable {N} {E : Type} [Fintype E] [DecidableEq E] {s : Fin l → E → Bool} {u : Fin r → E → Bool}
  {c : ℝ} {ν : E → ℝ} {M : ℕ} (h : IsCubeProduct N s u c ν) (hs : Function.Surjective s)
  (hu : Function.Surjective u) (hM : ∀ v, (Finset.univ.filter fun y => u y = v).card = M)
include h hs hu hM

theorem intervalWord_relabel : ∃ (e : Fin (nbCountOf (SameTableRows N) (IntervalAdj N)) ≃ E)
    (t : Fin (nbCountOf (SameTableRows N) (IntervalAdj N)) → Bool),
    ∀ x, intervalWord N x = fun j => xor (s x (e j)) (t j) :=
  readWordOf_relabel (fun x x' => sameTableRows_iff h hu x x')
    (fun x x' => intervalAdj_iff h hs hu hM x x') hs

/-- **The words of Step 5 meet the specification of Step 4**: they are equal
exactly on the parts. -/
theorem intervalWord_iff (x x' : Fin l) : intervalWord N x = intervalWord N x' ↔
    SameTableRows N x x' := by
  obtain ⟨e, t, he⟩ := intervalWord_relabel h hs hu hM
  rw [sameTableRows_iff h hu, he, he]
  constructor
  · intro k
    funext i
    have := congrFun k (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    cases ha : s x i <;> cases hb : s x' i <;> cases t (e.symm i) <;> simp_all
  · intro k; rw [k]

/-- **The words of Step 5 meet the specification of Step 5**: they are adjacent
exactly at the edges of the interval test. -/
theorem intervalWord_adj_iff (x x' : Fin l) :
    hammingDist (intervalWord N x) (intervalWord N x') = 1 ↔ IntervalAdj N x x' := by
  obtain ⟨e, t, he⟩ := intervalWord_relabel h hs hu hM
  rw [he, he, hammingDist_translate, intervalAdj_iff h hs hu hM]

/-- **The words of Step 6 meet the specification of Step 6**: a column has the
word of a row exactly when it holds a largest entry of `N` in that row. -/
theorem matchedWord_iff (x : Fin l) (y : Fin r) : matchedWord N y = intervalWord N x ↔
    RowMax N x y := by
  have hrow : ∀ x', RowMax N x' y ↔ s x' = largestWord ν (u y) := fun x' => by
    rw [rowMax_iff h hu]
    constructor
    · intro e; rw [e, largestWord_largestWord]
    · intro e; rw [e, largestWord_largestWord]
  have hex : ∃ x', RowMax N x' y := by
    obtain ⟨x', hx'⟩ := hs (largestWord ν (u y))
    exact ⟨x', (hrow x').mpr hx'⟩
  unfold matchedWord
  rw [dite_eq_left hex, intervalWord_iff h hs hu hM, sameTableRows_iff h hu,
    (hrow _).mp hex.choose_spec, hrow]
  exact eq_comm

end Table

end SymPlGH.Paper.Procedure
