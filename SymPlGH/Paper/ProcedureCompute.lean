module

public import SymPlGH.Paper.ProcedureDistance
public import SymPlGH.Paper.ProcedureQuotient

/-!
# Steps 4, 5 and 7 as constructions on one side of a table

For a table `D` (its rows):

* *Step 4*: the class of words of a row is the set of rows with `SameWordRows`;
  its representative is the first row of the class (`partRep`).
* *Step 5*: the graph joins rows with `AdjacentRows` (`cubeGraph`); the root
  `o` is the representative of the class of the first row (`root`); its
  neighbours are the representatives of the classes adjacent to `o`, in the
  order of the rows (`neighbour`); the bit `j` of a row is set when its
  representative is nearer to the `j`th neighbour than to `o`
  (`readWord`).
* *Step 7*: the class of indices of a row is the set of rows with
  `SameCoreRows` at a fixed column; the classes are numbered in the order of
  their first rows (`readIndex`).

If the table has a reduced presentation with classes of one size, these
constructions read its words, up to a bijection of the bits and the
translation by the word of the root (`readWord_eq`), and its core labels up
to a bijection (`readIndex_eq_iff`, `readIndex_surjective`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Paper.Choices
open scoped BigOperators
open Classical

variable {l r : ℕ} (D : Fin l → Fin r → ℂ)

/-! ### The constructions -/

/-- The rows with the same word as `x`. -/
def wordClass (x : Fin l) : Finset (Fin l) := Finset.univ.filter fun x' => SameWordRows D x' x

/-- **Step 4**: the representative of the class of words of a row. -/
def partRep (x : Fin l) : Fin l :=
  if h : (wordClass D x).Nonempty then (wordClass D x).min' h else x

/-- **Step 5**: the graph of adjacent rows. -/
def cubeGraph : SimpleGraph (Fin l) := SimpleGraph.fromRel fun x x' => AdjacentRows D x x'

variable [NeZero l]

/-- The root: the representative of the class of the first row. -/
def root : Fin l := partRep D 0

/-- The representatives of the classes adjacent to the root. -/
def neighbourSet : Finset (Fin l) :=
  (Finset.univ.filter fun x => AdjacentRows D (root D) x).image (partRep D)

/-- The number of neighbours of the root, the number of bits. -/
def nbCount : ℕ := (neighbourSet D).card

/-- The neighbours of the root, in the order of the rows. -/
def neighbour (j : Fin (nbCount D)) : Fin l := (neighbourSet D).orderEmbOfFin rfl j

/-- **Step 5**: the word of a row read from distances. -/
def readWord (x : Fin l) : Fin (nbCount D) → Bool :=
  distanceWord (cubeGraph D) (partRep D) (root D) (neighbour D) x

/-- The rows with the same index as `x`, read at the column `y₀`. -/
def coreClass (y₀ : Fin r) (x : Fin l) : Finset (Fin l) :=
  Finset.univ.filter fun x' => SameCoreRows D y₀ x' x

/-- The representative of the class of indices of a row. -/
def coreRep (y₀ : Fin r) (x : Fin l) : Fin l :=
  if h : (coreClass D y₀ x).Nonempty then (coreClass D y₀ x).min' h else x

/-- The representatives of the classes of indices. -/
def coreSet (y₀ : Fin r) : Finset (Fin l) := Finset.univ.image (coreRep D y₀)

/-- The number of indices. -/
def coreCount (y₀ : Fin r) : ℕ := (coreSet D y₀).card

/-- **Step 7**: the index of a row, the position of its class. -/
def readIndex (y₀ : Fin r) (x : Fin l) : Fin (coreCount D y₀) :=
  (coreSet D y₀).equivFin ⟨coreRep D y₀ x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-! ### What the constructions read on a presented table -/

section Presented

variable {D} (G : GridPresentation D) (red : G.Reduced) (hU : UniformClasses D)
include red hU

omit [NeZero l] in
theorem wordClass_eq (x : Fin l) :
    wordClass D x = Finset.univ.filter fun x' => G.leftWord x' = G.leftWord x := by
  ext x'
  simp only [wordClass, Finset.mem_filter, Finset.mem_univ, true_and, G.sameWordRows_iff red hU]

omit [NeZero l] in
theorem wordClass_nonempty (x : Fin l) : (wordClass D x).Nonempty :=
  ⟨x, by rw [wordClass_eq G red hU]; simp⟩

omit [NeZero l] in
theorem partRep_word (x : Fin l) : G.leftWord (partRep D x) = G.leftWord x := by
  unfold partRep
  rw [dite_eq_left (wordClass_nonempty G red hU x)]
  have := Finset.min'_mem _ (wordClass_nonempty G red hU x)
  simp only [wordClass, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact (G.sameWordRows_iff red hU _ _).mp this

omit [NeZero l] in
theorem partRep_eq_iff (x x' : Fin l) :
    partRep D x = partRep D x' ↔ G.leftWord x = G.leftWord x' := by
  constructor
  · intro h
    rw [← partRep_word G red hU x, ← partRep_word G red hU x', h]
  · intro h
    have e : wordClass D x = wordClass D x' := by
      rw [wordClass_eq G red hU, wordClass_eq G red hU, h]
    unfold partRep
    rw [dite_eq_left (wordClass_nonempty G red hU x), dite_eq_left (wordClass_nonempty G red hU x')]
    congr 1

omit [NeZero l] in
theorem partRep_partRep (x : Fin l) : partRep D (partRep D x) = partRep D x :=
  (partRep_eq_iff G red hU _ _).mpr (partRep_word G red hU x)

omit [NeZero l] in
theorem isCubeGraph_cubeGraph : IsCubeGraph G.leftWord (cubeGraph D) := by
  intro x x'
  unfold cubeGraph
  rw [SimpleGraph.fromRel_adj, G.adjacentRows_iff red hU, G.adjacentRows_iff red hU,
    hammingDist_comm (G.leftWord x'), or_self]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun e => ?_, h⟩
    rw [e, hammingDist_self] at h
    exact zero_ne_one h

omit red hU in
theorem leftWord_surjective' : Function.Surjective G.leftWord := fun s => by
  obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore 0) s
  exact ⟨x, hx⟩

theorem mem_neighbourSet_iff (z : Fin l) :
    z ∈ neighbourSet D ↔ partRep D z = z ∧ hammingDist (G.leftWord (root D))
      (G.leftWord z) = 1 := by
  unfold neighbourSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    G.adjacentRows_iff red hU]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨partRep_partRep G red hU x, by rw [partRep_word G red hU]; exact hx⟩
  · rintro ⟨h1, h2⟩
    exact ⟨z, h2, h1⟩

omit red hU in
theorem neighbour_mem (j : Fin (nbCount D)) : neighbour D j ∈ neighbourSet D :=
  Finset.orderEmbOfFin_mem _ _ _

theorem neighbour_rep (j : Fin (nbCount D)) : partRep D (neighbour D j) = neighbour D j :=
  ((mem_neighbourSet_iff G red hU _).mp (neighbour_mem j)).1

theorem neighbour_dist (j : Fin (nbCount D)) :
    hammingDist (G.leftWord (neighbour D j)) (G.leftWord (root D)) = 1 := by
  rw [hammingDist_comm]; exact ((mem_neighbourSet_iff G red hU _).mp (neighbour_mem j)).2

/-- The bit of the presentation in which the `j`th neighbour differs from the root. -/
def nbBit (j : Fin (nbCount D)) : G.Axis :=
  Classical.choose (exists_eq_flipBit (neighbour_dist G red hU j))

theorem neighbour_word (j : Fin (nbCount D)) :
    G.leftWord (neighbour D j) = flipBit (G.leftWord (root D)) (nbBit G red hU j) :=
  Classical.choose_spec (exists_eq_flipBit (neighbour_dist G red hU j))

omit red hU [NeZero l] in
theorem flipBit_injective (s : G.Axis → Bool) : Function.Injective (flipBit s) := by
  intro k k' h
  by_contra hne
  have := congrFun h k
  rw [flipBit_self, flipBit_of_ne s hne] at this
  cases hs : s k <;> simp [hs] at this

theorem nbBit_bijective : Function.Bijective (nbBit G red hU) := by
  constructor
  · intro j j' h
    have e : G.leftWord (neighbour D j) = G.leftWord (neighbour D j') := by
      rw [neighbour_word G red hU, neighbour_word G red hU, h]
    have := (partRep_eq_iff G red hU _ _).mpr e
    rw [neighbour_rep G red hU, neighbour_rep G red hU] at this
    exact (Finset.orderEmbOfFin _ rfl).injective this
  · intro k
    obtain ⟨x, hx⟩ := leftWord_surjective' G (flipBit (G.leftWord (root D)) k)
    have hmem : partRep D x ∈ neighbourSet D := by
      rw [mem_neighbourSet_iff G red hU]
      refine ⟨partRep_partRep G red hU x, ?_⟩
      rw [partRep_word G red hU, hx]
      exact hammingDist_flipBit_self _ _
    obtain ⟨j, hj⟩ : ∃ j, neighbour D j = partRep D x := by
      have := Finset.range_orderEmbOfFin (neighbourSet D) rfl
      have hm : partRep D x ∈ Set.range ((neighbourSet D).orderEmbOfFin rfl) := by
        rw [this]; exact hmem
      obtain ⟨j, hj⟩ := hm
      exact ⟨j, hj⟩
    refine ⟨j, flipBit_injective G (G.leftWord (root D)) ?_⟩
    rw [← neighbour_word G red hU, hj, partRep_word G red hU, hx]

/-- **Step 5 reads the words**: the word read from distances is the word of
the presentation, translated by the word of the root and with its bits
renamed by `nbBit`. -/
theorem readWord_eq (x : Fin l) (j : Fin (nbCount D)) :
    readWord D x j = xor (G.leftWord x (nbBit G red hU j))
      (G.leftWord (root D) (nbBit G red hU j)) := by
  apply distanceWord_eq (isCubeGraph_cubeGraph G red hU) (leftWord_surjective' G)
    (partRep D) (partRep_word G red hU)
  · intro x' h
    unfold root at h ⊢
    rw [partRep_word G red hU, partRep_word G red hU] at h
    exact (partRep_eq_iff G red hU _ _).mpr h
  · intro x' j' h
    rw [partRep_word G red hU] at h
    exact ((partRep_eq_iff G red hU _ _).mpr h).trans (neighbour_rep G red hU j')
  · exact neighbour_word G red hU

omit [NeZero l] in
theorem coreClass_eq (y₀ : Fin r) (x : Fin l) :
    coreClass D y₀ x = Finset.univ.filter fun x' => G.leftCore x' = G.leftCore x := by
  ext x'
  simp only [coreClass, Finset.mem_filter, Finset.mem_univ, true_and, G.sameCoreRows_iff red hU]

omit [NeZero l] in
theorem coreRep_eq_iff (y₀ : Fin r) (x x' : Fin l) :
    coreRep D y₀ x = coreRep D y₀ x' ↔ G.leftCore x = G.leftCore x' := by
  have ne : ∀ z, (coreClass D y₀ z).Nonempty := fun z => ⟨z, by rw [coreClass_eq G red hU]; simp⟩
  have core : ∀ z, G.leftCore (coreRep D y₀ z) = G.leftCore z := by
    intro z
    unfold coreRep
    rw [dite_eq_left (ne z)]
    have := Finset.min'_mem _ (ne z)
    simp only [coreClass, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact (G.sameCoreRows_iff red hU _ _ _).mp this
  constructor
  · intro h; rw [← core x, ← core x', h]
  · intro h
    unfold coreRep
    rw [dite_eq_left (ne x), dite_eq_left (ne x')]
    congr 1
    rw [coreClass_eq G red hU, coreClass_eq G red hU, h]

omit [NeZero l] in
/-- **Step 7 reads the core labels**. -/
theorem readIndex_eq_iff (y₀ : Fin r) (x x' : Fin l) :
    readIndex D y₀ x = readIndex D y₀ x' ↔ G.leftCore x = G.leftCore x' := by
  constructor
  · intro h
    exact (coreRep_eq_iff G red hU y₀ x x').mp
      (congrArg Subtype.val ((coreSet D y₀).equivFin.injective h))
  · intro h
    exact congrArg (coreSet D y₀).equivFin (Subtype.ext ((coreRep_eq_iff G red hU y₀ x x').mpr h))

omit red hU [NeZero l] in
theorem readIndex_surjective (y₀ : Fin r) : Function.Surjective (readIndex D y₀) := by
  intro a
  obtain ⟨⟨z, hz⟩, hza⟩ := (coreSet D y₀).equivFin.surjective a
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨x, hza⟩

end Presented

end SymPlGH.Paper.Procedure
