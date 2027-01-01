module

public import SymPlGH.Core.Code.CodeDiagramPassageNaturality
public import SymPlGH.Core.OrderedCarrierMerge
public import SymPlGH.Core.Physical.PhysicalCarrierUnitPassage

/-!
# Ordered crossings of two code words

A moving word passes a single code by the inverse of the ordered
one-carrier passage. Passing that moving word through a longer
word gives the two-word exchange matrix. Concatenation on either
side has the respective ordered product law. Involutive
self-adjoint local exchange then gives inverse word exchanges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix

/-- Change basis addresses on the carrier side of a passage. -/
def reindexCarrierPassage {U A B : Type} (e : B ≃ A)
    (p : Matrix (A × U) (U × A) ℂ) : Matrix (B × U) (U × B) ℂ :=
  p.submatrix (e.prodCongr (Equiv.refl U)) ((Equiv.refl U).prodCongr e)

private theorem reindexMatrixPassage_adjoint {U V A : Type} (e : V ≃ U)
    (p : Matrix (A × U) (U × A) ℂ) :
    (reindexMatrixPassage e p)ᴴ = reindexCarrierPassage e pᴴ := by
  simp only [reindexMatrixPassage, reindexCarrierPassage, Matrix.conjTranspose_submatrix]

/-- Taking ordered cable passages commutes with reindexing the carrier. -/
theorem orderedCablePassage_reindexCarrier {I A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (e : B ≃ A) (p : Matrix (A × I) (I × A) ℂ) (n : ℕ) :
    orderedCablePassage (reindexCarrierPassage e p) n =
      reindexCarrierPassage e (orderedCablePassage p n) := by
  ext ⟨u, a⟩ ⟨b, v⟩
  let cast := Matrix.reindexRingEquiv ℂ e.symm
  change (List.ofFn fun i : Fin n =>
      passageBlock (reindexCarrierPassage e p) (a i) (b i)).prod u v =
    cast ((List.ofFn fun i : Fin n => passageBlock p (a i) (b i)).prod) u v
  rw [map_list_prod, List.map_ofFn]
  rfl

/-- The ordered cable passage of a one-letter word is the passage reindexed along `Fin 1 → I ≃ I`. -/
theorem orderedCablePassage_one_reindex {I A : Type} [Fintype A] [DecidableEq A]
    (p : Matrix (A × I) (I × A) ℂ) :
    orderedCablePassage p 1 = reindexMatrixPassage (Equiv.funUnique (Fin 1) I) p := by
  ext ⟨a, u⟩ ⟨v, b⟩
  simp [orderedCablePassage, reindexMatrixPassage, List.ofFn_succ, passageBlock]

end SymPlGH.CopyPartition

namespace SymPlGH.CodeDiagramSeed

open CopyPartition
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (S : CodeDiagramSeed I)

/-- Exchange the two ordered words, reading the base-word index on
the left of the input and on the right of the output. -/
def wordCrossing (m n : ℕ) :
    Matrix (CodeWordIndex I n × CodeWordIndex I m) (CodeWordIndex I m × CodeWordIndex I n) ℂ :=
  orderedCablePassage (orderedCablePassage (exchangePassage S) n)ᴴ m

/-- The word crossing of a left word of length `a + b` with a word of length `n` is the successive
    cable passage of the crossings for `a` and for `b`, reindexed along `Fin.appendEquiv a b`. -/
theorem wordCrossing_add_left (a b n : ℕ) :
    wordCrossing S (a + b) n =
      reindexMatrixPassage (Fin.appendEquiv a b).symm
        (successiveCablePassage (wordCrossing S a n) (wordCrossing S b n)) :=
  orderedCablePassage_append _ _ _

/-- Crossing with a concatenated word is the successive crossing. -/
theorem wordCrossing_add_right (m a b : ℕ) :
    wordCrossing S m (a + b) =
      reindexCarrierPassage (Fin.appendEquiv a b).symm
        (successiveCarrierPassage (wordCrossing S m a) (wordCrossing S m b)) := by
  have concatenate : (orderedCablePassage (exchangePassage S) (a + b))ᴴ =
      reindexCarrierPassage (Fin.appendEquiv a b).symm
        (successiveCarrierPassage (orderedCablePassage (exchangePassage S) a)ᴴ
          (orderedCablePassage (exchangePassage S) b)ᴴ) := by
    rw [orderedCablePassage_append]
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose,
      reindexCarrierPassage, reindexMatrixPassage, Matrix.conjTranspose_submatrix]
  unfold wordCrossing
  rw [concatenate, orderedCablePassage_reindexCarrier, orderedCablePassage_successiveCarrierPassage]

private theorem wordCrossing_zero_left (n : ℕ) :
    wordCrossing S 0 n =
      reindexMatrixPassage (Equiv.ofUnique (CodeWordIndex I 0) Unit)
        (unitCarrierPassage (H := CodeWordIndex I n)) :=
  orderedCablePassage_zero_eq _

private theorem wordCrossing_zero_right (m : ℕ) :
    wordCrossing S m 0 =
      reindexCarrierPassage (Equiv.ofUnique (CodeWordIndex I 0) Unit)
        (unitCarrierPassage (H := CodeWordIndex I m))ᴴ := by
  unfold wordCrossing
  rw [orderedCablePassage_zero_eq (exchangePassage S), reindexMatrixPassage_adjoint]
  rw [orderedCablePassage_reindexCarrier, orderedCablePassage_emptyCarrier]

private theorem wordCrossing_one_right (selfAdjoint : S.exchangeᴴ = S.exchange) (m : ℕ) :
    wordCrossing S m 1 =
      reindexCarrierPassage (Equiv.funUnique (Fin 1) I) (orderedCablePassage (exchangePassage S) m) := by
  unfold wordCrossing
  rw [orderedCablePassage_one_reindex (exchangePassage S), reindexMatrixPassage_adjoint]
  have adjoint : (exchangePassage S)ᴴ = exchangePassage S := by
    simp only [exchangePassage, Matrix.conjTranspose_submatrix, selfAdjoint]
  rw [adjoint, orderedCablePassage_reindexCarrier]

/-- Reversing the order of the two words gives the adjoint crossing. -/
theorem wordCrossing_reverse (selfAdjoint : S.exchangeᴴ = S.exchange) (m n : ℕ) :
    wordCrossing S m n = (wordCrossing S n m)ᴴ := by
  have single : wordCrossing S m 1 = (wordCrossing S 1 m)ᴴ := by
    rw [wordCrossing_one_right S selfAdjoint]
    unfold wordCrossing
    rw [orderedCablePassage_one_reindex (orderedCablePassage (exchangePassage S) m)ᴴ]
    simp only [reindexCarrierPassage, reindexMatrixPassage, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_conjTranspose]
  induction n with
  | zero =>
    rw [wordCrossing_zero_right, wordCrossing_zero_left]
    rfl
  | succ n ih =>
    change wordCrossing S m (n + 1) = (wordCrossing S (n + 1) m)ᴴ
    rw [wordCrossing_add_right S m n 1, wordCrossing_add_left S n 1 m, ih, single,
      reindexMatrixPassage_adjoint]
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]

end SymPlGH.CodeDiagramSeed
