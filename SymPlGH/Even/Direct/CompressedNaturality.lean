module

public import SymPlGH.Even.Direct.Table.TableTransfer
public import SymPlGH.Even.Direct.Table.TableBlocks
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Naturality of table states from operator identities

See Section 14. A state of a
word of old letters is natural for a passage when `p_W (e_i ⊗ t) = t ⊗ e_i`, that is
`h^W_{j i} t = [j = i] t`. The operator identities are stated on the occupied coordinates
of a letter, or of a two-letter word through the successive passage `successiveCarrierPassage`,
whose blocks are `Σ_k h^x_{k i} ⊗ h^y_{j k}` (`passageBlock_successiveCarrierPassage`): the block of
the whole word of Theorem 14.1. These lemmas read such an identity as `IsNaturalState` of the table,
over any field embedded in `ℂ`.

* `isNaturalState_single`, `isNaturalState_pair`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition
open scoped BigOperators Matrix Kronecker

variable {K : Type} [CommRing K] (φ : K →+* ℂ)

/-- The word block of one-letter words is the block of the letter, or zero for an index beyond `n`. -/
theorem wordBlock_single (n : ℕ) (h : Blocks K) (x : Letter) (j i a' a : ℕ) :
    wordBlock n h [x] j i [a'] [a] = if j < n then h x j i a' a else 0 := by
  simp only [wordBlock, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have : ¬ j = k.val := fun e => hk (Fin.ext e.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    have : ¬ j = k.val := fun e => hj (e ▸ k.isLt)
    simp [this]

variable {φ}

/-- **A one-letter state is natural** when its occupied coordinates `v` are fixed by the diagonal
blocks and killed by the others of the passage `P` whose blocks the table reads. -/
theorem isNaturalState_single (inj : Function.Injective φ) {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} {x : Letter}
    (P : Matrix (Fin (dim x.1) × Fin n) (Fin n × Fin (dim x.1)) ℂ)
    (hP : ∀ j i a b, φ (h x j i a b) = natBlock P j i a b) (t : List ℕ → K) (v : Fin (dim x.1) → ℂ)
    (hv : ∀ a : Fin (dim x.1), φ (t [a.val]) = v a)
    (nat : ∀ j i : Fin n, passageBlock P j i *ᵥ v = if j = i then v else 0) :
    IsNaturalState dim n h [x] t := by
  intro i j hi hj y' valid
  obtain ⟨a', rfl, ha'⟩ : ∃ a', y' = [a'] ∧ a' < dim x.1 := by
    rcases valid with _ | ⟨ha, rest⟩
    cases rest
    exact ⟨_, rfl, ha⟩
  apply inj
  have e := congrFun (nat ⟨j, hj⟩ ⟨i, hi⟩) ⟨a', ha'⟩
  simp only [sumOver, map_sum, map_mul, wordBlock_single, hj, ↓reduceIte, hP]
  rw [Matrix.mulVec, dotProduct] at e
  simp only [Fin.mk.injEq] at e
  have lhs : ∑ c : Fin (dim x.1), natBlock P j i a' c * φ (t [c.val]) =
      ∑ c : Fin (dim x.1), passageBlock P ⟨j, hj⟩ ⟨i, hi⟩ ⟨a', ha'⟩ c * v c :=
    Finset.sum_congr rfl fun c _ => by rw [natBlock_lt P hj hi ha' c.isLt, hv]
  rw [lhs, e]
  split_ifs with same
  · rw [hv ⟨a', ha'⟩]
  · exact (map_zero φ).symm

end SymPlGH.Record.Direct
