module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireKeys
public import SymPlGH.Evaluation.Odd.Record.JoinSemantic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pairing of chain composites under a split key

See Section 15.

If a key of `u₁ u₂` acts on chain composites as `∑_n (A_n X₁) ⋆ (B_n X₂)`, then the pairing of two chain composites
under it is `∑_n ∑_{s, s'} (X₁'^* A_n X₁)(s, s') · (X₂'^* (E_{s s'} ⊗ 1) B_n X₂)` (`pairing_of_chainSplit`), and in
the numbered line indices of the tables (`linePair`) the sum over `s, s' < |R|` (`linePair_of_chainSplit`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The pairing of chain composites under a split key.** -/
theorem pairing_of_chainSplit {u₁ u₂ : List (Fin R.letters)} {N : Type} [Fintype N]
    (K : Matrix (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) L.K)
    (A : N → Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
    (B : N → Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × WordIdx R.letterDim u₂) L.K)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K)
    (h : K * R.chainComp X₁ X₂ = ∑ n, R.chainComp (A n * X₁) (B n * X₂)) :
    R.adj (R.chainComp X₁' X₂') * K * R.chainComp X₁ X₂ =
      ∑ n, ∑ s, ∑ s', (R.adj X₁' * (A n * X₁)) (s, ()) (s', ()) •
        (R.adj X₂' * (R.lineInsert (W := WordIdx R.letterDim u₂) (Matrix.single (s, ()) (s', ()) 1) * B n) * X₂) := by
  rw [Matrix.mul_assoc, h, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [adj_chainComp_mul_chainComp, adj_mul_lineInsert_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  simp only [Matrix.mul_assoc]

/-- The `R`-line matrix unit at numbered indices. -/
def lineUnit (R : RecordDatum L) (s s' : Fin (Fintype.card R.Reg)) : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K :=
  Matrix.single ((Fintype.equivFin R.Reg).symm s, ()) ((Fintype.equivFin R.Reg).symm s', ()) 1

/-- **The pairing of chain composites under a split key, in numbered line indices.** -/
theorem linePair_of_chainSplit {u₁ u₂ : List (Fin R.letters)} {N : Type} [Fintype N]
    (K : Matrix (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) L.K)
    (A : N → Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
    (B : N → Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × WordIdx R.letterDim u₂) L.K)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K)
    (h : K * R.chainComp X₁ X₂ = ∑ n, R.chainComp (A n * X₁) (B n * X₂)) (t t' : ℕ) :
    linePair R (R.chainComp X₁' X₂') K (R.chainComp X₁ X₂) t t' =
      ∑ n, ∑ s : Fin (Fintype.card R.Reg), ∑ s' : Fin (Fintype.card R.Reg),
        linePair R X₁' (A n) X₁ s s' *
          linePair R X₂' (R.lineInsert (W := WordIdx R.letterDim u₂) (lineUnit R s s') * B n) X₂ t t' := by
  by_cases ht : t < Fintype.card R.Reg ∧ t' < Fintype.card R.Reg
  · have hp := congrFun (congrFun (pairing_of_chainSplit K A B X₁ X₁' X₂ X₂' h)
      ((Fintype.equivFin R.Reg).symm ⟨t, ht.1⟩, ())) ((Fintype.equivFin R.Reg).symm ⟨t', ht.2⟩, ())
    simp only [linePair, ht, and_self, dite_true, Fin.is_lt, Fin.eta]
    rw [hp]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← (Fintype.equivFin R.Reg).symm.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← (Fintype.equivFin R.Reg).symm.sum_comp]
    simp only [Matrix.mul_assoc]
    rfl
  · have h0 : ∀ {w : List (Fin R.letters)} (Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) Z W,
        linePair R Y Z W t t' = 0 := fun _ _ _ => by simp only [linePair]; exact dite_eq_right_iff.mpr (fun h => absurd h ht)
    rw [h0]
    simp only [h0, mul_zero, Finset.sum_const_zero]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
