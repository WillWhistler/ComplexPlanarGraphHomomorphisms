module

public import SymPlGH.Paper.Section14PlusKeyTop

/-!
# A reader summed over its slots is an identity (proof of Lemma 14.36, the colour summands)

The readers of a letter at a lift sum to the identity over its slots (`LiftedLetters.liftedReader_sum`). So, in the term
of the record with lifts, a reader node summed over the slot of its label is the identity node on its letter with the
same list (`liftTerm_read_sum`): the completion of the identity by the passages of a word is the left extension of the
identity (`conjugate_one`). The colour summands of the value of a disc (Section 14.10, 'The value at a station': the
summands inside a loop are components of one vector) are summed in this way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

section ReadSum

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G]

omit [Fintype G] [DecidableEq Λ] in
/-- The resolution on the reference edge is additive in the map. -/
theorem resolve_sum {Y V ι : Type} [Fintype Y] [DecidableEq Y] [Fintype ι] (Pi : Matrix (Λ × Λ) (Λ × Λ) 𝕜)
    (M : ι → Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    ∑ i, Expr.resolve Pi (M i) = Expr.resolve Pi (∑ i, M i) := by
  unfold Expr.resolve
  rw [Matrix.sum_mul]

omit [Fintype G] in
/-- **A reader node summed over the slot of its label is the identity node on its letter** with the same list
(Lemma 15.17: the readers of a letter sum to the identity). -/
theorem liftTerm_read_sum (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
    (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
    (hΘ : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) (a : Fin n) (g : G) :
    ∑ i : Fin (readers a), Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.read (S := S) a) (g, i) =
      Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.id (S := S) [a]) g := by
  change ∑ i : Fin (readers a), Expr.resolve (Pi (nodeTwist σ [a] [a] ρ) g)
      (leftExtend A (Θ (leftLift σ [a] ρ) a i)) =
    Expr.resolve (Pi (nodeTwist σ [a] [a] ρ) g)
      (completion A (wordPassageAt σ P [a] (leftLift σ [a] ρ)) (wordPassageAt σ P [a] (leftLift σ [a] ρ)) 1)
  rw [resolve_sum, ← Expr.leftExtend_sum, hΘ, completion_eq_leftExtend, conjugate_one]

end ReadSum

end SymPlGH.Paper.Section14Record
