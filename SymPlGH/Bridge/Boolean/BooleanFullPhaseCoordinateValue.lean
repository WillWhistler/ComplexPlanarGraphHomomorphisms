module

public import SymPlGH.Core.Boolean.BooleanModFourLocalPairSum

/-!
# Value recurrence under an explicit coordinate change

These are exact one-step sum identities. A supplied assignment
equivalence and its stated vector equality identify the original
coordinate sum with an orthogonal pivot plus residual coordinates.
No basis-change algorithm or complexity bound is claimed here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}
variable {K : Type*} [CommRing K]

/-- One diagonal block factors from the original Boolean coordinate
sum when an explicit coordinate equivalence supplies the pivot and
residual decomposition. -/
theorem BooleanModFourQuadratic.diagonal_coordinate_value
    {n m : ℕ}
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (u : V) (residual : Fin m → V)
    (tag : Fin 4)
    (htag : ((tag.val : ℕ) : ZMod 4) = Q u)
    (horth : ∀ j, C u (residual j) = 0)
    (coord : (Bool × (Fin m → Bool)) ≃
      (Fin n → Bool))
    (hcoord : ∀ a bits,
      (∑ i, boolToF2 ((coord (a, bits)) i) • basis i) =
        boolToF2 a • u +
          ∑ j, boolToF2 (bits j) • residual j) :
    (∑ bits : Fin n → Bool,
      fourthPhase ι
        (Q (∑ i, boolToF2 (bits i) • basis i))) =
      (1 + fourthPhase ι (tag.val : ZMod 4)) *
        (∑ bits : Fin m → Bool,
          fourthPhase ι
            (Q (∑ j,
              boolToF2 (bits j) • residual j))) := by
  have hsum :
      (∑ bits : Fin n → Bool,
        fourthPhase ι
          (Q (∑ i, boolToF2 (bits i) • basis i))) =
      ∑ a : Bool, ∑ bits : Fin m → Bool,
        fourthPhase ι
          (Q (boolToF2 a • u +
            ∑ j, boolToF2 (bits j) • residual j)) := by
    rw [← Equiv.sum_comp coord,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro bits _
    rw [hcoord]
  rw [hsum, Q.diagonal_sum ι hι u]
  · rw [htag]
  · intro bits
    simp [horth]

/-- One hyperbolic block factors from the original coordinate sum
under an explicit two-bit assignment equivalence and orthogonality
of the residual vectors. -/
theorem BooleanModFourQuadratic.pair_coordinate_value
    {n m : ℕ}
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (u v : V) (residual : Fin m → V)
    (huv : C u v = 1)
    (firstTag secondTag : Fin 4)
    (hfirst : ((firstTag.val : ℕ) : ZMod 4) = Q u)
    (hsecond : ((secondTag.val : ℕ) : ZMod 4) = Q v)
    (horthU : ∀ j, C u (residual j) = 0)
    (horthV : ∀ j, C v (residual j) = 0)
    (coord : (Bool × Bool × (Fin m → Bool)) ≃
      (Fin n → Bool))
    (hcoord : ∀ a b bits,
      (∑ i, boolToF2 ((coord (a, b, bits)) i) • basis i) =
        boolToF2 a • u + boolToF2 b • v +
          ∑ j, boolToF2 (bits j) • residual j) :
    (∑ bits : Fin n → Bool,
      fourthPhase ι
        (Q (∑ i, boolToF2 (bits i) • basis i))) =
      booleanHyperbolicBlock ι firstTag secondTag *
        (∑ bits : Fin m → Bool,
          fourthPhase ι
            (Q (∑ j,
              boolToF2 (bits j) • residual j))) := by
  have hsum :
      (∑ bits : Fin n → Bool,
        fourthPhase ι
          (Q (∑ i, boolToF2 (bits i) • basis i))) =
      ∑ a : Bool, ∑ b : Bool,
        ∑ bits : Fin m → Bool,
          fourthPhase ι
            (Q (boolToF2 a • u +
              boolToF2 b • v +
                ∑ j, boolToF2 (bits j) • residual j)) := by
    rw [← Equiv.sum_comp coord,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro bits _
    rw [hcoord]
  rw [hsum, Q.alternating_pair_sum ι hι u v huv]
  · have htag (tag : Fin 4) :
        phaseFin4 (tag.val : ZMod 4) = tag := by
        fin_cases tag <;> decide
    rw [← hfirst, ← hsecond, htag, htag]
  · intro bits
    simp [horthU]
  · intro bits
    simp [horthV]

end SymPlGH.Bridge
