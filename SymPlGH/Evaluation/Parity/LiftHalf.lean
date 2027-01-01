module

public import SymPlGH.Evaluation.Parity.BTwoNet
public import SymPlGH.Problem.Projecting.ProjectingHalfAlgebraicRegular

/-!
# The even code of a normalized ordinary lift

See Section 16. At the normal form of Section 17 (core diagonal one,
order at least two) and physical finite raw type, the mixed triangle
matrices of the core commute (`commute_of_ordinaryFRT`), so the core is
the physical half of a projecting half. Its slices then have a common
orthonormal eigenbasis, which gives the regular block: a unitary `G` with
row and column sums one and the triangle law `TriangleLaw H G`, whose
scaled matrix `F = √n · G` is a complex Hadamard matrix with algebraic
unimodular entries and row and column sums `√n`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.ProjectingSpider SymPlGH.Assembly SymPlGH.FiniteType
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- An entry of finite multiplicative order is algebraic. -/
theorem isAlgebraic_of_pow_eq_one {z : ℂ} {k : ℕ} (hk : 0 < k) (h : z ^ k = 1) :
    IsAlgebraic ℚ z :=
  IsAlgebraic.of_pow hk (h ▸ isAlgebraic_one)

/-- The entries of the core of an ordinary lift are algebraic. -/
theorem lift_core_isAlgebraic {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D)
    (i j : Fin L.order) : IsAlgebraic ℚ (L.core i j) := by
  obtain ⟨k, hk, hpow⟩ := L.core_torsion i j
  exact isAlgebraic_of_pow_eq_one hk hpow

/-- **The projecting half of a normalized ordinary lift** (Sections 17 and 16): physical finite raw type makes the core,
with scale `√n`, a projecting half. -/
def projectingHalfOfLift (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
    (order : 2 ≤ L.order) (frt : OrdinaryFRT M) : ProjectingHalf L.order where
  H := (triangleDataOfLift L hdiag).H
  scale := (triangleDataOfLift L hdiag).scale
  order_ge_two := order
  scale_sq := (triangleDataOfLift L hdiag).scale_sq
  scale_real := (triangleDataOfLift L hdiag).scale_real
  symmetric := (triangleDataOfLift L hdiag).symmetric
  diagonal_one := (triangleDataOfLift L hdiag).diagonal_one
  row_hadamard := (triangleDataOfLift L hdiag).row_hadamard
  entry_unit := (triangleDataOfLift L hdiag).entry_unit
  slices_commute a b := commute_of_ordinaryFRT L hdiag frt a b

/-- The host matrix of the projecting half of a normalized lift is the core of the lift. -/
@[simp] theorem projectingHalfOfLift_H (L : OrdinaryLift fun x y => ι (M x y))
    (hdiag : ∀ a, L.core a a = 1) (order : 2 ≤ L.order) (frt : OrdinaryFRT M) :
    (projectingHalfOfLift L hdiag order frt).H = L.core := rfl

/-- The scale of the projecting half of a normalized lift is `√order`. -/
@[simp] theorem projectingHalfOfLift_scale (L : OrdinaryLift fun x y => ι (M x y))
    (hdiag : ∀ a, L.core a a = 1) (order : 2 ≤ L.order) (frt : OrdinaryFRT M) :
    (projectingHalfOfLift L hdiag order frt).scale = (Real.sqrt L.order : ℂ) := rfl

/-- **The regular block of a normalized ordinary lift** (Lemma 16.4):
a unitary `G` with row and column sums one satisfying the triangle law
with the core, whose scaled matrix `F = √n · G` is an algebraic complex
Hadamard matrix with unimodular entries and row and column sums `√n`. -/
theorem exists_regular_block_of_lift (L : OrdinaryLift fun x y => ι (M x y))
    (hdiag : ∀ a, L.core a a = 1) (order : 2 ≤ L.order) (frt : OrdinaryFRT M) :
    ∃ G F : Matrix (Fin L.order) (Fin L.order) ℂ,
      F = (Real.sqrt L.order : ℂ) • G ∧
      Gᴴ * G = 1 ∧
      (∀ r, ∑ c, G c r = 1) ∧
      (∀ c, ∑ r, G c r = 1) ∧
      TriangleLaw L.core G ∧
      Fᴴ * F = (L.order : ℂ) • (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ∧
      F * Fᴴ = (L.order : ℂ) • (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ∧
      (∀ c r, F c r * star (F c r) = 1) ∧
      (∀ r, ∑ c, F c r = (Real.sqrt L.order : ℂ)) ∧
      (∀ c, ∑ r, F c r = (Real.sqrt L.order : ℂ)) ∧
      (∀ c r, IsAlgebraic ℚ (F c r)) :=
  (projectingHalfOfLift L hdiag order frt).exists_algebraic_regular_block
    (lift_core_isAlgebraic L)

end SymPlGH.Evaluation.Parity
