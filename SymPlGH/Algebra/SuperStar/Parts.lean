module

public import SymPlGH.Algebra.SuperStar.SuperCentre

/-!
# Even and odd parts in a `*`-superalgebra

The even part `ev x = (x + γ x)/2` and the odd part `od x = (x - γ x)/2` of an element of a
`FinSuperStarAlgebra`; how they multiply, how the star and the trace see them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators

namespace FinSuperStarAlgebra

variable (A : FinSuperStarAlgebra)

/-- The even part. -/
def ev (x : Fin A.N → ℂ) : Fin A.N → ℂ := (1 / 2 : ℂ) • (x + A.γ *ᵥ x)
/-- The odd part. -/
def od (x : Fin A.N → ℂ) : Fin A.N → ℂ := (1 / 2 : ℂ) • (x - A.γ *ᵥ x)

variable {A}

/-- Every element is the sum of its even and odd parts. -/
theorem ev_add_od (x : Fin A.N → ℂ) : A.ev x + A.od x = x := by
  rw [ev, od, ← smul_add]; ext i; simp; ring

/-- The even part minus the odd part is the grading operator applied to the vector. -/
theorem ev_sub_od (x : Fin A.N → ℂ) : A.ev x - A.od x = A.γ *ᵥ x := by
  rw [ev, od, ← smul_sub]; ext i; simp; ring

/-- The grading fixes the even part. -/
theorem γ_ev (x : Fin A.N → ℂ) : A.γ *ᵥ A.ev x = A.ev x := by
  rw [ev, mulVec_smul, mulVec_add, γ_γ, add_comm]

/-- The grading negates the odd part. -/
theorem γ_od (x : Fin A.N → ℂ) : A.γ *ᵥ A.od x = -A.od x := by
  rw [od, mulVec_smul, mulVec_sub, γ_γ, ← smul_neg, neg_sub]

/-- The even part of `γ x` is the even part of `x`. -/
theorem ev_γ (x : Fin A.N → ℂ) : A.ev (A.γ *ᵥ x) = A.ev x := by
  rw [ev, ev, γ_γ, add_comm]

/-- The odd part of `γ x` is minus the odd part of `x`. -/
theorem od_γ (x : Fin A.N → ℂ) : A.od (A.γ *ᵥ x) = -A.od x := by
  rw [od, od, γ_γ, ← smul_neg, neg_sub]

/-- Taking the even part is additive. -/
theorem ev_add (x y : Fin A.N → ℂ) : A.ev (x + y) = A.ev x + A.ev y := by
  simp only [ev, mulVec_add, ← smul_add]; congr 1; abel
/-- The odd part is additive. -/
theorem od_add (x y : Fin A.N → ℂ) : A.od (x + y) = A.od x + A.od y := by
  simp only [od, mulVec_add, ← smul_add]; congr 1; abel
/-- The even part is linear over `ℂ`. -/
theorem ev_smul (c : ℂ) (x : Fin A.N → ℂ) : A.ev (c • x) = c • A.ev x := by
  simp only [ev, mulVec_smul, ← smul_add, smul_smul, mul_comm c]
/-- The odd part is linear over `ℂ`. -/
theorem od_smul (c : ℂ) (x : Fin A.N → ℂ) : A.od (c • x) = c • A.od x := by
  simp only [od, mulVec_smul, ← smul_sub, smul_smul, mul_comm c]
/-- The even part commutes with negation. -/
theorem ev_neg (x : Fin A.N → ℂ) : A.ev (-x) = -A.ev x := by
  rw [eq_neg_iff_add_eq_zero, ← ev_add, neg_add_cancel]; simp [ev]

/-- An even element is its own even part. -/
theorem ev_of_even {x : Fin A.N → ℂ} (h : A.γ *ᵥ x = x) : A.ev x = x := by
  rw [ev, h]; ext i; simp; ring
/-- The odd part of an even element is zero. -/
theorem od_of_even {x : Fin A.N → ℂ} (h : A.γ *ᵥ x = x) : A.od x = 0 := by
  rw [od, h, sub_self, smul_zero]
/-- The even part of an odd element is zero. -/
theorem ev_of_odd {x : Fin A.N → ℂ} (h : A.γ *ᵥ x = -x) : A.ev x = 0 := by
  rw [ev, h, add_neg_cancel, smul_zero]
/-- An odd element is its own odd part. -/
theorem od_of_odd {x : Fin A.N → ℂ} (h : A.γ *ᵥ x = -x) : A.od x = x := by
  rw [od, h, sub_neg_eq_add]; ext i; simp; ring

/-- The even part is idempotent. -/
theorem ev_ev (x : Fin A.N → ℂ) : A.ev (A.ev x) = A.ev x := ev_of_even (γ_ev x)
/-- The odd part of an even part is zero. -/
theorem od_ev (x : Fin A.N → ℂ) : A.od (A.ev x) = 0 := od_of_even (γ_ev x)
/-- The even part of an odd part is zero. -/
theorem ev_od (x : Fin A.N → ℂ) : A.ev (A.od x) = 0 := ev_of_odd (γ_od x)
/-- The odd part is idempotent. -/
theorem od_od (x : Fin A.N → ℂ) : A.od (A.od x) = A.od x := od_of_odd (γ_od x)

/-- The even part of a product is the product of the even parts plus the product of the odd parts. -/
theorem ev_mul (p q : Fin A.N → ℂ) :
    A.ev (A.mul p q) = A.mul (A.ev p) (A.ev q) + A.mul (A.od p) (A.od q) := by
  have e : A.mul p q + A.γ *ᵥ A.mul p q =
      (2 : ℂ) • (A.mul (A.ev p) (A.ev q) + A.mul (A.od p) (A.od q)) := by
    have e1 : A.mul p q = A.mul (A.ev p + A.od p) (A.ev q + A.od q) := by rw [ev_add_od, ev_add_od]
    rw [γ_mul, ← ev_sub_od p, ← ev_sub_od q, e1]
    simp only [mul_add, add_mul, mul_sub, sub_mul]
    module
  rw [ev, e, smul_smul]; norm_num

/-- The odd part of a product is even times odd plus odd times even. -/
theorem od_mul (p q : Fin A.N → ℂ) :
    A.od (A.mul p q) = A.mul (A.ev p) (A.od q) + A.mul (A.od p) (A.ev q) := by
  have e : A.mul p q - A.γ *ᵥ A.mul p q =
      (2 : ℂ) • (A.mul (A.ev p) (A.od q) + A.mul (A.od p) (A.ev q)) := by
    have e1 : A.mul p q = A.mul (A.ev p + A.od p) (A.ev q + A.od q) := by rw [ev_add_od, ev_add_od]
    rw [γ_mul, ← ev_sub_od p, ← ev_sub_od q, e1]
    simp only [mul_add, add_mul, mul_sub, sub_mul]
    module
  rw [od, e, smul_smul]; norm_num

/-- The super star of an even part is even. -/
theorem γ_sstar_ev (x : Fin A.N → ℂ) : A.γ *ᵥ A.sstar (A.ev x) = A.sstar (A.ev x) := by
  rw [γ_sstar, γ_ev]
/-- The super star of an odd part is odd. -/
theorem γ_sstar_od (x : Fin A.N → ℂ) : A.γ *ᵥ A.sstar (A.od x) = -A.sstar (A.od x) := by
  rw [γ_sstar, γ_od, eq_neg_iff_add_eq_zero, ← sstar_add, neg_add_cancel, sstar_zero]

/-! ### The trace and the parity -/

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
