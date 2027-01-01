module

public import SymPlGH.Problem.Projecting.ProjectingHalfTriangleSlice
public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import SymPlGH.Core.ChannelReadoutProjection
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.ColoredSeriesComposition
public import PlanarHom.PlanarFaces
public import PlanarHom.TwoTerminalSeriesDegree
public import PlanarHom.TwoTerminalSeriesStrip
public import SymPlGH.Problem.Projecting.ProjectingHalfScaledRegular

/-!
# The exact paid equality on a retained corner lead

The two edges on each original lead enforce equality of its original
vertex colour and its private rim colour. Distinct visits pay their
own factor and still use the single original vertex assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open scoped Matrix Classical
open Matrix

variable {q : ℕ}
variable (P : ProjectingHalf q) (G : Matrix (Fin q) (Fin q) ℂ)

/-- The two pure F arms of a corner sleeve, using the issued odd bundle
on the arm next to the rim mark. -/
def reverseFaceSleeve (F : Matrix (Fin q) (Fin q) ℂ) (period : ℕ) (a b : Fin q) : ℂ :=
  ∑ r, F a r * F b r ^ (period-1)

/-- The actual contracted sleeve is a scalar equality, by the same
F Fᴴ identity as the original degree-one boundary padding. -/
theorem reverseFaceSleeve_scaled (unitary : Gᴴ * G = 1)
    (period : ℕ) (payment : ℂ)
    (bundle : ∀ i j, star ((P.scale • G) i j) = payment * ((P.scale • G) i j) ^ (period-1))
    (a b : Fin q) :
    payment * reverseFaceSleeve (P.scale • G) period a b = if a = b then (q : ℂ) else 0 := by
  let F := P.scale • G
  have unitary' : G * Gᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr unitary)
  have equal : F * Fᴴ = (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
    change (P.scale • G) * (P.scale • G)ᴴ = _
    rw [Matrix.conjTranspose_smul,P.scale_real,Matrix.smul_mul,Matrix.mul_smul,unitary',smul_smul,
      ← pow_two,P.scale_sq]
  have read := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M a b) equal
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul] at read
  rw [reverseFaceSleeve,Finset.mul_sum]
  have same : (∑ r, payment * ((P.scale • G) a r * ((P.scale • G) b r)^(period-1))) =
      ∑ r, F a r * star (F b r) := by
    apply Finset.sum_congr rfl
    intro r _
    change _ = (P.scale • G) a r * star ((P.scale • G) b r)
    rw [bundle]
    ring
  rw [same,read]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero]

/-- Summing the exact padded visits retains the original pinned colour
at every occurrence, even when the arrival map repeats a vertex. -/
theorem reverseFaceSleeves_sum (unitary : Gᴴ * G = 1)
    (period : ℕ) (payment : ℂ) (live : payment ≠ 0)
    (bundle : ∀ i j, star ((P.scale • G) i j) = payment * ((P.scale • G) i j) ^ (period-1))
    {V A : Type} [Fintype A] (arrive : A → V)
    (old : V → Fin q) (body : (A → Fin q) → ℂ) :
    (∑ pin : A → Fin q,
      (∏ a, reverseFaceSleeve (P.scale • G) period (old (arrive a)) (pin a)) * body pin) =
      ((q : ℂ)/payment) ^ Fintype.card A * body (old ∘ arrive) := by
  let fixed := old ∘ arrive
  have factor (a b : Fin q) :
      reverseFaceSleeve (P.scale • G) period a b = if b = a then (q : ℂ)/payment else 0 := by
    apply mul_left_cancel₀ live
    rw [reverseFaceSleeve_scaled P G unitary period payment bundle]
    by_cases equal : b = a
    · simp only [equal,ite_true]
      field_simp
    · exact by simp [equal,Ne.symm equal]
  simp only [factor]
  rw [show (∑ pin : A → Fin q, (∏ a, if pin a = old (arrive a) then (q : ℂ)/payment else 0)
      * body pin) = ∑ pin : A → Fin q,
      if pin = fixed then ((q : ℂ)/payment) ^ Fintype.card A * body pin else 0 from by
    apply Finset.sum_congr rfl
    intro pin _
    have pair : ((∏ a, if pin a = fixed a then (q : ℂ)/payment else 0) * body pin) =
        if pin = fixed then ((q : ℂ)/payment) ^ Fintype.card A * body pin else 0 := by
      rw [Fintype.prod_ite_zero]
      by_cases same : pin = fixed
      · subst pin
        simp [div_pow]
      · have nowhere : ¬ ∀ a, pin a = fixed a := fun read => same (funext read)
        simp [nowhere,same]
    exact pair]
  simp [fixed]

end SymPlGH.ProjectingSpider
