module

public import SymPlGH.Problem.Ordered.OrderedBoundaryLoop
public import SymPlGH.Problem.Ordinary.OrdinaryBoundaryPowerLabels
public import SymPlGH.Problem.CopyVertexGraph
public import SymPlGH.Hardness.Ordinary.GradedLibrary
public import SymPlGH.Hardness.Ordinary.DiamondGadget

/-!
# The physical band gadget

Sections 36, 34 and 6 (loops and negative edges). With `p = L.period` (even,
killing the phases and the core), the four-mark plane gadget at marks
`(u, w, z, v)` in boundary order (`bandGadget`):

* a centre vertex with spokes: one edge to `u` and to `z`, a bundle of
  `p - 1` parallel edges (the negative edge `H̄`) to `w` and to `v`;
* chords between consecutive marks: one edge on `(u, w)`, a bundle of
  `p - 1` edges on `(z, v)`;
* loops: `p/2 - 1` at `u`, one at `v`.

Every mark has degree `0` modulo `p` (`u`: `2 + (p - 2)`, `w`: `p`, `z`: `p`,
`v`: `2p - 2 + 2`), so the gadget is an even ordinary marked tensor
(`bandGadget_mem`), and its complex reading is a nonzero constant times the
class tensor `Σ_c H(a₀, c) conj H(a₁, c) H(a₂, c) conj H(a₃, c) · H(a₀, a₁) conj H(a₂, a₃)`
(`bandGadget_read`; the loops read the diagonal one of the core).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom PlanarHom.MultiGraph Fisher
open scoped BigOperators ComplexConjugate

variable {q : ℕ} (P : Presentation q) (L : OrdLift P)

/-- The multiplicities of the four spokes, in the boundary order `(u, w, z, v)`. -/
def bandSpokes : Fin 4 → ℕ := ![1, L.period - 1, 1, L.period - 1]

/-- **The physical band gadget.** -/
def bandGadget (x : Fin 4 → Fin q) : P.field.K :=
  (∑ c, ∏ t, edge P (x t) c ^ bandSpokes P L t) * edge P (x 0) (x 1) *
    edge P (x 2) (x 3) ^ (L.period - 1) * edge P (x 0) (x 0) ^ (L.period / 2 - 1) *
      edge P (x 3) (x 3)

/-- Multiplying an ordinary marked tensor by a power of the edge between adjacent ports gives an
    ordinary marked tensor. -/
theorem adjacent_pow_mem {n : ℕ} {f : (Fin n → Fin q) → P.field.K}
    (hf : f ∈ ordinaryMarkedTensors (edge P) n) (i : Fin (n - 1)) (k : ℕ) :
    (fun x => f x * edge P (x (pathSource i)) (x (pathTarget i)) ^ k) ∈
      ordinaryMarkedTensors (edge P) n := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have := orderedBoundaryTensor_mul_adjacent_actual {edge P} _ ih i (edge P) rfl
    refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) n) (funext fun x => ?_)).mp this
    simp only [pow_succ]; ring

/-- Multiplying an ordinary marked tensor by a power of the loop at a port gives an ordinary marked
    tensor. -/
theorem loop_pow_mem {n : ℕ} {f : (Fin n → Fin q) → P.field.K}
    (hf : f ∈ ordinaryMarkedTensors (edge P) n) (j : Fin n) (k : ℕ) :
    (fun x => f x * edge P (x j) (x j) ^ k) ∈ ordinaryMarkedTensors (edge P) n := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have := orderedBoundaryTensor_mul_loop_actual {edge P} _ ih j (edge P) rfl
    refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) n) (funext fun x => ?_)).mp this
    simp only [pow_succ]; ring

/-- The star with spoke multiplicities `bandSpokes`. -/
theorem bandStar_mem :
    (fun x : Fin 4 → Fin q => ∑ c, ∏ t, edge P (x t) c ^ bandSpokes P L t) ∈
      ordinaryMarkedTensors (edge P) 4 := by
  have h := orderedBoundaryGraphValues_replicate {edge P} (copyVertexGraph 4)
    (copyVertexOrderedDrawing 4) (fun _ => edge P) (fun _ => rfl) (bandSpokes P L)
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) 4) (funext fun x => ?_)).mp h
  simp only [boundaryGraphValue, copyVertexGraph, Finset.prod_const_one, one_mul, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr]
  convert Fintype.sum_equiv (Equiv.funUnique Unit (Fin q))
    (fun colour : Unit → Fin q => ∏ t, edge P (x t) (colour ()) ^ bandSpokes P L t)
    (fun c => ∏ t, edge P (x t) c ^ bandSpokes P L t) (fun c => rfl) using 2
  all_goals first | rfl | (congr; exact Subsingleton.elim _ _)

/-- **The band gadget is an ordinary marked tensor.** -/
theorem bandGadget_mem : bandGadget P L ∈ ordinaryMarkedTensors (edge P) 4 := by
  have h1 := adjacent_pow_mem P (bandStar_mem P L) (0 : Fin 3) 1
  have h2 := adjacent_pow_mem P h1 (2 : Fin 3) (L.period - 1)
  have h3 := loop_pow_mem P h2 0 (L.period / 2 - 1)
  have h4 := loop_pow_mem P h3 3 1
  refine (congrArg (· ∈ ordinaryMarkedTensors (edge P) 4) (funext fun x => ?_)).mp h4
  simp only [bandGadget, pow_one]
  rfl

/-- The first band spoke has exponent one. -/
theorem bandSpokes_zero : bandSpokes P L 0 = 1 := rfl
/-- The second band spoke has exponent `p - 1`. -/
theorem bandSpokes_one : bandSpokes P L 1 = L.period - 1 := rfl
/-- The third band spoke has exponent one. -/
theorem bandSpokes_two : bandSpokes P L 2 = 1 := rfl
/-- The fourth band spoke has exponent `p - 1`. -/
theorem bandSpokes_three : bandSpokes P L 3 = L.period - 1 := rfl

/-- The class tensor of the band gadget:
`Σ_c H(a₀, c) conj H(a₁, c) H(a₂, c) conj H(a₃, c) · H(a₀, a₁) conj H(a₂, a₃)`. -/
def bandClass (a : Fin 4 → Fin L.order) : ℂ :=
  (∑ c, L.core (a 0) c * conj (L.core (a 1) c) * L.core (a 2) c * conj (L.core (a 3) c)) *
    L.core (a 0) (a 1) * conj (L.core (a 2) (a 3))

/-- The constant of the reading of the band gadget. -/
def bandConst : ℂ :=
  L.scale ^ (2 * L.period) * L.rowSize * L.scale * L.scale ^ (L.period - 1) *
    L.scale ^ (L.period / 2 - 1) * L.scale

/-- The period of the lift is even. -/
theorem period_mod_two : L.period % 2 = 0 := Nat.even_iff.mp L.toPeriodicLift.period_even

/-- The band constant is nonzero. -/
theorem bandConst_ne_zero : bandConst P L ≠ 0 := by
  have hs := L.scale_ne_zero
  have hr : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
  unfold bandConst
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs) hr) hs)
    (pow_ne_zero _ hs)) (pow_ne_zero _ hs)) hs

/-- **The reading of the band gadget**: a nonzero constant times the class
tensor (the loops read the diagonal one of the core). -/
theorem bandGadget_read (hdiag : ∀ a, L.core a a = 1) (x : Fin 4 → Fin q) :
    P.field.complexEmbedding (bandGadget P L x) =
      bandConst P L * bandClass P L (fun t => L.rowClass (x t)) := by
  obtain ⟨k, hp⟩ : ∃ k, L.period = 2 * k + 2 :=
    ⟨L.period / 2 - 1, by have := period_mod_two P L; have := L.two_le_period; omega⟩
  have hβ : ∀ y, L.rowPhase y ^ (2 * k + 2) = 1 := fun y => by rw [← hp]; exact L.rowPhase_torsion' y
  have hH : ∀ a b, L.core a b ^ (2 * k + 2) = 1 := fun a b => by rw [← hp]; exact L.core_torsion' a b
  have hβ0 : ∀ y, L.rowPhase y ≠ 0 := fun y => L.rowPhase_ne_zero y
  have hH0 : ∀ a b, L.core a b ≠ 0 := fun a b => L.core_ne_zero a b
  have inv_of : ∀ z : ℂ, z ^ (2 * k + 2) = 1 → z ^ (2 * k + 1) = z⁻¹ := fun z hz =>
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hz])
  have invk_of : ∀ z : ℂ, z ^ (2 * k + 2) = 1 → z ^ k * z ^ k = z⁻¹ * z⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hz; exact zero_ne_one hz
    rw [← pow_add, ← mul_inv]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← sq, ← pow_add, show k + k + 2 = 2 * k + 2 by ring, hz]
  have hconj : ∀ a b, conj (L.core a b) = (L.core a b)⁻¹ := fun a b =>
    eq_inv_of_mul_eq_one_left (star_mul_self_of_torsion (by omega) (hH a b))
  have hentry : ∀ y y', P.field.complexEmbedding (edge P y y') =
      L.scale * L.rowPhase y * L.rowPhase y' * L.core (L.rowClass y) (L.rowClass y') :=
    fun y y' => L.entry' y y'
  unfold bandGadget bandConst bandClass
  simp only [map_mul, map_sum, map_pow, hentry, Fin.prod_univ_four, bandSpokes_zero, bandSpokes_one,
    bandSpokes_two, bandSpokes_three, hconj, hdiag, mul_one]
  rw [hp, show (2 * k + 2) / 2 - 1 = k by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
  simp only [mul_pow, pow_one, inv_of _ (hβ _), inv_of _ (hH _ _)]
  have hcentre : ∀ c : Fin q,
      L.scale * L.rowPhase (x 0) * L.rowPhase c * L.core (L.rowClass (x 0)) (L.rowClass c) *
        (L.scale ^ (2 * k + 1) * (L.rowPhase (x 1))⁻¹ * (L.rowPhase c)⁻¹ *
          (L.core (L.rowClass (x 1)) (L.rowClass c))⁻¹) *
        (L.scale * L.rowPhase (x 2) * L.rowPhase c * L.core (L.rowClass (x 2)) (L.rowClass c)) *
        (L.scale ^ (2 * k + 1) * (L.rowPhase (x 3))⁻¹ * (L.rowPhase c)⁻¹ *
          (L.core (L.rowClass (x 3)) (L.rowClass c))⁻¹) =
      (L.scale ^ (2 * (2 * k + 2)) * (L.rowPhase (x 0) * (L.rowPhase (x 1))⁻¹ * L.rowPhase (x 2) *
        (L.rowPhase (x 3))⁻¹)) *
        (fun b => L.core (L.rowClass (x 0)) b * (L.core (L.rowClass (x 1)) b)⁻¹ *
          L.core (L.rowClass (x 2)) b * (L.core (L.rowClass (x 3)) b)⁻¹) (L.rowClass c) := by
    intro c
    have := hβ0 c
    field_simp
    ring
  rw [Finset.sum_congr rfl fun c _ => hcentre c, ← Finset.mul_sum,
    L.toPeriodicLift.sum_rowClass (M := ℂ) (fun b => L.core (L.rowClass (x 0)) b *
      (L.core (L.rowClass (x 1)) b)⁻¹ * L.core (L.rowClass (x 2)) b * (L.core (L.rowClass (x 3)) b)⁻¹),
    nsmul_eq_mul]
  have h0 := hβ0 (x 0); have h1 := hβ0 (x 1); have h2 := hβ0 (x 2); have h3 := hβ0 (x 3)
  have hk0 := invk_of _ (hβ (x 0))
  have hk2 : L.scale ^ k * L.rowPhase (x 0) ^ k * L.rowPhase (x 0) ^ k =
      L.scale ^ k * ((L.rowPhase (x 0))⁻¹ * (L.rowPhase (x 0))⁻¹) := by rw [mul_assoc, hk0]
  rw [hk2]
  field_simp

end SymPlGH.Hardness.Ordinary
