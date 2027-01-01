module

public import SymPlGH.Assembly.Sheet
public import SymPlGH.FiniteType.SheetAlgebra
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCompletion

/-!
# The sorted lift over the coefficient field

Section 28: the scalar `κ` is removed, and `K` is dephased by absorbing
row and column phases into the twin phases. A sorted sheet is a complex
periodic lift of the embedded edge. Its twin phases and its core can be
read inside the coefficient field: fix one physical colour on each shore
and one representative of every class, with `x₀, y₀` the representatives
of the class `0`. The core becomes the dephased
`B(a, b) B(x₀, y₀) / (B(a, y₀) B(x₀, b))` on representatives, the twin
phases `B(x, y₀) / B(x₀, y₀)` and `B(x₀, y) / B(x₀, y₀)`, and the edge is
`B(x₀, y₀)` times the phased block. The core is the complex core up to
torsion gauges on both sides.

* `exists_twinPhaseData`: for every positive multiple `h` of the lift period,
  `TwinPhaseCompletionData` with period and coupon exponent `h`,
  the classes of the lift, the core dephased at the class `0`, the edge as a
  scalar times its phased block (`originalPresentation.block`), and
  the complex core up to torsion row and column gauges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Primary

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Assembly

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

private theorem torsion_pow {z : ℂ} {h : ℕ} (P : ℕ) (hP : P ∣ h) (hz : z ^ P = 1) : z ^ h = 1 := by
  obtain ⟨k, rfl⟩ := hP
  rw [pow_mul, hz, one_pow]

/-- Section 28: the sorted lift read in the coefficient field, with
the core dephased at the class `0` on both shores. -/
theorem exists_twinPhaseData (L : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (h : ℕ) (hpos : 0 < h) (hdiv : L.period ∣ h) :
    ∃ (D : TwinPhaseCompletionData F l r L.order L.order) (κ : F.K),
      D.period = h ∧ D.couponExponent = h ∧
      D.leftClass = L.rowClass ∧ D.rightClass = L.colClass ∧
      (∀ b, D.core ⟨0, L.order_pos⟩ b = 1) ∧ (∀ a, D.core a ⟨0, L.order_pos⟩ = 1) ∧
      κ ≠ 0 ∧
      (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y)) ∧
      ∃ ρ σ : Fin L.order → ℂ, (∀ a, ρ a ^ h = 1) ∧ (∀ b, σ b ^ h = 1) ∧
        ∀ a b, F.complexEmbedding (D.core a b) = ρ a * L.core a b * σ b := by
  classical
  let ι := F.complexEmbedding
  have rowNonempty (a : Fin L.order) : ∃ x, L.rowClass x = a := by
    have card := L.row_card a
    have : 0 < Fintype.card {x // L.rowClass x = a} := card ▸ L.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  have colNonempty (b : Fin L.order) : ∃ y, L.colClass y = b := by
    have card := L.col_card b
    have : 0 < Fintype.card {y // L.colClass y = b} := card ▸ L.colSize_pos
    obtain ⟨⟨y, hy⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨y, hy⟩
  let rowRep (a : Fin L.order) : Fin l := (rowNonempty a).choose
  let colRep (b : Fin L.order) : Fin r := (colNonempty b).choose
  have rowRep_class (a : Fin L.order) : L.rowClass (rowRep a) = a := (rowNonempty a).choose_spec
  have colRep_class (b : Fin L.order) : L.colClass (colRep b) = b := (colNonempty b).choose_spec
  let zero : Fin L.order := ⟨0, L.order_pos⟩
  let x₀ := rowRep zero
  let y₀ := colRep zero
  have rowTorsion (x : Fin l) : L.rowPhase x ^ h = 1 := torsion_pow _ hdiv (L.rowPhase_pow_period x)
  have colTorsion (y : Fin r) : L.colPhase y ^ h = 1 := torsion_pow _ hdiv (L.colPhase_pow_period y)
  have coreTorsion (a b : Fin L.order) : L.core a b ^ h = 1 :=
    torsion_pow _ hdiv (L.core_pow_period a b)
  have nz {z : ℂ} (hz : z ^ h = 1) : z ≠ 0 := by
    intro zero
    rw [zero, zero_pow hpos.ne'] at hz
    exact zero_ne_one hz
  have entry (x : Fin l) (y : Fin r) : ι (B x y) =
      L.scale * L.rowPhase x * L.colPhase y * L.core (L.rowClass x) (L.colClass y) := L.entry x y
  have live (x : Fin l) (y : Fin r) : B x y ≠ 0 := by
    intro zero
    have := entry x y
    rw [zero, map_zero] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero L.scale_ne_zero (nz (rowTorsion x)))
      (nz (colTorsion y))) (nz (coreTorsion _ _)) this.symm
  let κ := B x₀ y₀
  let core (a b : Fin L.order) : F.K :=
    B (rowRep a) (colRep b) * κ / (B (rowRep a) y₀ * B x₀ (colRep b))
  let leftPhase (x : Fin l) : F.K := B x y₀ / κ
  let rightPhase (y : Fin r) : F.K := B x₀ y / κ
  have hx₀ : L.rowClass x₀ = zero := rowRep_class zero
  have hy₀ : L.colClass y₀ = zero := colRep_class zero
  have K₀ := nz (coreTorsion zero zero)
  have s₀ := L.scale_ne_zero
  have ξ₀ := nz (rowTorsion x₀)
  have η₀ := nz (colTorsion y₀)
  have leftRead (x : Fin l) : ι (leftPhase x) =
      L.rowPhase x * L.core (L.rowClass x) zero / (L.rowPhase x₀ * L.core zero zero) := by
    simp only [leftPhase, κ, map_div₀, entry, hx₀, hy₀]
    field_simp
  have rightRead (y : Fin r) : ι (rightPhase y) =
      L.colPhase y * L.core zero (L.colClass y) / (L.colPhase y₀ * L.core zero zero) := by
    simp only [rightPhase, κ, map_div₀, entry, hx₀, hy₀]
    field_simp
  have coreRead (a b : Fin L.order) : ι (core a b) =
      L.core a b * L.core zero zero / (L.core a zero * L.core zero b) := by
    simp only [core, κ, map_div₀, map_mul, entry, rowRep_class, colRep_class, hx₀, hy₀]
    have := nz (rowTorsion (rowRep a))
    have := nz (colTorsion (colRep b))
    have := nz (coreTorsion a zero)
    have := nz (coreTorsion zero b)
    field_simp
  have pow_of_image {z : F.K} (hz : ι z ^ h = 1) : z ^ h = 1 :=
    F.complexEmbedding_injective (by rw [map_pow, hz, map_one])
  let D : TwinPhaseCompletionData F l r L.order L.order :=
    { leftClass := L.rowClass
      rightClass := L.colClass
      core := core
      leftPhase := leftPhase
      rightPhase := rightPhase
      period := h
      period_pos := hpos
      leftPhase_pow := fun x => pow_of_image (by
        rw [leftRead, div_pow, mul_pow, mul_pow, rowTorsion, rowTorsion, coreTorsion, coreTorsion,
          mul_one, div_one])
      rightPhase_pow := fun y => pow_of_image (by
        rw [rightRead, div_pow, mul_pow, mul_pow, colTorsion, colTorsion, coreTorsion, coreTorsion,
          mul_one, div_one])
      couponExponent := h }
  let ρ (a : Fin L.order) : ℂ := (L.core a zero)⁻¹
  let σ (b : Fin L.order) : ℂ := L.core zero zero / L.core zero b
  refine ⟨D, κ, rfl, rfl, rfl, rfl, ?_, ?_, live x₀ y₀, ?_, ρ, σ, ?_, ?_, ?_⟩
  · intro b
    apply F.complexEmbedding_injective
    change ι (core zero b) = ι 1
    rw [coreRead, map_one]
    have := nz (coreTorsion zero b)
    field_simp
  · intro a
    apply F.complexEmbedding_injective
    change ι (core a zero) = ι 1
    rw [coreRead, map_one]
    have := nz (coreTorsion a zero)
    field_simp
  · intro x y
    apply F.complexEmbedding_injective
    change ι (B x y) = ι (κ * (leftPhase x * core (L.rowClass x) (L.colClass y) * rightPhase y))
    rw [map_mul, map_mul, map_mul, leftRead, rightRead, coreRead]
    simp only [κ, entry, hx₀, hy₀]
    have := nz (coreTorsion (L.rowClass x) zero)
    have := nz (coreTorsion zero (L.colClass y))
    field_simp
  · intro a
    simp only [ρ, inv_pow, coreTorsion, inv_one]
  · intro b
    simp only [σ, div_pow, coreTorsion, div_one]
  · intro a b
    change ι (core a b) = ρ a * L.core a b * σ b
    rw [coreRead]
    simp only [ρ, σ]
    have := nz (coreTorsion a zero)
    have := nz (coreTorsion zero b)
    field_simp

end SymPlGH.Structure.Primary
