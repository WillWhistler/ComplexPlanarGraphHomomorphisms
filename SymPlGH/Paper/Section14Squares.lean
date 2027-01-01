module

public import SymPlGH.Structure.Primary.Powers
public import SymPlGH.Problem.PoweredHadamardBlowupFibres

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 14.12: the squares

At finite type (finite rays at two terminals of one side, on both sides) the entrywise square
`C^{∘2}` of the Hadamard block is a twinned Hadamard matrix whose twin classes have one size `t`
on both sides: maps `ι` and `κ` from the left and from the right colours onto a set of `n / t`
elements with all fibres of size `t`, roots of unity `α x`, `β y` and a complex Hadamard matrix
`C_sq` of order `n / t` with `C(x, y)^2 = α x β y C_sq(ι x, κ y)`.

The two Hadamard blow-ups of `C^{∘2}` and of its transpose (`exists_poweredHadamardBlowup_of_finiteRawType`)
give the classes and the uniform size on both sides (`rowCard_eq_transposeColumnMultiplicity`,
`order_eq_of_transpose`); the unit gauges are renormalised at class representatives, which makes
them ratios of entries, hence roots of unity.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Squares

open SymPlGH.TwoSorted SymPlGH.TwoSorted.HadamardBlowup
open scoped Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- **Lemma 14.12** (the squares): if the palette has finite type at two terminals of one side
(finite rays at the two-terminal words of either side), with entries and grades of period
`period`, then there are `t > 0` and `m` with `m * t = q`, maps `ι`, `κ` from the left and from
the right colours to `Fin m` whose fibres all have `t` elements, roots of unity `α x`, `β y` and a
complex Hadamard matrix `C_sq` of order `m` such that `C(x, y)^2 = α x β y C_sq(ι x, κ y)`. -/
theorem squares (embed : P.field.K →+* ℂ) (qPositive : 0 < q) (period : ℕ) (wide : 2 ≤ period)
    (left : R.leftOrder ∣ period) (right : R.rightOrder ∣ period)
    (root : ∀ i j, P.block i j ^ period = 1)
    (finite : ∀ side : Bool, (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite) :
    ∃ (t m : ℕ) (ι κ : Fin q → Fin m) (α β : Fin q → ℂ) (Csq : Matrix (Fin m) (Fin m) ℂ),
      0 < t ∧ m * t = q ∧ (∀ a, Nat.card {x // ι x = a} = t) ∧ (∀ b, Nat.card {y // κ y = b} = t) ∧
      (∀ x, ∃ k, 0 < k ∧ α x ^ k = 1) ∧ (∀ y, ∃ k, 0 < k ∧ β y ^ k = 1) ∧ Csq.IsHadamard ∧
      ∀ x y, embed (P.block x y) ^ 2 = α x * β y * Csq (ι x) (κ y) := by
  let N : Fin q → Fin q → ℂ := fun i j => embed (P.block i j ^ 2)
  obtain ⟨B, ontoB⟩ := exists_poweredHadamardBlowup_of_finiteRawType R embed qPositive period 2 wide
    left right root finite
  obtain ⟨C₀, ontoC⟩ := exists_poweredHadamardBlowup_of_finiteRawType R.transpose embed qPositive period 2
    wide right left (fun i j => root j i) (SymPlGH.Structure.Primary.finite_rays_transpose_all R finite)
  let C : HadamardBlowup (fun i j => N j i) := C₀
  have mult := (SymPlGH.Structure.Primary.order_eq_of_transpose qPositive B C ontoB ontoC).2
  have ontoK := B.columnClass_surjective qPositive
  let r : Fin B.order → Fin q := fun a => (ontoB a).choose
  let s : Fin B.order → Fin q := fun b => (ontoK b).choose
  have hr (a : Fin B.order) : B.rowClass (r a) = a := (ontoB a).choose_spec
  have hs (b : Fin B.order) : B.columnClass (s b) = b := (ontoK b).choose_spec
  have liveL (i : Fin q) : B.left i ≠ 0 := nonzero_of_unitary (B.leftUnit i)
  have liveR (j : Fin q) : B.right j ≠ 0 := nonzero_of_unitary (B.rightUnit j)
  have tPos : 0 < B.columnMultiplicity := B.columnMultiplicity_pos qPositive
  have orderPos : 0 < B.order := Fin.pos (B.rowClass ⟨0, qPositive⟩)
  have periodPos : 0 < period := by omega
  have entryRoot (i j : Fin q) : N i j ^ period = 1 := by
    change embed (P.block i j ^ 2) ^ period = 1
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, root, one_pow, map_one]
  have entryLive (i j : Fin q) : N i j ≠ 0 := by
    intro zero
    have h := entryRoot i j
    rw [zero, zero_pow periodPos.ne'] at h
    exact zero_ne_one h
  refine ⟨B.columnMultiplicity, B.order, B.rowClass, B.columnClass,
    fun x => B.left x / B.left (r (B.rowClass x)), fun y => B.right y / B.right (s (B.columnClass y)),
    gaugeCore B.core (fun a => B.left (r a)) (fun b => B.right (s b)), tPos, ?_, ?_, B.columnCard,
    fun x => ⟨period, periodPos, ?_⟩, fun y => ⟨period, periodPos, ?_⟩, ?_, fun x y => ?_⟩
  · obtain ⟨e, _⟩ := B.exists_columnFibreIndex
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_prod] at h
    exact h.symm
  · intro a
    rw [rowCard_eq_transposeColumnMultiplicity B C ontoB ontoC a, mult]
  · -- `α x` is the ratio of two entries in one column
    have ratio : B.left x / B.left (r (B.rowClass x)) = N x ⟨0, qPositive⟩ / N (r (B.rowClass x)) ⟨0, qPositive⟩ := by
      have t₁ : N x ⟨0, qPositive⟩ = _ := B.table x ⟨0, qPositive⟩
      have t₂ : N (r (B.rowClass x)) ⟨0, qPositive⟩ = _ := B.table (r (B.rowClass x)) ⟨0, qPositive⟩
      rw [t₁, t₂, hr]
      field_simp [liveL x, liveL (r (B.rowClass x)), liveR ⟨0, qPositive⟩,
        nonzero_of_unitary (B.hadamard.apply_mem (B.rowClass x) (B.columnClass ⟨0, qPositive⟩))]
    show (B.left x / B.left (r (B.rowClass x))) ^ period = 1
    rw [ratio, div_pow, entryRoot, entryRoot, div_one]
  · have ratio : B.right y / B.right (s (B.columnClass y)) = N ⟨0, qPositive⟩ y / N ⟨0, qPositive⟩ (s (B.columnClass y)) := by
      have t₁ : N ⟨0, qPositive⟩ y = _ := B.table ⟨0, qPositive⟩ y
      have t₂ : N ⟨0, qPositive⟩ (s (B.columnClass y)) = _ := B.table ⟨0, qPositive⟩ (s (B.columnClass y))
      rw [t₁, t₂, hs]
      field_simp [liveR y, liveR (s (B.columnClass y)), liveL ⟨0, qPositive⟩,
        nonzero_of_unitary (B.hadamard.apply_mem (B.rowClass ⟨0, qPositive⟩) (B.columnClass y))]
    show (B.right y / B.right (s (B.columnClass y))) ^ period = 1
    rw [ratio, div_pow, entryRoot, entryRoot, div_one]
  · exact gaugeCore_isHadamard B.core B.hadamard orderPos _ _ (fun a => B.leftUnit (r a))
      (fun b => B.rightUnit (s b))
  · have table := B.table x y
    change embed (P.block x y ^ 2) = _ at table
    rw [← map_pow, table]
    change _ = B.left x / B.left (r (B.rowClass x)) * (B.right y / B.right (s (B.columnClass y))) *
      (B.left (r (B.rowClass x)) * B.core (B.rowClass x) (B.columnClass y) * B.right (s (B.columnClass y)))
    field_simp [liveL (r (B.rowClass x)), liveR (s (B.columnClass y))]

end SymPlGH.Paper.Squares
