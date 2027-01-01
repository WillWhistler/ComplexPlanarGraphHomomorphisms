module

public import SymPlGH.Hardness.Sorted.PumpOneBox
public import SymPlGH.Hardness.Sorted.PumpOneAnnulus
public import SymPlGH.Paper.OpeningPeriod

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diamond of a bipartite twinned Hadamard matrix on twin classes

Lemma 9.7(i), bipartite kind. For a Hadamard matrix
`H` and a matrix `Y` indexed by the columns of `H`, the *diamond* of `Y` is the
matrix indexed by the rows of `H` with the entries
`◇(Y)(a, a') = ∑_{y, y'} Y(y, y') H(a, y) conj H(a', y) conj H(a, y') H(a', y')`
(`coreDiamond`).

Let `B` be a bipartite twinned Hadamard matrix, read in `ℂ` through a
periodic lift (scalar `c`, phases, Hadamard core `H`, twin classes of `t` and
`t'` colours on the left and on the right), and let `h` be any period of the
lift. Take a gadget value `X` with two terminals on the right, and join both
terminals to two new left terminals `x, x'` by the four bundles of the
four-cycle: `x y` and `x' y'` single edges, `x' y` and `x y'` conjugate edges
(bundles of `h - 1` edges). This is the box of `PumpOne` with the
multiplicities `1, h - 1, h - 1, 1`; it is a gadget value with two terminals on
the left (`PumpOne.mem_box`).

If `X` is constant on twin classes, with value `Y` on the classes, then the box
at the colours `x, x'` is `t'^2 c^{2h} ◇(Y)` at the classes of `x` and `x'`
(`box_diamond_classes`): the phases cancel and each pair of right classes is
summed over `t'^2` pairs of colours. The paper takes `c = 1`.
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Classical

/-- **The diamond** of a matrix `Y` on the columns of `H`: the matrix on the
rows of `H` with the entries
`∑_{y, y'} Y(y, y') H(a, y) conj H(a', y) conj H(a, y') H(a', y')`. -/
def coreDiamond {m : ℕ} (H Y : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun a a' => ∑ y, ∑ y', Y y y' * (H a y * star (H a' y) * star (H a y') * H a' y')

variable {K : Type} [Field K] {l r : ℕ} (B : Matrix (Fin l) (Fin r) K) (ι : K →+* ℂ)

/-- The box at two left colours, with both right marks summed over the right
colours only. -/
theorem box_inl (a₁ a₂ b₁ b₂ : ℕ) (X : (Fin 2 → Fin l ⊕ Fin r) → K) (x x' : Fin l) :
    box B 1 a₁ a₂ b₁ b₂ X ![.inl x, .inl x'] =
      ∑ y, ∑ y', (B x y' ^ b₁ * B x y ^ a₁) *
        (X ![.inr y, .inr y'] * (B x' y ^ a₂ * B x' y' ^ b₂)) := by
  have z10 : ¬ ((0 : Fin 2) = 1) := by decide
  simp only [box, sum_fin_two_fun, Fintype.sum_sum_type, edge_apply, shoreOf, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, z10, false_and,
    ite_false, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, true_and, doubleTable, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
  rfl

variable {B ι}

/-- The four entries of the four-cycle, at a period of the lift. -/
theorem fourCycle_entries (L : PeriodicLift fun x y => ι (B x y)) {h : ℕ} (hper : L.IsPeriod h)
    (x x' : Fin l) (y y' : Fin r) :
    ι ((B x y' ^ (h - 1) * B x y ^ 1) * (B x' y ^ (h - 1) * B x' y' ^ 1)) =
      L.scale ^ (2 * h) *
        (L.core (L.rowClass x) (L.colClass y) * star (L.core (L.rowClass x') (L.colClass y)) *
          star (L.core (L.rowClass x) (L.colClass y')) *
          L.core (L.rowClass x') (L.colClass y')) := by
  have hpos := hper.pos
  have ne {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : z ≠ 0 := ne_zero_of_torsion hn hz
  have starInv (a b : Fin L.order) : star (L.core a b) = (L.core a b)⁻¹ :=
    eq_inv_of_mul_eq_one_left (star_mul_self_of_torsion hpos (hper.core_pow a b))
  have entryNe (u : Fin l) (v : Fin r) : ι (B u v) ≠ 0 := by
    rw [L.entry]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero L.scale_ne_zero (ne hpos (hper.rowPhase_pow u)))
      (ne hpos (hper.colPhase_pow v))) (ne hpos (hper.core_pow _ _))
  have entryPow (u : Fin l) (v : Fin r) : ι (B u v) ^ h = L.scale ^ h := by
    rw [L.entry, mul_pow, mul_pow, mul_pow, hper.rowPhase_pow, hper.colPhase_pow, hper.core_pow,
      mul_one, mul_one, mul_one]
  have pred (u : Fin l) (v : Fin r) : ι (B u v) ^ (h - 1) = L.scale ^ h * (ι (B u v))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (entryNe u v), ← pow_succ, Nat.sub_add_cancel hpos, entryPow]
  simp only [map_mul, map_pow, pow_one, pred]
  rw [starInv, starInv, L.entry x y, L.entry x' y, L.entry x y', L.entry x' y']
  have s0 := L.scale_ne_zero
  have p0 := ne hpos (hper.rowPhase_pow x)
  have p1 := ne hpos (hper.rowPhase_pow x')
  have q0 := ne hpos (hper.colPhase_pow y)
  have q1 := ne hpos (hper.colPhase_pow y')
  have c0 := ne hpos (hper.core_pow (L.rowClass x) (L.colClass y))
  have c1 := ne hpos (hper.core_pow (L.rowClass x') (L.colClass y))
  have c2 := ne hpos (hper.core_pow (L.rowClass x) (L.colClass y'))
  have c3 := ne hpos (hper.core_pow (L.rowClass x') (L.colClass y'))
  rw [two_mul, pow_add]
  field_simp

/-- **The diamond on twin classes, bipartite kind.** Let `L` be a periodic
lift of a rectangular block `B` read in `ℂ` through `ι`, and `h` a period of
it. Let `X` be a gadget value with two terminals on the right, and join its
terminals to two new left terminals by the four-cycle with one edge `x y`, one
edge `x' y'` and conjugate edges (`h - 1` parallel edges) `x' y` and `x y'`.
The result is a gadget value with two terminals on the left. If `X` is `Y` on
twin classes, then at the colours `x, x'` its value is
`t'^2 c^{2h} ◇(Y)(a(x), a(x'))`, where `t'` is the number of colours of a right
twin class, `c` the scalar and `◇` the diamond on the Hadamard core. -/
theorem box_diamond_classes (L : PeriodicLift fun x y => ι (B x y)) {h : ℕ}
    (hper : L.IsPeriod h) {X : (Fin 2 → Fin l ⊕ Fin r) → K}
    (hX : X ∈ sortedMarkedTensors B ![1, 1]) (Y : Matrix (Fin L.order) (Fin L.order) ℂ)
    (classes : ∀ y y', ι (X ![.inr y, .inr y']) = Y (L.colClass y) (L.colClass y')) :
    box B 1 1 (h - 1) (h - 1) 1 X ∈ sortedMarkedTensors B ![0, 0] ∧
    ∀ x x', ι (box B 1 1 (h - 1) (h - 1) 1 X ![.inl x, .inl x']) =
      (L.colSize : ℂ) ^ 2 * L.scale ^ (2 * h) *
        coreDiamond L.core Y (L.rowClass x) (L.rowClass x') := by
  refine ⟨mem_box B 1 1 (h - 1) (h - 1) 1 hX, fun x x' => ?_⟩
  rw [box_inl, map_sum]
  have term (y y' : Fin r) :
      ι ((B x y' ^ (h - 1) * B x y ^ 1) * (X ![.inr y, .inr y'] *
        (B x' y ^ (h - 1) * B x' y' ^ 1))) =
      Y (L.colClass y) (L.colClass y') * (L.scale ^ (2 * h) *
        (L.core (L.rowClass x) (L.colClass y) * star (L.core (L.rowClass x') (L.colClass y)) *
          star (L.core (L.rowClass x) (L.colClass y')) *
          L.core (L.rowClass x') (L.colClass y'))) := by
    rw [← fourCycle_entries L hper x x' y y', ← classes, ← map_mul]
    congr 1
    ring
  refine (Finset.sum_congr rfl fun y _ =>
    (map_sum ι _ _).trans (Finset.sum_congr rfl fun y' _ => term y y')).trans ?_
  let G : Fin L.order → Fin L.order → ℂ := fun b b' => Y b b' * (L.scale ^ (2 * h) *
    (L.core (L.rowClass x) b * star (L.core (L.rowClass x') b) *
      star (L.core (L.rowClass x) b') * L.core (L.rowClass x') b'))
  change ∑ y, ∑ y', G (L.colClass y) (L.colClass y') = _
  rw [Finset.sum_congr rfl fun y _ => L.sum_colClass (G (L.colClass y)),
    L.sum_colClass (fun b => L.colSize • ∑ b', G b b')]
  simp only [G, coreDiamond, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

end SymPlGH.Hardness.Sorted.PumpOne
