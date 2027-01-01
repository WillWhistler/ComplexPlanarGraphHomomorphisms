module

public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product of the two densities at the unit

Lemma 15.24 (`P Q = c M`, the product on the right being the left action of the central element `c` of `e R`;
`Z := D P Q D` is the sum of `c_α 1_α M_0`).

Matrices of opened maps at the unit, over `R ⊗ X` (the physical word) and `R ⊗ Y` (the unit). The tree
state `u` is twisted by `g`, the cup system `c = v^*` by `g⁻¹`, `c u = L_γ ⊗ 1`, `e` is a central
self-adjoint idempotent and `Π` a self-adjoint matrix fixing `e u` (the projection onto the selected
pieces). With `E = L_e ⊗ 1`, `e' = α_g⁻¹ e`:

* `density_tree`: `Π (E u u^*) Π = (E u)(E u)^*`; `density_cup`: `Π (E c^* c) Π = (c E Π)^* (c E Π)`;
* `densities_mul`: **`P Q = (L_w ⊗ 1) u c E Π` with `w = α_g(e' (e' γ)^*)`**;
* `corner_densities_mul_sel`: for `A` commuting with every `L_x ⊗ 1` and `Π` cut by `E`,
  `A P Q A = (L_w ⊗ 1) A u c Π A` (the right factor `Π` is the identity of the selected pieces `T` on which
  Lemma 15.24 reads the block components; `A` itself is not supported on `T`);
* `densities_zero_tree`, `densities_zero_cup`: if one density vanishes then `e' γ = 0`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker ComplexOrder

namespace PhaseMember

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- Left multiplication by an element of `R` on `R ⊗ W`. -/
def lc (W : Type) [DecidableEq W] (x : R.Reg → L.K) : Matrix (R.Reg × W) (R.Reg × W) L.K :=
  R.leftMul x ⊗ₖ (1 : Matrix W W L.K)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

include laws in
/-- Left multiplication matrices are multiplicative. -/
theorem lc_mul (W : Type) [Fintype W] [DecidableEq W] (x y : R.Reg → L.K) :
    lc W x * lc W y = lc W (R.prod x y) := by
  unfold lc
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, leftMul_mul_leftMul laws]

include laws in
/-- The record adjoint of the left multiplication by `x` is the left multiplication by the star of
`x`. -/
theorem adj_lc (W : Type) [DecidableEq W] (x : R.Reg → L.K) : R.adj (lc W x) = lc W (R.star x) := by
  unfold lc
  rw [R.adj_kronecker, R.adj_one, adj_leftMul' laws]

omit [Fintype Y] in
include laws in
/-- On a nonempty factor, a vanishing left multiplication matrix comes from zero. -/
theorem lc_eq_zero [Nonempty Y] {x : R.Reg → L.K} (h : lc Y x = 0) : x = 0 := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hL : R.leftMul x = 0 := by
    ext i j
    have := congrFun (congrFun h (i, y)) (j, y)
    simpa [lc, Matrix.kroneckerMap_apply] using this
  rw [← leftMul_mulVec_unit laws x, hL, Matrix.zero_mulVec]

/-- The data of the two densities at the unit, with the twist `g` and the component `e`. -/
structure DensityData (g : R.Perms) (e γ : R.Reg → L.K) (u : Matrix (R.Reg × X) (R.Reg × Y) L.K)
    (c : Matrix (R.Reg × Y) (R.Reg × X) L.K) (Pr : Matrix (R.Reg × X) (R.Reg × X) L.K) : Prop where
  e_idem : R.prod e e = e
  e_star : R.star e = e
  twist_u : ∀ x, u * lc Y x = lc X (R.slotAction g *ᵥ x) * u
  twist_c : ∀ y, c * lc X y = lc Y (R.slotAction g⁻¹ *ᵥ y) * c
  closed : c * u = lc Y γ
  select : Pr * (lc X e * u) = lc X e * u
  proj_adj : R.adj Pr = Pr

namespace DensityData

variable {g : R.Perms} {e γ : R.Reg → L.K} {u : Matrix (R.Reg × X) (R.Reg × Y) L.K}
  {c : Matrix (R.Reg × Y) (R.Reg × X) L.K} {Pr : Matrix (R.Reg × X) (R.Reg × X) L.K}

include laws

/-- The moved idempotent `g⁻¹ · e` is idempotent. -/
theorem e'_idem (h : DensityData g e γ u c Pr) :
    R.prod (R.slotAction g⁻¹ *ᵥ e) (R.slotAction g⁻¹ *ᵥ e) = R.slotAction g⁻¹ *ᵥ e := by
  rw [← R.slotAction_prod laws, h.e_idem]

/-- The moved idempotent `g⁻¹ · e` is self-adjoint. -/
theorem e'_star (h : DensityData g e γ u c Pr) : R.star (R.slotAction g⁻¹ *ᵥ e) = R.slotAction g⁻¹ *ᵥ e := by
  rw [← R.slotAction_star laws, h.e_star]

/-- The density `u` intertwines `e` and the moved idempotent. -/
theorem Eu (h : DensityData g e γ u c Pr) : lc X e * u = u * lc Y (R.slotAction g⁻¹ *ᵥ e) := by
  rw [h.twist_u, slotAction_inv_cancel laws]

omit laws in
/-- The density `c` intertwines `e` and the moved idempotent. -/
theorem cE (h : DensityData g e γ u c Pr) : c * lc X e = lc Y (R.slotAction g⁻¹ *ᵥ e) * c :=
  h.twist_c e

/-- **The tree density is `(E u)(E u)^*`.** -/
theorem density_tree (h : DensityData g e γ u c Pr) :
    Pr * (lc X e * (u * R.adj u) * Pr) = (lc X e * u) * R.adj (lc X e * u) := by
  set E := lc X e
  set E' := lc Y (R.slotAction g⁻¹ *ᵥ e)
  have hE'E' : E' * E' = E' := by rw [lc_mul laws, h.e'_idem laws]
  have hadjE' : R.adj E' = E' := by rw [adj_lc laws, h.e'_star laws]
  have h1 : E * (u * R.adj u) = (E * u) * R.adj (E * u) := by
    calc E * (u * R.adj u) = (E * u) * R.adj u := (Matrix.mul_assoc _ _ _).symm
      _ = (u * E') * R.adj u := by rw [h.Eu laws]
      _ = (u * E') * R.adj (u * E') := by
          rw [R.adj_mul, hadjE', ← Matrix.mul_assoc, Matrix.mul_assoc u E' E', hE'E']
      _ = (E * u) * R.adj (E * u) := by rw [h.Eu laws]
  have h2 : R.adj (E * u) * Pr = R.adj (E * u) := by
    conv_lhs => rw [← h.proj_adj, ← R.adj_mul, h.select]
  rw [h1]
  calc Pr * ((E * u) * R.adj (E * u) * Pr) = (Pr * (E * u)) * (R.adj (E * u) * Pr) := by
        simp only [Matrix.mul_assoc]
    _ = (E * u) * R.adj (E * u) := by rw [h.select, h2]

/-- **The cup density is `(c E Pr)^* (c E Pr)`.** -/
theorem density_cup (h : DensityData g e γ u c Pr) :
    Pr * (lc X e * (R.adj c * c) * Pr) = R.adj (c * lc X e * Pr) * (c * lc X e * Pr) := by
  set E := lc X e
  set E' := lc Y (R.slotAction g⁻¹ *ᵥ e)
  have hE'E' : E' * E' = E' := by rw [lc_mul laws, h.e'_idem laws]
  have hadjE' : R.adj E' = E' := by rw [adj_lc laws, h.e'_star laws]
  have hadjE : R.adj E = E := by rw [adj_lc laws, h.e_star]
  have h1 : E * (R.adj c * c) = R.adj (c * E) * (c * E) := by
    calc E * (R.adj c * c) = R.adj (c * E) * c := by rw [R.adj_mul, hadjE, Matrix.mul_assoc]
      _ = R.adj (E' * c) * c := by rw [h.cE]
      _ = R.adj (E' * c) * (E' * c) := by
          rw [R.adj_mul, hadjE', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc E' E' c, hE'E']
      _ = R.adj (c * E) * (c * E) := by rw [h.cE]
  rw [h1, R.adj_mul (c * E) Pr, h.proj_adj]
  simp only [Matrix.mul_assoc]

/-- The closed composite of the cut factors: `c E Pr E u = L_{e' γ} ⊗ 1`. -/
theorem closed_cut (h : DensityData g e γ u c Pr) :
    (c * lc X e * Pr) * (lc X e * u) = lc Y (R.prod (R.slotAction g⁻¹ *ᵥ e) γ) := by
  have hEE : lc X e * lc X e = lc X e := by rw [lc_mul laws, h.e_idem]
  calc (c * lc X e * Pr) * (lc X e * u) = c * lc X e * (Pr * (lc X e * u)) := by
        simp only [Matrix.mul_assoc]
    _ = c * (lc X e * lc X e) * u := by rw [h.select]; simp only [Matrix.mul_assoc]
    _ = lc Y (R.slotAction g⁻¹ *ᵥ e) * (c * u) := by rw [hEE, h.cE, Matrix.mul_assoc]
    _ = _ := by rw [h.closed, lc_mul laws]

/-- **The product of the two densities** (Lemma 15.24 with the twist):
`P Q = (L_w ⊗ 1) u c E Pr`, `w = α_g(e' (e' γ)^*)`. -/
theorem densities_mul (h : DensityData g e γ u c Pr) :
    (Pr * (lc X e * (u * R.adj u) * Pr)) * (Pr * (lc X e * (R.adj c * c) * Pr)) =
      lc X (R.slotAction g *ᵥ R.prod (R.slotAction g⁻¹ *ᵥ e)
          (R.star (R.prod (R.slotAction g⁻¹ *ᵥ e) γ))) * (u * (c * lc X e * Pr)) := by
  rw [h.density_tree laws, h.density_cup laws]
  set B := c * lc X e * Pr
  set s := R.prod (R.slotAction g⁻¹ *ᵥ e) γ
  have hS : R.adj (lc X e * u) * R.adj B = lc Y (R.star s) := by
    rw [← R.adj_mul, h.closed_cut laws, adj_lc laws]
  calc lc X e * u * R.adj (lc X e * u) * (R.adj B * B)
      = (lc X e * u) * (R.adj (lc X e * u) * R.adj B) * B := by simp only [Matrix.mul_assoc]
    _ = u * (lc Y (R.slotAction g⁻¹ *ᵥ e) * lc Y (R.star s)) * B := by
        rw [hS, h.Eu laws]; simp only [Matrix.mul_assoc]
    _ = u * lc Y (R.prod (R.slotAction g⁻¹ *ᵥ e) (R.star s)) * B := by rw [lc_mul laws]
    _ = _ := by rw [h.twist_u, Matrix.mul_assoc]

/-- **The product of the densities cut by the corner** (Lemma 15.24): for `A` commuting with
the left multiplications and `Pr` cut by `E`, `A P Q A = (L_w ⊗ 1) A u c Pr A`. The factor `Pr` stays
between `c` and `A`: the corner `A` acts on the whole physical word, the block components of `M_0` are read
on the selected pieces. -/
theorem corner_densities_mul_sel (h : DensityData g e γ u c Pr) (A : Matrix (R.Reg × X) (R.Reg × X) L.K)
    (hAc : ∀ x, lc X x * A = A * lc X x) (hEP : lc X e * Pr = Pr) :
    A * ((Pr * (lc X e * (u * R.adj u) * Pr)) * (Pr * (lc X e * (R.adj c * c) * Pr))) * A =
      lc X (R.slotAction g *ᵥ R.prod (R.slotAction g⁻¹ *ᵥ e)
          (R.star (R.prod (R.slotAction g⁻¹ *ᵥ e) γ))) * (A * (u * (c * Pr)) * A) := by
  rw [h.densities_mul laws]
  set w := R.slotAction g *ᵥ R.prod (R.slotAction g⁻¹ *ᵥ e) (R.star (R.prod (R.slotAction g⁻¹ *ᵥ e) γ))
  calc A * (lc X w * (u * (c * lc X e * Pr))) * A
      = (A * lc X w) * (u * (c * (lc X e * Pr))) * A := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hEP, ← hAc]; simp only [Matrix.mul_assoc]

/-! ## The densities vanish only when the coefficient does -/

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **Trace positivity**: `A A^* = 0` forces `A = 0`. -/
theorem eq_zero_of_mul_adj_self {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n L.K)
    (hA : A * R.adj A = 0) : A = 0 := by
  have h : Matrix.trace (R.adj A * A) = 0 := by rw [Matrix.trace_mul_comm, hA, Matrix.trace_zero]
  have hc : ((A.map L.complexEmbedding)ᴴ * A.map L.complexEmbedding).trace = 0 := by
    have := congrArg L.complexEmbedding h
    rw [map_zero] at this
    rw [← this]
    simp [Matrix.trace, Matrix.mul_apply, RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hc
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa using this

/-- **A vanishing tree density gives `e' γ = 0`.** -/
theorem densities_zero_tree [Nonempty Y] (h : DensityData g e γ u c Pr)
    (h0 : Pr * (lc X e * (u * R.adj u) * Pr) = 0) : R.prod (R.slotAction g⁻¹ *ᵥ e) γ = 0 := by
  rw [h.density_tree laws] at h0
  have hEu := eq_zero_of_mul_adj_self laws _ h0
  apply lc_eq_zero laws (Y := Y)
  rw [← h.closed_cut laws, hEu, Matrix.mul_zero]

/-- **A vanishing cup density gives `e' γ = 0`.** -/
theorem densities_zero_cup [Nonempty Y] (h : DensityData g e γ u c Pr)
    (h0 : Pr * (lc X e * (R.adj c * c) * Pr) = 0) : R.prod (R.slotAction g⁻¹ *ᵥ e) γ = 0 := by
  rw [h.density_cup laws] at h0
  have h0' : R.adj (c * lc X e * Pr) * R.adj (R.adj (c * lc X e * Pr)) = 0 := by
    rw [R.adj_adj laws]; exact h0
  have hB := R.adj_adj laws (c * lc X e * Pr) ▸ congrArg R.adj (eq_zero_of_mul_adj_self laws _ h0')
  apply lc_eq_zero laws (Y := Y)
  rw [← h.closed_cut laws]
  have : c * lc X e * Pr = 0 := by
    rw [hB]; ext i j; simp [RecordDatum.adj]
  rw [this, Matrix.zero_mul]

/-- **A vanishing product of the densities gives `s s^* s = 0`, `s = e' γ`** (Lemma 15.24, the zero case). -/
theorem densities_mul_zero [Nonempty Y] (h : DensityData g e γ u c Pr)
    (h0 : (Pr * (lc X e * (u * R.adj u) * Pr)) * (Pr * (lc X e * (R.adj c * c) * Pr)) = 0) :
    R.prod (R.prod (R.prod (R.slotAction g⁻¹ *ᵥ e) γ) (R.star (R.prod (R.slotAction g⁻¹ *ᵥ e) γ)))
      (R.prod (R.slotAction g⁻¹ *ᵥ e) γ) = 0 := by
  rw [h.density_tree laws, h.density_cup laws] at h0
  set B := c * lc X e * Pr
  set S := B * (lc X e * u)
  have hS : S = lc Y (R.prod (R.slotAction g⁻¹ *ᵥ e) γ) := h.closed_cut laws
  have h1 : S * R.adj S * S = 0 := by
    have : S * R.adj S * S = B * (lc X e * u * R.adj (lc X e * u) * (R.adj B * B)) * (lc X e * u) := by
      simp only [S, R.adj_mul, Matrix.mul_assoc]
    rw [this, h0, Matrix.mul_zero, Matrix.zero_mul]
  rw [hS, adj_lc laws, lc_mul laws, lc_mul laws] at h1
  exact lc_eq_zero laws h1

end DensityData

end PhaseMember

end SymPlGH.Evaluation.Odd.Record
