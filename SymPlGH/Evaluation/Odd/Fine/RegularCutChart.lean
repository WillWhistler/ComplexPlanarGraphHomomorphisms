module

public import SymPlGH.Evaluation.Odd.Fine.RegularCutAlgebra
public import SymPlGH.Evaluation.Odd.Selection.CutRepresentation

/-!
# The matching cut of a graded Frobenius algebra read on a wire through a chart (Section 15)

Section 15 (`C:= S Sᵛ`, the double cut of the wire, is the fine host `C_0` of
Lemma 15.16 with its product).

A chart of a standard special dagger Frobenius algebra `(m, η)` on `X` into the operators of a wire `ℂ^κ`
(`WireChart`) is a linear map `χ` carrying the unit to the identity and the product to the composition, and
isometric up to a scale `c` for the trace forms: `Tr(χ(a)ᴴ χ(b)) = c aᴴ b`. This is the double cut `S Sᵛ = End(S)`
of the text, read in its coordinates. The trace of the wire is then `c` times the counit (`trace_map`), the point
adjoint goes to the adjoint (`map_pointAdjoint`), and `c = |κ| / |X|` (`scale_mul_card`).

* `WireChart.rep`: the left multiplications `L_a` acting on the wire by `L_a ↦ χ(L_a η) = χ(a)`; it is unital,
  multiplicative and star preserving, with `Tr ρ(L_a) = c Tr L_a`.
* `WireChart.cutRepresentation`: a representation of the matching cut of the regular reading on the wire with
  standard traces (`Selection.CutRepresentation`).
* `WireChart.compress`: a chart into the operators of a larger wire, carrying the unit to the projection `V Vᴴ` onto
  the cut (`Vᴴ V = 1`), compressed by `V` is a chart into the operators of the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker ComplexOrder

section Chart

variable {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)
  (κ : Type) [Fintype κ] [DecidableEq κ]

/-- **A chart of a Frobenius algebra on the operators of a wire** (Section 15): a linear map carrying the
unit to the identity and the product to the composition, isometric up to the scale `c` for the trace forms. -/
structure WireChart where
  χ : Matrix X Unit ℂ →ₗ[ℂ] Matrix κ κ ℂ
  map_unit : χ η = 1
  map_mul : ∀ a b, χ (frobeniusLeftAction m a * b) = χ a * χ b
  scale : ℝ
  inner : ∀ a b, ((χ a)ᴴ * χ b).trace = (scale : ℂ) * (aᴴ * b) () ()

namespace WireChart

variable {m η κ} (W : WireChart m η κ)

/-- **The scale of a chart is `|κ| / |X|`** when the unit has squared norm `|X|`. -/
theorem scale_mul_card (hη : (ηᴴ * η) () () = Fintype.card X) :
    (W.scale : ℂ) * Fintype.card X = Fintype.card κ := by
  have h := W.inner η η
  rw [W.map_unit, conjTranspose_one, Matrix.one_mul, trace_one, hη] at h
  exact h.symm

/-- The scale of the chart is positive. -/
theorem scale_pos [Nonempty κ] (hη : (ηᴴ * η) () () = Fintype.card X) : 0 < W.scale := by
  have h := W.scale_mul_card hη
  have h' : W.scale * (Fintype.card X : ℝ) = Fintype.card κ := by exact_mod_cast h
  have hκ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [← h'] at hκ
  rcases lt_or_gt_of_ne (show W.scale ≠ 0 by rintro h0; rw [h0, zero_mul] at hκ; exact lt_irrefl _ hκ)
    with hs | hs
  · exact absurd hκ (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hs.le (Nat.cast_nonneg _)))
  · exact hs

/-- **The trace of the wire is `c` times the counit.** -/
theorem trace_map (a : Matrix X Unit ℂ) : (W.χ a).trace = (W.scale : ℂ) * (ηᴴ * a) () () := by
  have h := W.inner η a
  rwa [W.map_unit, conjTranspose_one, Matrix.one_mul] at h

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws
/-- `η♯ᴴ`-form of the squared norm of the point adjoint: `ηᴴ L_a a♯ = a♯ᴴ a♯`. -/
theorem unit_leftAction_pointAdjoint (a : Matrix X Unit ℂ) :
    (ηᴴ * (frobeniusLeftAction m a * frobeniusPointAdjoint m η a)) () () =
      ((frobeniusPointAdjoint m η a)ᴴ * frobeniusPointAdjoint m η a) () () := by
  rw [frobeniusPointAdjoint, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The point adjoint goes to the adjoint** on a standard algebra: `χ(a♯) = χ(a)ᴴ`. -/
theorem map_pointAdjoint (hη : (ηᴴ * η) () () = Fintype.card X) (a : Matrix X Unit ℂ) :
    W.χ (frobeniusPointAdjoint m η a) = (W.χ a)ᴴ := by
  set b := frobeniusPointAdjoint m η a with hb
  have hstd := std_of_unitNorm laws hη
  -- the squared norms of `a` and of `a♯` agree
  have hN : (bᴴ * b) () () = (aᴴ * a) () () := by
    rw [← unit_leftAction_pointAdjoint laws a, hstd, leftAction_leftAction laws, ← leftAction_conjTranspose laws,
      trace_mul_comm, trace_leftAction_inner laws hstd]
  set N := (aᴴ * a) () () with hNdef
  have hNs : star N = N := by
    rw [hNdef]
    have e : star (aᴴ * a) = aᴴ * a := by
      rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    exact congrFun (congrFun e ()) ()
  have hab : (W.χ a * W.χ b).trace = (W.scale : ℂ) * N := by
    rw [← W.map_mul, W.trace_map, unit_leftAction_pointAdjoint laws a, hN]
  set D := W.χ b - (W.χ a)ᴴ with hD
  have hzero : (Dᴴ * D).trace = 0 := by
    have e1 : ((W.χ b)ᴴ * W.χ b).trace = (W.scale : ℂ) * N := by rw [W.inner, hN]
    have e2 : ((W.χ b)ᴴ * (W.χ a)ᴴ).trace = (W.scale : ℂ) * N := by
      rw [← conjTranspose_mul, trace_conjTranspose, hab, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def, hNs]
    have e3 : (W.χ a * W.χ b).trace = (W.scale : ℂ) * N := hab
    have e4 : (W.χ a * (W.χ a)ᴴ).trace = (W.scale : ℂ) * N := by
      rw [trace_mul_comm, W.inner]
    rw [hD, conjTranspose_sub, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      trace_sub, trace_sub, trace_sub, e1, e2, e3, e4]
    ring
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hzero)


omit laws in
/-- **The left multiplications acting on the wire** through the chart: `M ↦ χ(M η)`, so `L_a ↦ χ(a)`. -/
def rep : Matrix X X ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun M := W.χ (M * η)
  map_add' M N := by rw [Matrix.add_mul, map_add]
  map_smul' t M := by rw [Matrix.smul_mul, map_smul, RingHom.id_apply]

omit laws in
/-- The wire chart representation of `M` is the chart applied to `M * η`. -/
theorem rep_apply (M : Matrix X X ℂ) : W.rep M = W.χ (M * η) := rfl

/-- The representation of the chart on the left action of `a` is the chart map of `a`. -/
theorem rep_leftAction (a : Matrix X Unit ℂ) : W.rep (frobeniusLeftAction m a) = W.χ a := by
  rw [rep_apply, leftAction_unit laws]

/-- The representation of the chart sends the identity to the identity. -/
theorem rep_one : W.rep 1 = 1 := by
  rw [rep_apply, Matrix.one_mul, W.map_unit]
/-- The wire chart representation is multiplicative on left Frobenius actions. -/
theorem rep_mul (a b : Matrix X Unit ℂ) :
    W.rep (frobeniusLeftAction m a * frobeniusLeftAction m b) =
      W.rep (frobeniusLeftAction m a) * W.rep (frobeniusLeftAction m b) := by
  rw [rep_leftAction W laws, rep_leftAction W laws, rep_apply, Matrix.mul_assoc, leftAction_unit laws, W.map_mul]

/-- When the unit has squared norm the size of `X`, the wire chart representation commutes with
    adjoints on left Frobenius actions. -/
theorem rep_star (hη : (ηᴴ * η) () () = Fintype.card X) (a : Matrix X Unit ℂ) :
    W.rep (frobeniusLeftAction m a)ᴴ = (W.rep (frobeniusLeftAction m a))ᴴ := by
  rw [rep_leftAction W laws, rep_apply, ← frobeniusPointAdjoint, W.map_pointAdjoint laws hη]

/-- **The traces of the wire are standard**: `Tr ρ(L_a) = c Tr L_a`. -/
theorem trace_rep (hη : (ηᴴ * η) () () = Fintype.card X) (a : Matrix X Unit ℂ) :
    (W.rep (frobeniusLeftAction m a)).trace = (W.scale : ℂ) * (frobeniusLeftAction m a).trace := by
  rw [rep_leftAction W laws, W.trace_map, std_of_unitNorm laws hη]


end WireChart

end Chart

/-! ### The matching cut on the wire -/

namespace WireChart

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
/-- **The matching cut of the regular reading acts on the wire with standard traces** (Section 15): a
chart of a graded standard Frobenius algebra into the operators of a nonempty wire is a
representation of its matching cut, with the scale of the chart. -/
def cutRepresentation (F : GradedFrobenius X G) (W : WireChart F.m F.η κ) :
    CutRepresentation F.toMatchingCutAlgebra κ where
  ρ := W.rep
  map_one := W.rep_one F.laws
  map_mul {g h x y} hx hy := by
    obtain ⟨a, -, rfl⟩ := F.mem_part.mp hx
    obtain ⟨b, -, rfl⟩ := F.mem_part.mp hy
    exact W.rep_mul F.laws a b
  map_star {g x} hx := by
    obtain ⟨a, -, rfl⟩ := F.mem_part.mp hx
    exact W.rep_star F.laws F.unitNorm a
  scale := W.scale
  scale_pos := W.scale_pos F.unitNorm
  trace {g x} hx := by
    obtain ⟨a, -, rfl⟩ := F.mem_part.mp hx
    exact W.trace_rep F.laws F.unitNorm a


end WireChart

/-! ### Compression to the cut -/

namespace WireChart

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {Y κ : Type} [Fintype Y] [DecidableEq Y] [Fintype κ] [DecidableEq κ]

/-- **The compression of a chart to the cut** (Section 15, `S = e W`): a linear map into the operators of a wire `ℂ^Y`
carrying the unit to the projection `V Vᴴ` (with `Vᴴ V = 1`) and the product to the composition, isometric up to `c`,
compressed by `V` is a chart into the operators of the cut `ℂ^κ`. -/
def compress (laws : SpecialDaggerFrobeniusMatrix m η 1) (χ : Matrix X Unit ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (V : Matrix Y κ ℂ) (hV : Vᴴ * V = 1) (hunit : χ η = V * Vᴴ)
    (hmul : ∀ a b, χ (frobeniusLeftAction m a * b) = χ a * χ b) (c : ℝ)
    (hinner : ∀ a b, ((χ a)ᴴ * χ b).trace = (c : ℂ) * (aᴴ * b) () ()) : WireChart m η κ :=
  have hl (a : Matrix X Unit ℂ) : V * Vᴴ * χ a = χ a := by
    rw [← hunit, ← hmul, leftAction_unit_one laws, Matrix.one_mul]
  have hr (a : Matrix X Unit ℂ) : χ a * (V * Vᴴ) = χ a := by
    rw [← hunit, ← hmul, leftAction_unit laws]
  { χ :=
      { toFun := fun a => Vᴴ * χ a * V
        map_add' := fun a b => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun t a => by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    map_unit := by
      change Vᴴ * χ η * V = 1
      rw [hunit, ← Matrix.mul_assoc, hV, Matrix.one_mul, hV]
    map_mul := fun a b => by
      change Vᴴ * χ (frobeniusLeftAction m a * b) * V = Vᴴ * χ a * V * (Vᴴ * χ b * V)
      rw [hmul]
      conv_lhs => rw [← hr a]
      simp only [Matrix.mul_assoc]
    scale := c
    inner := fun a b => by
      change ((Vᴴ * χ a * V)ᴴ * (Vᴴ * χ b * V)).trace = _
      rw [← hinner]
      have e : (Vᴴ * χ a * V)ᴴ * (Vᴴ * χ b * V) = Vᴴ * ((χ a)ᴴ * (V * Vᴴ * χ b) * V) := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [e, trace_mul_comm, hl]
      simp only [Matrix.mul_assoc, hr] }

end WireChart

end SymPlGH.Evaluation.Odd.Fine
