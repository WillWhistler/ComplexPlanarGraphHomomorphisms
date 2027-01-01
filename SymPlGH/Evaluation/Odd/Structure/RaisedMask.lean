module

public import SymPlGH.Evaluation.Odd.Structure.DoubleHadamard
public import SymPlGH.Problem.Placed.PlacedMaskedHadamardForm
public import SymPlGH.Problem.Marked.MarkedMirror

/-!
# The raised mask palette (Section 15)

Section 15: in the gadgets of the native chart a negative incidence (an edge carrying `conj H`) is a bundle of
`h − 1` edges, `h` the period of the cyclic palette, which `N'`, `σ_L` and `σ_R` divide, and a vertex with `t`
incidences
of each sign has the degree `t h`, divisible by its core index, hence charge `0` on its shore.

The constructions of the library for Theorem 15.11 (the placed class mean, the placed charged correlation, the
charged and neutral passages, the anchor cap, the cycle powers) is stated at a palette whose two
shore moduli are equal and divide a period of the interaction, with a marked mirror. The local
palette of a cyclic datum has two moduli, both dividing the period `N` of the entries. As in
`nonempty_doubleHadamard_of_placedMask`, all those gadgets are read at the palette
`raisedMaskPalette`: the one-field palette of the placed neutral mask `1_S` with both moduli
raised to `N`. Its gadgets are legal for the original palette (`rays_raised_subset`,
`finite_rays_of_original`), so finite raw type passes to it, and its one field is the literal
mask, which is real, so the mirror is the identity on labels.

* `raisedMaskPalette`, `raisedMask_finite`: the palette and its finite raw type.
* `raisedMaskPlacement`: the literal mask as a placed neutral field of that palette.
* `raisedMaskMirror` with `raisedMask_edge`, `raisedMask_leftMirror`, `raisedMask_rightMirror`:
  the marked mirror of period `N`.
* `raisedMask_periodic`: the interaction has period `N` there.
* `nonempty_raisedMaskForm`: for every class numbering and double Hadamard form of the mask
  (in particular the S-form of Corollary 15.10), the placed masked form `PlacedMaskedHadamardForm`
  at the raised palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix
open SymPlGH.TwoSorted.PlacedUnaryPalette (singletonNeutralRight singletonNeutralRightLabel)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

section Raised

variable (table : Fin q → P.field.K) (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex))
  (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)

/-- The one-field palette of a placed neutral right mask, with both shore moduli raised to `N`. -/
abbrev raisedMaskPalette : ResiduePalette (singletonNeutralRight table placed).presentation :=
  (singletonNeutralRight table placed).residuePalette.raised N positive leftDivides rightDivides

/-- Finite raw type passes from the original palette to the raised mask palette. -/
theorem raisedMask_finite {n : ℕ} {word : Fin n → Bool}
    (finite : (ResidueBoundaryGadget.rays R word).Finite) :
    (ResidueBoundaryGadget.rays (raisedMaskPalette table placed N positive leftDivides rightDivides)
      word).Finite :=
  ResidueBoundaryGadget.finite_rays_raised _ _ _ _ _
    ((singletonNeutralRight table placed).finite_rays_of_original finite)

/-- The literal mask is a placed neutral field of the raised palette (an isolated root carrying
the one label). -/
def raisedMaskPlacement :
    PlacedUnaryField (raisedMaskPalette table placed N positive leftDivides rightDivides) true 0
      (table ∘ rightUnaryIndex) := by
  let B := raisedMaskPalette table placed N positive leftDivides rightDivides
  let label : ShoreMark (singletonNeutralRight table placed).presentation true :=
    singletonNeutralRightLabel table placed
  let F := PlacedUnaryField.ofWord B true [label]
  refine ⟨F.gadget, F.scale, F.scaleLive, ?_, ?_⟩
  · rw [F.compensated]
    have zero : EffectiveProduct.markGrade B true [label] = 0 := rfl
    rw [zero, Nat.cast_zero]
  · intro x
    rw [F.read]
    rcases x with ⟨a | b, typed⟩
    · cases typed
    · congr 1
      change (List.map _ [label]).prod = _
      rw [List.map_singleton, List.prod_singleton]
      rfl

/-- The marked mirror of the raised mask palette: period `N`, identity on labels. -/
def raisedMaskMirror : MarkedMirrorPlacement (raisedMaskPalette table placed N positive leftDivides
    rightDivides) where
  period := N
  positive := positive
  leftDivides := dvd_refl N
  rightDivides := dvd_refl N
  leftLabel := id
  rightLabel := id
  left_grade m := Fin.elim0 m
  right_grade m := by
    change ((0 : ℕ) : ZMod N) = -((0 : ℕ) : ZMod N)
    simp

/-- The raised mask mirror palette has period `N`. -/
@[simp] theorem raisedMaskMirror_period :
    (raisedMaskMirror table placed N positive leftDivides rightDivides).period = N := rfl

variable {table placed N positive leftDivides rightDivides}

/-- The interaction has period `N` at the raised palette. -/
theorem raisedMask_periodic (torsion : ∀ a b, P.block a b ^ N = 1) (a b : Fin q) :
    (singletonNeutralRight table placed).presentation.block a b ^
      (raisedMaskPalette table placed N positive leftDivides rightDivides).leftOrder = 1 :=
  torsion a b

/-- The edges of the mirror: `H^(N-1) = conj H` entrywise. -/
theorem raisedMask_edge (torsion : ∀ a b, P.block a b ^ N = 1) (a b : Fin q) :
    P.field.complexEmbedding ((singletonNeutralRight table placed).presentation.block a b ^
      ((raisedMaskMirror table placed N positive leftDivides rightDivides).period - 1)) =
      star (P.field.complexEmbedding ((singletonNeutralRight table placed).presentation.block a b)) := by
  change P.field.complexEmbedding (P.block a b ^ (N - 1)) = star (P.field.complexEmbedding (P.block a b))
  have root : P.field.complexEmbedding (P.block a b) ^ N = 1 := by rw [← map_pow, torsion, map_one]
  have unit : P.field.complexEmbedding (P.block a b) * star (P.field.complexEmbedding (P.block a b)) = 1 := by
    have norm : ‖P.field.complexEmbedding (P.block a b)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one root positive.ne'
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm]
    simp
  have split : P.field.complexEmbedding (P.block a b) ^ (N - 1) * P.field.complexEmbedding (P.block a b) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel positive, root]
  rw [map_pow]
  calc
    _ = P.field.complexEmbedding (P.block a b) ^ (N - 1) *
        (P.field.complexEmbedding (P.block a b) * star (P.field.complexEmbedding (P.block a b))) := by
      rw [unit, mul_one]
    _ = _ := by rw [← mul_assoc, split, one_mul]

/-- The one right field is the real mask, fixed by conjugation. -/
theorem raisedMask_rightMirror {S : Finset (Fin q)}
    (maskRead : ∀ j, P.field.complexEmbedding (table j) = if j ∈ S then 1 else 0)
    (m : Fin (singletonNeutralRight table placed).presentation.rightFields.length) (b : Fin q) :
    P.field.complexEmbedding ((singletonNeutralRight table placed).presentation.rightFields.get
      ((raisedMaskMirror table placed N positive leftDivides rightDivides).rightLabel m) b) =
      star (P.field.complexEmbedding ((singletonNeutralRight table placed).presentation.rightFields.get m b)) := by
  have only : m = singletonNeutralRightLabel table placed := Subsingleton.elim (α := Fin 1) _ _
  subst only
  change P.field.complexEmbedding (table b) = star (P.field.complexEmbedding (table b))
  rw [maskRead]
  split_ifs <;> simp

end Raised

end SymPlGH.TwoSorted
