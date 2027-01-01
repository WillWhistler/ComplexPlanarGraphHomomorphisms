module

public import SymPlGH.Evaluation.Symmetric.LabelStates
public import SymPlGH.Literature.CompactOpeningStructuralLabels
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointed labels from positive labels with finite resolutions

See Lemma 17.16. Labels of a dagger category with scalar endomorphisms, no arrows between distinct
labels, positive and definite squares `u ≫ u†` and finite-dimensional Hom spaces out of them, such
that every object is a retract of a finite sum of labels (`PositiveLabels`), are pointed labels:
the Hom space `Hom(a, W)` out of a label is a Hilbert space for the scalar of `v ≫ u†`, and an
orthonormal basis of each of these spaces resolves `W` by isometries (`PositiveLabels.pointed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory
open SymPlGH.CompactOpening
open scoped InnerProductSpace

universe u v w

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]

/-- **Positive labels** of a dagger category: scalar endomorphisms, no arrows between distinct
labels, nonzero identities, positive and definite squares, finite-dimensional Hom spaces out of
labels, and a finite resolution of every object through labels. -/
structure PositiveLabels (d : MonoidalDagger Q) (Lab : Type w) where
  obj : Lab → Q
  scalar : ∀ a (f : obj a ⟶ obj a), ∃ c : ℂ, f = c • 𝟙 _
  off : ∀ {a b : Lab}, a ≠ b → ∀ f : obj a ⟶ obj b, f = 0
  id_ne : ∀ a, 𝟙 (obj a) ≠ 0
  positive : ∀ a (W : Q) (u : obj a ⟶ W), ∃ r : ℝ, 0 ≤ r ∧ u ≫ d.adjoint u = (r : ℂ) • 𝟙 _
  definite : ∀ a (W : Q) (u : obj a ⟶ W), u ≫ d.adjoint u = 0 → u = 0
  finite : ∀ a (W : Q), FiniteDimensional ℂ (obj a ⟶ W)
  resolution : ∀ W : Q, FiniteResolution obj W

namespace PositiveLabels

variable {d : MonoidalDagger Q} {Lab : Type w} (P : PositiveLabels d Lab)

/-- The scalar of an endomorphism of a label. -/
def coeff (a : Lab) (f : P.obj a ⟶ P.obj a) : ℂ := (P.scalar a f).choose

/-- Every endomorphism of a label is its coefficient times the identity. -/
theorem coeff_spec (a : Lab) (f : P.obj a ⟶ P.obj a) : f = P.coeff a f • 𝟙 _ :=
  (P.scalar a f).choose_spec

/-- The coefficient of `c` times the identity is `c`. -/
theorem coeff_eq (a : Lab) {f : P.obj a ⟶ P.obj a} {c : ℂ} (h : f = c • 𝟙 _) : P.coeff a f = c :=
  smul_left_injective ℂ (P.id_ne a) ((P.coeff_spec a f).symm.trans h)

/-- The scalar of an endomorphism of a label, as a linear functional. -/
def coeffLinear (a : Lab) : (P.obj a ⟶ P.obj a) →ₗ[ℂ] ℂ where
  toFun := P.coeff a
  map_add' f g := P.coeff_eq a (by
    rw [add_smul, ← P.coeff_spec a f, ← P.coeff_spec a g])
  map_smul' c f := P.coeff_eq a (by
    rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← P.coeff_spec a f])

/-- The coefficient of the adjoint of an endomorphism of a label is the conjugate of its
    coefficient. -/
theorem coeff_adjoint (a : Lab) (f : P.obj a ⟶ P.obj a) :
    P.coeff a (d.adjoint f) = star (P.coeff a f) :=
  P.coeff_eq a (by
    conv_lhs => rw [P.coeff_spec a f]
    rw [map_smulₛₗ, d.adjoint_id]
    rfl)

/-- The scalar of a label as a faithful positive functional. -/
def rowState (a : Lab) : d.toComplexDagger.RowState (P.obj a) where
  functional := P.coeffLinear a
  hermitian f := P.coeff_adjoint a f
  positive W f := by
    obtain ⟨r, hr, e⟩ := P.positive a W f
    change 0 ≤ (P.coeff a (f ≫ d.adjoint f)).re
    rw [P.coeff_eq a e]
    simpa using hr
  faithful W f h := by
    apply P.definite a W f
    change P.coeff a (f ≫ d.adjoint f) = 0 at h
    rw [P.coeff_spec a (f ≫ d.adjoint f), h, zero_smul]

/-- **An orthonormal family spanning the Hom space out of a label.** -/
theorem exists_orthonormal (a : Lab) (W : Q) :
    ∃ (n : ℕ) (v : Fin n → (P.obj a ⟶ W)),
      (∀ i, v i ≫ d.adjoint (v i) = 𝟙 _) ∧ (∀ i j, i ≠ j → v i ≫ d.adjoint (v j) = 0) ∧
        ∀ u : P.obj a ⟶ W, ∑ i, u ≫ d.adjoint (v i) ≫ v i = u := by
  let h := P.rowState a
  have : FiniteDimensional ℂ (h.Vectors W) := P.finite a W
  let b := stdOrthonormalBasis ℂ (h.Vectors W)
  let v : Fin _ → (P.obj a ⟶ W) := fun i => (h.vector W).symm (b i)
  have inner_v (i : Fin _) (u : P.obj a ⟶ W) :
      ⟪b i, h.vector W u⟫_ℂ = P.coeff a (u ≫ d.adjoint (v i)) := rfl
  have read (i : Fin _) (u : P.obj a ⟶ W) :
      u ≫ d.adjoint (v i) = ⟪b i, h.vector W u⟫_ℂ • 𝟙 _ := by
    rw [inner_v]
    exact P.coeff_spec a _
  refine ⟨_, v, fun i => ?_, fun i j ne => ?_, fun u => ?_⟩
  · have e := read i (v i)
    have one : ⟪b i, h.vector W (v i)⟫_ℂ = 1 := by
      change ⟪b i, b i⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    rw [e, one, one_smul]
  · rw [read j (v i)]
    have zero : ⟪b j, h.vector W (v i)⟫_ℂ = 0 := b.orthonormal.2 ne.symm
    rw [zero, zero_smul]
  · have sum := b.sum_repr' (h.vector W u)
    apply (h.vector W).injective
    conv_rhs => rw [← sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Category.assoc, read i u, Linear.smul_comp, Category.id_comp, map_smul]
    rfl

section Pointed

variable {Lab₀ : Type} (P₀ : PositiveLabels d Lab₀) [Fintype Lab₀] [DecidableEq Lab₀]

/-- **Positive labels with finite resolutions are pointed labels.** -/
def pointed : PointedLabels d Lab₀ where
  obj := P₀.obj
  scalar := P₀.scalar
  off := P₀.off
  id_ne := P₀.id_ne
  resolve W := by
    choose n v iso orth expand using fun a => P₀.exists_orthonormal a W
    let I := Σ a : Lab₀, Fin (n a)
    let e := Fintype.equivFin I
    let E : W ⟶ W := ∑ i : I, d.adjoint (v i.1 i.2) ≫ v i.1 i.2
    have fix : ∀ (b : Lab₀) (u : P₀.obj b ⟶ W), u ≫ E = u := by
      intro b u
      simp only [E, Preadditive.comp_sum]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single b]
      · simpa only [Category.assoc] using expand b u
      · intro a _ ne
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Category.assoc, P₀.off (Ne.symm ne) (u ≫ d.adjoint (v a i)), Limits.zero_comp]
      · intro h
        exact absurd (Finset.mem_univ b) h
    obtain ⟨m, j, p, q, total⟩ := P₀.resolution W
    have hE : E = 𝟙 W := by
      calc E = 𝟙 W ≫ E := (Category.id_comp E).symm
        _ = 𝟙 W := by
          rw [← total, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, fix]
    refine ⟨Fintype.card I, fun i => (e.symm i).1, fun i => v (e.symm i).1 (e.symm i).2,
      fun i => iso _ _, ?_⟩
    rw [← hE]
    exact Equiv.sum_comp e.symm (fun i : I => d.adjoint (v i.1 i.2) ≫ v i.1 i.2)

end Pointed

end PositiveLabels

end SymPlGH.Evaluation.Symmetric
