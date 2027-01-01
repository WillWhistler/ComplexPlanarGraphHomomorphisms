module

public import SymPlGH.Evaluation.Odd.Detectors.EnvelopeDagger

/-!
# Orthogonal sums of the matrix envelope

See Section 44 and Theorem 13.32. For a monoidal dagger category `C`, every finite family of
objects of the matrix envelope `Mat_ C` with its dagger (`Envelope.monoidalDagger`) has an orthogonal sum:
the concatenation of the summands (`envSumObj`) with the identity blocks at the concatenated addresses as
inclusions (`envSumIncl`, `envSumDecomp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Tensor.Symmetry
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The concatenation of finitely many objects of the matrix envelope. -/
abbrev envSumObj {n : ℕ} (A : Fin n → Mat_ C) : Mat_ C :=
  ⟨Σ j, (A j).ι, fun k => (A k.1).X k.2⟩

/-- The inclusion of a summand: identity blocks at the concatenated addresses. -/
def envSumIncl {n : ℕ} (A : Fin n → Mat_ C) (j : Fin n) : A j ⟶ envSumObj A :=
  fun i k => if h : (⟨j, i⟩ : Σ j, (A j).ι) = k then eqToHom (congrArg (envSumObj A).X h) else 0

/-- The inclusion into an envelope sum is the identity at its own entry. -/
theorem envSumIncl_self {n : ℕ} (A : Fin n → Mat_ C) (j : Fin n) (i : (A j).ι) :
    envSumIncl A j i ⟨j, i⟩ = 𝟙 _ := by
  simp [envSumIncl]

/-- The inclusion into an envelope sum is zero at the other entries. -/
theorem envSumIncl_other {n : ℕ} (A : Fin n → Mat_ C) (j : Fin n) (i : (A j).ι)
    (k : Σ j, (A j).ι) (h : (⟨j, i⟩ : Σ j, (A j).ι) ≠ k) : envSumIncl A j i k = 0 := by
  simp [envSumIncl, h]

/-- The adjoint of an entry of the sum inclusion is the transport at its own entry and zero
    elsewhere. -/
theorem adjoint_envSumIncl_entry {n : ℕ} (A : Fin n → Mat_ C) (j : Fin n) (i : (A j).ι)
    (k : Σ j, (A j).ι) :
    d.adjoint (envSumIncl A j i k) =
      if h : (⟨j, i⟩ : Σ j, (A j).ι) = k then eqToHom (congrArg (envSumObj A).X h).symm else 0 := by
  unfold envSumIncl
  split_ifs with h
  · subst h; simp [d.adjoint_id]
  · exact map_zero _

/-- The entry of a matrix at two addresses, as an additive map. -/
def envEntryHom {X Y : Mat_ C} (i : X.ι) (k : Y.ι) : (X ⟶ Y) →+ (X.X i ⟶ Y.X k) where
  toFun f := f i k
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Orthogonal sums of the matrix envelope** (Section 44).
-/
def envSumDecomp {n : ℕ} (A : Fin n → Mat_ C) : OrthDecomp (monoidalDagger d) (envSumObj A) n A where
  ι := envSumIncl A
  iso j := by
    apply Mat_.hom_ext
    intro i i'
    rw [Mat_.comp_apply, Finset.sum_eq_single ⟨j, i⟩]
    · change envSumIncl A j i ⟨j, i⟩ ≫ d.adjoint (envSumIncl A j i' ⟨j, i⟩) = _
      rw [envSumIncl_self, Category.id_comp, adjoint_envSumIncl_entry]
      by_cases e : i' = i
      · subst e; simp
      · have : (⟨j, i'⟩ : Σ j, (A j).ι) ≠ ⟨j, i⟩ := fun h => e (eq_of_heq (Sigma.mk.inj h).2)
        rw [Mat_.id_apply_of_ne _ _ _ (Ne.symm e)]
        split_ifs with h
        · exact absurd h this
        · rfl
    · intro k _ hk
      rw [show (envSumIncl A j i k) = 0 from envSumIncl_other A j i k (Ne.symm hk), Limits.zero_comp]
    · simp
  orth j k jk := by
    apply Mat_.hom_ext
    intro i i'
    rw [Mat_.comp_apply, Finset.sum_eq_single ⟨j, i⟩]
    · change envSumIncl A j i ⟨j, i⟩ ≫ d.adjoint (envSumIncl A k i' ⟨j, i⟩) = _
      rw [adjoint_envSumIncl_entry]
      split_ifs with h
      · exact absurd (Sigma.mk.inj h).1.symm jk
      · rw [Limits.comp_zero]; rfl
    · intro m _ hm
      rw [show (envSumIncl A j i m) = 0 from envSumIncl_other A j i m (Ne.symm hm), Limits.zero_comp]
    · simp
  total := by
    apply Mat_.hom_ext
    rintro ⟨j, i⟩ m
    rw [show (∑ k, ((monoidalDagger d).adjoint (envSumIncl A k) ≫ envSumIncl A k)) ⟨j, i⟩ m =
      ∑ k, ((monoidalDagger d).adjoint (envSumIncl A k) ≫ envSumIncl A k) ⟨j, i⟩ m from
        map_sum (envEntryHom (X := envSumObj A) (Y := envSumObj A) ⟨j, i⟩ m)
          (fun k => (monoidalDagger d).adjoint (envSumIncl A k) ≫ envSumIncl A k) Finset.univ,
      Finset.sum_eq_single j]
    · rw [Mat_.comp_apply, Finset.sum_eq_single i]
      · change d.adjoint (envSumIncl A j i ⟨j, i⟩) ≫ envSumIncl A j i m = _
        rw [envSumIncl_self, d.adjoint_id, Category.id_comp]
        by_cases h : (⟨j, i⟩ : Σ j, (A j).ι) = m
        · subst h; rw [envSumIncl_self, Mat_.id_apply_self]
        · rw [envSumIncl_other A j i m h, Mat_.id_apply_of_ne _ _ _ h]
      · intro i' _ hi'
        change d.adjoint (envSumIncl A j i' ⟨j, i⟩) ≫ _ = 0
        rw [adjoint_envSumIncl_entry]
        split_ifs with h
        · exact absurd (eq_of_heq (Sigma.mk.inj h).2) hi'
        · rw [Limits.zero_comp]
      · simp
    · intro k _ hk
      rw [Mat_.comp_apply]
      apply Finset.sum_eq_zero
      intro i' _
      change d.adjoint (envSumIncl A k i' ⟨j, i⟩) ≫ _ = 0
      rw [adjoint_envSumIncl_entry]
      split_ifs with h
      · exact absurd (Sigma.mk.inj h).1 hk
      · rw [Limits.zero_comp]
    · simp

end SymPlGH.Evaluation.Odd.Detectors.Envelope
