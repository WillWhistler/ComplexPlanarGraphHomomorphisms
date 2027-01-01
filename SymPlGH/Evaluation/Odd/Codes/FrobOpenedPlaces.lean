module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Evaluation.Odd.Codes.FrobCentreComm
public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Evaluation.Ordinary.ProbeCommute

/-!
# The opened places of a code on a strand (Lemma 13.19, opened points)

Lemma 13.19 (the reader `Θ_i = Σ_x R(z_(x,i)) ⊗ ρ_x`
of a slot).

A natural dagger action of a code on a strand `Y` is given by its slices `ρ_h` at the coordinates of the code
(`placeSlice`), multiplicative, unital and carrying the adjoint to the star of the code (`FrobCode.PlaceAction`). The
code need not be commutative. For a resolution `R` of the regular frame, the opened projection of a place `x` of the
sort of the code on the opened strand `K ⊗ Y` is `Θ_x = Σ_h (z_(h,x))ᴴ ⊗ ρ_h` (`openedProj`), the action composed with
the adjoint merge of the place. The opened projections are self-adjoint idempotents (`openedProj_mul_self`,
`openedProj_conjTranspose`), sum to the identity over the places (`openedProj_sum`) and are therefore orthogonal
(`openedProj_mul`). For a COPY code they are `Σ_h z_(h,x) ⊗ ρ_h`, the slot readers at the points beside the
projections of the points (`openedProj_copy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

section Slices

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The slice of an action at a coordinate of the code**: `ρ_h = ρ (e_h ⊗ ·)`. -/
def placeSlice (ρ : Matrix Y (H × Y) ℂ) (h : H) : Matrix Y Y ℂ := ρ.submatrix id fun y => (h, y)

/-- The Kronecker product distributes over a finite sum in the first factor. -/
theorem sum_kronecker_place {ι A B C D : Type} (s : Finset ι) (M : ι → Matrix A B ℂ) (N : Matrix C D ℂ) :
    (∑ i ∈ s, M i) ⊗ₖ N = ∑ i ∈ s, M i ⊗ₖ N := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The Kronecker product distributes over a finite sum in the second factor. -/
theorem kronecker_sum_place {ι A B C D : Type} (s : Finset ι) (M : Matrix A B ℂ) (N : ι → Matrix C D ℂ) :
    M ⊗ₖ (∑ i ∈ s, N i) = ∑ i ∈ s, M ⊗ₖ N i := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Kronecker products of scalar multiples are scalar multiples. -/
theorem smul_kronecker_smul {A B C D : Type} (a b : ℂ) (M : Matrix A B ℂ) (N : Matrix C D ℂ) :
    (a • M) ⊗ₖ (b • N) = (a * b) • (M ⊗ₖ N) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- A quadruple finite sum may be regrouped. -/
theorem sum_comm₄ {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

end Slices

namespace FrobCode

variable (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A natural dagger action of a code on a strand**, by its slices Lemma 13.19: multiplicative, unital and carrying
the adjoint of a slice to the star of the code, `ρ_hᴴ = Σ_c cup(h, c) ρ_c`. -/
structure PlaceAction (ρ : Matrix Y (K.H × Y) ℂ) : Prop where
  mul : ∀ h h', placeSlice ρ h * placeSlice ρ h' = ∑ g, K.m g (h, h') • placeSlice ρ g
  unit : ∑ h, K.η h () • placeSlice ρ h = 1
  dagger : ∀ h, (placeSlice ρ h)ᴴ = ∑ c, K.cup h c • placeSlice ρ c

variable {K} {ρ : Matrix Y (K.H × Y) ℂ}

/-- **The action reads its input on the code**: `Σ_g P_(g, g') ρ_g = ρ_(g')`. -/
theorem PlaceAction.sum_P_smul (hρ : K.PlaceAction ρ) (g' : K.H) :
    ∑ g, K.P g g' • placeSlice ρ g = placeSlice ρ g' := by
  calc ∑ g, K.P g g' • placeSlice ρ g = ∑ g, (∑ a, K.m g (a, g') * K.unitV a) • placeSlice ρ g := by
        simp only [K.unit_left_apply]
    _ = ∑ a, K.η a () • ∑ g, K.m g (a, g') • placeSlice ρ g := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul, unitV]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => by rw [mul_comm]
    _ = (∑ a, K.η a () • placeSlice ρ a) * placeSlice ρ g' := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [smul_mul_assoc, hρ.mul]
    _ = placeSlice ρ g' := by rw [hρ.unit, Matrix.one_mul]

end FrobCode

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The opened projection of a place** (Lemma 13.19, opened points): for an action `ρ` of the code
of the sort `s` on a
strand `Y` and a place `x` of the sort, the action composed with the adjoint merge of the place on the opened strand,
`Θ_x = Σ_h (z_(h,x))ᴴ ⊗ ρ_h`. -/
def openedProj (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (x : C.X s) : Matrix (Fin k × Y) (Fin k × Y) ℂ :=
  ∑ h, (R.z s h x)ᴴ ⊗ₖ placeSlice ρ h

variable {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ}

/-- **The opened projections of the places sum to the identity** (Lemma 13.19: the copies of the opened code are
complete). -/
theorem openedProj_sum (hρ : (F.code s).PlaceAction ρ) : ∑ x, R.openedProj s ρ x = 1 := by
  unfold openedProj
  rw [Finset.sum_comm]
  have hx : ∀ h, ∑ x, (R.z s h x)ᴴ ⊗ₖ placeSlice ρ h =
      (F.code s).η h () • ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ placeSlice ρ h) := by
    intro h
    rw [← sum_kronecker_place, ← Matrix.conjTranspose_sum, R.sum_z, Matrix.conjTranspose_smul, star_star,
      Matrix.conjTranspose_one, Matrix.smul_kronecker]
  simp only [hx]
  calc ∑ h, (F.code s).η h () • ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ placeSlice ρ h)
      = ∑ h, (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((F.code s).η h () • placeSlice ρ h) :=
        Finset.sum_congr rfl fun h _ => (Matrix.kronecker_smul _ _ _).symm
    _ = 1 := by rw [← kronecker_sum_place, hρ.unit, Matrix.one_kronecker_one]

/-- **The opened projection of a place is idempotent** (Lemma 13.19: the merges intertwine the products; the code is
special). -/
theorem openedProj_mul_self (hρ : (F.code s).PlaceAction ρ) (x : C.X s) :
    R.openedProj s ρ x * R.openedProj s ρ x = R.openedProj s ρ x := by
  have hz : ∀ h h', (R.z s h x)ᴴ * (R.z s h' x)ᴴ = ∑ g, star ((F.code s).m g (h, h')) • (R.z s g x)ᴴ := by
    intro h h'
    rw [← Matrix.conjTranspose_mul, ← R.sum_mul_smul_z, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul]
  have hP : ∀ g g', ∑ h, ∑ h', (F.code s).m g' (h, h') * star ((F.code s).m g (h, h')) = (F.code s).P g' g := by
    intro g g'
    have e := congrFun (congrFun (F.code s).frob.special g') g
    rw [← e, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply]
  calc R.openedProj s ρ x * R.openedProj s ρ x
      = ∑ h, ∑ h', ((R.z s h x)ᴴ * (R.z s h' x)ᴴ) ⊗ₖ (placeSlice ρ h * placeSlice ρ h') := by
        unfold openedProj
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h' _ => (Matrix.mul_kronecker_mul _ _ _ _).symm
    _ = ∑ h, ∑ h', ∑ g, ∑ g', (star ((F.code s).m g (h, h')) * (F.code s).m g' (h, h')) •
          ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g') := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
        rw [hz, hρ.mul, sum_kronecker_place]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [kronecker_sum_place]
        exact Finset.sum_congr rfl fun g' _ => smul_kronecker_smul _ _ _ _
    _ = ∑ g, ∑ g', (∑ h, ∑ h', star ((F.code s).m g (h, h')) * (F.code s).m g' (h, h')) •
          ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g') := by
        refine (sum_comm₄ fun h h' g g' => (star ((F.code s).m g (h, h')) * (F.code s).m g' (h, h')) •
          ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g')).trans ?_
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_smul.symm
    _ = ∑ g, ∑ g', (F.code s).P g' g • ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g') := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
        rw [← hP g g']
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => mul_comm _ _
    _ = R.openedProj s ρ x := by
        unfold openedProj
        refine Finset.sum_congr rfl fun g _ => ?_
        calc ∑ g', (F.code s).P g' g • ((R.z s g x)ᴴ ⊗ₖ placeSlice ρ g')
            = ∑ g', (R.z s g x)ᴴ ⊗ₖ ((F.code s).P g' g • placeSlice ρ g') :=
              Finset.sum_congr rfl fun g' _ => (Matrix.kronecker_smul _ _ _).symm
          _ = _ := by rw [← kronecker_sum_place, hρ.sum_P_smul]

/-- **The opened projection of a place is self-adjoint** (Lemma 13.19: the merges intertwine the dagger): the adjoint of
a slot reader and of a slice are both the star of the code. -/
theorem openedProj_conjTranspose (hρ : (F.code s).PlaceAction ρ) (x : C.X s) :
    (R.openedProj s ρ x)ᴴ = R.openedProj s ρ x := by
  unfold openedProj
  rw [Matrix.conjTranspose_sum]
  calc ∑ h, ((R.z s h x)ᴴ ⊗ₖ placeSlice ρ h)ᴴ
      = ∑ h, ∑ c, (F.code s).cup h c • (R.z s h x ⊗ₖ placeSlice ρ c) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, hρ.dagger, kronecker_sum_place]
        exact Finset.sum_congr rfl fun c _ => Matrix.kronecker_smul _ _ _
    _ = ∑ c, ∑ h, (F.code s).cup h c • (R.z s h x ⊗ₖ placeSlice ρ c) := Finset.sum_comm
    _ = ∑ c, (R.z s c x)ᴴ ⊗ₖ placeSlice ρ c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [R.conjTranspose_z, sum_kronecker_place]
        exact Finset.sum_congr rfl fun h _ => (Matrix.smul_kronecker _ _ _).symm

/-- **The opened projections of two places are orthogonal** (Lemma 13.19: orthogonal bimodule projections summing to
the identity). -/
theorem openedProj_mul (hρ : (F.code s).PlaceAction ρ) (x x' : C.X s) :
    R.openedProj s ρ x * R.openedProj s ρ x' = if x = x' then R.openedProj s ρ x else 0 := by
  split_ifs with hx
  · subst hx
    exact R.openedProj_mul_self hρ x
  · exact SymPlGH.Evaluation.Ordinary.proj_orth_of_sum (R.openedProj s ρ) (R.openedProj_mul_self hρ)
      (R.openedProj_conjTranspose hρ) (R.openedProj_sum hρ) (Ne.symm hx)

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes
