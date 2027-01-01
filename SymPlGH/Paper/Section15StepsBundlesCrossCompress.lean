module

public import SymPlGH.Paper.Section15StepsBundlesFreeLists
public import SymPlGH.Paper.Section15StepsBundlesCoarseFree

/-!
# Section 15.11, Lemma 15.57: the passage of one lift through another, read on the free modules

The passage `c_{X,Y}` of a lift `X` through a lift `Y` (15.liftcross) satisfies `R_{X,T_Y} (1 ⊗ ρ_Y) = (ρ_Y ⊗ 1) c_{X,Y}`
on the product. When the realised vectors `ρ_Y ι_Y y` of the inserted vectors are written in the free right module
`𝒩 ⊗ T` as `∑_b (𝟙 ⊗ G_b y) d_b`, and the passage of `X` on `ι_X x ⊗ 𝟙 ⊗ t` is read on the free module as a passage
`R̲` (`R (ι_X ⊗ 𝟙) = freeLA (1 ⊗ ι_X) R̲`), the passage of the two lifts read through the balanced insertions
`J = B (ι_X ⊗ ι_Y)` and `J' = B (ι_Y ⊗ ι_X)` is carried, on the free module, to the passage `R̲` beside the elements
`d_b` acting on the two sides of `X`:
`∑_b (G_b ⊗ l(d_b) ι_X) J'^* c J = ∑_b (1 ⊗ r(d_b) ι_X) R̲ (1 ⊗ G_b)`.

* `mul_gram_eq_self`: a map whose Gram matrix is a self-adjoint idempotent is unchanged by it;
* `cross_compress_free`: the passage of the two lifts read on the free module.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A map whose Gram matrix is a self-adjoint idempotent is unchanged by it**: `R^* R = P`, `P² = P = P^*` give
`R P = R`. -/
theorem mul_gram_eq_self {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (R : Matrix A B ℂ) (Pm : Matrix B B ℂ)
    (h : Rᴴ * R = Pm) (hP : Pm * Pm = Pm) (hPh : Pmᴴ = Pm) : R * Pm = R := by
  have hD : (R * Pm - R)ᴴ * (R * Pm - R) = 0 := by
    have e : ∀ M : Matrix B B ℂ, Rᴴ * (R * M) = Pm * M := fun M => by rw [← Matrix.mul_assoc, h]
    rw [conjTranspose_sub, conjTranspose_mul, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc, e, h, hP, sub_self]
  have := Matrix.conjTranspose_mul_self_eq_zero.mp hD
  exact sub_eq_zero.mp this

section Generic

/-- **The product over the list algebra carries a map of right modules on the first factor.** -/
theorem balanceWith_mapL_free {F : CodeFamily Bool} {N : ℕ} (s : Fin N → Bool) {X X₁ Y : Type} [Fintype X] [DecidableEq X]
    [Fintype X₁] [DecidableEq X₁] [Fintype Y] [DecidableEq Y]
    {r : (F.Tup s → ℂ) → Matrix X X ℂ} {r₁ : (F.Tup s → ℂ) → Matrix X₁ X₁ ℂ}
    (l : (F.Tup s → ℂ) → Matrix Y Y ℂ) (A : Matrix X₁ X ℂ) (hA : ∀ η, A * r η = r₁ η * A) :
    (A ⊗ₖ (1 : Matrix Y Y ℂ)) * balanceWith s r l = balanceWith s r₁ l * (A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

/-- **The product over the list algebra carries a map of left modules on the second factor.** -/
theorem balanceWith_mapR_free {F : CodeFamily Bool} {N : ℕ} (s : Fin N → Bool) {X Y Y₁ : Type} [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Y₁] [DecidableEq Y₁]
    (r : (F.Tup s → ℂ) → Matrix X X ℂ) {l : (F.Tup s → ℂ) → Matrix Y Y ℂ}
    {l₁ : (F.Tup s → ℂ) → Matrix Y₁ Y₁ ℂ} (A : Matrix Y₁ Y ℂ) (hA : ∀ η, A * l η = l₁ η * A) :
    ((1 : Matrix X X ℂ) ⊗ₖ A) * balanceWith s r l = balanceWith s r l₁ * ((1 : Matrix X X ℂ) ⊗ₖ A) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  {U V Lx Lz : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype Lx] [DecidableEq Lx]
  [Fintype Lz] [DecidableEq Lz]

/-- **The passage of one lift through another, read on the free module.** Let `R` be a passage of a bimodule `X`
(actions `l`, `r`) through `𝒩 ⊗ T`, read on the free module as `R̲`: `R (ι_X ⊗ 𝟙) = freeLA (1 ⊗ ι_X) R̲`. Let `ρ` be a
map of bimodules from a second bimodule (actions `l₂`, `r₂`) into `𝒩 ⊗ T`, and `c` a map with
`R (1 ⊗ ρ) B = (ρ ⊗ 1) c` whose range lies in the range of `J' = B (ι_Y ⊗ ι_X)`. If
`ρ ι_Y = ∑_b r_{𝒩⊗T}(d_b) (𝟙 ⊗ G_b)`, then
`∑_b (G_b ⊗ l(d_b) ι_X) J'^* c J = ∑_b (1 ⊗ r(d_b) ι_X) R̲ (1 ⊗ G_b)`, `J = B (ι_X ⊗ ι_Y)`. -/
theorem cross_compress_free (P : F.Carrier Y)
    {l r : (F.Tup sort → ℂ) → Matrix U U ℂ} (hr : IsRightActionOf sort r) (hl : IsLeftActionOf sort l)
    (hcomm : ∀ η η', l η * r η' = r η' * l η)
    {l₂ r₂ : (F.Tup sort → ℂ) → Matrix V V ℂ} (hr₂ : IsRightActionOf sort r₂) (hl₂ : IsLeftActionOf sort l₂)
    (Rm : Matrix ((F.Tup sort × Y) × U) (U × (F.Tup sort × Y)) ℂ)
    (hRR : Rmᴴ * Rm = balanceWith sort r (adjLeft (Y := Y) F sort))
    (hRr : ∀ η, Rm * ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P η) =
      ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r η) * Rm)
    (hBh : (balanceWith sort (adjRight F sort P) l)ᴴ = balanceWith sort (adjRight F sort P) l)
    (ins : Matrix U Lx ℂ) (Rb : Matrix (Y × Lx) (Lx × Y) ℂ)
    (hkey : Rm * (ins ⊗ₖ unitIns (F := F) sort Y) =
      freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ ins) * Rb)
    (ρ : Matrix (F.Tup sort × Y) V ℂ)
    (hρl : ∀ η, ρ * l₂ η = adjLeft (Y := Y) F sort η * ρ) (hρr : ∀ η, ρ * r₂ η = adjRight F sort P η * ρ)
    (c : Matrix (V × U) (U × V) ℂ)
    (hc : Rm * ((1 : Matrix U U ℂ) ⊗ₖ ρ) * balanceWith sort r l₂ = (ρ ⊗ₖ (1 : Matrix U U ℂ)) * c)
    (insZ : Matrix V Lz ℂ)
    (hJ' : balanceWith sort r₂ l * (insZ ⊗ₖ ins) * (balanceWith sort r₂ l * (insZ ⊗ₖ ins))ᴴ * c = c)
    {ι : Type} [Fintype ι] (dd : ι → F.Tup sort → ℂ) (G : ι → Matrix Y Lz ℂ)
    (hw : ρ * insZ = ∑ b, adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) :
    ∑ b, (G b ⊗ₖ (l (dd b) * ins)) *
        ((balanceWith sort r₂ l * (insZ ⊗ₖ ins))ᴴ * c * (balanceWith sort r l₂ * (ins ⊗ₖ insZ))) =
      ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ (r (dd b) * ins)) * Rb * ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) := by
  set J := balanceWith sort r l₂ * (ins ⊗ₖ insZ) with hJdef
  set J' := balanceWith sort r₂ l * (insZ ⊗ₖ ins) with hJ'def
  set X := J'ᴴ * c * J with hXdef
  have hlA : IsLeftActionOf sort (adjLeft (Y := Y) F sort) := isLeftActionOf_adjLeft
  have hrA : IsRightActionOf sort (adjRight F sort P) := isRightActionOf_adjRight (sort := sort) P
  have h1 : J' * X = c * J := by
    rw [hXdef, show J' * (J'ᴴ * c * J) = (J' * J'ᴴ * c) * J by simp only [Matrix.mul_assoc], hJ']
  -- the right side
  have hsrc : Rm * balanceWith sort r (adjLeft (Y := Y) F sort) = Rm := by
    refine mul_gram_eq_self Rm _ hRR (balanceWith_idem hr hlA) ?_
    rw [← hRR, conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : (ρ ⊗ₖ (1 : Matrix U U ℂ)) * (J' * X) = Rm * (ins ⊗ₖ (ρ * insZ)) := by
    rw [h1, ← Matrix.mul_assoc, ← hc, hJdef]
    rw [show Rm * ((1 : Matrix U U ℂ) ⊗ₖ ρ) * balanceWith sort r l₂ * (balanceWith sort r l₂ * (ins ⊗ₖ insZ)) =
      Rm * ((1 : Matrix U U ℂ) ⊗ₖ ρ) * (balanceWith sort r l₂ * balanceWith sort r l₂) * (ins ⊗ₖ insZ) by
        simp only [Matrix.mul_assoc], balanceWith_idem hr hl₂, Matrix.mul_assoc Rm,
      balanceWith_mapR_free sort r ρ hρl, ← Matrix.mul_assoc Rm, hsrc, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul]
  have h3 : Rm * (ins ⊗ₖ (ρ * insZ)) = freeLA sort Y P l *
      ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ (r (dd b) * ins)) * Rb * ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) := by
    rw [hw, ← const_kron_sum, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ins ⊗ₖ (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) =
        ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P (dd b)) * (ins ⊗ₖ unitIns (F := F) sort Y) *
          ((1 : Matrix Lx Lx ℂ) ⊗ₖ G b) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have eF : ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r (dd b)) * freeLA sort Y P l =
        freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)) := by
      unfold freeLA
      rw [← Matrix.mul_assoc, balanceWith_commute_right (fun η => (hcomm η (dd b)).symm), Matrix.mul_assoc,
        Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_one]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRr, Matrix.mul_assoc _ Rm, hkey, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      eF]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)), ← mul_kronecker_mul, Matrix.one_mul]
  -- the left side
  have h4' : (ρ ⊗ₖ (1 : Matrix U U ℂ)) * J' = freeLA sort Y P l *
      ∑ b, (G b ⊗ₖ (l (dd b) * ins)) := by
    rw [hJ'def, ← Matrix.mul_assoc, balanceWith_mapL_free sort l ρ hρr, Matrix.mul_assoc _ (ρ ⊗ₖ _),
      ← mul_kronecker_mul, Matrix.one_mul, hw, ← sum_kron_const, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) ⊗ₖ ins =
        (adjRight F sort P (dd b) ⊗ₖ (1 : Matrix U U ℂ)) * (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) *
          (G b ⊗ₖ ins) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, balanceWith_balance hrA hl (dd b), Matrix.mul_assoc _ (_ ⊗ₖ l (dd b)),
      show ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ l (dd b)) * (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) =
        (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ l (dd b)) by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]]
    unfold freeLA
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have h4 : (ρ ⊗ₖ (1 : Matrix U U ℂ)) * (J' * X) = freeLA sort Y P l *
      ∑ b, (G b ⊗ₖ (l (dd b) * ins)) * X := by
    rw [← Matrix.mul_assoc, h4', Matrix.mul_assoc, Matrix.sum_mul]
  have hF := freeLA_iso sort Y P hl hBh
  have key := h4.symm.trans (h2.trans h3)
  have := congrArg (fun Z => (freeLA sort Y P l)ᴴ * Z) key
  simp only [← Matrix.mul_assoc, hF, Matrix.one_mul] at this
  simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc] using this

end Generic

end SymPlGH.Paper.Section15Steps
