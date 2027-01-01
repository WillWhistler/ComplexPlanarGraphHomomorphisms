module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCrossSub
public import SymPlGH.Even.Record.ActionReaderCoaction

/-!
# The naturality of a reader passes to sub-codes (Section 15)

Lemma 15.17 (the sub-codes on isometries into the ranges), Section 15.

A reader `ρ` natural for a passage `pass` of a code through its strand, with line `line` (the passage of the code
through the code of the reader), stays natural after compressing the passing code along an isometry `u` and the code
of the reader along an isometry `w` (`passReaderNatural_compress`): the reader becomes `ρ' x' = Σ_x w(x, x') ρ_x`, the
passage `cabCompress u pass` and the line `cabCompress₂ w u line`, provided the line keeps the range `w wᴴ` of the
code of the reader in its blocks and the range `u uᴴ` of the passing code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record

variable {Y Z Z' U U' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
  [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']

/-- The scalar identity behind the compression of the line. -/
theorem compress_line_coeff (u : Matrix U U' ℂ) (hu : uᴴ * u = 1) (w : Matrix Z Z' ℂ) (hw : wᴴ * w = 1)
    (line : Matrix (Z × U) (U × Z) ℂ)
    (hZ : ∀ b c, passageBlock line b c * (w * wᴴ) = (w * wᴴ) * passageBlock line b c)
    (hU : ∀ b c, ∑ c₁, (u * uᴴ) c₁ c • passageBlock line b c₁ = ∑ b₁, (u * uᴴ) b b₁ • passageBlock line b₁ c)
    (c' : U') (x' : Z') (b₂ : U) (y : Z) :
    ∑ b', ∑ y', (∑ b₁, ∑ c, (star (u b₁ b') * u c c') * (wᴴ * passageBlock line b₁ c * w) y' x') *
        (w y y' * u b₂ b') =
      ∑ c, u c c' * ∑ x, passageBlock line b₂ c y x * w x x' := by
  -- contract the reader index: `w wᴴ ℓ w = ℓ w`
  have hZw : ∀ b c, w * (wᴴ * passageBlock line b c * w) = passageBlock line b c * w := by
    intro b c
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hZ, Matrix.mul_assoc, Matrix.mul_assoc, hw, Matrix.mul_one]
  have e1 : ∀ b₁ c, ∑ y', (wᴴ * passageBlock line b₁ c * w) y' x' * w y y' =
      ∑ x, passageBlock line b₁ c y x * w x x' := by
    intro b₁ c
    have h := congrFun (congrFun (hZw b₁ c) y) x'
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun y' _ => mul_comm _ _
  -- contract the passing index: `Σ_b' ū(b₁, b') u(b₂, b') = (u uᴴ)(b₂, b₁)`
  have e2 : ∀ b₁, ∑ b', star (u b₁ b') * u b₂ b' = (u * uᴴ) b₂ b₁ := by
    intro b₁
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b' _ => by rw [Matrix.conjTranspose_apply, mul_comm]
  have e3 : ∀ c₁, ∑ c, (u * uᴴ) c₁ c * u c c' = u c₁ c' := by
    intro c₁
    have h := congrFun (congrFun (show u * uᴴ * u = u by rw [Matrix.mul_assoc, hu, Matrix.mul_one]) c₁) c'
    rw [Matrix.mul_apply] at h
    exact h
  -- the line read against `w` at `x'`
  set G : U → U → ℂ := fun b c => ∑ x, passageBlock line b c y x * w x x' with hG
  have hUG : ∀ c, ∑ c₁, (u * uᴴ) c₁ c * G b₂ c₁ = ∑ b₁, (u * uᴴ) b₂ b₁ * G b₁ c := by
    intro c
    have h := congrArg (fun M : Matrix Z Z ℂ => ∑ x, M y x * w x x') (hU b₂ c)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul] at h
    calc ∑ c₁, (u * uᴴ) c₁ c * G b₂ c₁
        = ∑ x, ∑ c₁, (u * uᴴ) c₁ c * passageBlock line b₂ c₁ y x * w x x' := by
          simp only [hG, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c₁ _ => by ring
      _ = ∑ x, ∑ b₁, (u * uᴴ) b₂ b₁ * passageBlock line b₁ c y x * w x x' := h
      _ = ∑ b₁, (u * uᴴ) b₂ b₁ * G b₁ c := by
          simp only [hG, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun x _ => by ring
  calc ∑ b', ∑ y', (∑ b₁, ∑ c, (star (u b₁ b') * u c c') * (wᴴ * passageBlock line b₁ c * w) y' x') *
        (w y y' * u b₂ b')
      = ∑ b₁, ∑ c, (∑ b', star (u b₁ b') * u b₂ b') * u c c' *
          ∑ y', (wᴴ * passageBlock line b₁ c * w) y' x' * w y y' := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => enter [2, b']; rw [Finset.sum_comm]
        conv_lhs => enter [2, b', 2, b₁]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => enter [2, b₁]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun c _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun b' _ => by ring
    _ = ∑ b₁, ∑ c, (u * uᴴ) b₂ b₁ * u c c' * G b₁ c := by
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun c _ => ?_
        rw [e2, e1]
    _ = ∑ c, u c c' * ∑ b₁, (u * uᴴ) b₂ b₁ * G b₁ c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b₁ _ => by ring
    _ = ∑ c₁, (∑ c, (u * uᴴ) c₁ c * u c c') * G b₂ c₁ := by
        simp only [← hUG, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c, u c c' * ∑ x, passageBlock line b₂ c y x * w x x' := by
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [e3]

/-- Reordering five finite sums. -/
theorem sum_reorder₅ {I J K A B M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B]
    [AddCommMonoid M] (F : I → J → K → A → B → M) :
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, F i j k a b = ∑ a, ∑ b, ∑ k, ∑ i, ∑ j, F i j k a b := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.2.2.2.1, x.2.2.2.2, x.2.2.1, x.1, x.2.1)
      invFun := fun x => (x.2.2.2.1, x.2.2.2.2, x.2.2.1, x.1, x.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Reordering five finite sums, the second form. -/
theorem sum_reorder₅' {I J K A B M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B]
    [AddCommMonoid M] (F : A → I → J → B → K → M) :
    ∑ a, ∑ i, ∑ j, ∑ b, ∑ k, F a i j b k = ∑ a, ∑ b, ∑ k, ∑ i, ∑ j, F a i j b k := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => (x.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1)
      invFun := fun x => (x.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- **The naturality of a reader passes to sub-codes**: compressing the passing code along `u` and the code of the
reader along `w`, with the line keeping both ranges. -/
theorem passReaderNatural_compress (u : Matrix U U' ℂ) (hu : uᴴ * u = 1) (w : Matrix Z Z' ℂ) (hw : wᴴ * w = 1)
    (pass : Matrix (Y × U) (U × Y) ℂ) (line : Matrix (Z × U) (U × Z) ℂ) (ρ : Z → Matrix Y Y ℂ)
    (hZ : ∀ b c, passageBlock line b c * (w * wᴴ) = (w * wᴴ) * passageBlock line b c)
    (hU : ∀ b c, ∑ c₁, (u * uᴴ) c₁ c • passageBlock line b c₁ = ∑ b₁, (u * uᴴ) b b₁ • passageBlock line b₁ c)
    (h : PassReaderNatural pass line ρ) :
    PassReaderNatural (cabCompress u pass) (cabCompress₂ w u line) (fun x' => ∑ x, w x x' • ρ x) := by
  intro a' c' x'
  have hl' : ∀ b' y', passageBlock (cabCompress₂ w u line) b' c' y' x' =
      ∑ b₁, ∑ c, (star (u b₁ b') * u c c') * (wᴴ * passageBlock line b₁ c * w) y' x' := by
    intro b' y'
    rw [passageBlock_cabCompress₂]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hL : passageBlock (cabCompress u pass) a' c' * ∑ x, w x x' • ρ x =
      ∑ a, ∑ c, ∑ x, ∑ b, ∑ y, (star (u a a') * u c c' * w x x' * passageBlock line b c y x) •
        (ρ y * passageBlock pass a b) := by
    rw [passageBlock_cabCompress, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, h a c x, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, smul_smul]
  have hR : ∑ b', ∑ y', passageBlock (cabCompress₂ w u line) b' c' y' x' •
        ((∑ y, w y y' • ρ y) * passageBlock (cabCompress u pass) a' b') =
      ∑ b', ∑ y', ∑ y, ∑ a, ∑ b, ((∑ b₁, ∑ c, (star (u b₁ b') * u c c') *
        (wᴴ * passageBlock line b₁ c * w) y' x') * (w y y' * (star (u a a') * u b b'))) •
          (ρ y * passageBlock pass a b) := by
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [hl', passageBlock_cabCompress, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, smul_smul, smul_smul, mul_assoc]
  rw [hL.trans (sum_reorder₅' _), hR.trans (sum_reorder₅ _)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have e := compress_line_coeff u hu w hw line hZ hU c' x' b y
  calc ∑ c, ∑ x, star (u a a') * u c c' * w x x' * passageBlock line b c y x
      = star (u a a') * ∑ c, u c c' * ∑ x, passageBlock line b c y x * w x x' := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring
    _ = star (u a a') * ∑ b', ∑ y', (∑ b₁, ∑ c, (star (u b₁ b') * u c c') *
        (wᴴ * passageBlock line b₁ c * w) y' x') * (w y y' * u b b') := by rw [e]
    _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun y' _ => by ring

end SymPlGH.Evaluation.Odd.Codes
