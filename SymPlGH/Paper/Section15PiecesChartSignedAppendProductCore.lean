module

public import SymPlGH.Paper.Section15PiecesChartSignedAppendProductCoefficients

/-!
# Rebracketing four signed factors

The tensor expression for the middle crossing uses the bracketing
`(U (V W)) Z`. Multiplication on the two factors uses `(U V) (W Z)`.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps.ChartSignedAppend

open Matrix
open scoped Kronecker
set_option autoImplicit false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

universe u

variable {F : MatFrame.{u}} {K : CutCalc F} (ω : CutSignedCoords K)

local infixr:70 " ⋆ₐ " => F.prod

/-- Associativity of the words in the underlying matrix frame. -/
abbrev Assoc (F : MatFrame.{u}) : Prop :=
  ∀ U V W, F.prod (F.prod U V) W = F.prod U (F.prod V W)

/-- Associativity of the splittings in signed coordinates. -/
abbrev SplitAssoc : Prop :=
  ∀ X Y Z (h : (X ⋆ₐ Y) ⋆ₐ Z = X ⋆ₐ (Y ⋆ₐ Z)) (s : ω.S ((X ⋆ₐ Y) ⋆ₐ Z)),
    ((ω.split X (Y ⋆ₐ Z) (cast (congrArg ω.S h) s)).1,
      ω.split Y Z (ω.split X (Y ⋆ₐ Z) (cast (congrArg ω.S h) s)).2) =
      ((ω.split X Y (ω.split (X ⋆ₐ Y) Z s).1).1,
       (ω.split X Y (ω.split (X ⋆ₐ Y) Z s).1).2, (ω.split (X ⋆ₐ Y) Z s).2)

variable (assoc : Assoc F) (hsplit : SplitAssoc ω)

/-- Change the bracketing from two adjacent pairs to a pair in the middle. -/
theorem reassoc (assoc : Assoc F) (U V W Z : F.Obj) :
    (U ⋆ₐ V) ⋆ₐ (W ⋆ₐ Z) = (U ⋆ₐ (V ⋆ₐ W)) ⋆ₐ Z :=
  (assoc (U ⋆ₐ V) W Z).symm.trans (congrArg (fun A => A ⋆ₐ Z) (assoc U V W))

private theorem split_cast_left (X X' Y : F.Obj) (h : X = X') (s : ω.S (X ⋆ₐ Y)) :
    ω.split X' Y (cast (congrArg ω.S (congrArg (fun A => A ⋆ₐ Y) h)) s) =
      (cast (congrArg ω.S h) (ω.split X Y s).1, (ω.split X Y s).2) := by
  subst X'
  rfl

/-- The four coordinates when the middle two form a pair. -/
def legs (U V W Z : F.Obj) (s : ω.S ((U ⋆ₐ (V ⋆ₐ W)) ⋆ₐ Z)) : ω.S U × ω.S V × ω.S W × ω.S Z :=
  let x := ω.split (U ⋆ₐ (V ⋆ₐ W)) Z s
  let y := ω.split U (V ⋆ₐ W) x.1
  let z := ω.split V W y.2
  (y.1,z.1,z.2,x.2)

include hsplit in
/-- Rebracketing preserves all four signed coordinates. -/
theorem legs_reassoc (U V W Z : F.Obj) (s : ω.S ((U ⋆ₐ V) ⋆ₐ (W ⋆ₐ Z))) :
    legs ω U V W Z (Equiv.cast (congrArg ω.S (reassoc assoc U V W Z)) s) =
      ((ω.split U V (ω.split (U ⋆ₐ V) (W ⋆ₐ Z) s).1).1,
       (ω.split U V (ω.split (U ⋆ₐ V) (W ⋆ₐ Z) s).1).2,
       (ω.split W Z (ω.split (U ⋆ₐ V) (W ⋆ₐ Z) s).2).1,
       (ω.split W Z (ω.split (U ⋆ₐ V) (W ⋆ₐ Z) s).2).2) := by
  let t := cast (congrArg ω.S (assoc (U ⋆ₐ V) W Z).symm) s
  have ht : cast (congrArg ω.S (assoc (U ⋆ₐ V) W Z)) t = s := by simp [t]
  have h₁ := hsplit (U ⋆ₐ V) W Z (assoc (U ⋆ₐ V) W Z) t
  rw [ht] at h₁
  have h₂ := hsplit U V W (assoc U V W) (ω.split ((U ⋆ₐ V) ⋆ₐ W) Z t).1
  have hs : Equiv.cast (congrArg ω.S (reassoc assoc U V W Z)) s =
      cast (congrArg ω.S (congrArg (fun A => A ⋆ₐ Z) (assoc U V W))) t := by
    simp [t]
  rw [hs]
  unfold legs
  rw [split_cast_left ω _ _ Z (assoc U V W)]
  simp only [Prod.ext_iff] at h₁ h₂
  simp only [h₁.1, h₁.2.1, h₁.2.2, h₂.1, h₂.2.1, h₂.2.2]

/-- The signed exchange in the middle, in the bracketing suitable for a crossing. -/
def middle (U V : F.Obj) :
    Matrix (ω.S ((U ⋆ₐ (U ⋆ₐ V)) ⋆ₐ V)) (ω.S ((U ⋆ₐ (V ⋆ₐ U)) ⋆ₐ V)) ℂ :=
  ((((1 : Matrix (ω.S U) (ω.S U) ℂ) ⊗ₖ
      (superSwap (ω.par V) (ω.par U)).submatrix (ω.split U V) (ω.split V U)).submatrix
        (ω.split U (U ⋆ₐ V)) (ω.split U (V ⋆ₐ U))) ⊗ₖ (1 : Matrix (ω.S V) (ω.S V) ℂ)).submatrix
          (ω.split (U ⋆ₐ (U ⋆ₐ V)) V) (ω.split (U ⋆ₐ (V ⋆ₐ U)) V)

/-- Coefficients of this exchange. -/
theorem middle_apply (U V : F.Obj) (z : ω.S ((U ⋆ₐ (U ⋆ₐ V)) ⋆ₐ V)) (t : ω.S ((U ⋆ₐ (V ⋆ₐ U)) ⋆ₐ V)) :
    middle ω U V z t =
      let a := legs ω U U V V z
      let b := legs ω U V U V t
      if a = (b.1,b.2.2.1,b.2.1,b.2.2.2) then zSign (ω.par V b.2.1 * ω.par U b.2.2.1) else 0 := by
  simp only [middle, legs, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    superSwap, Matrix.of_apply, zSign_eq_pow, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Multiplication of the two separate factors following the signed middle exchange. -/
def signedMul (assoc : Assoc F) (U V : F.Obj)
    (μ₁ : Matrix (ω.S U) (ω.S (U ⋆ₐ U)) ℂ) (μ₂ : Matrix (ω.S V) (ω.S (V ⋆ₐ V)) ℂ) :
    Matrix (ω.S (U ⋆ₐ V)) (ω.S ((U ⋆ₐ V) ⋆ₐ (U ⋆ₐ V))) ℂ :=
  (μ₁ ⊗ₖ μ₂).submatrix (ω.split U V) (ω.split (U ⋆ₐ U) (V ⋆ₐ V)) *
    (middle ω U V).submatrix
      (Equiv.cast (congrArg ω.S (reassoc assoc U U V V)))
      (Equiv.cast (congrArg ω.S (reassoc assoc U V U V)))

variable (U V : F.Obj)
  (μ₁ : Matrix (ω.S U) (ω.S (F.prod U U)) ℂ) (μ₂ : Matrix (ω.S V) (ω.S (F.prod V V)) ℂ)

local notation "sp" => ω.split U V
local notation "s₁" => ω.split U U
local notation "s₂" => ω.split V V
local notation "s₄" => ω.split (U ⋆ₐ V) (U ⋆ₐ V)
local notation "s₄'" => ω.split (U ⋆ₐ U) (V ⋆ₐ V)

include hsplit in
/-- Reading the middle crossing produces exactly one sign on each coefficient. -/
theorem signedMul_apply (s c d : ω.S (U ⋆ₐ V)) :
    signedMul ω assoc U V μ₁ μ₂ s ((s₄).symm (c,d)) =
      μ₁ (sp s).1 ((s₁).symm ((sp c).1, (sp d).1)) *
      μ₂ (sp s).2 ((s₂).symm ((sp c).2, (sp d).2)) *
        zSign (ω.par V (sp c).2 * ω.par U (sp d).1) := by
  let z₀ := (s₄').symm ((s₁).symm ((sp c).1, (sp d).1), (s₂).symm ((sp c).2, (sp d).2))
  rw [signedMul, Matrix.mul_apply, Finset.sum_eq_single z₀]
  · simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, middle_apply, legs_reassoc ω assoc hsplit,
      z₀, Equiv.apply_symm_apply, ite_true]
  · intro z _ hz
    simp only [Matrix.submatrix_apply, middle_apply, legs_reassoc ω assoc hsplit,
      Equiv.apply_symm_apply]
    split_ifs with h
    · exfalso
      apply hz
      apply (s₄').injective
      simp only [z₀, Equiv.apply_symm_apply]
      simp only [Prod.mk.injEq] at h
      apply Prod.ext
      · apply (s₁).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext h.1 h.2.1
      · apply (s₂).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext h.2.2.1 h.2.2.2
    · rw [mul_zero]
  · simp

include hsplit in
/-- The signed matrix after the middle crossing satisfies the graded glue law. -/
theorem glue :
    GradedGlue sp (ω.par U) (ω.par V) μ₁ s₁ μ₂ s₂ (signedMul ω assoc U V μ₁ μ₂) s₄ :=
  chart_graded_glue_of_coeff _ _ _ _ _ _ _ _ _ (signedMul_apply ω assoc hsplit U V μ₁ μ₂)

include hsplit in
/-- The same glue law with the product word specified by an equality. -/
theorem glue_cast (X : F.Obj) (hX : X = U ⋆ₐ V) :
    GradedGlue ((Equiv.cast (congrArg ω.S hX)).trans sp)
      (ω.par U) (ω.par V) μ₁ s₁ μ₂ s₂
      ((signedMul ω assoc U V μ₁ μ₂).submatrix (Equiv.cast (congrArg ω.S hX))
        (Equiv.cast (congrArg ω.S (congrArg (fun W => W ⋆ₐ W) hX)))) (ω.split X X) := by
  subst X
  exact glue ω assoc hsplit U V μ₁ μ₂

end SymPlGH.Paper.Section15Steps.ChartSignedAppend
