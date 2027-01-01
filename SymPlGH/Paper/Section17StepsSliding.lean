module

public import SymPlGH.Paper.Section17StepsClosures

/-!
# Lemma 17.13: sliding

A map `U` of the algebra of numberings `𝒩` to itself that commutes with both actions of `𝒩`, and with
the passage of the numbering through one further colour wire `C` (a carrier of the family, through
which the list wire passes, `P_{𝒩C} (U ⊗ 1) = (1 ⊗ U) P_{𝒩C}`), is the multiplication by a central
element `ζ`, and the character of `ζ` is the same at two base points `e`, `e'` that the colour wire
links (`e (𝒩 ⊗ C) e' ≠ 0`, for the left action of `e` and the right action of `e'`); hence on every
linked class. The building blocks of Lemma 17.13 (the maps `1 ⊗ f` with `f` structural, the maps
`η ⊗ v ↦ η ι_γ(v)` and their adjoints), and the maps obtained from them by composition,
`⊗_𝒩` and closures, have these two properties; `sliding` is the step from the properties to the
conclusion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

theorem mat_ext_mulVec {A B : Matrix H H ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single j 1)) i

theorem rightMulM_mulVec_eq_prod (x y : H → ℂ) : rightMulM m y *ᵥ x = prod F s n x y := by
  rw [← leftMulM_mulVec_eq, leftMulM_mulVec_eq_prod]

theorem prod_assoc (u v w : H → ℂ) : prod F s n (prod F s n u v) w = prod F s n u (prod F s n v w) :=
  numProd_assoc F s n u v w

theorem prod_inN (u v : H → ℂ) : InN F s n (prod F s n u v) := by
  have h := congrArg (fun M => M *ᵥ v) (regularProjection_leftMulM F s n u)
  rw [← Matrix.mulVec_mulVec, leftMulM_mulVec_eq_prod] at h
  exact h

theorem leftAct_mul (x y : H → ℂ) :
    leftAct (Y := Y) F s n x * leftAct F s n y = leftAct F s n (prod F s n x y) := by
  unfold leftAct
  rw [← Matrix.mul_kronecker_mul, leftMulM_mul, Matrix.one_mul]

theorem leftAct_smul (r : ℂ) (x : H → ℂ) :
    leftAct (Y := Y) F s n (r • x) = r • leftAct F s n x := by
  unfold leftAct
  rw [leftMulM_smul, Matrix.smul_kronecker]

theorem passVec_smul (P : F.Carrier Y) (a y : Y) (r : ℂ) (w : H → ℂ) :
    passVec F s n (P.pass s) a y (r • w) = r • passVec F s n (P.pass s) a y w := by
  funext t
  simp only [passVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem blockExt {T U : Matrix (H × Y) (H × Y) ℂ} (h : ∀ a b, numBlock F s n T a b = numBlock F s n U a b) :
    T = U := by
  ext ⟨k', a⟩ ⟨k, b⟩
  exact congrFun (congrFun (h a b) k') k

/-- **Lemma 17.13 (sliding).** Let `C` be a colour wire, a carrier of the family, and let `U` be a map
of `𝒩` (supported on `𝒩`) that commutes with the left and the right multiplications by the elements of
`𝒩` and with the passage of the numbering through `C`. Then `U` is the multiplication by an element
`ζ` of the centre, and for two base points `e`, `e'` linked by `C`, `e (𝒩 ⊗ C) e' ≠ 0`, the characters
of `ζ` at `e` and at `e'` agree. -/
theorem sliding (P : F.Carrier Y) (U : Matrix H H ℂ) (hUO : U * O = U)
    (hl : ∀ x, InN F s n x → U * leftMulM m x = leftMulM m x * U)
    (hr : ∀ x, InN F s n x → U * rightMulM m x = rightMulM m x * U)
    (hslide : numPass F s n (P.pass s) * (U ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ U) * numPass F s n (P.pass s)) :
    ∃ ζ, IsCentral F s n ζ ∧ U = leftMulM m ζ * O ∧
      ∀ e e', BasePoint F s n e → BasePoint F s n e' →
        leftAct F s n e * rightAct F s n (P.pass s) e' ≠ 0 →
        ∀ r r' : ℂ, prod F s n e ζ = r • e → prod F s n e' ζ = r' • e' → r = r' := by
  set ζ := U *ᵥ F.regularUnit s n with hζdef
  have hUrm : U = rightMulM m ζ := eq_rightMulM_of_commute F s n hUO hl
  have hOU : O * U = U := by rw [hUrm, regularProjection_rightMulM]
  have hζN : InN F s n ζ := by
    show O *ᵥ (U *ᵥ F.regularUnit s n) = U *ᵥ F.regularUnit s n
    rw [Matrix.mulVec_mulVec, hOU]
  have hUw : ∀ w, U *ᵥ w = prod F s n w ζ := fun w => by
    rw [hUrm, rightMulM_mulVec_eq_prod]
  have hcen : IsCentral F s n ζ := by
    refine ⟨hζN, fun w hw => ?_⟩
    have h := congrArg (fun M => M *ᵥ F.regularUnit s n) (hr w hw)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rightMulM_mulVec_eq_prod,
      rightMulM_mulVec_eq_prod, ← hζdef] at h
    have hu : prod F s n (F.regularUnit s n) w = w := by
      funext k
      have hwk := congrFun hw k
      simp only [Matrix.mulVec, dotProduct] at hwk
      rw [← hwk]
      simp only [prod]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← numUnit_left_apply F s n k b, Finset.sum_mul]
    rw [hu, hUw] at h
    exact h.symm
  have hUlm : U = leftMulM m ζ * O := by rw [hUrm, rightMulM_eq_leftMulM_of_central F s n hcen]
  refine ⟨ζ, hcen, hUlm, fun e e' he he' hlink r r' hre hre' => ?_⟩
  -- the passage of the numbering through `C` commutes with `U` on both sides
  set c := numPass F s n (P.pass s) with hc
  have hnp := SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n P
  have hcc : cᴴ * c = O ⊗ₖ (1 : Matrix Y Y ℂ) := hnp.2.1
  have hcc' : c * cᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ O := hnp.2.2.1
  have hinv : (U ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ U) := by
    calc (U ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ = ((O * U) ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ := by rw [hOU]
      _ = cᴴ * c * (U ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ := by
          rw [hcc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      _ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ U) * (c * cᴴ) := by
          rw [Matrix.mul_assoc cᴴ c, hslide]; simp only [Matrix.mul_assoc]
      _ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ U) := by
          rw [hcc', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUO]
  have pslide : ∀ (a y : Y) (w : H → ℂ),
      passVec F s n (P.pass s) a y (U *ᵥ w) = U *ᵥ passVec F s n (P.pass s) a y w := by
    intro a y w
    funext t
    have e1 : ∀ h', (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ U)) (t, a) (y, h') = ∑ h, cᴴ (t, a) (y, h) * U h h' := by
      intro h'
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, mul_ite, mul_zero]
      rw [Finset.sum_eq_single y (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx]) (by simp)]
      simp
    have e2 : ∀ h', ((U ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ) (t, a) (y, h') = ∑ t', U t t' * cᴴ (t', a) (y, h') := by
      intro h'
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single a (fun x' _ hx' => by simp [Ne.symm hx']) (by simp)]
      simp
    simp only [passVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [← hc]
    calc ∑ h, ∑ h', cᴴ (t, a) (y, h) * (U h h' * w h')
        = ∑ h', (∑ h, cᴴ (t, a) (y, h) * U h h') * w h' := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ h', (∑ t', U t t' * cᴴ (t', a) (y, h')) * w h' := by
          simp only [← e1, ← e2, hinv]
      _ = _ := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have prod_smul : ∀ (x v : H → ℂ) (r : ℂ), prod F s n x (r • v) = r • prod F s n x v := by
    intro x v r
    funext k
    simp only [prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- `ζ` acts on the passage vectors of `e'` by its character at `e'`
  have hpv : ∀ a b, prod F s n ζ (passVec F s n (P.pass s) a b e') =
      r' • passVec F s n (P.pass s) a b e' := by
    intro a b
    have hN := passVec_inN F s n P a b e'
    rw [hcen.2 _ hN, ← hUw, ← pslide, hUw, hre', passVec_smul]
  have hlz : ∀ (pv : H → ℂ), InN F s n pv → prod F s n ζ pv = r' • pv →
      rightMulM m pv * leftMulM m ζ = r' • rightMulM m pv := by
    intro pv hN hz
    refine mat_ext_mulVec F s n fun x => ?_
    rw [← Matrix.mulVec_mulVec, leftMulM_mulVec_eq_prod, rightMulM_mulVec_eq_prod, Matrix.smul_mulVec,
      rightMulM_mulVec_eq_prod, prod_assoc, hcen.2 _ (prod_inN F s n x pv), prod_assoc,
      ← hcen.2 _ hN, hz, prod_smul]
  have hcomm : ∀ pv : H → ℂ, leftMulM m ζ * rightMulM m pv = rightMulM m pv * leftMulM m ζ := by
    intro pv
    refine mat_ext_mulVec F s n fun x => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, leftMulM_mulVec_eq_prod, rightMulM_mulVec_eq_prod,
      rightMulM_mulVec_eq_prod, leftMulM_mulVec_eq_prod, prod_assoc]
  have hze : prod F s n ζ e = r • e := by rw [hcen.2 _ he.1.1.1, hre]
  set X := leftAct F s n e * rightAct F s n (P.pass s) e' with hX
  have hblock : ∀ a b, numBlock F s n X a b =
      leftMulM m e * rightMulM m (passVec F s n (P.pass s) a b e') := by
    intro a b
    rw [hX, (block_leftAct_mul F s n _ e a b).2, block_rightAct]
  have hA : leftAct F s n ζ * X = r • X := by
    rw [hX, ← Matrix.mul_assoc, leftAct_mul, hze, leftAct_smul, Matrix.smul_mul]
  have hB : X * leftAct F s n ζ = r' • X := by
    refine blockExt F s n fun a b => ?_
    rw [(block_leftAct_mul F s n X ζ a b).1, hblock, Matrix.mul_assoc,
      hlz _ (passVec_inN F s n P a b e') (hpv a b)]
    have hb := hblock a b
    rw [Matrix.mul_smul, ← hb]
    ext k' k
    simp [numBlock]
  have hC : leftAct F s n ζ * X = X * leftAct F s n ζ := by
    refine blockExt F s n fun a b => ?_
    rw [(block_leftAct_mul F s n X ζ a b).1, (block_leftAct_mul F s n X ζ a b).2, hblock,
      ← Matrix.mul_assoc, leftMulM_mul, hcen.2 _ he.1.1.1, ← leftMulM_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, hcomm]
  have hsub : (r - r') • X = 0 := by rw [sub_smul, ← hA, hC, hB, sub_self]
  by_contra hne
  exact hlink ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))

end SymPlGH.Paper.Section17Steps
