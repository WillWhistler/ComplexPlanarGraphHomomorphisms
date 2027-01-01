module

public import SymPlGH.Paper.Section15PairsOfLoopsConjLaws
public import SymPlGH.Paper.Section15PairsOfLoopsProductRange
public import SymPlGH.Paper.Section15LoopsGradeZeroGram

/-!
# Lemma 15.66: the products of `J′` and of `J` agree on the pairs of grade zero

The products `m̄` and `m` of the doubled wire agree on `𝖡 ⊗ 𝖢` and on `𝖢 ⊗ 𝖡`, `𝖡 = P₀ F_R ⊗ P₀ F_L` the
grade-zero algebra ((15.conjpass) for the one-letter objects `P₀ F_L`, `P₀ F_R`). Hence the product of the conjugate
`J′` agrees with the product of `J` on every pair `a ⊗ ξ` whose first factor `a` lies in the part of grade zero of
the string `𝖢 𝖢` and has both letters in `𝖡` (`conjPairsMul_mul_kron_of_gradeZeroPairs`): the passage of the pair
`a` through the letter `x₂` is fixed by conjugation ((15.conjpass) for the object of grade zero), it keeps
`𝖡 ⊗ 𝖡` on the passed pair (`stringCross_keeps_gradeZeroPairProj`), and each of the two products then has a factor
in `𝖡`.

Paper: Lemma 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The projection `𝖡 ⊗ 𝖡`** on the string `𝖢 𝖢`: both letters in the grade-zero algebra. -/
def gradeZeroPairProj : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ :=
  (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
    (stringAppendEquiv d (loopWord true) (loopWord true)) (stringAppendEquiv d (loopWord true) (loopWord true))

theorem gradeZeroPairProj_isOrth : IsOrthProjection (gradeZeroPairProj d) := by
  have h := (gradeZeroProj_isOrth d (loopWord true)).kronecker (gradeZeroProj_isOrth d (loopWord true))
  refine ⟨?_, ?_⟩
  · rw [gradeZeroPairProj, Matrix.submatrix_mul_equiv, h.idempotent]
  · rw [gradeZeroPairProj, Matrix.conjTranspose_submatrix, h.hermitian]

theorem gradeZeroPairProj_ones : gradeZeroPairProj d *ᵥ (fun _ => 1) = (fun _ => 1) := by
  have h1 := gradeZeroProj_ones d (loopWord true)
  funext t
  rw [gradeZeroPairProj, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply]
  have e : (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) *ᵥ (fun _ => (1 : ℂ)) =
      fun _ => 1 := by
    funext p
    have hA := congrFun h1 p.1
    have hB := congrFun h1 p.2
    simp only [Matrix.mulVec, dotProduct, mul_one] at hA hB ⊢
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hA, hB, one_mul]
  show ((gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)) *ᵥ (fun _ => (1 : ℂ))) _ = 1
  rw [e]

theorem gradeZeroPairProj_mem :
    gradeZeroPairProj d ∈ X.palette.currentCodeMapBank (stringWord d (pairWord true)) (stringWord d (pairWord true))
      0 0 (stringChart d (pairWord true)) (stringChart d (pairWord true)) := by
  refine mem_of_bankMap_idem d (bankMap_juxt d (bankMap_gradeZeroProj d _) (bankMap_gradeZeroProj d _))
    (gradeZeroPairProj_isOrth d).idempotent ?_
  intro hz
  apply stringOnes_ne' d (pairWord true)
  have h := gradeZeroPairProj_ones d
  rw [← h, hz, Matrix.zero_mulVec]

/-- **The passage of `𝖢 𝖢` through `𝖢` keeps `𝖡 ⊗ 𝖡`** (15.keeps for the object `𝖡 ⊗ 𝖡` of grade zero). -/
theorem stringCross_keeps_gradeZeroPairProj :
    stringCross d (pairWord true) (loopWord true) *
        (gradeZeroPairProj d ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) =
      ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ gradeZeroPairProj d) *
        stringCross d (pairWord true) (loopWord true) :=
  keeps_of_transparent (stringWireA d (loopWord true)) (pairWord true) (gradeZeroPairProj_isOrth d).hermitian
    (gradeZeroPairProj_isOrth d).idempotent (gradeZeroPairProj_mem d) (gradeZeroPairProj_ones d)
    (stringOnes_ne d (loopWord true)) (fun l _ => stringWireA_ones d (loopWord true) l.1)

section Entries

variable {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']

local notation "PW" => stringWire d (pairWord true)
local notation "LW" => stringWire d (loopWord true)
local notation "sp" => pairSplit d true

/-- The entries of the product of pairs built from `fp`, applied to `A ⊗ Ξ`, through the passage applied to `A`. -/
theorem pairsMulOf_mul_kron_apply (fp : PassFamily d) (A : Matrix PW Xo ℂ) (Ξ : Matrix PW Xo' ℂ) (z : PW)
    (i : Xo) (k : Xo') :
    (pairsMulOf d fp true * (A ⊗ₖ Ξ)) z (i, k) =
      ∑ p₂ : PW, ∑ x : LW, ∑ r : PW,
        (stringCrossOf d fp (pairWord true) (loopWord true) * (A ⊗ₖ (1 : Matrix LW LW ℂ))) (x, r) (i, (sp p₂).1) *
          loopMulOf d true (fp (!true) true) (sp z).1 (x, (sp r).1) *
          loopMulOf d true (fp (!true) true) (sp z).2 ((sp r).2, (sp p₂).2) * Ξ p₂ k := by
  have hY : ∀ (x : LW) (r : PW) (y : LW),
      (stringCrossOf d fp (pairWord true) (loopWord true) * (A ⊗ₖ (1 : Matrix LW LW ℂ))) (x, r) (i, y) =
        ∑ q₁ : PW, stringCrossOf d fp (pairWord true) (loopWord true) (x, r) (q₁, y) * A q₁ i := by
    intro x r y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [hY]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, pairsMulOf, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  ring

/-- Inserting `𝖡 ⊗ 𝖡` on the passed pair: if `Y` has its pair in `𝖡 ⊗ 𝖡`, the two products may be read after `P₀`. -/
theorem sum_gradeZeroPairProj_insert (Y : Matrix (LW × PW) (Xo × LW) ℂ)
    (hY : ((1 : Matrix LW LW ℂ) ⊗ₖ gradeZeroPairProj d) * Y = Y) (m₁ m₂ : Matrix LW (LW × LW) ℂ)
    (x : LW) (c : Xo × LW) (z₁ z₂ w : LW) :
    ∑ r : PW, Y (x, r) c * m₁ z₁ (x, (sp r).1) * m₂ z₂ ((sp r).2, w) =
      ∑ r : PW, Y (x, r) c * (m₁ * ((1 : Matrix LW LW ℂ) ⊗ₖ gradeZeroProj d (loopWord true))) z₁ (x, (sp r).1) *
        (m₂ * (gradeZeroProj d (loopWord true) ⊗ₖ (1 : Matrix LW LW ℂ))) z₂ ((sp r).2, w) := by
  set Q := gradeZeroProj d (loopWord true)
  have hQh : Qᴴ = Q := (gradeZeroProj_isOrth d (loopWord true)).hermitian
  have hYe : ∀ r, Y (x, r) c = ∑ r', gradeZeroPairProj d r r' * Y (x, r') c := by
    intro r
    conv_lhs => rw [← hY]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (fun x' _ hx => Finset.sum_eq_zero fun r' _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  have hQQ : ∀ r r', gradeZeroPairProj d r r' = Q (sp r).1 (sp r').1 * Q (sp r).2 (sp r').2 := fun _ _ => rfl
  conv_lhs => arg 2; ext r; rw [hYe r, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  simp only [hQQ]
  have e1 : (m₁ * ((1 : Matrix LW LW ℂ) ⊗ₖ Q)) z₁ (x, (sp r').1) = ∑ u, m₁ z₁ (x, u) * Q u (sp r').1 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single x (fun x' _ hx => Finset.sum_eq_zero fun u _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  have e2 : (m₂ * (Q ⊗ₖ (1 : Matrix LW LW ℂ))) z₂ ((sp r').2, w) = ∑ u, m₂ z₂ (u, w) * Q u (sp r').2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single w (fun w' _ hw => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hw])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  rw [e1, e2]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← (sp).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  ring

end Entries

/-- **The products of `J′` and of `J` agree on the pairs of grade zero with both letters in `𝖡`**: for `A` in the
part of grade zero of `𝖢 𝖢` with both letters in the grade-zero algebra, and any `Ξ`, `v̄ (A ⊗ Ξ) = v (A ⊗ Ξ)`. -/
theorem conjPairsMul_mul_kron_of_gradeZeroPairs {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo']
    [DecidableEq Xo'] (A : Matrix (stringWire d (pairWord true)) Xo ℂ) (Ξ : Matrix (stringWire d (pairWord true)) Xo' ℂ)
    (hP : gradeZeroProj d (pairWord true) * A = A) (hB : gradeZeroPairProj d * A = A) :
    conjPairsMul d * (A ⊗ₖ Ξ) = pairsMul d true * (A ⊗ₖ Ξ) := by
  set fp : PassFamily d := fun i j => finePass d i j
  have hX : stringCrossOf d fp.conj (pairWord true) (loopWord true) * (A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) =
      stringCrossOf d fp (pairWord true) (loopWord true) * (A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) := by
    have h := stringCrossOf_conj_gradeZero d (pairWord true) (loopWord true)
    have hA : A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) = (gradeZeroProj d (pairWord true) ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) * (A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, hP, Matrix.one_mul]
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * (A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ))) h
  have hK : ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ gradeZeroPairProj d) * (stringCrossOf d fp (pairWord true) (loopWord true) * (A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ))) =
      stringCrossOf d fp (pairWord true) (loopWord true) * (A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) := by
    have hk := stringCross_keeps_gradeZeroPairProj d
    rw [stringCross_eq_stringCrossOf] at hk
    have hA : A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) = (gradeZeroPairProj d ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) * (A ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, hB, Matrix.one_mul]
    conv_rhs => rw [hA, ← Matrix.mul_assoc, hk]
    rw [Matrix.mul_assoc]
  have hLam := loopLamOf_conj d true
  have hR := loopMulOf_conj_mul_right d true
  simp only [loopLamOf] at hLam
  ext z ⟨i, k⟩
  rw [conjPairsMul, pairsMul_eq_pairsMulOf, entryConj_pairsMulOf, pairsMulOf_mul_kron_apply,
    pairsMulOf_mul_kron_apply, hX]
  refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun x _ => ?_
  have e := fun (m₁ m₂ : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true) × stringWire d (loopWord true)) ℂ) =>
    sum_gradeZeroPairProj_insert d _ hK m₁ m₂ x (i, (pairSplit d true p₂).1) (pairSplit d true z).1
      (pairSplit d true z).2 (pairSplit d true p₂).2
  have e' := fun (m₁ m₂ : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true) × stringWire d (loopWord true)) ℂ) =>
    congrArg (· * Ξ p₂ k) (e m₁ m₂)
  simp only [Finset.sum_mul] at e'
  refine (e' _ _).trans (Eq.trans ?_ (e' _ _).symm)
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := congrFun (congrFun hR (pairSplit d true z).1) (x, (pairSplit d true r).1)
  have h2 := congrFun (congrFun hLam (pairSplit d true z).2) ((pairSplit d true r).2, (pairSplit d true p₂).2)
  exact congrArg (· * Ξ p₂ k) (congrArg₂ (· * ·) (congrArg (_ * ·) h1) h2)

end SymPlGH.Paper.Section15Steps
