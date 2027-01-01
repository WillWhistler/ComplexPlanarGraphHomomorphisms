module

public import SymPlGH.Paper.Section15StepsStringsAppend
public import SymPlGH.Paper.Section15StepsLiftsJunctions

/-!
# Section 15.11: the concatenation of strings is associative

The coordinates of `S S' U` split the same way read as `S (S' U)` and as `(S S') U`
(`strAppendEquiv_assoc`), and the two ways of concatenating three strings with lists adjoined agree:
`ε_{S, S' U} (1 ⊗ ε_{S', U}) = ε_{S S', U} (ε_{S, S'} ⊗ 1)` (`strConcat_assoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Coordinates

variable {q : ℕ}

/-- A cast of the coordinates of a string with one more letter in front. -/
theorem cast_strCons {b : Bool} {L L' : List Bool} (h : b :: L = b :: L') (x : Fin q) (t : strType q L) :
    cast (congrArg (strType q) h) ((x, t) : strType q (b :: L)) =
      ((x, cast (congrArg (strType q) (List.cons.inj h).2) t) : strType q (b :: L')) := by
  obtain ⟨-, rfl⟩ := List.cons.inj h
  rfl

/-- **The coordinates of `S S' U`, read as `S (S' U)` and as `(S S') U`.** -/
theorem strAppendEquiv_assoc : ∀ (S S' U : List Bool) (h : S ++ S' ++ U = S ++ (S' ++ U)) (t : strType q (S ++ S' ++ U)),
    strAppendEquiv S (S' ++ U) (cast (congrArg (strType q) h) t) =
      ((strAppendEquiv S S' (strAppendEquiv (S ++ S') U t).1).1,
        (strAppendEquiv S' U).symm ((strAppendEquiv S S' (strAppendEquiv (S ++ S') U t).1).2,
          (strAppendEquiv (S ++ S') U t).2))
  | [], S', U, h, t => by
    simp only [cast_eq]
    show (((), t) : Unit × strType q (S' ++ U)) = ((), (strAppendEquiv S' U).symm
      ((strAppendEquiv S' U t).1, (strAppendEquiv S' U t).2))
    simp
  | b :: S, S', U, h, t => by
    obtain ⟨x, t₀⟩ := t
    rw [cast_strCons h x t₀]
    have ih := strAppendEquiv_assoc S S' U (List.cons.inj h).2 t₀
    change ((x, (strAppendEquiv S (S' ++ U) (cast _ t₀)).1), (strAppendEquiv S (S' ++ U) (cast _ t₀)).2) = _
    rw [ih]
    rfl

end Coordinates

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- **The entries of a concatenation**: the right action of the second list on the first string. -/
theorem strConcatTo_apply (S S' U : List Bool) (h : S ++ S' = U) (g : G) (t : strType q U)
    (r₁ : G × strType q S) (r₂ : G × strType q S') :
    strConcatTo K sort S S' U h (g, t) (r₁, r₂) =
      adjRight F sort (K.strCarrier S) (Pi.single r₂.1 1)
          (g, (strAppendEquiv S S' (cast (congrArg (strType q) h.symm) t)).1) r₁ *
        if (strAppendEquiv S S' (cast (congrArg (strType q) h.symm) t)).2 = r₂.2 then 1 else 0 := by
  subst h
  have := congrFun (congrFun (strConcat_eq_submatrix K sort S S') (g, t)) (r₁, r₂)
  exact this

/-- **The concatenation of strings is associative**: `ε_{S, S' U} (1 ⊗ ε_{S', U}) = ε_{S S', U} (ε_{S, S'} ⊗ 1)`. -/
theorem strConcat_assoc (S S' U V : List Bool) (h₁ : S ++ (S' ++ U) = V) (h₂ : S ++ S' ++ U = V) :
    strConcatTo K sort S (S' ++ U) V h₁ *
        ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ strConcat K sort S' U) =
      (strConcatTo K sort (S ++ S') U V h₂ *
          (strConcat K sort S S' ⊗ₖ (1 : Matrix (G × strType q U) (G × strType q U) ℂ))).submatrix id
        (Equiv.prodAssoc (G × strType q S) (G × strType q S') (G × strType q U)).symm := by
  subst h₂
  have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)
  ext ⟨g, t⟩ ⟨r₁, ⟨g₂, t₂⟩, ⟨g₃, t₃⟩⟩
  have hsp := strAppendEquiv_assoc S S' U h₁.symm t
  set u := (strAppendEquiv (S ++ S') U t).1 with hu
  set B := (strAppendEquiv (S ++ S') U t).2 with hB
  set A := strAppendEquiv S S' u with hA
  -- the left side
  have lhs : (strConcatTo K sort S (S' ++ U) (S ++ S' ++ U) h₁ *
      ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ strConcat K sort S' U)) (g, t) (r₁, ((g₂, t₂), (g₃, t₃))) =
      ∑ g' : G, adjRight F sort (K.strCarrier S) (Pi.single g' 1) (g, A.1) r₁ *
        (adjRight F sort (K.strCarrier S') (Pi.single g₃ 1) (g', A.2) (g₂, t₂) * if B = t₃ then 1 else 0) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r₁ (fun a _ ha => Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]) (by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, strConcatTo_apply]
    have hc : cast (congrArg (strType q) h₁.symm) t = cast (congrArg (strType q) h₁.symm) t := rfl
    rw [show (cast (congrArg (strType q) h₁.symm) t) = cast (congrArg (strType q) h₁.symm) t from rfl]
    rw [hsp]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single ((strAppendEquiv S' U).symm (A.2, B)) (fun b _ hb => by
      rw [if_neg (Ne.symm hb)]; simp) (by simp)]
    simp only [if_true, cast_eq, Equiv.apply_symm_apply]
  -- the right side
  have rhs : ((strConcatTo K sort (S ++ S') U (S ++ S' ++ U) rfl *
      (strConcat K sort S S' ⊗ₖ (1 : Matrix (G × strType q U) (G × strType q U) ℂ))).submatrix id
        (Equiv.prodAssoc (G × strType q S) (G × strType q S') (G × strType q U)).symm) (g, t)
          (r₁, ((g₂, t₂), (g₃, t₃))) =
      (adjRight F sort (K.strCarrier S) (backThrough K sort S' A.2 t₂ (Pi.single g₃ 1)) *
        adjRight F sort (K.strCarrier S) (Pi.single g₂ 1)) (g, A.1) r₁ * if B = t₃ then 1 else 0 := by
    rw [Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, strConcatTo_apply, cast_eq,
      Matrix.one_apply_eq]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases hb : B = t₃
    · rw [if_pos hb]
      simp only [← hB, if_pos hb]
      refine Finset.sum_congr rfl fun g'' _ => ?_
      rw [← (strAppendEquiv S S').symm.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      rw [Finset.sum_congr rfl fun t₁ _ => Finset.sum_eq_single t₂ (fun b _ hb => by simp [hb]) (by simp)]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      simp only [if_true]
      rw [adjRight_append_apply, Equiv.apply_symm_apply]
    · rw [if_neg hb]
      simp [← hB, hb]
  rw [lhs, rhs, ← hr.mul]
  -- the action of the second list on the middle string
  have hT : ∀ n₂ : G, adjRight F sort (K.strCarrier S') (Pi.single g₃ 1) (n₂, A.2) (g₂, t₂) =
      F.frameProd sort (Pi.single g₂ 1) (backThrough K sort S' A.2 t₂ (Pi.single g₃ 1)) n₂ := by
    intro n₂
    simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, backThrough,
      CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp only [hT]
  conv_rhs => rw [hr.expand (F.frameProd sort (Pi.single g₂ 1) (backThrough K sort S' A.2 t₂ (Pi.single g₃ 1)))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Paper.Section15Steps
