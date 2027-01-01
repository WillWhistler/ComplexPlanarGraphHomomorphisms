module

public import SymPlGH.Paper.Section15StepsStringsAppend
public import SymPlGH.Paper.Section15StepsLiftsJunctions

/-!
# Section 15.11, Lemma 15.43 (8b): the concatenation of strings is associative

The concatenation `ε_{S,S'} : (𝒩 ⊗ S) ⊗ (𝒩 ⊗ S') → 𝒩 ⊗ S S'` carries the second list to the left through the
first string and multiplies; concatenating three strings in either order gives the same map, read through the
identification `strAssocEquiv` of the coordinates of `S (S' S'')` and `(S S') S''`.

* `strConcat_apply'`: the entries of the concatenation, the right action of the second list on the first string.
* `adjRight_apply_back`: the entries of the right action, the left factor of the carried-back element.
* `strAppendEquiv_assocCast`: the coordinates of `(S S') S''` read from those of `S (S' S'')`.
* `strConcat_assoc_apply`: **`ε_{S, S' S''} (1 ⊗ ε_{S', S''}) = ε_{S S', S''} (ε_{S, S'} ⊗ 1)`**, in entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The coordinates of a triple juxtaposition -/

section Coords

variable {q : ℕ}

/-- The identification of the coordinates of `S (S' S'')` and `(S S') S''`. -/
def strAssocEquiv (S S' S'' : List Bool) : strType q (S ++ (S' ++ S'')) ≃ strType q ((S ++ S') ++ S'') :=
  Equiv.cast (congrArg (strType q) (List.append_assoc S S' S'').symm)

theorem strCast_cons {L₁ L₂ : List Bool} (b : Bool) (h : L₁ = L₂) (x : Fin q) (y : strType q L₁) :
    cast (congrArg (strType q) (congrArg (b :: ·) h)) ((x, y) : strType q (b :: L₁)) =
      ((x, cast (congrArg (strType q) h) y) : strType q (b :: L₂)) := by
  subst h; rfl

theorem strAssocEquiv_cons (b : Bool) (S S' S'' : List Bool) (x : Fin q) (y : strType q (S ++ (S' ++ S''))) :
    strAssocEquiv (b :: S) S' S'' ((x, y) : strType q (b :: (S ++ (S' ++ S'')))) =
      ((x, strAssocEquiv S S' S'' y) : strType q (b :: ((S ++ S') ++ S''))) :=
  strCast_cons b (List.append_assoc S S' S'').symm x y

/-- **The coordinates of `(S S') S''` read from those of `S (S' S'')`.** -/
theorem strAppendEquiv_assocCast : ∀ (S S' S'' : List Bool) (y : strType q (S ++ (S' ++ S''))),
    strAppendEquiv (S ++ S') S'' (strAssocEquiv S S' S'' y) =
      ((strAppendEquiv S S').symm ((strAppendEquiv S (S' ++ S'') y).1,
          (strAppendEquiv S' S'' (strAppendEquiv S (S' ++ S'') y).2).1),
        (strAppendEquiv S' S'' (strAppendEquiv S (S' ++ S'') y).2).2)
  | [], S', S'', y => by
    simp only [strAssocEquiv, Equiv.cast_apply, cast_eq]
    rfl
  | b :: S, S', S'', y => by
    obtain ⟨x, y₀⟩ := y
    rw [strAssocEquiv_cons]
    have ih := strAppendEquiv_assocCast S S' S'' y₀
    change ((x, (strAppendEquiv (S ++ S') S'' (strAssocEquiv S S' S'' y₀)).1),
        (strAppendEquiv (S ++ S') S'' (strAssocEquiv S S' S'' y₀)).2) = _
    rw [ih]
    rfl

end Coords

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- **The entries of the concatenation**: the right action of the second list on the first string, the letters
of the second string appended. -/
theorem strConcat_apply' (S S' : List Bool) (g : G) (y : strType q (S ++ S')) (n : G) (s : strType q S) (n' : G)
    (t' : strType q S') :
    strConcat K sort S S' (g, y) ((n, s), (n', t')) =
      adjRight F sort (K.strCarrier S) (Pi.single n' 1) (g, (strAppendEquiv S S' y).1) (n, s) *
        (if (strAppendEquiv S S' y).2 = t' then 1 else 0) := by
  rw [strConcat_eq_submatrix, Matrix.submatrix_apply, concatSplit_apply]
  rfl

/-- **The entries of the right action**: `r(η)` at `(c, y), (n', t')` is the coefficient of `c` in
`e_{n'} · back(η)`, `back(η)` the element carried back through the string. -/
theorem adjRight_apply_back (S : List Bool) (η : G → ℂ) (c : G) (y : strType q S) (n' : G) (t' : strType q S) :
    adjRight F sort (K.strCarrier S) η (c, y) (n', t') =
      F.frameProd sort (Pi.single n' 1) (backThrough K sort S y t' η) c := by
  simp only [adjRight, Evaluation.Odd.Structure.rightActM, Matrix.of_apply, Matrix.conjTranspose_apply,
    backThrough, CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The concatenation is associative**, in entries:
`ε_{S, S' S''} (1 ⊗ ε_{S', S''}) = ε_{S S', S''} (ε_{S, S'} ⊗ 1)`. -/
theorem strConcat_assoc_apply (S S' S'' : List Bool) (g : G) (y : strType q (S ++ (S' ++ S''))) (n : G)
    (s : strType q S) (n' : G) (t' : strType q S') (n'' : G) (t'' : strType q S'') :
    (strConcat K sort S (S' ++ S'') * ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        strConcat K sort S' S'')) (g, y) ((n, s), ((n', t'), (n'', t''))) =
      (strConcat K sort (S ++ S') S'' * (strConcat K sort S S' ⊗ₖ
        (1 : Matrix (G × strType q S'') (G × strType q S'') ℂ))) (g, strAssocEquiv S S' S'' y)
        (((n, s), (n', t')), (n'', t'')) := by
  have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)
  set rS := adjRight F sort (K.strCarrier S) with hrS
  set y₁ := (strAppendEquiv S (S' ++ S'') y).1
  set y₂ := (strAppendEquiv S (S' ++ S'') y).2
  set z₁ := (strAppendEquiv S' S'' y₂).1
  set z₂ := (strAppendEquiv S' S'' y₂).2
  set β := backThrough K sort S' z₁ t' (Pi.single n'' 1) with hβ
  set γ := F.frameProd sort (Pi.single n' 1) β with hγ
  have lhs : (strConcat K sort S (S' ++ S'') * ((1 : Matrix (G × strType q S) (G × strType q S) ℂ) ⊗ₖ
        strConcat K sort S' S'')) (g, y) ((n, s), ((n', t'), (n'', t''))) =
      (∑ c, rS (Pi.single c 1) (g, y₁) (n, s) * γ c) * (if z₂ = t'' then 1 else 0) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((n, s) : G × strType q S) (fun a _ ha => Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]) (by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single y₂ (fun t₂ _ ht => by
      rw [strConcat_apply']; simp [Matrix.kroneckerMap_apply, y₂, Ne.symm ht]) (by simp)]
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, strConcat_apply', strConcat_apply',
      if_pos rfl, mul_one, adjRight_apply_back K sort S' (Pi.single n'' 1)]
    ring
  have rhs : (strConcat K sort (S ++ S') S'' * (strConcat K sort S S' ⊗ₖ
        (1 : Matrix (G × strType q S'') (G × strType q S'') ℂ))) (g, strAssocEquiv S S' S'' y)
        (((n, s), (n', t')), (n'', t'')) = (rS β * rS (Pi.single n' 1)) (g, y₁) (n, s) *
          (if z₂ = t'' then 1 else 0) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_eq_single (n'', t'') (fun b _ hb => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb]) (by simp)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    rw [← (strAppendEquiv S S').symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_eq_single t' (fun t₂ _ ht => by
      simp [Matrix.kroneckerMap_apply, strConcat_apply', ht]) (by simp)]
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, strConcat_apply', strConcat_apply',
      strAppendEquiv_assocCast, adjRight_append_apply]
    simp only [Equiv.apply_symm_apply, if_true, mul_one]
    ring
  rw [lhs, rhs, ← hr.mul, ← hγ]
  conv_rhs => rw [hr.expand γ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end SymPlGH.Paper.Section15Steps
