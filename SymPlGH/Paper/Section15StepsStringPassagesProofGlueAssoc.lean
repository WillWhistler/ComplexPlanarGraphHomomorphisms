module

public import SymPlGH.Paper.Section15StepsStringPassagesProofSeeds
public import SymPlGH.Paper.Section15StepsStringsMaps

/-!
# Section 15.11, Lemma 15.38 (7g (iii)): the gluing maps are associative

The concatenation `ε` of `𝒩 ⊗ X` and `𝒩 ⊗ Y` is the product over `𝒩`; it is associative, and the gluing map
`Θ_{S,S'}` is, on `x ⊗ (z₁ ⊗_𝒩 z₂) ⊗ x'`, the concatenation of `x · z₁` (the last letter of `x` multiplied
by `z₁ ∈ 𝒩 ⊗ A`) and `z₂ · x'` (the first letter of `x'` multiplied by `z₂`), cut by `p`. Hence
`Θ_{a S'', S'} (Θ_{a, S''} ⊗ 1 ⊗ 1) = Θ_{a, S'' S'} (1 ⊗ 1 ⊗ Θ_{S'', S'})`, both sides multiplying each letter
by its neighbours (Lemma 15.38, (iii)).

* `concatGen_assoc_apply`: the product over `𝒩` is associative.
* `lastProd`, `firstProd`: the multiplication of the last and of the first letter by an element of `𝒩 ⊗ A`.
* `gluing_normal`: `Θ (x ⊗ ε(z₁ ⊗ z₂) ⊗ x') = R ε(R x · l(p) z₁ ⊗ r(p) z₂ · R x')`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {X Y Z : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The entries of the right action** through a carrier: the coefficient of `c` in `e_{n'} · back(η)`. -/
theorem adjRight_apply_backGen (Q : F.Carrier Y) (η : F.Tup sort → ℂ) (c : F.Tup sort) (y : Y) (n' : F.Tup sort)
    (y' : Y) :
    adjRight F sort Q η (c, y) (n', y') = F.frameProd sort (Pi.single n' 1) (backGen (sort := sort) Q y y' η) c := by
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, backGen, CodeFamily.frameProd,
    Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem frameProd_single_apply (n' : F.Tup sort) (β : F.Tup sort → ℂ) (c : F.Tup sort) :
    F.frameProd sort (Pi.single n' 1) β c = ∑ y, F.frameMul sort c (n', y) * β y := by
  simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The right action on a vector**, letter by letter: `(r(η) v)(c, y) = ∑_{y'} (v(·, y') · back(η))(c)`. -/
theorem adjRight_mulVec_apply (Q : F.Carrier Y) (η : F.Tup sort → ℂ) (v : F.Tup sort × Y → ℂ) (c : F.Tup sort)
    (y : Y) :
    (adjRight F sort Q η *ᵥ v) (c, y) =
      ∑ y' : Y, F.frameProd sort (fun a => v (a, y')) (backGen (sort := sort) Q y y' η) c := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, adjRight_apply_backGen, frameProd_single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp only [CodeFamily.frameProd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n' _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem adjRight_finsum {ι : Type} [Fintype ι] (P : F.Carrier X) (η : ι → F.Tup sort → ℂ) :
    adjRight F sort P (∑ i, η i) = ∑ i, adjRight F sort P (η i) := by
  have hr := isRightActionOf_adjRight (sort := sort) P
  rw [hr.expand]
  simp only [Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr.expand (η i)]

/-- **The right action through `P ⊗ Q`**, on the letters of `Q`. -/
theorem adjRight_tensor_mulVec_apply (P : F.Carrier X) (Q : F.Carrier Y) (η : F.Tup sort → ℂ)
    (W : F.Tup sort × (X × Y) → ℂ) (g : F.Tup sort) (x : X) (y : Y) :
    (adjRight F sort (P.tensor Q) η *ᵥ W) (g, (x, y)) =
      ∑ y' : Y, (adjRight F sort P (backGen (sort := sort) Q y y' η) *ᵥ fun p => W (p.1, (p.2, y'))) (g, x) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, adjRight_tensorGen_apply]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

/-- **The product over `𝒩` is associative**: `ε_{P ⊗ Q}(ε_P(u ⊗ v) ⊗ w) = ε_P(u ⊗ ε_Q(v ⊗ w))`. -/
theorem concatGen_assoc_apply (P : F.Carrier X) (Q : F.Carrier Y) (u : F.Tup sort × X → ℂ)
    (v : F.Tup sort × Y → ℂ) (w : F.Tup sort × Z → ℂ) (g : F.Tup sort) (x : X) (y : Y) (z : Z) :
    (concatGen sort (P.tensor Q) (Y := Z) *ᵥ
        Evaluation.Frames.tensorVec (concatGen sort P (Y := Y) *ᵥ Evaluation.Frames.tensorVec u v) w) (g, ((x, y), z)) =
      (concatGen sort P (Y := Y × Z) *ᵥ
        Evaluation.Frames.tensorVec u (concatGen sort Q (Y := Z) *ᵥ Evaluation.Frames.tensorVec v w)) (g, (x, (y, z))) := by
  have hr := isRightActionOf_adjRight (sort := sort) P
  rw [concatGen_mulVec_tensorVec, concatGen_mulVec_tensorVec]
  have hW : (fun a => (concatGen sort Q (Y := Z) *ᵥ Evaluation.Frames.tensorVec v w) (a, (y, z))) =
      ∑ y' : Y, F.frameProd sort (fun a => v (a, y')) (backGen (sort := sort) Q y y' (fun a => w (a, z))) := by
    funext a
    rw [concatGen_mulVec_tensorVec, adjRight_mulVec_apply, Finset.sum_apply]
  have hc : ∀ y' : Y, (fun p : F.Tup sort × X =>
      (concatGen sort P (Y := Y) *ᵥ Evaluation.Frames.tensorVec u v) (p.1, (p.2, y'))) =
        adjRight F sort P (fun a => v (a, y')) *ᵥ u :=
    fun y' => funext fun p => concatGen_mulVec_tensorVec sort P u v p.1 p.2 y'
  rw [hW, adjRight_tensor_mulVec_apply, adjRight_finsum, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [hc, Matrix.mulVec_mulVec, ← hr.mul]

/-- **The concatenation is natural in the second factor**, for any map of its letters. -/
theorem concatGen_mapSecond {Y' : Type} [Fintype Y'] [DecidableEq Y'] (P : F.Carrier X) (f : Matrix Y' Y ℂ) :
    concatGen sort P (Y := Y') * ((1 : Matrix (F.Tup sort × X) (F.Tup sort × X) ℂ) ⊗ₖ
        ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f)) =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ f)) * concatGen sort P (Y := Y) := by
  rw [concatGen_eq_submatrix, concatGen_eq_submatrix]
  ext ⟨g, x, y'⟩ ⟨⟨t1, x1⟩, ⟨t2, y⟩⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, concatSplitGen_apply, genSplit,
    Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single t1, Finset.sum_eq_single x1]
  · simp only [if_true]; ring
  · intro b _ hb; rw [if_neg (fun h => hb (congrArg Prod.snd h))]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by rw [if_neg (fun h => hb (congrArg Prod.fst h))]
  · simp

theorem concatGen_mapSecond_mulVec {Y' : Type} [Fintype Y'] [DecidableEq Y'] (P : F.Carrier X)
    (f : Matrix Y' Y ℂ) (u : F.Tup sort × X → ℂ) (v : F.Tup sort × Y → ℂ) :
    concatGen sort P (Y := Y') *ᵥ Evaluation.Frames.tensorVec u (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) *ᵥ v) =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ f)) *ᵥ
        (concatGen sort P (Y := Y) *ᵥ Evaluation.Frames.tensorVec u v) := by
  rw [Matrix.mulVec_mulVec, ← concatGen_mapSecond, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec',
    Matrix.one_mulVec]

end Generic

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => shoreKindCharts M

section Products

variable (S₀ : List Bool) (b : Bool) (b' : Bool) (S₁ : List Bool)

/-- **The multiplication of the last letter of `S₀ b` by an element `z` of `𝒩 ⊗ A`**: `u · z`. -/
def lastProd (u : ListTup M k × strType q (S₀ ++ [b]) → ℂ) (z : ListTup M k × Fin q → ℂ) :
    ListTup M k × strType q (S₀ ++ [b]) → ℂ :=
  ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *ᵥ
    (concatGen (listR k) ((KK).strCarrier (S₀ ++ [b])) (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec u z)

/-- **The multiplication of the first letter of `b' S₁` by an element `z` of `𝒩 ⊗ A`**: `z · v`. -/
def firstProd (z : ListTup M k × Fin q → ℂ) (v : ListTup M k × strType q (b' :: S₁) → ℂ) :
    ListTup M k × strType q (b' :: S₁) → ℂ :=
  ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ firstMul (q := q) b' S₁) *ᵥ
    (concatGen (listR k) M.AL (Y := strType q (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec z v)

theorem lastMul_mulVec_apply (W : ListTup M k × (strType q (S₀ ++ [b]) × Fin q) → ℂ) (g : ListTup M k)
    (s : strType q (S₀ ++ [b])) :
    (((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *ᵥ W) (g, s) = W (g, (s, strLast S₀ b s)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, (s, strLast S₀ b s))]
  · simp [Matrix.kroneckerMap_apply, lastMul, strLast]
  · rintro ⟨g', s', a⟩ _ h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, lastMul, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply h; obtain ⟨e1, e2⟩ := h2; subst h1; subst e1; rw [← e2]
    all_goals simp
  · simp

theorem firstMul_mulVec_apply (W : ListTup M k × (Fin q × strType q (b' :: S₁)) → ℂ) (g : ListTup M k)
    (s : strType q (b' :: S₁)) :
    (((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ firstMul (q := q) b' S₁) *ᵥ W) (g, s) = W (g, (s.1, s)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, (s.1, s))]
  · simp [Matrix.kroneckerMap_apply, firstMul]
  · rintro ⟨g', a, s'⟩ _ h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, firstMul, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply h; obtain ⟨e1, e2⟩ := h2; subst h1; subst e1; rw [← e2]
    all_goals simp
  · simp

theorem glueD_mulVec_apply (W : ListTup M k × ((strType q (S₀ ++ [b]) × (Fin q × Fin q)) × strType q (b' :: S₁)) → ℂ)
    (g : ListTup M k) (t : strType q ((S₀ ++ [b]) ++ (b' :: S₁))) :
    (glueD M k S₀ b b' S₁ *ᵥ W) (g, t) = W (g, glueEmb S₀ b b' S₁ t) := by
  simp only [Matrix.mulVec, dotProduct, glueD_apply]
  rw [Finset.sum_eq_single (g, glueEmb S₀ b b' S₁ t)]
  · simp
  · intro w _ hw; simp [hw]
  · simp

theorem strConcat_mulVec_tensorVec_apply (S S' : List Bool) (a : ListTup M k × strType q S → ℂ)
    (c : ListTup M k × strType q S' → ℂ) (g : ListTup M k) (t : strType q (S ++ S')) :
    (strConcat (KK) (listR k) S S' *ᵥ Evaluation.Frames.tensorVec a c) (g, t) =
      (adjRight (OF) (listR k) ((KK).strCarrier S) (fun h => c (h, (strAppendEquiv S S' t).2)) *ᵥ a)
        (g, (strAppendEquiv S S' t).1) := by
  rw [strConcat_eq_appendRelabel, ← Matrix.mulVec_mulVec]
  have hW : concatGen (listR k) ((KK).strCarrier S) (Y := strType q S') *ᵥ Evaluation.Frames.tensorVec a c =
      fun p => (adjRight (OF) (listR k) ((KK).strCarrier S) (fun h => c (h, p.2.2)) *ᵥ a) (p.1, p.2.1) :=
    funext fun p => concatGen_mulVec_tensorVec (listR k) _ a c p.1 p.2.1 p.2.2
  rw [hW]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, appendRelabel, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single g (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    if_neg (Ne.symm hx)) (by simp)]
  simp only [if_true]
  rw [Finset.sum_eq_single (strAppendEquiv S S' t).1, Finset.sum_eq_single (strAppendEquiv S S' t).2]
  · rw [if_pos (Prod.ext rfl rfl)]
  · intro y _ hy
    rw [if_neg (fun h => hy (congrArg Prod.snd h).symm)]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg (fun h => hx (congrArg Prod.fst h).symm)]
  · simp

/-- **The contraction and the concatenations on `x ⊗ ε(z₁ ⊗ z₂) ⊗ x'`** are the concatenation of `x · z₁`
and `z₂ · x'`. -/
theorem glueD_glueConcat_normal (u : ListTup M k × strType q (S₀ ++ [b]) → ℂ) (z₁ z₂ : ListTup M k × Fin q → ℂ)
    (v : ListTup M k × strType q (b' :: S₁) → ℂ) :
    glueD M k S₀ b b' S₁ *ᵥ (glueConcat M k S₀ b b' S₁ *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (concatGen (listR k) M.AL (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) v) =
      strConcat (KK) (listR k) (S₀ ++ [b]) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProd M k S₀ b u z₁) (firstProd M k b' S₁ z₂ v) := by
  funext ⟨g, t⟩
  rw [glueD_mulVec_apply, strConcat_mulVec_tensorVec_apply]
  set s := (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) t).1
  set s' := (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) t).2
  set η : ListTup M k → ℂ := fun h => firstProd M k b' S₁ z₂ v (h, s') with hη
  have he : glueEmb S₀ b b' S₁ t = ((s, (strLast S₀ b s, s'.1)), s') := rfl
  rw [glueConcat_eq, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, he,
    concatGen_assoc_apply, concatGen_mulVec_tensorVec]
  have hin : (fun a => (concatGen (listR k) (M.AL.tensor M.AL) (Y := strType q (b' :: S₁)) *ᵥ
      Evaluation.Frames.tensorVec (concatGen (listR k) M.AL (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec z₁ z₂) v)
        (a, ((strLast S₀ b s, s'.1), s'))) =
      fun a => (adjRight (OF) (listR k) M.AL η *ᵥ z₁) (a, strLast S₀ b s) := by
    funext a
    rw [concatGen_assoc_apply, concatGen_mulVec_tensorVec]
    congr 2
    funext h
    rw [hη]
    beta_reduce
    rw [firstProd, firstMul_mulVec_apply]
  rw [hin]
  -- the right side: the right action passes the multiplication of the last letter
  have hc := adjRight_carrierHom (listR k) (((KK).strCarrier (S₀ ++ [b])).tensor M.AL) ((KK).strCarrier (S₀ ++ [b]))
    _ (lastMul_hom M b S₀) η
  have hadj := concatGen_adjRight (sort := listR k) (Pc := (KK).strCarrier (S₀ ++ [b])) (Y := Fin q) M.AL η
  have hR : adjRight (OF) (listR k) ((KK).strCarrier (S₀ ++ [b])) η *ᵥ lastProd M k S₀ b u z₁ =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *ᵥ
        (concatGen (listR k) ((KK).strCarrier (S₀ ++ [b])) (Y := Fin q) *ᵥ
          Evaluation.Frames.tensorVec u (adjRight (OF) (listR k) M.AL η *ᵥ z₁)) := by
    rw [lastProd, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjRight _ _ _ _),
      ← hadj, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  rw [hR, lastMul_mulVec_apply, concatGen_mulVec_tensorVec]

theorem lastProd_apply (u : ListTup M k × strType q (S₀ ++ [b]) → ℂ) (z : ListTup M k × Fin q → ℂ)
    (g : ListTup M k) (s : strType q (S₀ ++ [b])) :
    lastProd M k S₀ b u z (g, s) =
      (adjRight (OF) (listR k) ((KK).strCarrier (S₀ ++ [b])) (fun h => z (h, strLast S₀ b s)) *ᵥ u) (g, s) := by
  rw [lastProd, lastMul_mulVec_apply, concatGen_mulVec_tensorVec]

theorem firstProd_apply (z : ListTup M k × Fin q → ℂ) (v : ListTup M k × strType q (b' :: S₁) → ℂ)
    (g : ListTup M k) (s : strType q (b' :: S₁)) :
    firstProd M k b' S₁ z v (g, s) = (adjRight (OF) (listR k) M.AL (fun h => v (h, s)) *ᵥ z) (g, s.1) := by
  rw [firstProd, firstMul_mulVec_apply, concatGen_mulVec_tensorVec]

/-- **The right action of `𝒩` passes the multiplication of the first letter.** -/
theorem adjRight_firstProd (η : ListTup M k → ℂ) (z : ListTup M k × Fin q → ℂ)
    (v : ListTup M k × strType q (b' :: S₁) → ℂ) :
    adjRight (OF) (listR k) ((KK).strCarrier (b' :: S₁)) η *ᵥ firstProd M k b' S₁ z v =
      firstProd M k b' S₁ z (adjRight (OF) (listR k) ((KK).strCarrier (b' :: S₁)) η *ᵥ v) := by
  have hc := adjRight_carrierHom (listR k) (M.AL.tensor ((KK).strCarrier (b' :: S₁))) ((KK).strCarrier (b' :: S₁))
    _ (firstMul_hom M b' S₁) η
  have hadj := concatGen_adjRight (sort := listR k) (Pc := M.AL) (Y := strType q (b' :: S₁)) ((KK).strCarrier (b' :: S₁)) η
  rw [firstProd, firstProd, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjRight _ _ _ _),
    ← hadj, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]

/-- **The left action of `𝒩` passes the multiplication of the last letter.** -/
theorem adjLeft_lastProd (η : ListTup M k → ℂ) (u : ListTup M k × strType q (S₀ ++ [b]) → ℂ)
    (z : ListTup M k × Fin q → ℂ) :
    adjLeft (OF) (listR k) η *ᵥ lastProd M k S₀ b u z = lastProd M k S₀ b (adjLeft (OF) (listR k) η *ᵥ u) z := by
  have hl := concatGen_adjLeft (sort := listR k) (Pc := (KK).strCarrier (S₀ ++ [b])) (Y := Fin q) η
  have hk : adjLeft (Y := strType q (S₀ ++ [b])) (OF) (listR k) η *
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *
        adjLeft (Y := strType q (S₀ ++ [b]) × Fin q) (OF) (listR k) η := by
    rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [lastProd, lastProd, Matrix.mulVec_mulVec, hk, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjLeft _ _ _),
    ← hl, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]

end Products

section Moves

theorem strLast_cons (a : Bool) (S₀ : List Bool) (b : Bool) (t : strType q ((a :: S₀) ++ [b])) :
    strLast (a :: S₀) b t = strLast S₀ b (strAppendEquiv [a] (S₀ ++ [b]) t).2 := rfl

/-- **The multiplication of the last letter passes a concatenation in front.** -/
theorem lastProd_strConcat (a : Bool) (S₀ : List Bool) (b : Bool) (A : ListTup M k × strType q [a] → ℂ)
    (B : ListTup M k × strType q (S₀ ++ [b]) → ℂ) (z : ListTup M k × Fin q → ℂ) :
    lastProd M k (a :: S₀) b (strConcat (KK) (listR k) [a] (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B) z =
      strConcat (KK) (listR k) [a] (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec A (lastProd M k S₀ b B z) := by
  funext ⟨g, t⟩
  rw [lastProd_apply]
  set η : ListTup M k → ℂ := fun h => z (h, strLast (a :: S₀) b t)
  have h := strConcat_adjRight (K := KK) (sort := listR k) [a] (S₀ ++ [b]) η
  show (adjRight (OF) (listR k) ((KK).strCarrier ([a] ++ (S₀ ++ [b]))) η *ᵥ
    (strConcat (KK) (listR k) [a] (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B)) (g, t) = _
  rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
    strConcat_mulVec_tensorVec_apply, strConcat_mulVec_tensorVec_apply]
  congr 2
  funext h'
  rw [lastProd_apply]
  rfl

/-- **The multiplication of the first letter passes a concatenation behind.** -/
theorem firstProd_strConcat (c : Bool) (L S' : List Bool) (z : ListTup M k × Fin q → ℂ)
    (A : ListTup M k × strType q (c :: L) → ℂ) (B : ListTup M k × strType q S' → ℂ) :
    firstProd M k c (L ++ S') z (strConcat (KK) (listR k) (c :: L) S' *ᵥ Evaluation.Frames.tensorVec A B) =
      strConcat (KK) (listR k) (c :: L) S' *ᵥ Evaluation.Frames.tensorVec (firstProd M k c L z A) B := by
  funext ⟨g, t⟩
  rw [firstProd_apply, strConcat_mulVec_tensorVec_apply, adjRight_firstProd, firstProd_apply]
  have e : ∀ h, (strConcat (KK) (listR k) (c :: L) S' *ᵥ Evaluation.Frames.tensorVec A B) (h, t) =
      (adjRight (OF) (listR k) ((KK).strCarrier (c :: L)) (fun h' => B (h', (strAppendEquiv (c :: L) S' t).2)) *ᵥ A)
        (h, (strAppendEquiv (c :: L) S' t).1) := fun h => strConcat_mulVec_tensorVec_apply M k _ _ A B h t
  simp only [e]
  rfl

theorem firstMul_kron_mulVec_apply (c : Bool) (L : List Bool)
    (W : ListTup M k × ((Fin q × strType q (c :: L)) × Fin q) → ℂ) (g : ListTup M k) (s : strType q (c :: L))
    (a : Fin q) :
    (((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ (firstMul (q := q) c L ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *ᵥ W)
      (g, (s, a)) = W (g, ((s.1, s), a)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, ((s.1, s), a))]
  · simp [Matrix.kroneckerMap_apply, firstMul]
  · rintro ⟨g', ⟨a', s'⟩, a''⟩ _ h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, firstMul, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · exfalso; apply h; obtain ⟨e1, e2⟩ := h2; subst h1; subst e1; subst h3; rw [← e2]
    all_goals simp
  · simp

theorem lastMul_kron_mulVec_apply (S₀ : List Bool) (b : Bool)
    (W : ListTup M k × (Fin q × (strType q (S₀ ++ [b]) × Fin q)) → ℂ) (g : ListTup M k) (a : Fin q)
    (s : strType q (S₀ ++ [b])) :
    (((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ lastMul (q := q) S₀ b)) *ᵥ W)
      (g, (a, s)) = W (g, (a, (s, strLast S₀ b s))) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, (a, (s, strLast S₀ b s)))]
  · simp [Matrix.kroneckerMap_apply, lastMul, strLast]
  · rintro ⟨g', a', s', a''⟩ _ h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, lastMul, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · exfalso; apply h; obtain ⟨e1, e2⟩ := h3; subst h1; subst h2; subst e1; rw [← e2]
    all_goals simp
  · simp

/-- **The multiplications of the first and of the last letter commute.** -/
theorem lastProd_firstProd (c : Bool) (S₀ : List Bool) (b : Bool) (z z' : ListTup M k × Fin q → ℂ)
    (x : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ) :
    lastProd M k (c :: S₀) b (firstProd M k c (S₀ ++ [b]) z x) z' =
      firstProd M k c (S₀ ++ [b]) z (lastProd M k (c :: S₀) b x z') := by
  funext ⟨g, s⟩
  have hHom : Carrier.Hom (M.AL.tensor ((KK).strCarrier ((c :: S₀) ++ [b]))) ((KK).strCarrier ((c :: S₀) ++ [b]))
      (firstMul (q := q) c (S₀ ++ [b])) := firstMul_hom M c (S₀ ++ [b])
  rw [lastProd, lastMul_mulVec_apply, firstProd, concatGen_hom_left_mulVec (listR k) _ hHom,
    firstMul_kron_mulVec_apply, concatGen_assoc_apply, firstProd, lastProd, firstMul_mulVec_apply,
    concatGen_mapSecond_mulVec, lastMul_kron_mulVec_apply]

/-- **The multiplications of the only letter from both sides commute.** -/
theorem lastProd_firstProd_one (b : Bool) (z z' : ListTup M k × Fin q → ℂ)
    (x : ListTup M k × strType q [b] → ℂ) :
    lastProd M k [] b (firstProd M k b [] z x) z' = firstProd M k b [] z (lastProd M k [] b x z') := by
  funext ⟨g, s⟩
  have hHom : Carrier.Hom (M.AL.tensor ((KK).strCarrier ([] ++ [b]))) ((KK).strCarrier ([] ++ [b]))
      (firstMul (q := q) b []) := firstMul_hom M b []
  rw [lastProd, lastMul_mulVec_apply, firstProd, concatGen_hom_left_mulVec (listR k) _ hHom,
    firstMul_kron_mulVec_apply, concatGen_assoc_apply, firstProd, lastProd, firstMul_mulVec_apply,
    concatGen_mapSecond_mulVec, lastMul_kron_mulVec_apply]

end Moves

section Normal

variable (r : Fin k)

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

/-- **The cut of a concatenation of strings**: `R_{S S'} ε(A ⊗ B) = ε(l(p) A ⊗ r(p) B)`. -/
theorem returning_strConcat_mulVec (S S' : List Bool) (A : ListTup M k × strType q S → ℂ)
    (B : ListTup M k × strType q S' → ℂ) :
    returning (KK) (listR k) pR (S ++ S') *ᵥ (strConcat (KK) (listR k) S S' *ᵥ Evaluation.Frames.tensorVec A B) =
      strConcat (KK) (listR k) S S' *ᵥ Evaluation.Frames.tensorVec (adjLeft (OF) (listR k) pR *ᵥ A)
        (adjRight (OF) (listR k) ((KK).strCarrier S') pR *ᵥ B) := by
  have hL := strConcat_adjLeft (K := KK) (sort := listR k) S S' pR
  have hR := strConcat_adjRight (K := KK) (sort := listR k) S S' pR
  have hT : returning (KK) (listR k) pR (S ++ S') =
      adjLeft (OF) (listR k) pR * adjRight (OF) (listR k) ((KK).strCarrier (S ++ S')) pR := rfl
  rw [hT, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjRight _ _ _ _), ← hR, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.mulVec_mulVec, ← hL, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]

/-- **The cut of the transfer wire on `ε(z₁ ⊗ z₂)`**: `l(p) r(p) ε(z₁ ⊗ z₂) = ε(l(p) z₁ ⊗ r(p) z₂)`. -/
theorem transferProj_concat_mulVec (z₁ z₂ : ListTup M k × Fin q → ℂ) :
    transferProj M k r *ᵥ (concatGen (listR k) M.AL (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec z₁ z₂) =
      concatGen (listR k) M.AL (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec (adjLeft (OF) (listR k) pR *ᵥ z₁)
        (adjRight (OF) (listR k) M.AL pR *ᵥ z₂) := by
  have hL := concatGen_adjLeft (sort := listR k) (Pc := M.AL) (Y := Fin q) pR
  have hR := concatGen_adjRight (sort := listR k) (Pc := M.AL) (Y := Fin q) M.AL pR
  have hT : transferProj M k r = adjLeft (OF) (listR k) pR * adjRight (OF) (listR k) (M.AL.tensor M.AL) pR := rfl
  rw [hT, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjRight _ _ _ _), ← hR, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.mulVec_mulVec, ← hL, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]

variable (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- **The gluing map on `x ⊗ ε(z₁ ⊗ z₂) ⊗ x'`**: `Θ = R ε(R x · l(p) z₁ ⊗ r(p) z₂ · R x')`. -/
theorem gluing_normal (u : ListTup M k × strType q (S₀ ++ [b]) → ℂ) (z₁ z₂ : ListTup M k × Fin q → ℂ)
    (v : ListTup M k × strType q (b' :: S₁) → ℂ) :
    gluing M k r S₀ b b' S₁ *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (concatGen (listR k) M.AL (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) v =
      returning (KK) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) *ᵥ
        (strConcat (KK) (listR k) (S₀ ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
          (lastProd M k S₀ b (returning (KK) (listR k) pR (S₀ ++ [b]) *ᵥ u) (adjLeft (OF) (listR k) pR *ᵥ z₁))
          (firstProd M k b' S₁ (adjRight (OF) (listR k) M.AL pR *ᵥ z₂) (returning (KK) (listR k) pR (b' :: S₁) *ᵥ v))) := by
  rw [gluing_eq_pieces, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, glueSourceCut,
    kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec', transferProj_concat_mulVec, glueD_glueConcat_normal]

end Normal

section Assoc

variable (r : Fin k)

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass
local notation "εA" => concatGen (listR k) M.AL (Y := Fin q)
local notation "lp" => adjLeft (OF) (listR k) pR

theorem adjLeft_strConcat_mulVec (S S' : List Bool) (A : ListTup M k × strType q S → ℂ)
    (B : ListTup M k × strType q S' → ℂ) :
    lp *ᵥ (strConcat (KK) (listR k) S S' *ᵥ Evaluation.Frames.tensorVec A B) =
      strConcat (KK) (listR k) S S' *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A) B := by
  have hL := strConcat_adjLeft (K := KK) (sort := listR k) S S' pR
  rw [Matrix.mulVec_mulVec, ← hL, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]

theorem adjLeft_adjLeft_mulVec {Y : Type} [Fintype Y] [DecidableEq Y] (w : ListTup M k × Y → ℂ) :
    adjLeft (Y := Y) (OF) (listR k) pR *ᵥ (adjLeft (Y := Y) (OF) (listR k) pR *ᵥ w) =
      adjLeft (Y := Y) (OF) (listR k) pR *ᵥ w := by
  rw [Matrix.mulVec_mulVec, ← adjLeft_mul, pR_idem M k r]

theorem adjRight_adjRight_mulVec {Y : Type} [Fintype Y] [DecidableEq Y] (P : (OF).Carrier Y)
    (w : ListTup M k × Y → ℂ) :
    adjRight (OF) (listR k) P pR *ᵥ (adjRight (OF) (listR k) P pR *ᵥ w) = adjRight (OF) (listR k) P pR *ᵥ w := by
  rw [Matrix.mulVec_mulVec, ← adjRight_mul, pR_idem M k r]

theorem returning_returning_mulVec (T : List Bool) (w : ListTup M k × strType q T → ℂ) :
    returning (KK) (listR k) pR T *ᵥ (returning (KK) (listR k) pR T *ᵥ w) = returning (KK) (listR k) pR T *ᵥ w := by
  rw [Matrix.mulVec_mulVec, returning_idem _ _ _ _ (pR_idem M k r)]

/-- **Associativity of the gluing maps** on `u ⊗ ε(z₁ ⊗ z₂) ⊗ x ⊗ ε(z₁' ⊗ z₂') ⊗ y`, for `S'' = c S₀ b`. -/
theorem gluing_assoc_cons (a c b b' : Bool) (S₀ S₁ : List Bool) (u : ListTup M k × strType q [a] → ℂ)
    (z₁ z₂ z₁' z₂' : ListTup M k × Fin q → ℂ) (x : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ)
    (y : ListTup M k × strType q (b' :: S₁) → ℂ) :
    gluing M k r (a :: c :: S₀) b b' S₁ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec
        (gluingCons M k r a c (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec
          (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) x)
        (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      gluingCons M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂))
        (gluing M k r (c :: S₀) b b' S₁ *ᵥ Evaluation.Frames.tensorVec
          (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y) := by
  -- notation for the strings
  set rA := adjRight (OF) (listR k) M.AL pR
  set U := lastProd M k [] a (returning (KK) (listR k) pR [a] *ᵥ u) (lp *ᵥ z₁)
  set Rx := returning (KK) (listR k) pR ((c :: S₀) ++ [b]) *ᵥ x
  set Yv := firstProd M k b' S₁ (rA *ᵥ z₂') (returning (KK) (listR k) pR (b' :: S₁) *ᵥ y)
  -- the inner gluing on the left
  have h3 : gluingCons M k r a c (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) x =
      returning (KK) (listR k) pR ([a] ++ ((c :: S₀) ++ [b])) *ᵥ (strConcat (KK) (listR k) [a] ((c :: S₀) ++ [b]) *ᵥ
        Evaluation.Frames.tensorVec U (firstProd M k c (S₀ ++ [b]) (rA *ᵥ z₂) Rx)) :=
    gluing_normal M k r [] a c (S₀ ++ [b]) u z₁ z₂ x
  have hL : ∀ W : ListTup M k × strType q ([a] ++ ((c :: S₀) ++ [b])) → ℂ,
      gluing M k r (a :: c :: S₀) b b' S₁ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec W
        (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      returning (KK) (listR k) pR (([a] ++ ((c :: S₀) ++ [b])) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listR k) ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProd M k (a :: c :: S₀) b (returning (KK) (listR k) pR ([a] ++ ((c :: S₀) ++ [b])) *ᵥ W)
          (lp *ᵥ z₁')) Yv) :=
    fun W => gluing_normal M k r (a :: c :: S₀) b b' S₁ W z₁' z₂' y
  have h2 : gluing M k r (c :: S₀) b b' S₁ *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      returning (KK) (listR k) pR (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listR k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProd M k (c :: S₀) b Rx (lp *ᵥ z₁')) Yv) :=
    gluing_normal M k r (c :: S₀) b b' S₁ x z₁' z₂' y
  have h1 : ∀ w : ListTup M k × strType q (((c :: S₀) ++ [b]) ++ (b' :: S₁)) → ℂ,
      gluingCons M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) w =
      returning (KK) (listR k) pR (([a] ++ ((c :: S₀) ++ [b])) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listR k) [a] (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ
        Evaluation.Frames.tensorVec U (firstProd M k c ((S₀ ++ [b]) ++ (b' :: S₁)) (rA *ᵥ z₂)
          (returning (KK) (listR k) pR (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ w))) :=
    fun w => gluing_normal M k r [] a c ((S₀ ++ [b]) ++ (b' :: S₁)) u z₁ z₂ w
  -- the moves
  have q3a : ∀ (A : ListTup M k × strType q [a] → ℂ) (B : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ),
      returning (KK) (listR k) pR ([a] ++ ((c :: S₀) ++ [b])) *ᵥ (strConcat (KK) (listR k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listR k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listR k) ((KK).strCarrier ((c :: S₀) ++ [b])) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVec M k r [a] ((c :: S₀) ++ [b]) A B
  have q3b : ∀ (A : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ) (B : ListTup M k × strType q (b' :: S₁) → ℂ),
      returning (KK) (listR k) pR (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listR k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listR k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listR k) ((KK).strCarrier (b' :: S₁)) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVec M k r ((c :: S₀) ++ [b]) (b' :: S₁) A B
  have q3c : ∀ (A : ListTup M k × strType q ([a] ++ ((c :: S₀) ++ [b])) → ℂ) (B : ListTup M k × strType q (b' :: S₁) → ℂ),
      returning (KK) (listR k) pR (([a] ++ ((c :: S₀) ++ [b])) ++ (b' :: S₁)) *ᵥ
          (strConcat (KK) (listR k) ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listR k) ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listR k) ((KK).strCarrier (b' :: S₁)) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVec M k r ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) A B
  have q1 : ∀ (A : ListTup M k × strType q [a] → ℂ) (B : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ) (z : ListTup M k × Fin q → ℂ),
      lastProd M k (a :: c :: S₀) b (strConcat (KK) (listR k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B) z =
        strConcat (KK) (listR k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec A (lastProd M k (c :: S₀) b B z) :=
    fun A B z => lastProd_strConcat M k a (c :: S₀) b A B z
  have q2 : ∀ (z : ListTup M k × Fin q → ℂ) (A : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ) (B : ListTup M k × strType q (b' :: S₁) → ℂ),
      firstProd M k c ((S₀ ++ [b]) ++ (b' :: S₁)) z (strConcat (KK) (listR k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listR k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (firstProd M k c (S₀ ++ [b]) z A) B :=
    fun z A B => firstProd_strConcat M k c (S₀ ++ [b]) (b' :: S₁) z A B
  have q4 : ∀ (A : ListTup M k × strType q [a] → ℂ) (B : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ)
      (C : ListTup M k × strType q (b' :: S₁) → ℂ),
      strConcat (KK) (listR k) [a] (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec A
          (strConcat (KK) (listR k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec B C) =
        strConcat (KK) (listR k) ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
          (strConcat (KK) (listR k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B) C :=
    fun A B C => strConcat_assoc_mulVec (KK) (listR k) [a] ((c :: S₀) ++ [b]) (b' :: S₁) ([a] ++ (((c :: S₀) ++ [b]) ++ (b' :: S₁))) rfl rfl A B C
  have q5 : ∀ (z z' : ListTup M k × Fin q → ℂ) (w : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ),
      lastProd M k (c :: S₀) b (firstProd M k c (S₀ ++ [b]) z w) z' =
        firstProd M k c (S₀ ++ [b]) z (lastProd M k (c :: S₀) b w z') :=
    fun z z' w => lastProd_firstProd M k c S₀ b z z' w
  have q6 : ∀ (z : ListTup M k × Fin q → ℂ) (w : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ),
      adjRight (OF) (listR k) ((KK).strCarrier ((c :: S₀) ++ [b])) pR *ᵥ firstProd M k c (S₀ ++ [b]) z w =
        firstProd M k c (S₀ ++ [b]) z (adjRight (OF) (listR k) ((KK).strCarrier ((c :: S₀) ++ [b])) pR *ᵥ w) :=
    fun z w => adjRight_firstProd M k c (S₀ ++ [b]) pR z w
  have q7 : ∀ (w : ListTup M k × strType q ((c :: S₀) ++ [b]) → ℂ) (z : ListTup M k × Fin q → ℂ),
      lp *ᵥ lastProd M k (c :: S₀) b w z = lastProd M k (c :: S₀) b (lp *ᵥ w) z :=
    fun w z => adjLeft_lastProd M k (c :: S₀) b pR w z
  have hrx : adjRight (OF) (listR k) ((KK).strCarrier ((c :: S₀) ++ [b])) pR *ᵥ Rx = Rx := by
    rw [Matrix.mulVec_mulVec, adjRight_returning]
  have hlx : lp *ᵥ Rx = Rx := by
    rw [Matrix.mulVec_mulVec, adjLeft_returning]
  rw [h3, hL, returning_returning_mulVec, q3a, q1, q3c, adjLeft_strConcat_mulVec, adjLeft_adjLeft_mulVec, q6, hrx,
    h2, h1, returning_returning_mulVec, q3b, q2, q4, q3c, adjLeft_strConcat_mulVec, adjRight_adjRight_mulVec, q7,
    hlx, q5]

/-- **Associativity of the gluing maps** on `u ⊗ ε(z₁ ⊗ z₂) ⊗ x ⊗ ε(z₁' ⊗ z₂') ⊗ y`, for `S'' = b`. -/
theorem gluing_assoc_one (a b b' : Bool) (S₁ : List Bool) (u : ListTup M k × strType q [a] → ℂ)
    (z₁ z₂ z₁' z₂' : ListTup M k × Fin q → ℂ) (x : ListTup M k × strType q [b] → ℂ)
    (y : ListTup M k × strType q (b' :: S₁) → ℂ) :
    gluing M k r [a] b b' S₁ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec
        (gluingCons M k r a b [] *ᵥ Evaluation.Frames.tensorVec
          (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) x)
        (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      gluingCons M k r a b (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂))
        (gluingCons M k r b b' S₁ *ᵥ Evaluation.Frames.tensorVec
          (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y) := by
  -- notation for the strings
  set rA := adjRight (OF) (listR k) M.AL pR
  set U := lastProd M k [] a (returning (KK) (listR k) pR [a] *ᵥ u) (lp *ᵥ z₁)
  set Rx := returning (KK) (listR k) pR [b] *ᵥ x
  set Yv := firstProd M k b' S₁ (rA *ᵥ z₂') (returning (KK) (listR k) pR (b' :: S₁) *ᵥ y)
  -- the inner gluing on the left
  have h3 : gluingCons M k r a b [] *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) x =
      returning (KK) (listR k) pR ([a] ++ [b]) *ᵥ (strConcat (KK) (listR k) [a] [b] *ᵥ
        Evaluation.Frames.tensorVec U (firstProd M k b [] (rA *ᵥ z₂) Rx)) :=
    gluing_normal M k r [] a b [] u z₁ z₂ x
  have hL : ∀ W : ListTup M k × strType q ([a] ++ [b]) → ℂ,
      gluing M k r [a] b b' S₁ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec W
        (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      returning (KK) (listR k) pR (([a] ++ [b]) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listR k) ([a] ++ [b]) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProd M k [a] b (returning (KK) (listR k) pR ([a] ++ [b]) *ᵥ W)
          (lp *ᵥ z₁')) Yv) :=
    fun W => gluing_normal M k r [a] b b' S₁ W z₁' z₂' y
  have h2 : gluingCons M k r b b' S₁ *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      returning (KK) (listR k) pR ([b] ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listR k) [b] (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProd M k [] b Rx (lp *ᵥ z₁')) Yv) :=
    gluing_normal M k r [] b b' S₁ x z₁' z₂' y
  have h1 : ∀ w : ListTup M k × strType q ([b] ++ (b' :: S₁)) → ℂ,
      gluingCons M k r a b (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) w =
      returning (KK) (listR k) pR (([a] ++ [b]) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listR k) [a] ([b] ++ (b' :: S₁)) *ᵥ
        Evaluation.Frames.tensorVec U (firstProd M k b (b' :: S₁) (rA *ᵥ z₂)
          (returning (KK) (listR k) pR ([b] ++ (b' :: S₁)) *ᵥ w))) :=
    fun w => gluing_normal M k r [] a b (b' :: S₁) u z₁ z₂ w
  -- the moves
  have q3a : ∀ (A : ListTup M k × strType q [a] → ℂ) (B : ListTup M k × strType q [b] → ℂ),
      returning (KK) (listR k) pR ([a] ++ [b]) *ᵥ (strConcat (KK) (listR k) [a] [b] *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listR k) [a] [b] *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listR k) ((KK).strCarrier [b]) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVec M k r [a] [b] A B
  have q3b : ∀ (A : ListTup M k × strType q [b] → ℂ) (B : ListTup M k × strType q (b' :: S₁) → ℂ),
      returning (KK) (listR k) pR ([b] ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listR k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listR k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listR k) ((KK).strCarrier (b' :: S₁)) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVec M k r [b] (b' :: S₁) A B
  have q3c : ∀ (A : ListTup M k × strType q ([a] ++ [b]) → ℂ) (B : ListTup M k × strType q (b' :: S₁) → ℂ),
      returning (KK) (listR k) pR (([a] ++ [b]) ++ (b' :: S₁)) *ᵥ
          (strConcat (KK) (listR k) ([a] ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listR k) ([a] ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listR k) ((KK).strCarrier (b' :: S₁)) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVec M k r ([a] ++ [b]) (b' :: S₁) A B
  have q1 : ∀ (A : ListTup M k × strType q [a] → ℂ) (B : ListTup M k × strType q [b] → ℂ) (z : ListTup M k × Fin q → ℂ),
      lastProd M k [a] b (strConcat (KK) (listR k) [a] [b] *ᵥ Evaluation.Frames.tensorVec A B) z =
        strConcat (KK) (listR k) [a] [b] *ᵥ Evaluation.Frames.tensorVec A (lastProd M k [] b B z) :=
    fun A B z => lastProd_strConcat M k a [] b A B z
  have q2 : ∀ (z : ListTup M k × Fin q → ℂ) (A : ListTup M k × strType q [b] → ℂ) (B : ListTup M k × strType q (b' :: S₁) → ℂ),
      firstProd M k b (b' :: S₁) z (strConcat (KK) (listR k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listR k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (firstProd M k b [] z A) B :=
    fun z A B => firstProd_strConcat M k b [] (b' :: S₁) z A B
  have q4 : ∀ (A : ListTup M k × strType q [a] → ℂ) (B : ListTup M k × strType q [b] → ℂ)
      (C : ListTup M k × strType q (b' :: S₁) → ℂ),
      strConcat (KK) (listR k) [a] ([b] ++ (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec A
          (strConcat (KK) (listR k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec B C) =
        strConcat (KK) (listR k) ([a] ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
          (strConcat (KK) (listR k) [a] [b] *ᵥ Evaluation.Frames.tensorVec A B) C :=
    fun A B C => strConcat_assoc_mulVec (KK) (listR k) [a] [b] (b' :: S₁) ([a] ++ ([b] ++ (b' :: S₁))) rfl rfl A B C
  have q5 : ∀ (z z' : ListTup M k × Fin q → ℂ) (w : ListTup M k × strType q [b] → ℂ),
      lastProd M k [] b (firstProd M k b [] z w) z' =
        firstProd M k b [] z (lastProd M k [] b w z') :=
    fun z z' w => lastProd_firstProd_one M k b z z' w
  have q6 : ∀ (z : ListTup M k × Fin q → ℂ) (w : ListTup M k × strType q [b] → ℂ),
      adjRight (OF) (listR k) ((KK).strCarrier [b]) pR *ᵥ firstProd M k b [] z w =
        firstProd M k b [] z (adjRight (OF) (listR k) ((KK).strCarrier [b]) pR *ᵥ w) :=
    fun z w => adjRight_firstProd M k b [] pR z w
  have q7 : ∀ (w : ListTup M k × strType q [b] → ℂ) (z : ListTup M k × Fin q → ℂ),
      lp *ᵥ lastProd M k [] b w z = lastProd M k [] b (lp *ᵥ w) z :=
    fun w z => adjLeft_lastProd M k [] b pR w z
  have hrx : adjRight (OF) (listR k) ((KK).strCarrier [b]) pR *ᵥ Rx = Rx := by
    rw [Matrix.mulVec_mulVec, adjRight_returning]
  have hlx : lp *ᵥ Rx = Rx := by
    rw [Matrix.mulVec_mulVec, adjLeft_returning]
  rw [h3, hL, returning_returning_mulVec, q3a, q1, q3c, adjLeft_strConcat_mulVec, adjLeft_adjLeft_mulVec, q6, hrx,
    h2, h1, returning_returning_mulVec, q3b, q2, q4, q3c, adjLeft_strConcat_mulVec, adjRight_adjRight_mulVec, q7,
    hlx, q5]

end Assoc

end Corner

end SymPlGH.Paper.Section15Steps
