module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueAssoc
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnTransferInsert
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnContract
/-!
# Section 15.11, Lemma 15.38 (7g (iii)) on the other side: the gluing maps are associative

The two sides exchanged (Lemma 15.39): for mirror strings and the lists `listL k`, the gluing map `Θ_{S,S'}` is, on
`x ⊗ (z₁ ⊗_𝒩 z₂) ⊗ x'`, the concatenation of `x · z₁` and `z₂ · x'` cut by the place `p = γ_𝔩(e_{rsup})`. Hence
`Θ_{a S'', S'} (Θ_{a, S''} ⊗ 1 ⊗ 1) = Θ_{a, S'' S'} (1 ⊗ 1 ⊗ Θ_{S'', S'})`, both sides multiplying each letter by
its neighbours.

* `lastProdColumn`, `firstProdColumn`: the multiplication of the last and of the first letter by an element of
  `𝒩 ⊗ A'`;
* `gluing_normalColumn`: `Θ (x ⊗ ε(z₁ ⊗ z₂) ⊗ x') = R ε(R x · l(p) z₁ ⊗ r(p) z₂ · R x')`;
* `gluing_assoc_consColumn`, `gluing_assoc_oneColumn`: the associativity.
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

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M

section Products

variable (S₀ : List Bool) (b : Bool) (b' : Bool) (S₁ : List Bool)

/-- **The multiplication of the last letter of `S₀ b` by an element `z` of `𝒩 ⊗ A`**: `u · z`. -/
def lastProdColumn (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ) (z : ListTupC M k × Fin q → ℂ) :
    ListTupC M k × strType q (S₀ ++ [b]) → ℂ :=
  ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *ᵥ
    (concatGen (listL k) ((KK).strCarrier (S₀ ++ [b])) (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec u z)

/-- **The multiplication of the first letter of `b' S₁` by an element `z` of `𝒩 ⊗ A`**: `z · v`. -/
def firstProdColumn (z : ListTupC M k × Fin q → ℂ) (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    ListTupC M k × strType q (b' :: S₁) → ℂ :=
  ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ firstMul (q := q) b' S₁) *ᵥ
    (concatGen (listL k) M.AR (Y := strType q (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec z v)

theorem lastMul_mulVec_applyColumn (W : ListTupC M k × (strType q (S₀ ++ [b]) × Fin q) → ℂ) (g : ListTupC M k)
    (s : strType q (S₀ ++ [b])) :
    (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *ᵥ W) (g, s) = W (g, (s, strLast S₀ b s)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, (s, strLast S₀ b s))]
  · simp [Matrix.kroneckerMap_apply, lastMul, strLast]
  · rintro ⟨g', s', a⟩ _ h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, lastMul, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply h; obtain ⟨e1, e2⟩ := h2; subst h1; subst e1; rw [← e2]
    all_goals simp
  · simp

theorem firstMul_mulVec_applyColumn (W : ListTupC M k × (Fin q × strType q (b' :: S₁)) → ℂ) (g : ListTupC M k)
    (s : strType q (b' :: S₁)) :
    (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ firstMul (q := q) b' S₁) *ᵥ W) (g, s) = W (g, (s.1, s)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, (s.1, s))]
  · simp [Matrix.kroneckerMap_apply, firstMul]
  · rintro ⟨g', a, s'⟩ _ h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, firstMul, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply h; obtain ⟨e1, e2⟩ := h2; subst h1; subst e1; rw [← e2]
    all_goals simp
  · simp

theorem glueD_mulVec_applyColumn (W : ListTupC M k × ((strType q (S₀ ++ [b]) × (Fin q × Fin q)) × strType q (b' :: S₁)) → ℂ)
    (g : ListTupC M k) (t : strType q ((S₀ ++ [b]) ++ (b' :: S₁))) :
    (glueDColumn M k S₀ b b' S₁ *ᵥ W) (g, t) = W (g, glueEmbColumn S₀ b b' S₁ t) := by
  simp only [Matrix.mulVec, dotProduct, glueD_applyColumn]
  rw [Finset.sum_eq_single (g, glueEmbColumn S₀ b b' S₁ t)]
  · simp
  · intro w _ hw; simp [hw]
  · simp

theorem strConcat_mulVec_tensorVec_applyColumn (S S' : List Bool) (a : ListTupC M k × strType q S → ℂ)
    (c : ListTupC M k × strType q S' → ℂ) (g : ListTupC M k) (t : strType q (S ++ S')) :
    (strConcat (KK) (listL k) S S' *ᵥ Evaluation.Frames.tensorVec a c) (g, t) =
      (adjRight (OF) (listL k) ((KK).strCarrier S) (fun h => c (h, (strAppendEquiv S S' t).2)) *ᵥ a)
        (g, (strAppendEquiv S S' t).1) := by
  rw [strConcat_eq_appendRelabel, ← Matrix.mulVec_mulVec]
  have hW : concatGen (listL k) ((KK).strCarrier S) (Y := strType q S') *ᵥ Evaluation.Frames.tensorVec a c =
      fun p => (adjRight (OF) (listL k) ((KK).strCarrier S) (fun h => c (h, p.2.2)) *ᵥ a) (p.1, p.2.1) :=
    funext fun p => concatGen_mulVec_tensorVec (listL k) _ a c p.1 p.2.1 p.2.2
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
theorem glueD_glueConcat_normalColumn (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ) (z₁ z₂ : ListTupC M k × Fin q → ℂ)
    (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    glueDColumn M k S₀ b b' S₁ *ᵥ (glueConcatColumn M k S₀ b b' S₁ *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (concatGen (listL k) M.AR (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) v) =
      strConcat (KK) (listL k) (S₀ ++ [b]) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProdColumn M k S₀ b u z₁) (firstProdColumn M k b' S₁ z₂ v) := by
  funext ⟨g, t⟩
  rw [glueD_mulVec_applyColumn, strConcat_mulVec_tensorVec_applyColumn]
  set s := (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) t).1
  set s' := (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) t).2
  set η : ListTupC M k → ℂ := fun h => firstProdColumn M k b' S₁ z₂ v (h, s') with hη
  have he : glueEmbColumn S₀ b b' S₁ t = ((s, (strLast S₀ b s, s'.1)), s') := rfl
  rw [glueConcat_eqColumn, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, he,
    concatGen_assoc_apply, concatGen_mulVec_tensorVec]
  have hin : (fun a => (concatGen (listL k) (M.AR.tensor M.AR) (Y := strType q (b' :: S₁)) *ᵥ
      Evaluation.Frames.tensorVec (concatGen (listL k) M.AR (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec z₁ z₂) v)
        (a, ((strLast S₀ b s, s'.1), s'))) =
      fun a => (adjRight (OF) (listL k) M.AR η *ᵥ z₁) (a, strLast S₀ b s) := by
    funext a
    rw [concatGen_assoc_apply, concatGen_mulVec_tensorVec]
    congr 2
    funext h
    rw [hη]
    beta_reduce
    rw [firstProdColumn, firstMul_mulVec_applyColumn]
  rw [hin]
  -- the right side: the right action passes the multiplication of the last letter
  have hc := adjRight_carrierHom (listL k) (((KK).strCarrier (S₀ ++ [b])).tensor M.AR) ((KK).strCarrier (S₀ ++ [b]))
    _ (lastMul_homColumn M b S₀) η
  have hadj := concatGen_adjRight (sort := listL k) (Pc := (KK).strCarrier (S₀ ++ [b])) (Y := Fin q) M.AR η
  have hR : adjRight (OF) (listL k) ((KK).strCarrier (S₀ ++ [b])) η *ᵥ lastProdColumn M k S₀ b u z₁ =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *ᵥ
        (concatGen (listL k) ((KK).strCarrier (S₀ ++ [b])) (Y := Fin q) *ᵥ
          Evaluation.Frames.tensorVec u (adjRight (OF) (listL k) M.AR η *ᵥ z₁)) := by
    rw [lastProdColumn, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjRight _ _ _ _),
      ← hadj, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  rw [hR, lastMul_mulVec_applyColumn, concatGen_mulVec_tensorVec]

theorem lastProd_applyColumn (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ) (z : ListTupC M k × Fin q → ℂ)
    (g : ListTupC M k) (s : strType q (S₀ ++ [b])) :
    lastProdColumn M k S₀ b u z (g, s) =
      (adjRight (OF) (listL k) ((KK).strCarrier (S₀ ++ [b])) (fun h => z (h, strLast S₀ b s)) *ᵥ u) (g, s) := by
  rw [lastProdColumn, lastMul_mulVec_applyColumn, concatGen_mulVec_tensorVec]

theorem firstProd_applyColumn (z : ListTupC M k × Fin q → ℂ) (v : ListTupC M k × strType q (b' :: S₁) → ℂ)
    (g : ListTupC M k) (s : strType q (b' :: S₁)) :
    firstProdColumn M k b' S₁ z v (g, s) = (adjRight (OF) (listL k) M.AR (fun h => v (h, s)) *ᵥ z) (g, s.1) := by
  rw [firstProdColumn, firstMul_mulVec_applyColumn, concatGen_mulVec_tensorVec]

/-- **The right action of `𝒩` passes the multiplication of the first letter.** -/
theorem adjRight_firstProdColumn (η : ListTupC M k → ℂ) (z : ListTupC M k × Fin q → ℂ)
    (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    adjRight (OF) (listL k) ((KK).strCarrier (b' :: S₁)) η *ᵥ firstProdColumn M k b' S₁ z v =
      firstProdColumn M k b' S₁ z (adjRight (OF) (listL k) ((KK).strCarrier (b' :: S₁)) η *ᵥ v) := by
  have hc := adjRight_carrierHom (listL k) (M.AR.tensor ((KK).strCarrier (b' :: S₁))) ((KK).strCarrier (b' :: S₁))
    _ (firstMul_homColumn M b' S₁) η
  have hadj := concatGen_adjRight (sort := listL k) (Pc := M.AR) (Y := strType q (b' :: S₁)) ((KK).strCarrier (b' :: S₁)) η
  rw [firstProdColumn, firstProdColumn, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjRight _ _ _ _),
    ← hadj, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]

/-- **The left action of `𝒩` passes the multiplication of the last letter.** -/
theorem adjLeft_lastProdColumn (η : ListTupC M k → ℂ) (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ)
    (z : ListTupC M k × Fin q → ℂ) :
    adjLeft (OF) (listL k) η *ᵥ lastProdColumn M k S₀ b u z = lastProdColumn M k S₀ b (adjLeft (OF) (listL k) η *ᵥ u) z := by
  have hl := concatGen_adjLeft (sort := listL k) (Pc := (KK).strCarrier (S₀ ++ [b])) (Y := Fin q) η
  have hk : adjLeft (Y := strType q (S₀ ++ [b])) (OF) (listL k) η *
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *
        adjLeft (Y := strType q (S₀ ++ [b]) × Fin q) (OF) (listL k) η := by
    rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [lastProdColumn, lastProdColumn, Matrix.mulVec_mulVec, hk, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjLeft _ _ _),
    ← hl, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]

end Products

section Moves

theorem strLast_consColumn (a : Bool) (S₀ : List Bool) (b : Bool) (t : strType q ((a :: S₀) ++ [b])) :
    strLast (a :: S₀) b t = strLast S₀ b (strAppendEquiv [a] (S₀ ++ [b]) t).2 := rfl

/-- **The multiplication of the last letter passes a concatenation in front.** -/
theorem lastProd_strConcatColumn (a : Bool) (S₀ : List Bool) (b : Bool) (A : ListTupC M k × strType q [a] → ℂ)
    (B : ListTupC M k × strType q (S₀ ++ [b]) → ℂ) (z : ListTupC M k × Fin q → ℂ) :
    lastProdColumn M k (a :: S₀) b (strConcat (KK) (listL k) [a] (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B) z =
      strConcat (KK) (listL k) [a] (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec A (lastProdColumn M k S₀ b B z) := by
  funext ⟨g, t⟩
  rw [lastProd_applyColumn]
  set η : ListTupC M k → ℂ := fun h => z (h, strLast (a :: S₀) b t)
  have h := strConcat_adjRight (K := KK) (sort := listL k) [a] (S₀ ++ [b]) η
  show (adjRight (OF) (listL k) ((KK).strCarrier ([a] ++ (S₀ ++ [b]))) η *ᵥ
    (strConcat (KK) (listL k) [a] (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B)) (g, t) = _
  rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
    strConcat_mulVec_tensorVec_applyColumn, strConcat_mulVec_tensorVec_applyColumn]
  congr 2
  funext h'
  rw [lastProd_applyColumn]
  rfl

/-- **The multiplication of the first letter passes a concatenation behind.** -/
theorem firstProd_strConcatColumn (c : Bool) (L S' : List Bool) (z : ListTupC M k × Fin q → ℂ)
    (A : ListTupC M k × strType q (c :: L) → ℂ) (B : ListTupC M k × strType q S' → ℂ) :
    firstProdColumn M k c (L ++ S') z (strConcat (KK) (listL k) (c :: L) S' *ᵥ Evaluation.Frames.tensorVec A B) =
      strConcat (KK) (listL k) (c :: L) S' *ᵥ Evaluation.Frames.tensorVec (firstProdColumn M k c L z A) B := by
  funext ⟨g, t⟩
  rw [firstProd_applyColumn, strConcat_mulVec_tensorVec_applyColumn, adjRight_firstProdColumn, firstProd_applyColumn]
  have e : ∀ h, (strConcat (KK) (listL k) (c :: L) S' *ᵥ Evaluation.Frames.tensorVec A B) (h, t) =
      (adjRight (OF) (listL k) ((KK).strCarrier (c :: L)) (fun h' => B (h', (strAppendEquiv (c :: L) S' t).2)) *ᵥ A)
        (h, (strAppendEquiv (c :: L) S' t).1) := fun h => strConcat_mulVec_tensorVec_applyColumn M k _ _ A B h t
  simp only [e]
  rfl

theorem firstMul_kron_mulVec_applyColumn (c : Bool) (L : List Bool)
    (W : ListTupC M k × ((Fin q × strType q (c :: L)) × Fin q) → ℂ) (g : ListTupC M k) (s : strType q (c :: L))
    (a : Fin q) :
    (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ (firstMul (q := q) c L ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *ᵥ W)
      (g, (s, a)) = W (g, ((s.1, s), a)) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (g, ((s.1, s), a))]
  · simp [Matrix.kroneckerMap_apply, firstMul]
  · rintro ⟨g', ⟨a', s'⟩, a''⟩ _ h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, firstMul, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · exfalso; apply h; obtain ⟨e1, e2⟩ := h2; subst h1; subst e1; subst h3; rw [← e2]
    all_goals simp
  · simp

theorem lastMul_kron_mulVec_applyColumn (S₀ : List Bool) (b : Bool)
    (W : ListTupC M k × (Fin q × (strType q (S₀ ++ [b]) × Fin q)) → ℂ) (g : ListTupC M k) (a : Fin q)
    (s : strType q (S₀ ++ [b])) :
    (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ lastMul (q := q) S₀ b)) *ᵥ W)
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
theorem lastProd_firstProdColumn (c : Bool) (S₀ : List Bool) (b : Bool) (z z' : ListTupC M k × Fin q → ℂ)
    (x : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ) :
    lastProdColumn M k (c :: S₀) b (firstProdColumn M k c (S₀ ++ [b]) z x) z' =
      firstProdColumn M k c (S₀ ++ [b]) z (lastProdColumn M k (c :: S₀) b x z') := by
  funext ⟨g, s⟩
  have hHom : Carrier.Hom (M.AR.tensor ((KK).strCarrier ((c :: S₀) ++ [b]))) ((KK).strCarrier ((c :: S₀) ++ [b]))
      (firstMul (q := q) c (S₀ ++ [b])) := firstMul_homColumn M c (S₀ ++ [b])
  rw [lastProdColumn, lastMul_mulVec_applyColumn, firstProdColumn, concatGen_hom_left_mulVec (listL k) _ hHom,
    firstMul_kron_mulVec_applyColumn, concatGen_assoc_apply, firstProdColumn, lastProdColumn, firstMul_mulVec_applyColumn,
    concatGen_mapSecond_mulVec, lastMul_kron_mulVec_applyColumn]

/-- **The multiplications of the only letter from both sides commute.** -/
theorem lastProd_firstProd_oneColumn (b : Bool) (z z' : ListTupC M k × Fin q → ℂ)
    (x : ListTupC M k × strType q [b] → ℂ) :
    lastProdColumn M k [] b (firstProdColumn M k b [] z x) z' = firstProdColumn M k b [] z (lastProdColumn M k [] b x z') := by
  funext ⟨g, s⟩
  have hHom : Carrier.Hom (M.AR.tensor ((KK).strCarrier ([] ++ [b]))) ((KK).strCarrier ([] ++ [b]))
      (firstMul (q := q) b []) := firstMul_homColumn M b []
  rw [lastProdColumn, lastMul_mulVec_applyColumn, firstProdColumn, concatGen_hom_left_mulVec (listL k) _ hHom,
    firstMul_kron_mulVec_applyColumn, concatGen_assoc_apply, firstProdColumn, lastProdColumn, firstMul_mulVec_applyColumn,
    concatGen_mapSecond_mulVec, lastMul_kron_mulVec_applyColumn]

end Moves

section Normal

variable (r : Fin k)

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-- **The cut of a concatenation of strings**: `R_{S S'} ε(A ⊗ B) = ε(l(p) A ⊗ r(p) B)`. -/
theorem returning_strConcat_mulVecColumn (S S' : List Bool) (A : ListTupC M k × strType q S → ℂ)
    (B : ListTupC M k × strType q S' → ℂ) :
    returning (KK) (listL k) pR (S ++ S') *ᵥ (strConcat (KK) (listL k) S S' *ᵥ Evaluation.Frames.tensorVec A B) =
      strConcat (KK) (listL k) S S' *ᵥ Evaluation.Frames.tensorVec (adjLeft (OF) (listL k) pR *ᵥ A)
        (adjRight (OF) (listL k) ((KK).strCarrier S') pR *ᵥ B) := by
  have hL := strConcat_adjLeft (K := KK) (sort := listL k) S S' pR
  have hR := strConcat_adjRight (K := KK) (sort := listL k) S S' pR
  have hT : returning (KK) (listL k) pR (S ++ S') =
      adjLeft (OF) (listL k) pR * adjRight (OF) (listL k) ((KK).strCarrier (S ++ S')) pR := rfl
  rw [hT, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjRight _ _ _ _), ← hR, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.mulVec_mulVec, ← hL, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]

/-- **The cut of the transfer wire on `ε(z₁ ⊗ z₂)`**: `l(p) r(p) ε(z₁ ⊗ z₂) = ε(l(p) z₁ ⊗ r(p) z₂)`. -/
theorem transferProj_concat_mulVecColumn (z₁ z₂ : ListTupC M k × Fin q → ℂ) :
    transferProjC M k r *ᵥ (concatGen (listL k) M.AR (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec z₁ z₂) =
      concatGen (listL k) M.AR (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec (adjLeft (OF) (listL k) pR *ᵥ z₁)
        (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) := by
  have hL := concatGen_adjLeft (sort := listL k) (Pc := M.AR) (Y := Fin q) pR
  have hR := concatGen_adjRight (sort := listL k) (Pc := M.AR) (Y := Fin q) M.AR pR
  have hT : transferProjC M k r = adjLeft (OF) (listL k) pR * adjRight (OF) (listL k) (M.AR.tensor M.AR) pR := rfl
  rw [hT, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (adjRight _ _ _ _), ← hR, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.mulVec_mulVec, ← hL, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]

variable (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

/-- **The gluing map on `x ⊗ ε(z₁ ⊗ z₂) ⊗ x'`**: `Θ = R ε(R x · l(p) z₁ ⊗ r(p) z₂ · R x')`. -/
theorem gluing_normalColumn (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ) (z₁ z₂ : ListTupC M k × Fin q → ℂ)
    (v : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    gluingC M k r S₀ b b' S₁ *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (concatGen (listL k) M.AR (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) v =
      returning (KK) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) *ᵥ
        (strConcat (KK) (listL k) (S₀ ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
          (lastProdColumn M k S₀ b (returning (KK) (listL k) pR (S₀ ++ [b]) *ᵥ u) (adjLeft (OF) (listL k) pR *ᵥ z₁))
          (firstProdColumn M k b' S₁ (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (returning (KK) (listL k) pR (b' :: S₁) *ᵥ v))) := by
  rw [gluing_eq_piecesColumn, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, glueSourceCutColumn,
    kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec', transferProj_concat_mulVecColumn, glueD_glueConcat_normalColumn]

end Normal

section Assoc

variable (r : Fin k)

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "lp" => adjLeft (OF) (listL k) pR

theorem adjLeft_strConcat_mulVecColumn (S S' : List Bool) (A : ListTupC M k × strType q S → ℂ)
    (B : ListTupC M k × strType q S' → ℂ) :
    lp *ᵥ (strConcat (KK) (listL k) S S' *ᵥ Evaluation.Frames.tensorVec A B) =
      strConcat (KK) (listL k) S S' *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A) B := by
  have hL := strConcat_adjLeft (K := KK) (sort := listL k) S S' pR
  rw [Matrix.mulVec_mulVec, ← hL, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]

theorem adjLeft_adjLeft_mulVecColumn {Y : Type} [Fintype Y] [DecidableEq Y] (w : ListTupC M k × Y → ℂ) :
    adjLeft (Y := Y) (OF) (listL k) pR *ᵥ (adjLeft (Y := Y) (OF) (listL k) pR *ᵥ w) =
      adjLeft (Y := Y) (OF) (listL k) pR *ᵥ w := by
  rw [Matrix.mulVec_mulVec, ← adjLeft_mul, pR_idemColumn M k r]

theorem adjRight_adjRight_mulVecColumn {Y : Type} [Fintype Y] [DecidableEq Y] (P : (OF).Carrier Y)
    (w : ListTupC M k × Y → ℂ) :
    adjRight (OF) (listL k) P pR *ᵥ (adjRight (OF) (listL k) P pR *ᵥ w) = adjRight (OF) (listL k) P pR *ᵥ w := by
  rw [Matrix.mulVec_mulVec, ← adjRight_mul, pR_idemColumn M k r]

theorem returning_returning_mulVecColumn (T : List Bool) (w : ListTupC M k × strType q T → ℂ) :
    returning (KK) (listL k) pR T *ᵥ (returning (KK) (listL k) pR T *ᵥ w) = returning (KK) (listL k) pR T *ᵥ w := by
  rw [Matrix.mulVec_mulVec, returning_idem _ _ _ _ (pR_idemColumn M k r)]

/-- **Associativity of the gluing maps** on `u ⊗ ε(z₁ ⊗ z₂) ⊗ x ⊗ ε(z₁' ⊗ z₂') ⊗ y`, for `S'' = c S₀ b`. -/
theorem gluing_assoc_consColumn (a c b b' : Bool) (S₀ S₁ : List Bool) (u : ListTupC M k × strType q [a] → ℂ)
    (z₁ z₂ z₁' z₂' : ListTupC M k × Fin q → ℂ) (x : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ)
    (y : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    gluingC M k r (a :: c :: S₀) b b' S₁ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec
        (gluingConsColumn M k r a c (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec
          (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) x)
        (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      gluingConsColumn M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂))
        (gluingC M k r (c :: S₀) b b' S₁ *ᵥ Evaluation.Frames.tensorVec
          (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y) := by
  -- notation for the strings
  set rA := adjRight (OF) (listL k) M.AR pR
  set U := lastProdColumn M k [] a (returning (KK) (listL k) pR [a] *ᵥ u) (lp *ᵥ z₁)
  set Rx := returning (KK) (listL k) pR ((c :: S₀) ++ [b]) *ᵥ x
  set Yv := firstProdColumn M k b' S₁ (rA *ᵥ z₂') (returning (KK) (listL k) pR (b' :: S₁) *ᵥ y)
  -- the inner gluing on the left
  have h3 : gluingConsColumn M k r a c (S₀ ++ [b]) *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) x =
      returning (KK) (listL k) pR ([a] ++ ((c :: S₀) ++ [b])) *ᵥ (strConcat (KK) (listL k) [a] ((c :: S₀) ++ [b]) *ᵥ
        Evaluation.Frames.tensorVec U (firstProdColumn M k c (S₀ ++ [b]) (rA *ᵥ z₂) Rx)) :=
    gluing_normalColumn M k r [] a c (S₀ ++ [b]) u z₁ z₂ x
  have hL : ∀ W : ListTupC M k × strType q ([a] ++ ((c :: S₀) ++ [b])) → ℂ,
      gluingC M k r (a :: c :: S₀) b b' S₁ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec W
        (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      returning (KK) (listL k) pR (([a] ++ ((c :: S₀) ++ [b])) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listL k) ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProdColumn M k (a :: c :: S₀) b (returning (KK) (listL k) pR ([a] ++ ((c :: S₀) ++ [b])) *ᵥ W)
          (lp *ᵥ z₁')) Yv) :=
    fun W => gluing_normalColumn M k r (a :: c :: S₀) b b' S₁ W z₁' z₂' y
  have h2 : gluingC M k r (c :: S₀) b b' S₁ *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      returning (KK) (listL k) pR (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listL k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProdColumn M k (c :: S₀) b Rx (lp *ᵥ z₁')) Yv) :=
    gluing_normalColumn M k r (c :: S₀) b b' S₁ x z₁' z₂' y
  have h1 : ∀ w : ListTupC M k × strType q (((c :: S₀) ++ [b]) ++ (b' :: S₁)) → ℂ,
      gluingConsColumn M k r a c ((S₀ ++ [b]) ++ (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) w =
      returning (KK) (listL k) pR (([a] ++ ((c :: S₀) ++ [b])) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listL k) [a] (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ
        Evaluation.Frames.tensorVec U (firstProdColumn M k c ((S₀ ++ [b]) ++ (b' :: S₁)) (rA *ᵥ z₂)
          (returning (KK) (listL k) pR (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ w))) :=
    fun w => gluing_normalColumn M k r [] a c ((S₀ ++ [b]) ++ (b' :: S₁)) u z₁ z₂ w
  -- the moves
  have q3a : ∀ (A : ListTupC M k × strType q [a] → ℂ) (B : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ),
      returning (KK) (listL k) pR ([a] ++ ((c :: S₀) ++ [b])) *ᵥ (strConcat (KK) (listL k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listL k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listL k) ((KK).strCarrier ((c :: S₀) ++ [b])) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVecColumn M k r [a] ((c :: S₀) ++ [b]) A B
  have q3b : ∀ (A : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ) (B : ListTupC M k × strType q (b' :: S₁) → ℂ),
      returning (KK) (listL k) pR (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listL k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listL k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listL k) ((KK).strCarrier (b' :: S₁)) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVecColumn M k r ((c :: S₀) ++ [b]) (b' :: S₁) A B
  have q3c : ∀ (A : ListTupC M k × strType q ([a] ++ ((c :: S₀) ++ [b])) → ℂ) (B : ListTupC M k × strType q (b' :: S₁) → ℂ),
      returning (KK) (listL k) pR (([a] ++ ((c :: S₀) ++ [b])) ++ (b' :: S₁)) *ᵥ
          (strConcat (KK) (listL k) ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listL k) ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listL k) ((KK).strCarrier (b' :: S₁)) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVecColumn M k r ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) A B
  have q1 : ∀ (A : ListTupC M k × strType q [a] → ℂ) (B : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ) (z : ListTupC M k × Fin q → ℂ),
      lastProdColumn M k (a :: c :: S₀) b (strConcat (KK) (listL k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B) z =
        strConcat (KK) (listL k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec A (lastProdColumn M k (c :: S₀) b B z) :=
    fun A B z => lastProd_strConcatColumn M k a (c :: S₀) b A B z
  have q2 : ∀ (z : ListTupC M k × Fin q → ℂ) (A : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ) (B : ListTupC M k × strType q (b' :: S₁) → ℂ),
      firstProdColumn M k c ((S₀ ++ [b]) ++ (b' :: S₁)) z (strConcat (KK) (listL k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listL k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (firstProdColumn M k c (S₀ ++ [b]) z A) B :=
    fun z A B => firstProd_strConcatColumn M k c (S₀ ++ [b]) (b' :: S₁) z A B
  have q4 : ∀ (A : ListTupC M k × strType q [a] → ℂ) (B : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ)
      (C : ListTupC M k × strType q (b' :: S₁) → ℂ),
      strConcat (KK) (listL k) [a] (((c :: S₀) ++ [b]) ++ (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec A
          (strConcat (KK) (listL k) ((c :: S₀) ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec B C) =
        strConcat (KK) (listL k) ([a] ++ ((c :: S₀) ++ [b])) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
          (strConcat (KK) (listL k) [a] ((c :: S₀) ++ [b]) *ᵥ Evaluation.Frames.tensorVec A B) C :=
    fun A B C => strConcat_assoc_mulVec (KK) (listL k) [a] ((c :: S₀) ++ [b]) (b' :: S₁) ([a] ++ (((c :: S₀) ++ [b]) ++ (b' :: S₁))) rfl rfl A B C
  have q5 : ∀ (z z' : ListTupC M k × Fin q → ℂ) (w : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ),
      lastProdColumn M k (c :: S₀) b (firstProdColumn M k c (S₀ ++ [b]) z w) z' =
        firstProdColumn M k c (S₀ ++ [b]) z (lastProdColumn M k (c :: S₀) b w z') :=
    fun z z' w => lastProd_firstProdColumn M k c S₀ b z z' w
  have q6 : ∀ (z : ListTupC M k × Fin q → ℂ) (w : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ),
      adjRight (OF) (listL k) ((KK).strCarrier ((c :: S₀) ++ [b])) pR *ᵥ firstProdColumn M k c (S₀ ++ [b]) z w =
        firstProdColumn M k c (S₀ ++ [b]) z (adjRight (OF) (listL k) ((KK).strCarrier ((c :: S₀) ++ [b])) pR *ᵥ w) :=
    fun z w => adjRight_firstProdColumn M k c (S₀ ++ [b]) pR z w
  have q7 : ∀ (w : ListTupC M k × strType q ((c :: S₀) ++ [b]) → ℂ) (z : ListTupC M k × Fin q → ℂ),
      lp *ᵥ lastProdColumn M k (c :: S₀) b w z = lastProdColumn M k (c :: S₀) b (lp *ᵥ w) z :=
    fun w z => adjLeft_lastProdColumn M k (c :: S₀) b pR w z
  have hrx : adjRight (OF) (listL k) ((KK).strCarrier ((c :: S₀) ++ [b])) pR *ᵥ Rx = Rx := by
    rw [Matrix.mulVec_mulVec, adjRight_returningColumn]
  have hlx : lp *ᵥ Rx = Rx := by
    rw [Matrix.mulVec_mulVec, adjLeft_returningColumn]
  rw [h3, hL, returning_returning_mulVecColumn, q3a, q1, q3c, adjLeft_strConcat_mulVecColumn, adjLeft_adjLeft_mulVecColumn, q6, hrx,
    h2, h1, returning_returning_mulVecColumn, q3b, q2, q4, q3c, adjLeft_strConcat_mulVecColumn, adjRight_adjRight_mulVecColumn, q7,
    hlx, q5]

/-- **Associativity of the gluing maps** on `u ⊗ ε(z₁ ⊗ z₂) ⊗ x ⊗ ε(z₁' ⊗ z₂') ⊗ y`, for `S'' = b`. -/
theorem gluing_assoc_oneColumn (a b b' : Bool) (S₁ : List Bool) (u : ListTupC M k × strType q [a] → ℂ)
    (z₁ z₂ z₁' z₂' : ListTupC M k × Fin q → ℂ) (x : ListTupC M k × strType q [b] → ℂ)
    (y : ListTupC M k × strType q (b' :: S₁) → ℂ) :
    gluingC M k r [a] b b' S₁ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec
        (gluingConsColumn M k r a b [] *ᵥ Evaluation.Frames.tensorVec
          (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) x)
        (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      gluingConsColumn M k r a b (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂))
        (gluingConsColumn M k r b b' S₁ *ᵥ Evaluation.Frames.tensorVec
          (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y) := by
  -- notation for the strings
  set rA := adjRight (OF) (listL k) M.AR pR
  set U := lastProdColumn M k [] a (returning (KK) (listL k) pR [a] *ᵥ u) (lp *ᵥ z₁)
  set Rx := returning (KK) (listL k) pR [b] *ᵥ x
  set Yv := firstProdColumn M k b' S₁ (rA *ᵥ z₂') (returning (KK) (listL k) pR (b' :: S₁) *ᵥ y)
  -- the inner gluing on the left
  have h3 : gluingConsColumn M k r a b [] *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) x =
      returning (KK) (listL k) pR ([a] ++ [b]) *ᵥ (strConcat (KK) (listL k) [a] [b] *ᵥ
        Evaluation.Frames.tensorVec U (firstProdColumn M k b [] (rA *ᵥ z₂) Rx)) :=
    gluing_normalColumn M k r [] a b [] u z₁ z₂ x
  have hL : ∀ W : ListTupC M k × strType q ([a] ++ [b]) → ℂ,
      gluingC M k r [a] b b' S₁ *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec W
        (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      returning (KK) (listL k) pR (([a] ++ [b]) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listL k) ([a] ++ [b]) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProdColumn M k [a] b (returning (KK) (listL k) pR ([a] ++ [b]) *ᵥ W)
          (lp *ᵥ z₁')) Yv) :=
    fun W => gluing_normalColumn M k r [a] b b' S₁ W z₁' z₂' y
  have h2 : gluingConsColumn M k r b b' S₁ *ᵥ Evaluation.Frames.tensorVec
      (Evaluation.Frames.tensorVec x (εA *ᵥ Evaluation.Frames.tensorVec z₁' z₂')) y =
      returning (KK) (listL k) pR ([b] ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listL k) [b] (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (lastProdColumn M k [] b Rx (lp *ᵥ z₁')) Yv) :=
    gluing_normalColumn M k r [] b b' S₁ x z₁' z₂' y
  have h1 : ∀ w : ListTupC M k × strType q ([b] ++ (b' :: S₁)) → ℂ,
      gluingConsColumn M k r a b (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
        (Evaluation.Frames.tensorVec u (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)) w =
      returning (KK) (listL k) pR (([a] ++ [b]) ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listL k) [a] ([b] ++ (b' :: S₁)) *ᵥ
        Evaluation.Frames.tensorVec U (firstProdColumn M k b (b' :: S₁) (rA *ᵥ z₂)
          (returning (KK) (listL k) pR ([b] ++ (b' :: S₁)) *ᵥ w))) :=
    fun w => gluing_normalColumn M k r [] a b (b' :: S₁) u z₁ z₂ w
  -- the moves
  have q3a : ∀ (A : ListTupC M k × strType q [a] → ℂ) (B : ListTupC M k × strType q [b] → ℂ),
      returning (KK) (listL k) pR ([a] ++ [b]) *ᵥ (strConcat (KK) (listL k) [a] [b] *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listL k) [a] [b] *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listL k) ((KK).strCarrier [b]) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVecColumn M k r [a] [b] A B
  have q3b : ∀ (A : ListTupC M k × strType q [b] → ℂ) (B : ListTupC M k × strType q (b' :: S₁) → ℂ),
      returning (KK) (listL k) pR ([b] ++ (b' :: S₁)) *ᵥ (strConcat (KK) (listL k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listL k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listL k) ((KK).strCarrier (b' :: S₁)) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVecColumn M k r [b] (b' :: S₁) A B
  have q3c : ∀ (A : ListTupC M k × strType q ([a] ++ [b]) → ℂ) (B : ListTupC M k × strType q (b' :: S₁) → ℂ),
      returning (KK) (listL k) pR (([a] ++ [b]) ++ (b' :: S₁)) *ᵥ
          (strConcat (KK) (listL k) ([a] ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listL k) ([a] ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (lp *ᵥ A)
          (adjRight (OF) (listL k) ((KK).strCarrier (b' :: S₁)) pR *ᵥ B) :=
    fun A B => returning_strConcat_mulVecColumn M k r ([a] ++ [b]) (b' :: S₁) A B
  have q1 : ∀ (A : ListTupC M k × strType q [a] → ℂ) (B : ListTupC M k × strType q [b] → ℂ) (z : ListTupC M k × Fin q → ℂ),
      lastProdColumn M k [a] b (strConcat (KK) (listL k) [a] [b] *ᵥ Evaluation.Frames.tensorVec A B) z =
        strConcat (KK) (listL k) [a] [b] *ᵥ Evaluation.Frames.tensorVec A (lastProdColumn M k [] b B z) :=
    fun A B z => lastProd_strConcatColumn M k a [] b A B z
  have q2 : ∀ (z : ListTupC M k × Fin q → ℂ) (A : ListTupC M k × strType q [b] → ℂ) (B : ListTupC M k × strType q (b' :: S₁) → ℂ),
      firstProdColumn M k b (b' :: S₁) z (strConcat (KK) (listL k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec A B) =
        strConcat (KK) (listL k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec (firstProdColumn M k b [] z A) B :=
    fun z A B => firstProd_strConcatColumn M k b [] (b' :: S₁) z A B
  have q4 : ∀ (A : ListTupC M k × strType q [a] → ℂ) (B : ListTupC M k × strType q [b] → ℂ)
      (C : ListTupC M k × strType q (b' :: S₁) → ℂ),
      strConcat (KK) (listL k) [a] ([b] ++ (b' :: S₁)) *ᵥ Evaluation.Frames.tensorVec A
          (strConcat (KK) (listL k) [b] (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec B C) =
        strConcat (KK) (listL k) ([a] ++ [b]) (b' :: S₁) *ᵥ Evaluation.Frames.tensorVec
          (strConcat (KK) (listL k) [a] [b] *ᵥ Evaluation.Frames.tensorVec A B) C :=
    fun A B C => strConcat_assoc_mulVec (KK) (listL k) [a] [b] (b' :: S₁) ([a] ++ ([b] ++ (b' :: S₁))) rfl rfl A B C
  have q5 : ∀ (z z' : ListTupC M k × Fin q → ℂ) (w : ListTupC M k × strType q [b] → ℂ),
      lastProdColumn M k [] b (firstProdColumn M k b [] z w) z' =
        firstProdColumn M k b [] z (lastProdColumn M k [] b w z') :=
    fun z z' w => lastProd_firstProd_oneColumn M k b z z' w
  have q6 : ∀ (z : ListTupC M k × Fin q → ℂ) (w : ListTupC M k × strType q [b] → ℂ),
      adjRight (OF) (listL k) ((KK).strCarrier [b]) pR *ᵥ firstProdColumn M k b [] z w =
        firstProdColumn M k b [] z (adjRight (OF) (listL k) ((KK).strCarrier [b]) pR *ᵥ w) :=
    fun z w => adjRight_firstProdColumn M k b [] pR z w
  have q7 : ∀ (w : ListTupC M k × strType q [b] → ℂ) (z : ListTupC M k × Fin q → ℂ),
      lp *ᵥ lastProdColumn M k [] b w z = lastProdColumn M k [] b (lp *ᵥ w) z :=
    fun w z => adjLeft_lastProdColumn M k [] b pR w z
  have hrx : adjRight (OF) (listL k) ((KK).strCarrier [b]) pR *ᵥ Rx = Rx := by
    rw [Matrix.mulVec_mulVec, adjRight_returningColumn]
  have hlx : lp *ᵥ Rx = Rx := by
    rw [Matrix.mulVec_mulVec, adjLeft_returningColumn]
  rw [h3, hL, returning_returning_mulVecColumn, q3a, q1, q3c, adjLeft_strConcat_mulVecColumn, adjLeft_adjLeft_mulVecColumn, q6, hrx,
    h2, h1, returning_returning_mulVecColumn, q3b, q2, q4, q3c, adjLeft_strConcat_mulVecColumn, adjRight_adjRight_mulVecColumn, q7,
    hlx, q5]

end Assoc

end Corner

end SymPlGH.Paper.Section15Steps
