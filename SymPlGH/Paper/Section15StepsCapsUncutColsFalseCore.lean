module

public import SymPlGH.Paper.Section15StepsCapsUncutColsTrueAssembly
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnCutRows
public import SymPlGH.Paper.Section15StepsColumnsTransferActions

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the cap of `Vᵛ V` at a junction, balanced

For `β ∈ 𝒩 ⊗ Vᵛ`, `γ ∈ 𝒩 ⊗ V` and `f, g ∈ 𝒩 ⊗ A` the list `⟨β, γ⟩` of the junction is balanced over `𝒩 ⊗ A`:
`⟨β · f, γ⟩ = ⟨β, f · γ⟩`, the multiplications of the first letter compose by the product of `𝒩 ⊗ A`, and the cut
by `p` passes the junction, `⟨β · p, γ⟩ = ⟨β, p γ⟩`. An element of `𝒩 ⊗ A` cut by `p` on both sides has its letter
constant on the fine classes of columns, and it multiplies the first letter by the action of `A^p`.

* `junctionCap_concat_apply`: the list of a junction is the diagonal of the concatenation;
* `junctionCap_lastProd`: **`⟨β · f, γ⟩ = ⟨β, f · γ⟩`**;
* `prodA`, `firstProd_firstProd`: the product of `𝒩 ⊗ A` and the composition of the multiplications;
* `junctionCap_adjRight_place`: **`⟨β · p, γ⟩ = ⟨β, p γ⟩`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "tv" => Evaluation.Frames.tensorVec

section Generic

variable {G X X' Y Y' : Type} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

theorem kron3L_apply (A : Matrix X' X ℂ) (W : G × (X × Y) → ℂ) (g : G) (x' : X') (y : Y) :
    (((1 : Matrix G G ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix Y Y ℂ))) *ᵥ W) (g, (x', y)) = ∑ x, A x' x * W (g, (x, y)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single g]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem kron3R_apply (B : Matrix Y' Y ℂ) (W : G × (X × Y) → ℂ) (g : G) (x : X) (y' : Y') :
    (((1 : Matrix G G ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ B)) *ᵥ W) (g, (x, y')) = ∑ y, B y' y * W (g, (x, y)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single g]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end Generic

/-- **The list of a junction is the diagonal of the concatenation** of the two letters. -/
theorem junctionCap_concat_apply (β : NN × strType q [false] → ℂ) (γ : NN × strType q [true] → ℂ) (h : NN) :
    junctionCap M k β γ h =
      ∑ x : Fin q, (concatGen (listL k) ((KK).strCarrier [false]) (Y := strType q [true]) *ᵥ tv β γ)
        (h, (strOne false x, strOne true x)) := by
  rw [junctionCap_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [concatGen_mulVec_tensorVec]

theorem lastMulKron_apply (W : NN × ((strType q [false] × Fin q) × strType q [true]) → ℂ) (g : NN)
    (t : strType q [false]) (y : strType q [true]) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ (lastMul (q := q) [] false ⊗ₖ (1 : Matrix (strType q [true]) (strType q [true]) ℂ))) *ᵥ W)
      (g, (t, y)) = W (g, ((t, t.1), y)) := by
  have e : ∀ w : strType q [false] × Fin q, lastMul (q := q) [] false t w = if (t, t.1) = w then 1 else 0 := by
    intro w
    change (if t = w.1 ∧ t.1 = w.2 then (1 : ℂ) else 0) = _
    by_cases h : (t, t.1) = w
    · subst h; simp
    · rw [if_neg h, if_neg]; rintro ⟨h1, h2⟩; exact h (Prod.ext h1 h2)
  rw [kron3L_apply]
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem firstMulKron_apply (W : NN × (strType q [false] × (Fin q × strType q [true])) → ℂ) (g : NN)
    (t : strType q [false]) (y : strType q [true]) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ ((1 : Matrix (strType q [false]) (strType q [false]) ℂ) ⊗ₖ firstMul (q := q) true [])) *ᵥ W)
      (g, (t, y)) = W (g, (t, (y.1, y))) := by
  have e : ∀ w : Fin q × strType q [true], firstMul (q := q) true [] y w = if (y.1, y) = w then 1 else 0 := by
    intro w
    change (if y = w.2 ∧ y.1 = w.1 then (1 : ℂ) else 0) = _
    by_cases h : (y.1, y) = w
    · subst h; simp
    · rw [if_neg h, if_neg]; rintro ⟨h1, h2⟩; exact h (Prod.ext h2 h1)
  rw [kron3R_apply]
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The list of a junction is balanced over `𝒩 ⊗ A`**: `⟨β · f, γ⟩ = ⟨β, f · γ⟩`. -/
theorem junctionCap_lastProd (β : NN × strType q [false] → ℂ) (f : NN × Fin q → ℂ) (γ : NN × strType q [true] → ℂ) :
    junctionCap M k (lastProdColumn M k [] false β f) γ = junctionCap M k β (firstProdColumn M k true [] f γ) := by
  funext h
  rw [junctionCap_concat_apply, junctionCap_concat_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hHom : Carrier.Hom (((KK).strCarrier ([] ++ [false])).tensor M.AR) ((KK).strCarrier ([] ++ [false]))
      (lastMul (q := q) [] false) := lastMul_homColumn M false []
  have hL := concatGen_hom_left_mulVec (listL k) (lastMul (q := q) [] false) hHom
    (concatGen (listL k) ((KK).strCarrier ([] ++ [false])) (Y := Fin q) *ᵥ tv β f) γ
  rw [lastProdColumn]
  erw [hL, lastMulKron_apply]
  erw [concatGen_assoc_apply]
  rw [firstProdColumn, concatGen_mapSecond_mulVec]
  erw [firstMulKron_apply]
  rfl

/-- **The multiplication of the last letter passes a concatenation in front**, the last string one letter. -/
theorem lastProd_strConcat_last (S : List Bool) (α : NN × strType q S → ℂ) (β : NN × strType q [false] → ℂ)
    (z : NN × Fin q → ℂ) :
    lastProdColumn M k S false (strConcat (KK) (listL k) S [false] *ᵥ tv α β) z =
      strConcat (KK) (listL k) S [false] *ᵥ tv α (lastProdColumn M k [] false β z) := by
  funext ⟨g, t⟩
  rw [lastProd_applyColumn]
  set η : NN → ℂ := fun h => z (h, strLast S false t)
  have h := strConcat_adjRight (K := KK) (sort := listL k) S [false] η
  show (adjRight (OF) (listL k) ((KK).strCarrier (S ++ [false])) η *ᵥ
    (strConcat (KK) (listL k) S [false] *ᵥ tv α β)) (g, t) = _
  rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
    strConcat_mulVec_tensorVec_applyColumn, strConcat_mulVec_tensorVec_applyColumn]
  congr 2
  funext h'
  rw [lastProd_applyColumn]
  rfl

/-- **The product of `𝒩 ⊗ A`**: the concatenation of the two elements read on the diagonal of the two letters. -/
def prodA (f g : NN × Fin q → ℂ) : NN × Fin q → ℂ :=
  ((1 : Matrix NN NN ℂ) ⊗ₖ (coordinateCopy (C := Fin q))ᴴ) *ᵥ (εA *ᵥ tv f g)

theorem copyAdj_apply (x : Fin q) (w : Fin q × Fin q) :
    (coordinateCopy (C := Fin q))ᴴ x w = if (x, x) = w then 1 else 0 := by
  rw [Matrix.conjTranspose_apply]
  obtain ⟨a, b⟩ := w
  simp only [coordinateCopy, Matrix.of_apply, Prod.mk.injEq]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2, eq_comm]

theorem firstMul_apply' (b : Bool) (S : List Bool) (s : strType q (b :: S)) (w : Fin q × strType q (b :: S)) :
    firstMul (q := q) b S s w = if (s.1, s) = w then 1 else 0 := by
  change (if s = w.2 ∧ s.1 = w.1 then (1 : ℂ) else 0) = _
  by_cases h : (s.1, s) = w
  · subst h; simp
  · rw [if_neg h, if_neg]; rintro ⟨h1, h2⟩; exact h (Prod.ext h2 h1)

theorem firstMul_one_kron_apply (b : Bool) (S : List Bool) (W : NN × (Fin q × strType q (b :: S)) → ℂ) (g : NN)
    (s : strType q (b :: S)) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ firstMul (q := q) b S) *ᵥ W) (g, s) = W (g, (s.1, s)) := by
  rw [one_kron_mulVec_apply']
  simp only [firstMul_apply', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The multiplications of the first letter compose by the product of `𝒩 ⊗ A`**: `f · (g · v) = (f g) · v`. -/
theorem firstProd_firstProd (b : Bool) (S : List Bool) (f g : NN × Fin q → ℂ) (v : NN × strType q (b :: S) → ℂ) :
    firstProdColumn M k b S f (firstProdColumn M k b S g v) = firstProdColumn M k b S (prodA M k f g) v := by
  funext ⟨h, s⟩
  have hHom : Carrier.Hom (M.AR.tensor M.AR) M.AR (coordinateCopy (C := Fin q))ᴴ := AL_AL_rightActColumn M
  rw [firstProdColumn, firstProdColumn, concatGen_mapSecond_mulVec, firstMul_one_kron_apply, kron3R_apply]
  simp only [firstMul_apply', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [firstProdColumn, prodA, concatGen_hom_left_mulVec (listL k) _ hHom, firstMul_one_kron_apply, kron3L_apply]
  simp only [copyAdj_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [concatGen_assoc_apply]

/-- **The cut by a list passes the junction**: `⟨β · η, γ⟩ = ⟨β, η γ⟩`. -/
theorem junctionCap_adjRight_left (η : NN → ℂ) (β : NN × strType q [false] → ℂ) (γ : NN × strType q [true] → ℂ) :
    junctionCap M k (adjRight (OF) (listL k) ((KK).strCarrier [false]) η *ᵥ β) γ =
      junctionCap M k β (adjLeft (OF) (listL k) η *ᵥ γ) := by
  funext h
  rw [junctionCap_apply, junctionCap_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_mulVec, ← adjRight_mul]
  congr 3
  funext a
  rw [adjLeft_mulVec_apply']

section Action

local notation "T'" => pair.leftSupport

/-- **The action of `A^p` on the first letter of `(b S)^p`**: `(η ⊗ d) ⊗ v ↦ η · (d v)`. -/
def actFirst (b : Bool) (S : List Bool) : Matrix (NN × strType q (b :: S)) ((NN × T') × (NN × strType q (b :: S))) ℂ :=
  leftActMap (F := OF) (listL k) (strType q (b :: S)) *
    ((1 : Matrix NN NN ℂ) ⊗ₖ firstLetterActionC M k b S) * (Carrier.assocMat NN T' (NN × strType q (b :: S)))ᴴ

theorem assocAdj_mulVec_tv' {Z : Type} [Fintype Z] [DecidableEq Z] (d : NN × T' → ℂ) (w : Z → ℂ) :
    (Carrier.assocMat NN T' Z)ᴴ *ᵥ tv d w = fun p => d (p.1, p.2.1) * w p.2.2 := by
  funext ⟨g₁, φ, f⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((g₁, φ), f)]
  · simp [Carrier.assocMat, Matrix.conjTranspose_apply, Evaluation.Frames.tensorVec]
  · rintro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (a = g₁ ∧ b = φ ∧ c = f) := by rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    simp only [Carrier.assocMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [if_neg this, star_zero, zero_mul]
  · simp

theorem firstLetterAction_mulVec (b : Bool) (S : List Bool) (V : T' × (NN × strType q (b :: S)) → ℂ) (g' : NN)
    (t : strType q (b :: S)) :
    (firstLetterActionC M k b S *ᵥ V) (g', t) =
      ∑ φ : T', (if (charts.left.row t.1).2 = φ then 1 else 0) * V (φ, (g', t)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_eq_single (g', t)]
  · obtain ⟨x, u⟩ := t
    simp [firstLetterActionC, legColAction, Matrix.diagonal_apply]
  · rintro ⟨g'', x', u'⟩ _ hne
    obtain ⟨x, u⟩ := t
    simp only [firstLetterActionC, Matrix.of_apply, legColAction, Matrix.diagonal_apply]
    by_cases h1 : g' = g''
    · subst h1
      by_cases hu : u = u'
      · subst hu
        have hx : x ≠ x' := fun h => hne (by rw [h])
        simp [hx]
      · simp [hu]
    · simp [h1]
  · simp

theorem leftActMap_mulVec_apply' {Z : Type} [Fintype Z] [DecidableEq Z] (U : NN × (NN × Z) → ℂ) (g : NN) (t : Z) :
    (leftActMap (F := OF) (listL k) Z *ᵥ U) (g, t) =
      ∑ g₁ : NN, ∑ g₂ : NN, (OF).frameMul (listL k) g (g₁, g₂) * U (g₁, (g₂, t)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g₂ _ => ?_
  rw [Finset.sum_eq_single t]
  · simp [leftActMap, adjLeft, listLeft, leftMulM, Matrix.kroneckerMap_apply, Pi.single_apply]
  · intro t' _ ht
    simp [leftActMap, adjLeft, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ht]
  · simp

theorem kronFirstLetter_mulVec (b : Bool) (S : List Bool) (V : NN × (T' × (NN × strType q (b :: S))) → ℂ)
    (g₁ g' : NN) (t : strType q (b :: S)) :
    (((1 : Matrix NN NN ℂ) ⊗ₖ firstLetterActionC M k b S) *ᵥ V) (g₁, (g', t)) =
      ∑ φ : T', (if (charts.left.row t.1).2 = φ then 1 else 0) * V (g₁, (φ, (g', t))) := by
  rw [one_kron_mulVec_apply']
  exact firstLetterAction_mulVec M k b S (fun p => V (g₁, p)) g' t

/-- **The action of `A^p` on the first letter in coordinates**. -/
theorem actFirst_apply (b : Bool) (S : List Bool) (d : NN × T' → ℂ) (w : NN × strType q (b :: S) → ℂ) (g : NN)
    (t : strType q (b :: S)) :
    (actFirst M k b S *ᵥ tv d w) (g, t) =
      ∑ φ : T', (if (charts.left.row t.1).2 = φ then 1 else 0) *
        (OF).frameProd (listL k) (fun h => d (h, φ)) (fun h => w (h, t)) g := by
  rw [actFirst, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, assocAdj_mulVec_tv', leftActMap_mulVec_apply']
  simp only [kronFirstLetter_mulVec, CodeFamily.frameProd, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun φ _ => by ring

/-- The class average of a letter, `(C f)(φ) = λ ∑_{x ∈ φ} f(x)`. -/
def classAvg : Matrix T' (Fin q) ℂ :=
  Matrix.of fun φ x => lamRColumn pair * (if (charts.left.row x).2 = φ then 1 else 0)

/-- The class indicators, `(I d)(x) = d(class of x)`. -/
def colIndMat : Matrix (Fin q) T' ℂ := Matrix.of fun x φ => if (charts.left.row x).2 = φ then 1 else 0

include M in
theorem colIndMat_classAvg :
    colIndMat (charts := charts) * classAvg (charts := charts) =
      passageBlock (M.AR.pass false) charts.left.referenceClass charts.left.referenceClass := by
  ext y x
  rw [ALBlockRef_eqColumn M y x, Matrix.mul_apply]
  simp only [colIndMat, classAvg, Matrix.of_apply]
  rw [Finset.sum_eq_single (charts.left.row y).2]
  · simp only [if_true, one_mul]
    by_cases h : (charts.left.row y).2 = (charts.left.row x).2
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  · intro φ _ hφ; rw [if_neg (Ne.symm hφ), zero_mul]
  · simp

theorem adjRight_DR (η : NN → ℂ) :
    adjRight (OF) (listL k) M.DR η = listRight (OF) (listL k) η ⊗ₖ (1 : Matrix T' T' ℂ) := by
  have h := adjRight_flip (F := OF) (listL k) M.DR (1 : Matrix T' T' ℂ) conjTranspose_one
    (fun i a b => by
      rw [Matrix.one_mul]
      change passageBlock (M.DR.pass false) a b = _
      rw [M.DR_false]; exact coordinateCodeExchange_block a b) η
  rwa [Matrix.one_kronecker_one, Matrix.mul_one] at h

theorem adjRight_colInd (η : NN → ℂ) (u : NN × T' → ℂ) :
    adjRight (OF) (listL k) M.AR η *ᵥ (((1 : Matrix NN NN ℂ) ⊗ₖ colIndMat (charts := charts)) *ᵥ u) =
      ((1 : Matrix NN NN ℂ) ⊗ₖ colIndMat (charts := charts)) *ᵥ ((listRight (OF) (listL k) η ⊗ₖ (1 : Matrix T' T' ℂ)) *ᵥ u) := by
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ≠ 0 := by
    haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  have hf : colIndMat (charts := charts) =
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))⁻¹ • fineIncidence charts.left := by
    ext x φ
    simp only [colIndMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, fineIncidence_apply]
    split_ifs
    · rw [inv_mul_cancel₀ hs]
    · simp
  have hc := adjRight_carrierHom (listL k) M.DR M.AR (fineIncidence charts.left) M.fineR_hom η
  rw [hf, kronecker_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← hc,
    adjRight_DR, ← Matrix.mulVec_mulVec]

end Action

section ClassConst

local notation "T'" => pair.leftSupport
variable (r : Fin k)
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

theorem listRight_mulVec_frameProd' (η μ : NN → ℂ) :
    listRight (OF) (listL k) η *ᵥ μ = (OF).frameProd (listL k) μ η := by
  funext z
  simp only [Matrix.mulVec, dotProduct, listRight, rightMulM, Matrix.of_apply, CodeFamily.frameProd, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **An element of `𝒩 ⊗ A` returning to the place is constant on the fine classes.** -/
theorem colInd_classAvg_of_returning (h : NN × Fin q → ℂ)
    (hh : returnProj (OF) (listL k) M.AR pR *ᵥ h = h) :
    ((1 : Matrix NN NN ℂ) ⊗ₖ colIndMat (charts := charts)) *ᵥ (((1 : Matrix NN NN ℂ) ⊗ₖ classAvg (charts := charts)) *ᵥ h) = h := by
  set B := passageBlock (M.AR.pass false) charts.left.referenceClass charts.left.referenceClass with hBdef
  have hBh : Bᴴ = B := ((M.AR.magic false).hermitian _ _).eq
  have hBB : B * B = B := by
    have h' := (M.AR.magic false).rowProduct charts.left.referenceClass charts.left.referenceClass
      charts.left.referenceClass
    split_ifs at h' with hh'
    · exact h'
    · exact absurd rfl hh'
  have hR : returnProj (OF) (listL k) M.AR pR = listLeft (OF) (listL k) pR ⊗ₖ Bᴴ :=
    returnProj_place (F := OF) (listL k) M.AR r charts.left.referenceClass M.flipsL
  rw [Matrix.mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, colIndMat_classAvg M]
  calc ((1 : Matrix NN NN ℂ) ⊗ₖ B) *ᵥ h = ((1 : Matrix NN NN ℂ) ⊗ₖ B) *ᵥ (returnProj (OF) (listL k) M.AR pR *ᵥ h) := by
        rw [hh]
    _ = returnProj (OF) (listL k) M.AR pR *ᵥ h := by
        rw [Matrix.mulVec_mulVec, hR, ← mul_kronecker_mul, Matrix.one_mul, hBh, hBB]
    _ = h := hh

/-- **An element of `𝒩 ⊗ A` returning to the place multiplies the first letter by the action of `A^p`** of its
class averages. -/
theorem firstProd_returning (b : Bool) (S : List Bool) (h : NN × Fin q → ℂ)
    (hh : returnProj (OF) (listL k) M.AR pR *ᵥ h = h) (v : NN × strType q (b :: S) → ℂ) :
    firstProdColumn M k b S h v =
      actFirst M k b S *ᵥ tv (((1 : Matrix NN NN ℂ) ⊗ₖ classAvg (charts := charts)) *ᵥ h) v := by
  have hB := colInd_classAvg_of_returning M k r h hh
  funext ⟨g, t⟩
  rw [firstProd_applyColumn, actFirst_apply]
  conv_lhs => rw [← hB]
  rw [adjRight_colInd, one_kron_mulVec_apply']
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [kron_one_mulVec_apply', listRight_mulVec_frameProd']
  rfl

end ClassConst

section Junction

local notation "T'" => pair.leftSupport
variable (r : Fin k)
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "lp" => adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) pR
local notation "rA" => adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) M.AR pR

/-- **The action of `A^p` is the multiplication by the class indicators.** -/
theorem actFirst_eq_firstProd (b : Bool) (S : List Bool) (d : NN × T' → ℂ) (w : NN × strType q (b :: S) → ℂ) :
    actFirst M k b S *ᵥ tv d w = firstProdColumn M k b S (((1 : Matrix NN NN ℂ) ⊗ₖ colIndMat (charts := charts)) *ᵥ d) w := by
  funext ⟨g, t⟩
  rw [firstProd_applyColumn, actFirst_apply, adjRight_colInd, one_kron_mulVec_apply']
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [kron_one_mulVec_apply', listRight_mulVec_frameProd']
  rfl

/-- **A cut on the left of the multiplied string passes to the right of the factor**: `z · (η v) = (z η) · v`. -/
theorem firstProd_adjLeft_right (b : Bool) (S : List Bool) (η : NN → ℂ) (z : NN × Fin q → ℂ)
    (v : NN × strType q (b :: S) → ℂ) :
    firstProdColumn M k b S z (adjLeft (OF) (listL k) η *ᵥ v) =
      firstProdColumn M k b S (adjRight (OF) (listL k) M.AR η *ᵥ z) v := by
  funext ⟨g, t⟩
  rw [firstProd_applyColumn, firstProd_applyColumn, Matrix.mulVec_mulVec, ← adjRight_mul]
  congr 3
  funext a
  rw [adjLeft_mulVec_apply']

/-- **The product of two elements cut by `p` on the outer sides returns to the place.** -/
theorem prodA_returning (z₁ z₂ : NN × Fin q → ℂ) :
    returnProj (OF) (listL k) M.AR pR *ᵥ prodA M k (lp *ᵥ z₁) (rA *ᵥ z₂) = prodA M k (lp *ᵥ z₁) (rA *ᵥ z₂) := by
  have hHom : Carrier.Hom (M.AR.tensor M.AR) M.AR (coordinateCopy (C := Fin q))ᴴ := AL_AL_rightActColumn M
  have hc := adjRight_carrierHom (listL k) (M.AR.tensor M.AR) M.AR _ hHom pR
  have hl := adjLeft_kron_comm (F := OF) (listL k) ((coordinateCopy (C := Fin q))ᴴ) pR
  have hT := transferProj_concat_mulVecColumn M k r (lp *ᵥ z₁) (rA *ᵥ z₂)
  rw [adjLeft_adjLeft_mulVecColumn, adjRight_adjRight_mulVecColumn] at hT
  have hR : returnProj (OF) (listL k) M.AR pR = lp * rA := rfl
  rw [prodA, hR, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, ← hl, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec]
  congr 1

/-- The value of the product map `m_J`, read through the class averages: `x ↦ C (δ^* (l(p) r(p) x))`. -/
def mJv : Matrix (NN × T') (NN × (Fin q × Fin q)) ℂ :=
  ((1 : Matrix NN NN ℂ) ⊗ₖ classAvg (charts := charts)) * ((1 : Matrix NN NN ℂ) ⊗ₖ (coordinateCopy (C := Fin q))ᴴ) *
    transferProjC M k r

theorem mJv_concat (z₁ z₂ : NN × Fin q → ℂ) :
    mJv M k r *ᵥ (εA *ᵥ tv z₁ z₂) =
      ((1 : Matrix NN NN ℂ) ⊗ₖ classAvg (charts := charts)) *ᵥ prodA M k (lp *ᵥ z₁) (rA *ᵥ z₂) := by
  rw [mJv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transferProj_concat_mulVecColumn, prodA]

/-- **The cap at the junction with the transfer wire in between** (15.uncutcap, at the junction):
`⟨β · l(p) z₁, r(p) z₂ · p γ⟩ = ⟨β, p (m(z₁ z₂) · γ)⟩`. -/
theorem junctionCap_transfer (β : NN × strType q [false] → ℂ) (γ : NN × strType q [true] → ℂ)
    (z₁ z₂ : NN × Fin q → ℂ) :
    junctionCap M k (lastProdColumn M k [] false β (lp *ᵥ z₁)) (firstProdColumn M k true [] (rA *ᵥ z₂) (lp *ᵥ γ)) =
      junctionCap M k β (lp *ᵥ (actFirst M k true [] *ᵥ tv (mJv M k r *ᵥ (εA *ᵥ tv z₁ z₂)) γ)) := by
  set h := prodA M k (lp *ᵥ z₁) (rA *ᵥ z₂) with hh
  have hret : returnProj (OF) (listL k) M.AR pR *ᵥ h = h := prodA_returning M k r z₁ z₂
  have hR : returnProj (OF) (listL k) M.AR pR = lp * rA := rfl
  have hl : lp *ᵥ h = h := by
    conv_lhs => rw [← hret]
    rw [hR, ← Matrix.mulVec_mulVec, adjLeft_adjLeft_mulVecColumn M k r, Matrix.mulVec_mulVec, ← hR, hret]
  have hr : rA *ᵥ h = h := by
    conv_lhs => rw [← hret]
    rw [hR, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← adjLeft_adjRight_comm, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adjRight_adjRight_mulVecColumn M k r, Matrix.mulVec_mulVec,
      ← hR, hret]
  rw [junctionCap_lastProd, firstProd_firstProd, ← hh, firstProd_adjLeft_right, hr, actFirst_eq_firstProd,
    mJv_concat, ← hh, colInd_classAvg_of_returning M k r h hret]
  congr 1
  rw [← firstProd_adjLeft, hl]

end Junction

end SymPlGH.Paper.Section15Steps.Corner
