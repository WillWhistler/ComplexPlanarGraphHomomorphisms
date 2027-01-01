module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnCap

/-!
# Section 15.11, Lemma 15.42 (8a) on the other side: the middle map `𝒥' ⊗ Vᵛ^p ⊗ V^p ⊗ 𝒥' → 𝒥'`

The contraction `ε_{S,S'}` read through the gluing maps `Θ_{S,Vᵛ}` and `Θ_{V,S'}` acts in the middle by the map
`Φ(x₁ ⊗ yb ⊗ y ⊗ x₂) = (x₁ · π(yb ⊗ y)) ∘ x₂` of the transfer wire (15.contraction): the four pieces are concatenated,
the second letter of `x₁`, the letters of `ȳ`, `y` and the first letter of `x₂` are set equal and summed, and the
result is cut to `𝒥'`. On `x₁ = ε(z₁ ⊗ z₂)`, `x₂ = ε(w₁ ⊗ w₂)` it is `ε(l(p) z₁ ⊗ ⟨z₂ ȳ, y w₁⟩ r(p) w₂)`, the list of
the junction of the two middle letters multiplying `w₂` from the left.

* `lastProd_adjRight`: the right action on the multiplier of the last letter is the right action on the string;
* `contrMid`, `concatMid`, `cutMid`, `middleMap`: the middle map;
* `contrMid_mulVec_apply`, `middleCore`, `middleMap_apply`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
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
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "JJ" => Fin q × Fin q
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-- **The right action on the multiplier of the last letter is the right action on the string.** -/
theorem lastProd_adjRight (S₀ : List Bool) (b : Bool) (u : ListTupC M k × strType q (S₀ ++ [b]) → ℂ)
    (z : ListTupC M k × Fin q → ℂ) (φ : ListTupC M k → ℂ) :
    lastProdColumn M k S₀ b u (adjRight (OF) (listL k) M.AR φ *ᵥ z) =
      adjRight (OF) (listL k) ((KK).strCarrier (S₀ ++ [b])) φ *ᵥ lastProdColumn M k S₀ b u z := by
  have hc := adjRight_carrierHom (listL k) (((KK).strCarrier (S₀ ++ [b])).tensor M.AR) ((KK).strCarrier (S₀ ++ [b]))
    _ (lastMul_homColumn M b S₀) φ
  have hadj := concatGen_adjRight (sort := listL k) (Pc := (KK).strCarrier (S₀ ++ [b])) (Y := Fin q) M.AR φ
  rw [lastProdColumn, lastProdColumn]
  have e1 : concatGen (listL k) ((KK).strCarrier (S₀ ++ [b])) (Y := Fin q) *ᵥ
      Evaluation.Frames.tensorVec u (adjRight (OF) (listL k) M.AR φ *ᵥ z) =
      adjRight (OF) (listL k) (((KK).strCarrier (S₀ ++ [b])).tensor M.AR) φ *ᵥ
        (concatGen (listL k) ((KK).strCarrier (S₀ ++ [b])) (Y := Fin q) *ᵥ Evaluation.Frames.tensorVec u z) := by
    rw [show Evaluation.Frames.tensorVec u (adjRight (OF) (listL k) M.AR φ *ᵥ z) =
        ((1 : Matrix (ListTupC M k × strType q (S₀ ++ [b])) _ ℂ) ⊗ₖ adjRight (OF) (listL k) M.AR φ) *ᵥ
          Evaluation.Frames.tensorVec u z by rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec],
      Matrix.mulVec_mulVec, hadj, ← Matrix.mulVec_mulVec]
  rw [e1, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec]

theorem sum_strOne (b : Bool) (f : strType q [b] → ℂ) : ∑ y, f y = ∑ x : Fin q, f (strOne b x) := by
  haveI : Unique (strType q []) := inferInstanceAs (Unique Unit)
  calc ∑ y, f y = ∑ p : Fin q × strType q [], f p := rfl
    _ = ∑ x, ∑ u : strType q [], f (x, u) := Fintype.sum_prod_type (f := fun p : Fin q × strType q [] => f p)
    _ = _ := Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_unique]; rfl

/-- **The contraction of the middle**: `(a₁, a₂) ⊗ ȳ ⊗ y ⊗ (a₁', a₂') ↦ [a₂ = ȳ = y = a₁'] (a₁, a₂')`. -/
def contrMid : Matrix (Fin q × Fin q) ((Fin q × Fin q) × (strType q [false] × (strType q [true] × (Fin q × Fin q)))) ℂ :=
  Matrix.of fun i w => if w.1.1 = i.1 ∧ w.2.2.2.2 = i.2 ∧ w.1.2 = w.2.1.1 ∧ w.2.1.1 = w.2.2.1.1 ∧
    w.2.2.1.1 = w.2.2.2.1 then 1 else 0

/-- **The concatenation of the four pieces** `𝒥' ⊗ (Vᵛ ⊗ (V ⊗ 𝒥'))`, the lists carried to the left. -/
def concatMid : Matrix (ListTupC M k × ((Fin q × Fin q) × (strType q [false] × (strType q [true] × (Fin q × Fin q)))))
    ((ListTupC M k × (Fin q × Fin q)) × ((ListTupC M k × strType q [false]) ×
      ((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))))) ℂ :=
  concatGen (listL k) (M.AR.tensor M.AR) (Y := strType q [false] × (strType q [true] × (Fin q × Fin q))) *
    ((1 : Matrix (ListTupC M k × (Fin q × Fin q)) (ListTupC M k × (Fin q × Fin q)) ℂ) ⊗ₖ
      (concatGen (listL k) ((KK).strCarrier [false]) (Y := strType q [true] × (Fin q × Fin q)) *
        ((1 : Matrix (ListTupC M k × strType q [false]) (ListTupC M k × strType q [false]) ℂ) ⊗ₖ
          concatGen (listL k) ((KK).strCarrier [true]) (Y := Fin q × Fin q))))

/-- **The cuts of the four pieces** to `𝒥'`, `Vᵛ^p`, `V^p`, `𝒥'`. -/
def cutMid : Matrix ((ListTupC M k × (Fin q × Fin q)) × ((ListTupC M k × strType q [false]) ×
      ((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q)))))
    ((ListTupC M k × (Fin q × Fin q)) × ((ListTupC M k × strType q [false]) ×
      ((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))))) ℂ :=
  transferProjC M k r ⊗ₖ (returning (KK) (listL k) pR [false] ⊗ₖ
    (returning (KK) (listL k) pR [true] ⊗ₖ transferProjC M k r))

/-- **The middle map** `Φ : 𝒥' ⊗ (Vᵛ^p ⊗ (V^p ⊗ 𝒥')) → 𝒥'` of (15.contraction). -/
def middleMap : Matrix (ListTupC M k × (Fin q × Fin q))
    ((ListTupC M k × (Fin q × Fin q)) × ((ListTupC M k × strType q [false]) ×
      ((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))))) ℂ :=
  transferProjC M k r * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ contrMid (q := q)) * concatMid M k *
    cutMid M k r

theorem contrMid_apply (i j a₁ a₂ fy ty a₁' a₂' : Fin q) :
    contrMid (q := q) (i, j) ((a₁, a₂), (strOne false fy, (strOne true ty, (a₁', a₂')))) =
      if a₁ = i ∧ a₂' = j ∧ a₂ = fy ∧ fy = ty ∧ ty = a₁' then 1 else 0 := rfl

theorem contrMid_mulVec_apply
    (W : ListTupC M k × ((Fin q × Fin q) × (strType q [false] × (strType q [true] × (Fin q × Fin q)))) → ℂ)
    (h : ListTupC M k) (i j : Fin q) :
    (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ contrMid (q := q)) *ᵥ W) (h, (i, j)) =
      ∑ x : Fin q, W (h, ((i, x), (strOne false x, (strOne true x, (x, j))))) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single h]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    simp only [Fintype.sum_prod_type]
    simp only [sum_strOne, contrMid_apply, ite_and, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · intro h' _ hh
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Matrix.kroneckerMap_apply, Ne.symm hh]
  · simp

theorem junctionCap_adjRight_nil (β : ListTupC M k × strType q [false] → ℂ)
    (γ : ListTupC M k × strType q ([] ++ [true]) → ℂ) (φ : ListTupC M k → ℂ) :
    junctionCap M k β (adjRight (OF) (listL k) ((KK).strCarrier ([] ++ [true])) φ *ᵥ γ) =
      (OF).frameProd (listL k) (junctionCap M k β γ) φ :=
  junctionCap_adjRight M k β γ φ

theorem concatMid_tv (X : ListTupC M k × (Fin q × Fin q) → ℂ) (c : ListTupC M k × strType q [false] → ℂ)
    (d : ListTupC M k × strType q [true] → ℂ) (Y : ListTupC M k × (Fin q × Fin q) → ℂ) :
    concatMid M k *ᵥ Evaluation.Frames.tensorVec X (Evaluation.Frames.tensorVec c (Evaluation.Frames.tensorVec d Y)) =
      concatGen (listL k) (M.AR.tensor M.AR) (Y := strType q [false] × (strType q [true] × (Fin q × Fin q))) *ᵥ
        Evaluation.Frames.tensorVec X
          (concatGen (listL k) ((KK).strCarrier [false]) (Y := strType q [true] × (Fin q × Fin q)) *ᵥ
            Evaluation.Frames.tensorVec c
              (concatGen (listL k) ((KK).strCarrier [true]) (Y := Fin q × Fin q) *ᵥ
                Evaluation.Frames.tensorVec d Y)) := by
  rw [concatMid, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]

/-- **The middle contraction on concatenated pieces** (before the cuts): on `ε(a ⊗ b) ⊗ c ⊗ d ⊗ ε(e ⊗ f)` it is
`ε(a ⊗ ⟨b c, d e⟩ f)`, the list of the junction of `b c` and `d e` multiplying `f` from the left. -/
theorem middleConcat (a b e f : ListTupC M k × Fin q → ℂ) (c : ListTupC M k × strType q [false] → ℂ)
    (d : ListTupC M k × strType q [true] → ℂ) :
    ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ contrMid (q := q)) *ᵥ (concatMid M k *ᵥ
        Evaluation.Frames.tensorVec (εA *ᵥ Evaluation.Frames.tensorVec a b)
          (Evaluation.Frames.tensorVec c (Evaluation.Frames.tensorVec d (εA *ᵥ Evaluation.Frames.tensorVec e f)))) =
      εA *ᵥ Evaluation.Frames.tensorVec a (adjLeft (OF) (listL k)
        (junctionCap M k (firstProdColumn M k false [] b c) (lastProdColumn M k [] true d e)) *ᵥ f) := by
  funext ⟨h, i, j⟩
  set e' := adjRight (OF) (listL k) M.AR (fun g => f (g, j)) *ᵥ e with he'
  have hΨ : ∀ x : Fin q, (fun h' => (concatGen (listL k) M.AR (Y := strType q [false] × (strType q [true] × (Fin q × Fin q))) *ᵥ
      Evaluation.Frames.tensorVec b
        (concatGen (listL k) ((KK).strCarrier [false]) (Y := strType q [true] × (Fin q × Fin q)) *ᵥ
          Evaluation.Frames.tensorVec c
            (concatGen (listL k) ((KK).strCarrier [true]) (Y := Fin q × Fin q) *ᵥ
              Evaluation.Frames.tensorVec d (εA *ᵥ Evaluation.Frames.tensorVec e f))))
        (h', (x, (strOne false x, (strOne true x, (x, j)))))) =
      fun h' => (adjRight (OF) (listL k) ((KK).strCarrier [false])
        (fun g => lastProdColumn M k [] true d e' (g, strOne true x)) *ᵥ firstProdColumn M k false [] b c)
          (h', strOne false x) := by
    intro x
    funext h'
    rw [concatGen_mulVec_tensorVec, adjRight_firstProdColumn, firstProd_applyColumn]
    congr 2
    funext h''
    rw [concatGen_mulVec_tensorVec]
    congr 2
    funext g
    rw [concatGen_mulVec_tensorVec, lastProd_applyColumn]
    congr 2
    funext g'
    rw [concatGen_mulVec_tensorVec, he']
    rfl
  have hstep : ∀ x : Fin q,
      (concatGen (listL k) (M.AR.tensor M.AR) (Y := strType q [false] × (strType q [true] × (Fin q × Fin q))) *ᵥ
        Evaluation.Frames.tensorVec (εA *ᵥ Evaluation.Frames.tensorVec a b)
          (concatGen (listL k) ((KK).strCarrier [false]) (Y := strType q [true] × (Fin q × Fin q)) *ᵥ
            Evaluation.Frames.tensorVec c
              (concatGen (listL k) ((KK).strCarrier [true]) (Y := Fin q × Fin q) *ᵥ
                Evaluation.Frames.tensorVec d (εA *ᵥ Evaluation.Frames.tensorVec e f))))
        (h, ((i, x), (strOne false x, (strOne true x, (x, j))))) =
      (adjRight (OF) (listL k) M.AR (fun h' => (concatGen (listL k) M.AR
          (Y := strType q [false] × (strType q [true] × (Fin q × Fin q))) *ᵥ
        Evaluation.Frames.tensorVec b
          (concatGen (listL k) ((KK).strCarrier [false]) (Y := strType q [true] × (Fin q × Fin q)) *ᵥ
            Evaluation.Frames.tensorVec c
              (concatGen (listL k) ((KK).strCarrier [true]) (Y := Fin q × Fin q) *ᵥ
                Evaluation.Frames.tensorVec d (εA *ᵥ Evaluation.Frames.tensorVec e f))))
          (h', (x, (strOne false x, (strOne true x, (x, j)))))) *ᵥ a) (h, i) := by
    intro x
    rw [concatGen_assoc_apply, concatGen_mulVec_tensorVec]
  rw [contrMid_mulVec_apply, concatMid_tv, Finset.sum_congr rfl fun x _ => hstep x, concatGen_mulVec_tensorVec]
  rw [← Finset.sum_apply, ← Matrix.sum_mulVec, ← adjRight_finsum]
  congr 2
  funext h'
  rw [Finset.sum_apply]
  simp only [fun x => congrFun (hΨ x) h']
  rw [← junctionCap_apply, he', lastProd_adjRight, junctionCap_adjRight_nil, adjLeft_mulVec_apply']

/-- **The middle map on concatenated pieces** (15.contraction): on `ε(z₁ ⊗ z₂) ⊗ ȳ ⊗ y ⊗ ε(w₁ ⊗ w₂)` it is
`ε(l(p) z₁ ⊗ ⟨r(p) z₂ · ȳ, y · l(p) w₁⟩ r(p) w₂)`, the letters cut to the place. -/
theorem middleMap_apply (z₁ z₂ w₁ w₂ : ListTupC M k × Fin q → ℂ) (yb : ListTupC M k × strType q [false] → ℂ)
    (y : ListTupC M k × strType q [true] → ℂ) :
    middleMap M k r *ᵥ Evaluation.Frames.tensorVec (εA *ᵥ Evaluation.Frames.tensorVec z₁ z₂)
        (Evaluation.Frames.tensorVec yb (Evaluation.Frames.tensorVec y (εA *ᵥ Evaluation.Frames.tensorVec w₁ w₂))) =
      εA *ᵥ Evaluation.Frames.tensorVec (adjLeft (OF) (listL k) pR *ᵥ z₁)
        (adjLeft (OF) (listL k) (junctionCap M k
          (firstProdColumn M k false [] (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (returning (KK) (listL k) pR [false] *ᵥ yb))
          (lastProdColumn M k [] true (returning (KK) (listL k) pR [true] *ᵥ y) (adjLeft (OF) (listL k) pR *ᵥ w₁))) *ᵥ
          (adjRight (OF) (listL k) M.AR pR *ᵥ w₂)) := by
  rw [middleMap, ← Matrix.mulVec_mulVec, cutMid, kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec',
    kronecker_mulVec_tensorVec', transferProj_concat_mulVecColumn, transferProj_concat_mulVecColumn,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, middleConcat, transferProj_concat_mulVecColumn,
    adjLeft_adjLeft_mulVecColumn]
  congr 2
  rw [Matrix.mulVec_mulVec, ← adjLeft_adjRight_comm, ← Matrix.mulVec_mulVec, adjRight_adjRight_mulVecColumn]

end SymPlGH.Paper.Section15Steps.Corner
