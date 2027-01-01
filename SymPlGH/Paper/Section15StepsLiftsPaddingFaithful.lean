module

public import SymPlGH.Paper.Section15StepsLiftsUnique
public import SymPlGH.Paper.Section15StepsLiftsSecondWayRange

/-!
# Section 15.11, Lemma 15.40, second part: the padding is faithful

With lists adjoined, the padding `f⁺` of a map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` that commutes with the two
actions carries the list past the first leg `V`, applies `f` and carries it back, and is cut by the
padded strings returning to the place (`padMap`). Through the concatenation
`C_T : M ⊗ (𝒩 ⊗ T) ⊗ H → T⁺` this is `f⁺ = C_{T'} (M ⊗ f ⊗ H) C_T^*`; the partial trace over the two
legs of `C_{T'}^* f⁺ C_T` is `m² f`, `m = |S| |T| / q` the size of a fine class pair.

* `conjV`, `vpad`: a map of the list algebra carried past the leg `V`, `P_V^* (1 ⊗ A) P_V`, and the
  map `1 ⊗ f` of `𝒩 ⊗ V T` with the list carried past `V`; `adjRight_cons_vpad`: the right action on
  `𝒩 ⊗ V T` is the padding of the right action on `𝒩 ⊗ T`; `vpad_mul`: the padding is multiplicative.
* `strConcatV_one_kron`: `ε_{V,T'} (1 ⊗ f) = (1 ⊗ f) ε_{V,T}` for a map of left modules.
* `padConc_one_kron`: `C_{T'} (1 ⊗ f ⊗ 1) = f⁺ C_T`, before the cut by the place.
* `padMap_eq_padConc`: `padMap f = C_{T'} (M ⊗ f ⊗ H) C_T^*`.
* `ptr_legs_balance`: the partial trace over the two legs of `(M ⊗ f ⊗ H) C_T^* C_T` is `m m' f`.
* `paddingFaithful_of_traces`, `paddingFaithful_shore`: **Lemma 15.40, second part**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section VPad

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- **A map of the list algebra carried past the leg `V`**: `P_V^* (1 ⊗ A) P_V` on `𝒩 ⊗ V`. -/
def conjV (A : Matrix G G ℂ) : Matrix (G × Fin q) (G × Fin q) ℂ :=
  (F.framePassage (K.legCarrier true) sort)ᴴ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ A) *
    F.framePassage (K.legCarrier true) sort

theorem conjV_apply (A : Matrix G G ℂ) (g : G) (x : Fin q) (g' : G) (x' : Fin q) :
    conjV K sort A (g, x) (g', x') =
      ∑ v, ∑ z, ∑ z', star (F.framePassage (K.legCarrier true) sort (v, z) (g, x)) * A z z' *
        F.framePassage (K.legCarrier true) sort (v, z') (g', x') := by
  simp only [conjV, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]

theorem conjV_mul (A B : Matrix G G ℂ) : conjV K sort A * conjV K sort B = conjV K sort (A * B) := by
  have hu := CodeFamily.cablePass_unitary (fun i => (K.legCarrier true).pass (sort i))
    (fun i => (K.legCarrier true).magic (sort i))
  unfold conjV
  calc (F.framePassage (K.legCarrier true) sort)ᴴ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ A) *
        F.framePassage (K.legCarrier true) sort *
        ((F.framePassage (K.legCarrier true) sort)ᴴ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ B) *
          F.framePassage (K.legCarrier true) sort)
      = (F.framePassage (K.legCarrier true) sort)ᴴ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ A) *
        (F.framePassage (K.legCarrier true) sort * (F.framePassage (K.legCarrier true) sort)ᴴ) *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ B) * F.framePassage (K.legCarrier true) sort := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hu.1, Matrix.mul_one, Matrix.mul_assoc _ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ A),
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem conjV_sum {ι : Type} (s : Finset ι) (A : ι → Matrix G G ℂ) :
    conjV K sort (∑ i ∈ s, A i) = ∑ i ∈ s, conjV K sort (A i) := by
  have e : (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (∑ i ∈ s, A i) = ∑ i ∈ s, (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ A i := by
    ext a b
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  simp only [conjV, e, Matrix.mul_sum, Matrix.sum_mul]

/-- The right action on `𝒩 ⊗ V` is the right multiplication carried past `V`. -/
theorem adjRight_legV_conjV (η : G → ℂ) :
    adjRight F sort (K.legCarrier true) η = conjV K sort (listRight F sort η) :=
  adjRight_eq_conj sort (K.legCarrier true) η

/-- The block of a map of `𝒩 ⊗ S` at two coordinates of `S`. -/
def strCoordBlock {S S' : List Bool} (f : Matrix (G × strType q S') (G × strType q S) ℂ) (t : strType q S')
    (t' : strType q S) : Matrix G G ℂ :=
  Matrix.of fun z z' => f (z, t) (z', t')

/-- **The map `1 ⊗ f` of `𝒩 ⊗ V S`, the list carried past `V`.** -/
def vpad {S S' : List Bool} (f : Matrix (G × strType q S') (G × strType q S) ℂ) :
    Matrix (G × strType q (true :: S')) (G × strType q (true :: S)) ℂ :=
  Matrix.of fun a b => conjV K sort (strCoordBlock sort f a.2.2 b.2.2) (a.1, a.2.1) (b.1, b.2.1)

theorem vpad_apply {S S' : List Bool} (f : Matrix (G × strType q S') (G × strType q S) ℂ) (g : G) (x : Fin q)
    (t : strType q S') (g' : G) (x' : Fin q) (t' : strType q S) :
    vpad K sort f (g, (x, t)) (g', (x', t')) = conjV K sort (strCoordBlock sort f t t') (g, x) (g', x') := rfl

theorem strCoordBlock_mul {S S' S'' : List Bool} (A : Matrix (G × strType q S'') (G × strType q S') ℂ)
    (B : Matrix (G × strType q S') (G × strType q S) ℂ) (t : strType q S'') (t' : strType q S) :
    strCoordBlock sort (A * B) t t' = ∑ s, strCoordBlock sort A t s * strCoordBlock sort B s t' := by
  ext z z'
  simp only [strCoordBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **The padding by the first leg is multiplicative.** -/
theorem vpad_mul {S S' S'' : List Bool} (A : Matrix (G × strType q S'') (G × strType q S') ℂ)
    (B : Matrix (G × strType q S') (G × strType q S) ℂ) :
    vpad K sort A * vpad K sort B = vpad K sort (A * B) := by
  ext ⟨g, x, t⟩ ⟨g', x', t'⟩
  rw [vpad_apply, strCoordBlock_mul, conjV_sum]
  simp only [← conjV_mul, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, sum_strCons true S']
  simp only [vpad_apply]
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

/-- The blocks of the right action are right multiplications by the element carried back. -/
theorem strCoordBlock_adjRight (T : List Bool) (η : G → ℂ) (t t' : strType q T) :
    strCoordBlock sort (adjRight F sort (K.strCarrier T) η) t t' = listRight F sort (backThrough K sort T t t' η) := by
  ext z z'
  simp only [strCoordBlock, Matrix.of_apply, adjRight, rightActM, listRight, rightMulM, backThrough,
    Matrix.conjTranspose_apply]

/-- **The right action on `𝒩 ⊗ V T` is the padding of the right action on `𝒩 ⊗ T`.** -/
theorem adjRight_cons_vpad (T : List Bool) (η : G → ℂ) :
    adjRight F sort (K.strCarrier (true :: T)) η = vpad K sort (adjRight F sort (K.strCarrier T) η) := by
  ext ⟨g, x, t⟩ ⟨g', x', t'⟩
  rw [adjRight_cons_apply, vpad_apply, strCoordBlock_adjRight, adjRight_legV_conjV]

/-- The padding of a map of right modules is a map of right modules. -/
theorem vpad_adjRight {S S' : List Bool} (f : Matrix (G × strType q S') (G × strType q S) ℂ)
    (hr : ∀ η, f * adjRight F sort (K.strCarrier S) η = adjRight F sort (K.strCarrier S') η * f) (η : G → ℂ) :
    vpad K sort f * adjRight F sort (K.strCarrier (true :: S)) η =
      adjRight F sort (K.strCarrier (true :: S')) η * vpad K sort f := by
  rw [adjRight_cons_vpad, adjRight_cons_vpad, vpad_mul, vpad_mul, hr]

/-- `L(e_w)` in coordinates. -/
theorem listLeft_single_apply (w z k : G) : listLeft F sort (Pi.single w 1) z k = F.frameMul sort z (w, k) := by
  simp only [listLeft, leftMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `R(e_w)` in coordinates. -/
theorem listRight_single_apply (w z k : G) : listRight F sort (Pi.single w 1) z k = F.frameMul sort z (k, w) := by
  simp only [listRight, rightMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For a map of left modules, a block followed by a right multiplication is a right multiplication. -/
theorem strCoordBlock_mul_listRight {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f) (t : strType q T') (t' : strType q T) (n : G) :
    strCoordBlock sort f t t' * listRight F sort (Pi.single n 1) = listRight F sort (fun k => f (k, t) (n, t')) := by
  ext z w
  have h := congrFun (congrFun (hl (Pi.single w 1)) (z, t)) (n, t')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, adjLeft, Matrix.kroneckerMap_apply, Matrix.one_apply,
    listLeft_single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [Matrix.mul_apply, strCoordBlock, Matrix.of_apply, listRight_single_apply]
  simp only [listRight, rightMulM, Matrix.of_apply]
  rw [h]

/-- **The concatenation with the first leg carries `1 ⊗ f` to its padding**, for a map of left modules:
`ε_{V,T'} (1 ⊗ f) = (1 ⊗ f) ε_{V,T}`. -/
theorem strConcatV_one_kron {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f) :
    strConcatTo K sort [true] T' (true :: T') rfl *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) =
      vpad K sort f * strConcatTo K sort [true] T (true :: T) rfl := by
  ext ⟨g, x, t⟩ ⟨⟨n, x₀, u₀⟩, ⟨n', t'⟩⟩
  have hr := isRightActionOf_adjRight (Y := Fin q) (sort := sort) (K.legCarrier true)
  have lhs : (strConcatTo K sort [true] T' (true :: T') rfl *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f)) (g, (x, t)) ((n, (x₀, u₀)), (n', t')) =
      ∑ k, adjRight F sort (K.legCarrier true) (Pi.single k 1) (g, x) (n, x₀) * f (k, t) (n', t') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ((n, (x₀, u₀)) : G × strType q [true]) (fun a _ ha => Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha]) (by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single t (fun s _ hs => by
      rw [Matrix.kroneckerMap_apply]; erw [strConcat_one_apply]; simp [Ne.symm hs]) (by simp)]
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    erw [strConcat_one_apply]
    simp only [↓reduceIte, mul_one]
  have rhs : (vpad K sort f * strConcatTo K sort [true] T (true :: T) rfl) (g, (x, t)) ((n, (x₀, u₀)), (n', t')) =
      (conjV K sort (strCoordBlock sort f t t') * conjV K sort (listRight F sort (Pi.single n' 1))) (g, x) (n, x₀) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_strCons true T]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single t' (fun c _ hc => by erw [strConcat_one_apply]; simp [hc]) (by simp)]
    erw [strConcat_one_apply]
    simp only [↓reduceIte, mul_one]
    rw [vpad_apply, adjRight_legV_conjV]
  rw [lhs, rhs, conjV_mul, strCoordBlock_mul_listRight sort f hl, ← adjRight_legV_conjV,
    hr.expand (fun k => f (k, t) (n', t'))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end VPad

/-! ### The concatenation of the padding carries `1 ⊗ f ⊗ 1` to the padding -/

section Concat

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- `Φ (A ⊗ 1) = (A ⊗ 1) Φ` for a map `A` of right modules between two first strings. -/
theorem concatSplit_kron_one (S S₂ S' : List Bool) (A : Matrix (G × strType q S₂) (G × strType q S) ℂ)
    (hA : ∀ η, A * adjRight F sort (K.strCarrier S) η = adjRight F sort (K.strCarrier S₂) η * A) :
    concatSplit K sort S₂ S' * (A ⊗ₖ (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) =
      (A ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)) * concatSplit K sort S S' := by
  have e1 : concatSplit K sort S₂ S' * (A ⊗ₖ (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) =
      Matrix.of fun p r => (adjRight F sort (K.strCarrier S₂) (Pi.single r.2.1 1) * A :
        Matrix (G × strType q S₂) (G × strType q S) ℂ) p.1 r.1 * if p.2 = r.2.2 then 1 else 0 := by
    ext ⟨q0, s0⟩ ⟨q1, ⟨b, s'⟩⟩
    by_cases h : s0 = s' <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, concatSplit_apply, Matrix.one_apply, h, Finset.sum_mul]
  have e2 : (A ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)) * concatSplit K sort S S' =
      Matrix.of fun p r => (A * adjRight F sort (K.strCarrier S) (Pi.single r.2.1 1) :
        Matrix (G × strType q S₂) (G × strType q S) ℂ) p.1 r.1 * if p.2 = r.2.2 then 1 else 0 := by
    ext ⟨q0, s0⟩ ⟨q1, ⟨b, s'⟩⟩
    by_cases h : s0 = s' <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, concatSplit_apply, Matrix.one_apply, h, Finset.sum_mul]
  rw [e1, e2]
  simp only [hA]

/-- **The concatenation carries a map of right modules of the first string**:
`ε_{S₂,S'} (A ⊗ 1) = (A ⊗ 1) ε_{S,S'}`. -/
theorem strConcat_kron_one (S S₂ S' : List Bool) (A : Matrix (G × strType q S₂) (G × strType q S) ℂ)
    (hA : ∀ η, A * adjRight F sort (K.strCarrier S) η = adjRight F sort (K.strCarrier S₂) η * A) :
    strConcat K sort S₂ S' * (A ⊗ₖ (1 : Matrix (G × strType q S') (G × strType q S') ℂ)) =
      (A ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)).submatrix (strSplit sort S₂ S') (strSplit sort S S') *
        strConcat K sort S S' := by
  rw [strConcat_submatrix_mul, strConcat_eq_submatrix K sort S S',
    ← Matrix.submatrix_mul _ _ _ _ id (strSplit sort S S').bijective, concatSplit_kron_one K sort S S₂ S' A hA]

/-- **The padding before the cut by the place**: `1 ⊗ f ⊗ 1` on `𝒩 ⊗ V T Vᵛ`, the list carried past `V`. -/
def padCore {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ) :
    Matrix (G × strType q (padded T')) (G × strType q (padded T)) ℂ :=
  (vpad K sort f ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ)).submatrix
    (strSplit sort (true :: T') [false]) (strSplit sort (true :: T) [false])

/-- **`C_{T'} (1 ⊗ f ⊗ 1) = f⁺ C_T`** for a map `f` that commutes with the two actions. -/
theorem padConc_one_kron {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f)
    (hr : ∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f) :
    padConc K sort T' * (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      padCore K sort f * padConc K sort T := by
  have hA : strConcatTo K sort (true :: T') [false] (padded T') rfl *
      (vpad K sort f ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      padCore K sort f * strConcatTo K sort (true :: T) [false] (padded T) rfl :=
    strConcat_kron_one K sort (true :: T) (true :: T') [false] (vpad K sort f) (vpad_adjRight K sort f hr)
  have hB := strConcatV_one_kron K sort f hl
  unfold padConc
  calc strConcatTo K sort (true :: T') [false] (padded T') rfl *
        (strConcatTo K sort [true] T' (true :: T') rfl ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))
      = strConcatTo K sort (true :: T') [false] (padded T') rfl *
        ((strConcatTo K sort [true] T' (true :: T') rfl * ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f)) ⊗ₖ
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) * 1)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
    _ = strConcatTo K sort (true :: T') [false] (padded T') rfl *
        (vpad K sort f ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        (strConcatTo K sort [true] T (true :: T) rfl ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
        rw [hB, Matrix.mul_kronecker_mul, Matrix.mul_assoc]
    _ = _ := by rw [hA, Matrix.mul_assoc]

end Concat

/-! ### The padding through the concatenation -/

section Padding

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

theorem paddedEquiv_mk (T : List Bool) (v : Fin q) (t : strType q T) (w : Fin q) :
    paddedEquiv T (v, (strAppendEquiv T [false]).symm (t, (w, ()))) = (v, (t, w)) := by
  change (v, ((Equiv.refl (strType q T)).prodCongr (Equiv.prodPUnit (Fin q)))
    ((strAppendEquiv T [false]) ((strAppendEquiv T [false]).symm (t, (w, ()))))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem strSplit_padded_mk (T : List Bool) (g : G) (v : Fin q) (t : strType q T) (w : Fin q) :
    strSplit sort (true :: T) [false] (g, (v, (strAppendEquiv T [false]).symm (t, (w, ())))) =
      ((g, (v, t)), (w, ())) := by
  change (Equiv.prodAssoc _ _ _).symm (g, (Equiv.prodAssoc _ _ _).symm
    (v, strAppendEquiv T [false] ((strAppendEquiv T [false]).symm (t, (w, ()))))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem padCore_apply {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ) (g : G) (v : Fin q)
    (t : strType q T') (w : Fin q) (g' : G) (v' : Fin q) (t' : strType q T) (w' : Fin q) :
    padCore K sort f (g, (v, (strAppendEquiv T' [false]).symm (t, (w, ()))))
        (g', (v', (strAppendEquiv T [false]).symm (t', (w', ())))) =
      vpad K sort f (g, (v, t)) (g', (v', t')) * (if w = w' then 1 else 0) := by
  simp only [padCore, Matrix.submatrix_apply]
  rw [strSplit_padded_mk, strSplit_padded_mk]
  show vpad K sort f (g, (v, t)) (g', (v', t')) *
    (1 : Matrix (strType q [false]) (strType q [false]) ℂ) (w, ()) (w', ()) = _
  congr 1
  by_cases h : w = w'
  · subst h; rw [if_pos rfl]; exact Matrix.one_apply_eq _
  · rw [if_neg h]; exact Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))

/-- **The padding is the padding before the cut, cut by the place**: `padMap f = Π' f⁺ Π`. -/
theorem padMap_eq_core (pc : G → ℂ) {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ) :
    padMap K sort pc f = returning K sort pc (padded T') * padCore K sort f * returning K sort pc (padded T) := by
  dsimp only [padMap]
  congr 2
  ext ⟨g, v, rest⟩ ⟨g', v', rest'⟩
  obtain ⟨⟨t, w, ⟨⟩⟩, rfl⟩ := (strAppendEquiv T' [false]).symm.surjective rest
  obtain ⟨⟨t', w', ⟨⟩⟩, rfl⟩ := (strAppendEquiv T [false]).symm.surjective rest'
  rw [padCore_apply]
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  rw [paddedEquiv_mk, paddedEquiv_mk]
  simp only [vpad_apply, conjV_apply, strCoordBlock, Matrix.of_apply]
  by_cases hw : w = w'
  · subst hw
    simp only [↓reduceIte, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    refine Finset.sum_congr rfl fun v0 _ => ?_
    rw [Finset.sum_eq_single v0 (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hb]) (by simp)]
    simp only [↓reduceIte]
  · simp [hw]

variable {sort}

/-- `Π Π = Π` from the idempotence of the two actions of the place. -/
theorem returning_idem_of_actions (pc : G → ℂ) (T : List Bool)
    (hL : adjLeft (Y := strType q T) F sort pc * adjLeft F sort pc = adjLeft F sort pc)
    (hR : adjRight F sort (K.strCarrier T) pc * adjRight F sort (K.strCarrier T) pc =
      adjRight F sort (K.strCarrier T) pc) :
    returning K sort pc T * returning K sort pc T = returning K sort pc T := by
  unfold returning returnProj
  calc adjLeft F sort pc * adjRight F sort (K.strCarrier T) pc * (adjLeft F sort pc * adjRight F sort (K.strCarrier T) pc)
      = adjLeft F sort pc * (adjRight F sort (K.strCarrier T) pc * adjLeft F sort pc) *
          adjRight F sort (K.strCarrier T) pc := by simp only [Matrix.mul_assoc]
    _ = adjLeft F sort pc * (adjLeft F sort pc * adjRight F sort (K.strCarrier T) pc) *
          adjRight F sort (K.strCarrier T) pc := by rw [adjLeft_adjRight_comm]
    _ = _ := by rw [← Matrix.mul_assoc, hL, Matrix.mul_assoc, hR]

/-- **The padding through the concatenation**: `padMap f = C_{T'} (M ⊗ f ⊗ H) C_T^*` for a map `f` that
commutes with the two actions, at a place whose strings returning to it are cut by projections. -/
theorem padMap_eq_padConc (pc : G → ℂ) {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f)
    (hr : ∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f)
    (hRR : returning K sort pc (padded T) * returning K sort pc (padded T) = returning K sort pc (padded T)) :
    padMap K sort pc f = padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) *
      (padConc K sort T)ᴴ := by
  set C := padConc K sort T
  set C' := padConc K sort T'
  set Q := padCore K sort f
  set Rt := returning K sort pc (padded T)
  set Rt' := returning K sort pc (padded T')
  set O := ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
    (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)
  set L := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) ⊗ₖ legHs K sort pc
  set L' := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)) ⊗ₖ legHs K sort pc
  have hCO : C' * O = Q * C := padConc_one_kron K sort f hl hr
  have hRC : Rt * C = C * L := returning_padConc K sort pc T
  have hRC' : Rt' * C' = C' * L' := returning_padConc K sort pc T'
  have hW1 : (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc = O * L := by
    simp only [O, L, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hW2 : (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc = L' * O := by
    simp only [O, L', ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hCC : C * Cᴴ = 1 := padConc_coisometry_gen K sort T
  have key1 : Q * Rt = C' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * Cᴴ := by
    calc Q * Rt = Q * Rt * (C * Cᴴ) := by rw [hCC, Matrix.mul_one]
      _ = Q * C * L * Cᴴ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc Q, hRC]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hCO, hW1]; simp only [Matrix.mul_assoc]
  have key2 : Rt' * Q = Q * Rt := by
    calc Rt' * Q = Rt' * Q * (C * Cᴴ) := by rw [hCC, Matrix.mul_one]
      _ = Rt' * C' * O * Cᴴ := by rw [Matrix.mul_assoc Rt' Q, ← Matrix.mul_assoc Q, ← hCO]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRC', key1, hW2]; simp only [Matrix.mul_assoc]
  rw [padMap_eq_core, key2, Matrix.mul_assoc, hRR, key1]

end Padding

/-! ### The partial trace over the two legs -/

section Trace

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {A B X X' X₂ Y : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X₂]
  [DecidableEq X₂] [Fintype Y] [DecidableEq Y]

theorem coUnit_smul_left_sum {lX : (F.Tup sort → ℂ) → Matrix X X ℂ} (hl : IsLeftActionOf sort lX) :
    ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p • lX (Pi.single p.2 1) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← leftAction_unit_sum sort hl]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [← Finset.sum_smul, coUnit_sum_fst, one_smul]

theorem coUnit_smul_right_sum {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} (hr : IsRightActionOf sort rX) :
    ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p • rX (Pi.single p.1 1) = 1 := by
  rw [Fintype.sum_prod_type, ← rightAction_unit_sum sort hr]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.sum_smul, coUnit_sum_snd, one_smul]

/-- **The partial trace over the two legs**: `∂_{M,H}[(P ⊗ f ⊗ Q)(bal(r_A, l_X) ⊗ 1)(1 ⊗ bal(r_X, l_B))] = m m' f`
when `Tr(P r_A(e_a)) = m` and `Tr(l_B(e_b) Q) = m'` for every `a`, `b`. -/
theorem ptr_legs_balance (Pm : Matrix A A ℂ) (Qm : Matrix B B ℂ) (rA : (F.Tup sort → ℂ) → Matrix A A ℂ)
    {lX rX : (F.Tup sort → ℂ) → Matrix X X ℂ} (lB : (F.Tup sort → ℂ) → Matrix B B ℂ)
    (hl : IsLeftActionOf sort lX) (hr : IsRightActionOf sort rX) (m m' : ℂ)
    (hM : ∀ a, (Pm * rA (Pi.single a 1)).trace = m) (hH : ∀ b, (lB (Pi.single b 1) * Qm).trace = m')
    (f : Matrix X' X ℂ) :
    ptrL (ptrR (((Pm ⊗ₖ f) ⊗ₖ Qm) * ((balanceWith sort rA lX ⊗ₖ (1 : Matrix B B ℂ)) *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort rX lB).submatrix (Equiv.prodAssoc A X B)
        (Equiv.prodAssoc A X B)))) = (m * m') • f := by
  set c := coUnit (F.frameMul sort) (F.frameUnit sort)
  have hS : (balanceWith sort rA lX ⊗ₖ (1 : Matrix B B ℂ)) *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort rX lB).submatrix (Equiv.prodAssoc A X B) (Equiv.prodAssoc A X B) =
      ∑ p : F.Tup sort × F.Tup sort, ∑ p' : F.Tup sort × F.Tup sort, (c p * c p') •
        ((rA (Pi.single p.1 1) ⊗ₖ (lX (Pi.single p.2 1) * rX (Pi.single p'.1 1))) ⊗ₖ lB (Pi.single p'.2 1)) := by
    unfold balanceWith
    rw [sum_smul_kronecker_left, sum_smul_kronecker_right, submatrix_sum_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [one_kron_kron_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hS, Matrix.mul_sum, ptrR_sum, ptrL_sum]
  simp only [Matrix.mul_sum, ptrR_sum, ptrL_sum, Matrix.mul_smul, ptrR_smul, ptrL_smul,
    ← Matrix.mul_kronecker_mul, ptrR_kron, ptrL_kron, hM]
  simp only [Matrix.trace_mul_comm Qm, hH, smul_smul]
  calc ∑ p : F.Tup sort × F.Tup sort, ∑ p' : F.Tup sort × F.Tup sort,
        (c p * c p' * (m' * m)) • (f * (lX (Pi.single p.2 1) * rX (Pi.single p'.1 1)))
      = (m * m') • (f * ((∑ p : F.Tup sort × F.Tup sort, c p • lX (Pi.single p.2 1)) *
          ∑ p' : F.Tup sort × F.Tup sort, c p' • rX (Pi.single p'.1 1))) := by
        simp only [Finset.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
        congr 1
        ring
    _ = _ := by rw [coUnit_smul_left_sum sort hl, coUnit_smul_right_sum sort hr, Matrix.one_mul, Matrix.mul_one]

/-- `B` carries a map of right modules of the first factor. -/
theorem balanceWith_kron_one {rX : (F.Tup sort → ℂ) → Matrix X X ℂ} {rX₂ : (F.Tup sort → ℂ) → Matrix X₂ X₂ ℂ}
    {lY : (F.Tup sort → ℂ) → Matrix Y Y ℂ} {A' : Matrix X₂ X ℂ} (hA : ∀ η, A' * rX η = rX₂ η * A') :
    (A' ⊗ₖ (1 : Matrix Y Y ℂ)) * balanceWith sort rX lY = balanceWith sort rX₂ lY * (A' ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

/-- `B` carries a map of left modules of the second factor. -/
theorem balanceWith_one_kron {rY : (F.Tup sort → ℂ) → Matrix Y Y ℂ} {lX : (F.Tup sort → ℂ) → Matrix X X ℂ}
    {lX₂ : (F.Tup sort → ℂ) → Matrix X₂ X₂ ℂ} {A' : Matrix X₂ X ℂ} (hA : ∀ η, A' * lX η = lX₂ η * A') :
    ((1 : Matrix Y Y ℂ) ⊗ₖ A') * balanceWith sort rY lX = balanceWith sort rY lX₂ * ((1 : Matrix Y Y ℂ) ⊗ₖ A') := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, hA, Matrix.one_mul, Matrix.mul_one]

end Trace

/-! ### Lemma 15.40, second part -/

section Faithful

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {n : ℕ} {sort : Fin (n + 2) → Bool}

local notation "G" => F.Tup sort

/-- **`M ⊗ f ⊗ H` intertwines the Gram matrices of the concatenations**:
`C_{T'}^* C_{T'} (M ⊗ f ⊗ H) = (M ⊗ f ⊗ H) C_T^* C_T` for a map `f` that commutes with the two actions. -/
theorem padConc_gram_mul (pc : G → ℂ) {T T' : List Bool} (f : Matrix (G × strType q T') (G × strType q T) ℂ)
    (hl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f)
    (hr : ∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f) :
    (padConc K sort T')ᴴ * padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) =
      ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * ((padConc K sort T)ᴴ * padConc K sort T) := by
  rw [padConc_gram, padConc_gram]
  have hb1 : (legMs (q := q) sort pc ⊗ₖ f) *
      balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T) F sort) =
      balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T') F sort) *
        (legMs (q := q) sort pc ⊗ₖ f) := by
    have hk : legMs (q := q) sort pc ⊗ₖ f =
        (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)) *
          ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have h1 := balanceWith_one_kron sort (rY := adjRight F sort (K.strCarrier [true]))
      (lX := adjLeft (Y := strType q T) F sort) (lX₂ := adjLeft (Y := strType q T') F sort) hl
    have h2 := balanceWith_commute_left (sort := sort) (rX := adjRight F sort (K.strCarrier [true]))
      (lX' := adjLeft (Y := strType q T') F sort) (A := legMs (q := q) sort pc)
      (fun η => adjLeft_adjRight_comm F sort (K.strCarrier [true]) pc η)
    rw [hk, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
  have h1 : ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) *
      (balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T) F sort) ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (balanceWith sort (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T') F sort) ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hb1, Matrix.mul_one, Matrix.one_mul]
  have hb2 : (f ⊗ₖ legHs K sort pc) *
      balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft (Y := strType q [false]) F sort) =
      balanceWith sort (adjRight F sort (K.strCarrier T')) (adjLeft (Y := strType q [false]) F sort) *
        (f ⊗ₖ legHs K sort pc) := by
    have hk : f ⊗ₖ legHs K sort pc = (f ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ legHs K sort pc) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hH := balanceWith_commute_right (sort := sort) (rX := adjRight F sort (K.strCarrier T))
      (lX' := adjLeft (Y := strType q [false]) F sort) (A := legHs K sort pc)
      (fun η => (adjLeft_adjRight_comm F sort _ η pc).symm)
    have hF := balanceWith_kron_one sort (rX := adjRight F sort (K.strCarrier T))
      (rX₂ := adjRight F sort (K.strCarrier T')) (lY := adjLeft (Y := strType q [false]) F sort) hr
    rw [hk, Matrix.mul_assoc, hH, ← Matrix.mul_assoc, hF, Matrix.mul_assoc]
  have hWeq : ∀ {S : List Bool} (g : Matrix (G × strType q T') (G × strType q S) ℂ),
      (legMs (q := q) sort pc ⊗ₖ g) ⊗ₖ legHs K sort pc =
        (legMs (q := q) sort pc ⊗ₖ (g ⊗ₖ legHs K sort pc)).submatrix (Equiv.prodAssoc _ _ _)
          (Equiv.prodAssoc _ _ _) := by
    intro S g
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [Matrix.kroneckerMap_apply, mul_assoc]
  have h2 : ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) *
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft (Y := strType q [false]) F sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        balanceWith sort (adjRight F sort (K.strCarrier T')) (adjLeft (Y := strType q [false]) F sort)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) := by
    rw [hWeq f, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hb2, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc]

/-- **The padding is faithful** (Lemma 15.40, second part), at a place whose strings returning to it are cut
by projections and whose legs have the traces `m`, `m'` against the actions of the basis of the list
algebra, `m m' ≠ 0`. -/
theorem paddingFaithful_of_traces (pc : G → ℂ)
    (hRR : ∀ T : List Bool, returning K sort pc (padded T) * returning K sort pc (padded T) =
      returning K sort pc (padded T)) (m m' : ℂ) (hmm : m * m' ≠ 0)
    (hM : ∀ e, (legMs sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m') :
    paddingFaithful_statement K sort pc := by
  intro T T' f hl hr h0
  rw [padMap_eq_padConc K pc f hl hr (hRR T)] at h0
  have hG : (padConc K sort T)ᴴ * padConc K sort T * ((padConc K sort T)ᴴ * padConc K sort T) =
      (padConc K sort T)ᴴ * padConc K sort T := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (padConc K sort T), padConc_coisometry_gen, Matrix.one_mul]
  have hz : ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * ((padConc K sort T)ᴴ * padConc K sort T) = 0 := by
    calc ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * ((padConc K sort T)ᴴ * padConc K sort T)
        = ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * ((padConc K sort T)ᴴ * padConc K sort T) *
            ((padConc K sort T)ᴴ * padConc K sort T) := by rw [Matrix.mul_assoc, hG]
      _ = (padConc K sort T')ᴴ * padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) *
            ((padConc K sort T)ᴴ * padConc K sort T) := by rw [padConc_gram_mul K pc f hl hr]
      _ = (padConc K sort T')ᴴ * (padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) *
            (padConc K sort T)ᴴ) * padConc K sort T := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have key := ptr_legs_balance sort (legMs (q := q) sort pc) (legHs K sort pc) (adjRight F sort (K.strCarrier [true]))
    (adjLeft (Y := strType q [false]) F sort) (isLeftActionOf_adjLeft (Y := strType q T) (sort := sort))
    (isRightActionOf_adjRight (K.strCarrier T)) m m' hM hH f
  rw [← padConc_gram, hz] at key
  have h1 : (m * m') • f = 0 := by
    rw [← key]
    ext i j
    simp [ptrL, ptrR]
  exact (smul_eq_zero.mp h1).resolve_left hmm

end Faithful

section Shore

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **Lemma 15.40, second part (the padding is faithful)**, at the matrices of the shores and a place of the
distinguished classes: a map between strings with lists adjoined that commutes with the two actions and
whose padding at the place vanishes is zero. -/
theorem paddingFaithful_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)
    (lnum rnum : Fin N) (hl : sort lnum = false) (hr : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum))
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) :
    paddingFaithful_statement (shoreKindCharts M) sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) := by
  have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  have hpc : IsPlace M sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) :=
    ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩
  obtain ⟨hL, hR, -⟩ := isPlace_facts hpc
  have hm := shore_size_ne_zero M
  exact paddingFaithful_of_traces (shoreKindCharts M) _
    (fun T => returning_idem_of_actions (shoreKindCharts M) _ (padded T) (hL _).1 (hR _ _).1) _ _ (mul_ne_zero hm hm)
    (legM_trace_shore M sort lnum rnum hl hr a b ha hb) (legH_trace_shore M sort lnum rnum hl hr a b ha hb)

/-- **Lemma 15.40, second part**, at a place `p_c`. -/
theorem paddingFaithful_place (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) :
    paddingFaithful_statement (shoreKindCharts M) sort pc := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  exact paddingFaithful_shore M sort lnum rnum hl hr a b ha hb

end Shore

end SymPlGH.Paper.Section15Steps
