module

public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15BundlesLabelsActHatMul
public import SymPlGH.Paper.Section15PairsOfLoopsProductRange
public import SymPlGH.Paper.Section15LoopsEqualizer
public import SymPlGH.Paper.FrobCupSaturation

/-!
# Lemma 15.68: the Gram of the action of the pairs of loops on the doubled wire

Lemma 15.68 (the adjoint of the action), Lemmas 15.61, 15.65, 15.67.

The matrices `ŵ` of the coordinates of the doubled wire are orthogonal, of squared norm `1/ν`
(`trace_loopHat_conjTranspose_mul`), so the cup of the doubled wire carries `ŵ_a` to its adjoint
(`sum_loopCupV_smul_loopHat`).

For an isometry `ι` onto the range of the pairs of loops, the product of pairs is `v (ι ⊗ ι) = (m ⊗ m) W`, where
`W = D (ι ⊗ ι)` passes the first pair across the first letter of the second (`pairPassMap`, `pairsMul_iota_eq`).
`W` is an isometry (`pairPassMap_iso`), and its middle pair stays in the range of the pairs of loops
(`pairPassMap_cut`). Let `A = (1 ⊗ E_J ⊗ 1)(Ω ⊗ Ω)` be the two cups of the doubled wire, cut in the middle by the
pairs of loops (`pairCupCut`). Then `A^* A = dim J` and `W^* A` is the cup of `J`, so `A = W m_J^* u_J`
(`FrobCode.eq_isometry_mul_cup`), and `(m ⊗ m) A = c 𝟙`. Read through the matrices of the coordinates this gives
**`Σ_x a(x) a(x)^* = c 1`** for the action `a` of the pairs (`pairHatAct_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### The matrices of the coordinates of the doubled wire are orthogonal -/

/-- The matrices of the fine classes of one side are orthogonal idempotents. -/
theorem fineCornerOf_mul (b : Bool) (u u' : fineWire d b) :
    fineCornerOf d b u * fineCornerOf d b u' = if u = u' then fineCornerOf d b u else 0 := by
  have had : Hc.IsHadamard := X.core ▸ X.hadamard
  cases b
  · exact fineRowCorner_mul CR u u'
  · exact fineColumnCorner_mul CL had u u'

/-- The matrices of the fine classes are self-adjoint. -/
theorem fineCornerOf_conjTranspose (b : Bool) (u : fineWire d b) : (fineCornerOf d b u)ᴴ = fineCornerOf d b u := by
  cases b
  · exact fineRowCorner_hermitian CR u
  · exact fineColumnCorner_hermitian CL u

variable (S T) in
/-- The real number `1/ν`, `ν` the fine host norm. -/
def loopHatNorm : ℝ :=
  ((Fintype.card (Fin q) : ℝ) * ((Fintype.card (Width S) : ℝ)⁻¹ * (Fintype.card (Width T) : ℝ)⁻¹))⁻¹

theorem loopHatNorm_eq : ((loopHatNorm S T : ℝ) : ℂ) = (fineHostNorm S T)⁻¹ := by
  rw [loopHatNorm, fineHostNorm]
  push_cast
  rfl

/-- The product of a fine class of each side has the trace `1/ν`. -/
theorem trace_fineCornerOf_mul (b : Bool) (v : fineWire d (!b)) (u : fineWire d b) :
    (fineCornerOf d (!b) v * fineCornerOf d b u).trace = ((loopHatNorm S T : ℝ) : ℂ) := by
  have had : Hc.IsHadamard := X.core ▸ X.hadamard
  rw [loopHatNorm_eq]
  cases b
  · have h := fineCorners_trace CR CL had u v
    show (fineColumnCorner CL v * fineRowCorner CR u).trace = (fineHostNorm S T)⁻¹
    rw [Matrix.trace_mul_comm]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)
  · have h := fineCorners_trace CR CL had v u
    show (fineRowCorner CR v * fineColumnCorner CL u).trace = (fineHostNorm S T)⁻¹
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)

/-- **The matrices of the coordinates of the doubled wire are orthogonal**, of squared norm `1/ν`. -/
theorem trace_loopHat_conjTranspose_mul (b : Bool) (w w' : stringWire d (loopWord b)) :
    ((loopHat d b w)ᴴ * loopHat d b w').trace = if w = w' then ((loopHatNorm S T : ℝ) : ℂ) else 0 := by
  have hww : (w = w') ↔ (w.1 = w'.1 ∧ w.2.1 = w'.2.1) := by
    rw [← (loopPair d b).apply_eq_iff_eq, loopPair_apply, loopPair_apply, Prod.ext_iff]
  unfold loopHat
  rw [Matrix.conjTranspose_mul, fineCornerOf_conjTranspose, fineCornerOf_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (fineCornerOf d b w.1), fineCornerOf_mul]
  by_cases h1 : w.1 = w'.1
  · rw [if_pos h1, Matrix.trace_mul_comm, Matrix.mul_assoc, fineCornerOf_mul]
    by_cases h2 : w'.2.1 = w.2.1
    · rw [if_pos h2, Matrix.trace_mul_comm, trace_fineCornerOf_mul, if_pos (hww.2 ⟨h1, h2.symm⟩)]
    · rw [if_neg h2, Matrix.mul_zero, Matrix.trace_zero, if_neg fun h => h2 (hww.1 h).2.symm]
  · rw [if_neg h1, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, if_neg fun h => h1 (hww.1 h).1]

/-- **The cup of the doubled wire carries the matrix of a coordinate to its adjoint**: `Σ_x V(x, a) ŵ_x = ŵ_a^*`. -/
theorem sum_loopCupV_smul_loopHat (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) (b : Bool)
    (a : stringWire d (loopWord b)) :
    ∑ x, loopCupV d b x a • loopHat d b x = (loopHat d b a)ᴴ :=
  SymPlGH.Evaluation.Odd.Codes.hat_adjoint_eq_sum_cup (loopMul d b) (loopCupV d b) (loopMul_adj_ones d b)
    (loopCupV_unitary d b) (loopCupV_symm d b) (loopHat d b) (loopHatNorm S T) (loopHat_mul d F G b)
    (sum_loopHat d b) (trace_loopHat_conjTranspose_mul d b) a

/-! ### Regrouping finite sums -/

section Perm

variable {α β γ δ ε M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [AddCommMonoid M]

/-- Five finite sums regrouped: `(a, b, c, d, e) ↦ (d, e, c, b, a)`. -/
theorem sum_perm₅ (f : α → β → γ → δ → ε → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ d, ∑ e, ∑ c, ∑ b, ∑ a, f a b c d e := by
  have h1 : ∑ t : α × β × γ × δ × ε, f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ t : δ × ε × γ × β × α, f t.2.2.2.2 t.2.2.2.1 t.2.2.1 t.1 t.2.1 =
      ∑ d, ∑ e, ∑ c, ∑ b, ∑ a, f a b c d e := by simp only [Fintype.sum_prod_type]
  rw [← h1, ← h2]
  exact Fintype.sum_equiv
    { toFun := fun t => (t.2.2.2.1, t.2.2.2.2, t.2.2.1, t.2.1, t.1)
      invFun := fun s => (s.2.2.2.2, s.2.2.2.1, s.2.2.1, s.1, s.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Four finite sums regrouped: `(a, b, c, d) ↦ (b, d, a, c)`. -/
theorem sum_perm₄ (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := by
  have h1 : ∑ t : α × β × γ × δ, f t.1 t.2.1 t.2.2.1 t.2.2.2 = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ t : β × δ × α × γ, f t.2.2.1 t.1 t.2.2.2 t.2.1 = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := by
    simp only [Fintype.sum_prod_type]
  rw [← h1, ← h2]
  exact Fintype.sum_equiv
    { toFun := fun t => (t.2.1, t.2.2.2, t.1, t.2.2.1)
      invFun := fun s => (s.2.2.1, s.1, s.2.2.2, s.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

end Perm

/-! ### The passage of the first pair across the first letter of the second -/

section Pass

variable (b : Bool) {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d (pairWord b)) Xo ℂ)

/-- **The first pair carried across the first letter of the second**: `W = D (ι ⊗ ι)`, `D` the passage of the first
pair of `𝖢 𝖢` through the first letter of the second pair, read on `(𝖢 ⊗ 𝖢 𝖢) ⊗ 𝖢`. -/
def pairPassMap :
    Matrix ((stringWire d (loopWord b) × stringWire d (pairWord b)) × stringWire d (loopWord b)) (Xo × Xo) ℂ :=
  ((stringCross d (pairWord b) (loopWord b) * (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b))
      (stringWire d (loopWord b)) ℂ))) ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)) *
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ ι.submatrix (pairSplit d b).symm id).submatrix
      (Equiv.prodAssoc Xo (stringWire d (loopWord b)) (stringWire d (loopWord b))) id

/-- **The product of the doubled wire on the two outer pairs of letters** of `(𝖢 ⊗ 𝖢 𝖢) ⊗ 𝖢`:
`(x, (a, c), w) ↦ m(x a) ⊗ m(c w)`. -/
def pairLoopMul :
    Matrix (stringWire d (pairWord b))
      ((stringWire d (loopWord b) × stringWire d (pairWord b)) × stringWire d (loopWord b)) ℂ :=
  Matrix.of fun z o => loopMul d b (pairSplit d b z).1 (o.1.1, (pairSplit d b o.1.2).1) *
    loopMul d b (pairSplit d b z).2 ((pairSplit d b o.1.2).2, o.2)

/-- **The two cups of the doubled wire** on `(𝖢 ⊗ 𝖢 𝖢) ⊗ 𝖢`: `V(x, a) V(c, w)`. -/
def pairOuterCups : Matrix ((stringWire d (loopWord b) × stringWire d (pairWord b)) × stringWire d (loopWord b)) Unit ℂ :=
  Matrix.of fun o _ => loopCupV d b o.1.1 (pairSplit d b o.1.2).1 * loopCupV d b (pairSplit d b o.1.2).2 o.2

/-- **The cut of the middle pair by the pairs of loops**, `1 ⊗ E_J ⊗ 1`. -/
abbrev pairMidCut : Matrix ((stringWire d (loopWord b) × stringWire d (pairWord b)) × stringWire d (loopWord b))
    ((stringWire d (loopWord b) × stringWire d (pairWord b)) × stringWire d (loopWord b)) ℂ :=
  ((1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ) ⊗ₖ pairLoopsProj d b) ⊗ₖ
    (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)

theorem pairPassMap_apply (x : stringWire d (loopWord b)) (r : stringWire d (pairWord b))
    (w : stringWire d (loopWord b)) (y₁ y₂ : Xo) :
    pairPassMap d b ι ((x, r), w) (y₁, y₂) = ∑ e, ∑ p, stringCross d (pairWord b) (loopWord b) (x, r) (p, e) *
      ι p y₁ * ι ((pairSplit d b).symm (e, w)) y₂ := by
  rw [pairPassMap, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y₁ (fun y' _ h => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun w' _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]) (by simp)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single w (fun w' _ h => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm h])
    (by simp)]
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, id, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
    mul_one, one_mul, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]

/-- **The product of pairs is the product of the doubled wire after the passage**: `v (ι ⊗ ι) = (m ⊗ m) W`. -/
theorem pairsMul_iota_eq : pairsMul d b * (ι ⊗ₖ ι) = pairLoopMul d b * pairPassMap d b ι := by
  ext z ⟨y₁, y₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [pairPassMap_apply, pairLoopMul, Matrix.of_apply, pairsMul_apply, Matrix.kroneckerMap_apply,
    Finset.sum_mul, Finset.mul_sum]
  -- the second input pair by its coordinates
  have e2 : ∀ p₁ : stringWire d (pairWord b), ∑ p₂ : stringWire d (pairWord b), ∑ x, ∑ r,
      stringCross d (pairWord b) (loopWord b) (x, r) (p₁, (pairSplit d b p₂).1) *
        loopMul d b (pairSplit d b z).1 (x, (pairSplit d b r).1) *
        loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, (pairSplit d b p₂).2) * (ι p₁ y₁ * ι p₂ y₂) =
      ∑ e, ∑ w, ∑ x, ∑ r, stringCross d (pairWord b) (loopWord b) (x, r) (p₁, e) *
        loopMul d b (pairSplit d b z).1 (x, (pairSplit d b r).1) *
        loopMul d b (pairSplit d b z).2 ((pairSplit d b r).2, w) *
        (ι p₁ y₁ * ι ((pairSplit d b).symm (e, w)) y₂) := fun p₁ => by
    rw [pairWord_sum d b]
    simp only [Equiv.apply_symm_apply]
  simp only [e2]
  -- regroup the five sums
  rw [sum_perm₅]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p₁ _ => by ring

/-- `G = C (ι ⊗ 1)`, the first pair carried across a letter. -/
abbrev pairCrossIota : Matrix (stringWire d (loopWord b) × stringWire d (pairWord b)) (Xo × stringWire d (loopWord b)) ℂ :=
  stringCross d (pairWord b) (loopWord b) * (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ))

/-- **`W` is an isometry**: the passage is unitary and `ι` is an isometry. -/
theorem pairPassMap_iso (hι : ιᴴ * ι = 1) : (pairPassMap d b ι)ᴴ * pairPassMap d b ι = 1 := by
  have hU := ((stringWireA d (loopWord b)).string_unitary (pairWord b)).1
  have hG : (pairCrossIota d b ι)ᴴ * pairCrossIota d b ι = 1 := by
    show (stringCross d (pairWord b) (loopWord b) * (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) _ ℂ)))ᴴ *
      (stringCross d (pairWord b) (loopWord b) * (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) _ ℂ))) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (stringCross d _ _)ᴴ]
    erw [hU]
    rw [Matrix.one_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hι,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hι' : (ι.submatrix (pairSplit d b).symm id)ᴴ * ι.submatrix (pairSplit d b).symm id = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hι, Matrix.submatrix_id_id]
  unfold pairPassMap
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _)ᴴ, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  erw [hG]
  rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hι',
    Matrix.one_kronecker_one, Matrix.submatrix_id_id]

/-- **The middle pair of `W` stays in the range of the pairs of loops**: `(1 ⊗ E_J ⊗ 1) W = W`. -/
theorem pairPassMap_cut (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) :
    pairMidCut d b * pairPassMap d b ι = pairPassMap d b ι := by
  have h := stringCross_loop_iota (d := d) b hι hp
  rw [hp] at h
  unfold pairPassMap pairMidCut
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, h]

theorem pairMidCut_herm : (pairMidCut d b)ᴴ = pairMidCut d b := by
  simp only [pairMidCut, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (pairLoopsProj_spec d b).1]

theorem pairMidCut_idem : pairMidCut d b * pairMidCut d b = pairMidCut d b := by
  simp only [pairMidCut, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (pairLoopsProj_spec d b).2.1]

/-- **The product of the doubled wire on the outer pairs reads the unit as the two cups**: `(m ⊗ m)^* 𝟙 = V ⊗ V`. -/
theorem pairLoopMul_adj_ones : (pairLoopMul d b)ᴴ * pairOnes d b = pairOuterCups d b := by
  ext ⟨⟨x, r⟩, w⟩ ⟨⟩
  rw [Matrix.mul_apply, pairWord_sum d b]
  simp only [Matrix.conjTranspose_apply, pairLoopMul, pairOuterCups, Matrix.of_apply, Equiv.apply_symm_apply,
    pairOnes, mul_one, star_mul']
  rw [← loopMul_adj_ones d b, ← loopMul_adj_ones d b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]

theorem pairMidCut_pairOuterCups_apply (x : stringWire d (loopWord b)) (r : stringWire d (pairWord b))
    (w : stringWire d (loopWord b)) :
    (pairMidCut d b * pairOuterCups d b) ((x, r), w) () =
      ∑ r', pairLoopsProj d b r r' * (loopCupV d b x (pairSplit d b r').1 * loopCupV d b (pairSplit d b r').2 w) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single x (fun x' _ h => Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun w' _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm h]) (by simp)]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_eq_single w (fun w' _ h => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm h])
    (by simp)]
  simp [Matrix.kroneckerMap_apply, pairOuterCups]

/-- **The two cups cut in the middle have the squared norm `dim J`**. -/
theorem pairOuterCups_gram (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) :
    (pairMidCut d b * pairOuterCups d b)ᴴ * (pairMidCut d b * pairOuterCups d b) = (Fintype.card Xo : ℂ) • 1 := by
  have hV := loopCupV_unitary d b
  have hV' : (loopCupV d b)ᴴ * loopCupV d b = 1 := mul_eq_one_comm.mp hV
  have hx : ∀ a a' : stringWire d (loopWord b), ∑ x, star (loopCupV d b x a) * loopCupV d b x a' =
      if a = a' then 1 else 0 := fun a a' => by
    have := congrFun (congrFun hV' a) a'
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hw : ∀ c c' : stringWire d (loopWord b), ∑ w, star (loopCupV d b c w) * loopCupV d b c' w =
      if c = c' then 1 else 0 := fun c c' => by
    have := congrFun (congrFun hV c') c
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] at this
    rw [show (if c = c' then (1 : ℂ) else 0) = if c' = c then 1 else 0 from by
      by_cases h : c = c' <;> simp [h, eq_comm], ← this]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  rw [Matrix.conjTranspose_mul, pairMidCut_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (pairMidCut d b),
    pairMidCut_idem]
  ext ⟨⟩ ⟨⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [pairMidCut_pairOuterCups_apply]
  simp only [Matrix.conjTranspose_apply, pairOuterCups, Matrix.of_apply, Finset.mul_sum,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [sum_perm₄]
  calc ∑ r, ∑ r', ∑ x, ∑ w, star (loopCupV d b x (pairSplit d b r).1 * loopCupV d b (pairSplit d b r).2 w) *
        (pairLoopsProj d b r r' * (loopCupV d b x (pairSplit d b r').1 * loopCupV d b (pairSplit d b r').2 w))
      = ∑ r, ∑ r', pairLoopsProj d b r r' *
          ((∑ x, star (loopCupV d b x (pairSplit d b r).1) * loopCupV d b x (pairSplit d b r').1) *
            (∑ w, star (loopCupV d b (pairSplit d b r).2 w) * loopCupV d b (pairSplit d b r').2 w)) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul, star_mul']
        exact (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring).trans Finset.sum_comm
    _ = ∑ r, pairLoopsProj d b r r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [hx, hw]
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr
          by_cases h1 : (pairSplit d b r).1 = (pairSplit d b r').1
          · have h2 : ¬ (pairSplit d b r).2 = (pairSplit d b r').2 :=
              fun h2 => hr ((pairSplit d b).injective (Prod.ext h1 h2)).symm
            rw [if_pos h1, if_neg h2, mul_zero, mul_zero]
          · rw [if_neg h1, zero_mul, mul_zero]
        · simp
    _ = Fintype.card Xo := by
        have e := congrArg Matrix.trace hp
        rw [Matrix.trace_mul_comm, hι, Matrix.trace_one] at e
        rw [e]
        rfl

end Pass

/-! ### The cup of the pairs of loops and the Gram of their action -/

section Object

variable (b : Bool) {r : ℕ} (ι : Matrix (stringWire d (pairWord b)) (Fin r) ℂ)

/-- **The pairs of loops as a code on their whole space** (Lemma 15.67): the normalised product `c^{-1/2} m₀` and
unit `c^{1/2} ι^* 𝟙`. -/
def pairObjectCode (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) {c : ℝ} (hc : 0 < c)
    (hg : pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = (c : ℂ) • 1) : SymPlGH.Evaluation.Odd.Codes.FrobCode where
  H := Fin r
  P := 1
  m := (((Real.sqrt c : ℝ) : ℂ))⁻¹ • pairsMul₀ d b ι
  η := (((Real.sqrt c : ℝ) : ℂ)) • pairsUnit₀ d b ι
  idem := Matrix.mul_one 1
  adj := Matrix.conjTranspose_one
  supp := ⟨Matrix.one_mul _, by rw [Matrix.one_kronecker_one, Matrix.mul_one],
    by rw [Matrix.one_kronecker_one, Matrix.mul_one], Matrix.one_mul _, (pairs_laws hι hp hc hg).leftUnit,
    (pairs_laws hι hp hc hg).rightUnit, (pairs_laws hι hp hc hg).assoc⟩
  frob := pairs_laws hι hp hc hg

theorem pairLoopsProj_mul_pairOnes : pairLoopsProj d b * pairOnes d b = pairOnes d b := by
  have h := (pairLoopsProj_spec d b).2.2.2.2
  ext z u
  have k := congrFun h z
  simp only [Matrix.mulVec, dotProduct, mul_one] at k
  simp only [Matrix.mul_apply, pairOnes, Matrix.of_apply, mul_one]
  exact k

/-- **The cup `m_J^* u_J` of the pairs of loops.** -/
def pairObjectCup (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) {c : ℝ} (hc : 0 < c)
    (hg : pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = (c : ℂ) • 1) : Matrix (Fin r × Fin r) Unit ℂ :=
  (pairObjectCode d b ι hι hp hc hg).mᴴ * (pairObjectCode d b ι hι hp hc hg).η

/-- **The cup of the pairs of loops is the compression of the two cups by the passage**: `m_J^* u_J = W^* (V ⊗ V)`. -/
theorem pairObjectCode_cup (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) {c : ℝ} (hc : 0 < c)
    (hg : pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = (c : ℂ) • 1) :
    pairObjectCup d b ι hι hp hc hg = (pairPassMap d b ι)ᴴ * pairOuterCups d b := by
  set s : ℂ := ((Real.sqrt c : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have hss : star s⁻¹ * s = 1 := by
    rw [star_inv₀, hs, Complex.star_def, Complex.conj_ofReal, ← hs, inv_mul_cancel₀ hs0]
  show (s⁻¹ • pairsMul₀ d b ι)ᴴ * (s • pairsUnit₀ d b ι) = _
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hss, one_smul, pairsMul₀,
    pairsUnit₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (ι ⊗ₖ ι)ᴴ * ((pairsMul d b)ᴴ * ι) * (ιᴴ * pairOnes d b)
      = (pairsMul d b * (ι ⊗ₖ ι))ᴴ * ((ι * ιᴴ) * pairOnes d b) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hp, pairLoopsProj_mul_pairOnes, pairsMul_iota_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          pairLoopMul_adj_ones]

/-- **The two cups cut in the middle are the image of the cup of the pairs of loops** (the norm `dim J` and the
compression determine the vector): `(1 ⊗ E_J ⊗ 1)(V ⊗ V) = W m_J^* u_J`. -/
theorem pairOuterCups_cut_eq (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) {c : ℝ} (hc : 0 < c)
    (hg : pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = (c : ℂ) • 1) :
    pairMidCut d b * pairOuterCups d b = pairPassMap d b ι * pairObjectCup d b ι hι hp hc hg := by
  refine (pairObjectCode d b ι hι hp hc hg).eq_isometry_mul_cup rfl (pairPassMap d b ι)
    (pairPassMap_iso d b ι hι) _ ?_ ?_
  · rw [pairOuterCups_gram d b ι hι hp]
    rfl
  · show (pairPassMap d b ι)ᴴ * (pairMidCut d b * pairOuterCups d b) = pairObjectCup d b ι hι hp hc hg
    rw [pairObjectCode_cup, ← Matrix.mul_assoc]
    congr 1
    have h := congrArg Matrix.conjTranspose (pairPassMap_cut d b ι hι hp)
    rwa [Matrix.conjTranspose_mul, pairMidCut_herm] at h

/-- **The product of the doubled wire on the outer pairs carries the cut cups to `c 𝟙`**. -/
theorem pairLoopMul_pairOuterCups_cut (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b) {c : ℝ} (hc : 0 < c)
    (hg : pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = (c : ℂ) • 1) :
    pairLoopMul d b * (pairMidCut d b * pairOuterCups d b) = (c : ℂ) • pairOnes d b := by
  set s : ℂ := ((Real.sqrt c : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have hspec : (s⁻¹ • pairsMul₀ d b ι) * (s⁻¹ • pairsMul₀ d b ι)ᴴ = 1 := (pairs_laws hι hp hc hg).special
  have hcup : pairObjectCup d b ι hι hp hc hg = (s⁻¹ • pairsMul₀ d b ι)ᴴ * (s • pairsUnit₀ d b ι) := rfl
  have hcc : s * s = (c : ℂ) := by
    rw [hs, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  have hmm : pairsMul₀ d b ι * (s⁻¹ • pairsMul₀ d b ι)ᴴ = s • 1 := by
    calc pairsMul₀ d b ι * (s⁻¹ • pairsMul₀ d b ι)ᴴ
        = (s • (s⁻¹ • pairsMul₀ d b ι)) * (s⁻¹ • pairsMul₀ d b ι)ᴴ := by
          rw [smul_smul s s⁻¹, mul_inv_cancel₀ hs0, one_smul]
      _ = s • 1 := by rw [Matrix.smul_mul, hspec]
  rw [pairOuterCups_cut_eq d b ι hι hp hc hg, ← Matrix.mul_assoc, ← pairsMul_iota_eq,
    pairsMul_iota (d := d) b hι hp, Matrix.mul_assoc, hcup, ← Matrix.mul_assoc (pairsMul₀ d b ι), hmm,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hcc, pairsUnit₀,
    ← Matrix.mul_assoc, hp, pairLoopsProj_mul_pairOnes]

end Object

section Hats

variable (b : Bool)

/-- The matrix of a coordinate of `𝖢 𝖢` acting on `Vᵛ V`: `ŵ₁ᵀ ⊗ ŵ₂`. -/
abbrev pairCoordHat (z : stringWire d (pairWord b)) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  (loopHat d b (pairSplit d b z).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2

theorem pairHatAct_eq_sum {Xo : Type} [Fintype Xo] (ι : Matrix (stringWire d (pairWord b)) Xo ℂ) (x : Xo) :
    pairHatAct d b ι x = ∑ z, ι z x • pairCoordHat d b z := by
  ext o i
  simp only [pairHatAct, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, mul_assoc]

theorem sum_pairHat : ∑ z, pairCoordHat d b z = 1 := by
  rw [show ∑ z, pairCoordHat d b z = ∑ z, (loopHat d b (pairSplit d b z).1)ᵀ ⊗ₖ loopHat d b (pairSplit d b z).2 from rfl]
  rw [← (pairSplit d b).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  simp only [← SymPlGH.Evaluation.Odd.Codes.kronecker_sum_place, ← SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place,
    ← Matrix.transpose_sum, sum_loopHat, Matrix.transpose_one, Matrix.one_kronecker_one]

theorem sum_pairLoopMul_smul_pairHat (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)
    (x : stringWire d (loopWord b)) (r : stringWire d (pairWord b)) (w : stringWire d (loopWord b)) :
    ∑ z, pairLoopMul d b z ((x, r), w) • pairCoordHat d b z =
      (loopHat d b x * loopHat d b (pairSplit d b r).1)ᵀ ⊗ₖ (loopHat d b (pairSplit d b r).2 * loopHat d b w) := by
  rw [loopHat_mul d F G, loopHat_mul d F G, ← (pairSplit d b).symm.sum_comp, Fintype.sum_prod_type]
  simp only [pairCoordHat, pairLoopMul, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.transpose_sum,
    Matrix.transpose_smul, SymPlGH.Evaluation.Odd.Codes.kronecker_sum_place,
    SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Finset.smul_sum, smul_smul]
  refine Eq.trans ?_ Finset.sum_comm
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [mul_comm]

/-- The product of the matrices of two coordinates of `𝖢 𝖢`, the second adjoint, through the cup. -/
theorem pairHat_mul_conjTranspose (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)
    (r r' : stringWire d (pairWord b)) :
    pairCoordHat d b r * (pairCoordHat d b r')ᴴ = ∑ x, ∑ w,
      (loopCupV d b x (pairSplit d b r').1 * loopCupV d b (pairSplit d b r').2 w) •
        ((loopHat d b x * loopHat d b (pairSplit d b r).1)ᵀ ⊗ₖ (loopHat d b (pairSplit d b r).2 * loopHat d b w)) := by
  have hs : ∀ x y, loopCupV d b x y = loopCupV d b y x := fun x y => by
    have := congrFun (congrFun (loopCupV_symm d b) y) x
    rwa [Matrix.transpose_apply] at this
  rw [pairCoordHat, pairCoordHat, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul,
    ← sum_loopCupV_smul_loopHat d F G, ← sum_loopCupV_smul_loopHat d F G]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_sum,
    Matrix.transpose_smul, SymPlGH.Evaluation.Odd.Codes.kronecker_sum_place,
    SymPlGH.Evaluation.Odd.Codes.sum_kronecker_place, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_)
  rw [hs w, mul_comm (loopCupV d b (pairSplit d b r').2 w)]

/-- **The Gram of the action of the pairs of loops on the doubled wire** (Lemma 15.68): for an isometry `ι` onto the
range of the pairs of loops with `m₀ m₀^* = c`, `Σ_x a(x) a(x)^* = c 1`. -/
theorem pairHatAct_gram (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL) {r : ℕ}
    (ι : Matrix (stringWire d (pairWord b)) (Fin r) ℂ) (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d b)
    {c : ℝ} (hc : 0 < c) (hg : pairsMul₀ d b ι * (pairsMul₀ d b ι)ᴴ = (c : ℂ) • 1) :
    ∑ x, pairHatAct d b ι x * (pairHatAct d b ι x)ᴴ = (c : ℂ) • 1 := by
  have key := pairLoopMul_pairOuterCups_cut d b ι hι hp hc hg
  have hread := congrArg (fun y : Matrix (stringWire d (pairWord b)) Unit ℂ => ∑ z, y z () • pairCoordHat d b z) key
  simp only [Matrix.smul_apply, pairOnes, Matrix.of_apply, smul_eq_mul, mul_one, ← Finset.smul_sum,
    sum_pairHat] at hread
  rw [← hread]
  -- the left-hand side through the coordinates of the pairs
  have e1 : ∀ x, pairHatAct d b ι x * (pairHatAct d b ι x)ᴴ =
      ∑ z, ∑ z', (ι z x * star (ι z' x)) • (pairCoordHat d b z * (pairCoordHat d b z')ᴴ) := by
    intro x
    rw [pairHatAct_eq_sum, Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have lhs : ∑ x, pairHatAct d b ι x * (pairHatAct d b ι x)ᴴ =
      ∑ z, ∑ z', pairLoopsProj d b z z' • (pairCoordHat d b z * (pairCoordHat d b z')ᴴ) := by
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← Finset.sum_smul, ← hp, Matrix.mul_apply]
    rfl
  rw [lhs]
  symm
  calc ∑ z, (pairLoopMul d b * (pairMidCut d b * pairOuterCups d b)) z () • pairCoordHat d b z
      = ∑ o, (pairMidCut d b * pairOuterCups d b) o () • ∑ z, pairLoopMul d b z o • pairCoordHat d b z := by
        simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun z _ => by rw [mul_comm]
    _ = ∑ x, ∑ z, ∑ w, ∑ z', (pairLoopsProj d b z z' * (loopCupV d b x (pairSplit d b z').1 *
          loopCupV d b (pairSplit d b z').2 w)) •
          ((loopHat d b x * loopHat d b (pairSplit d b z).1)ᵀ ⊗ₖ
            (loopHat d b (pairSplit d b z).2 * loopHat d b w)) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [sum_pairLoopMul_smul_pairHat d b F G, pairMidCut_pairOuterCups_apply, Finset.sum_smul]
    _ = ∑ z, ∑ z', ∑ x, ∑ w, (pairLoopsProj d b z z' * (loopCupV d b x (pairSplit d b z').1 *
          loopCupV d b (pairSplit d b z').2 w)) •
          ((loopHat d b x * loopHat d b (pairSplit d b z).1)ᵀ ⊗ₖ
            (loopHat d b (pairSplit d b z).2 * loopHat d b w)) :=
        sum_perm₄ (fun (x : stringWire d (loopWord b)) (z : stringWire d (pairWord b)) (w : stringWire d (loopWord b))
          (z' : stringWire d (pairWord b)) => (pairLoopsProj d b z z' * (loopCupV d b x (pairSplit d b z').1 *
            loopCupV d b (pairSplit d b z').2 w)) • ((loopHat d b x * loopHat d b (pairSplit d b z).1)ᵀ ⊗ₖ
              (loopHat d b (pairSplit d b z).2 * loopHat d b w)))
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
        rw [pairHat_mul_conjTranspose d b F G, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [smul_smul]

end Hats

end SymPlGH.Paper.Section15Steps
