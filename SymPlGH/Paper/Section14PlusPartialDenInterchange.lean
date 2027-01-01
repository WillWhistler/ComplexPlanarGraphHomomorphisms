module

public import SymPlGH.Paper.Section14PlusPartialDenLaws

/-!
# Interchange laws of the summed term at the unit (proof of Lemma 14.36, with Lemma 14.43)

At the unit the tensor rule of the summed term (`partDen_tensor`) is the matrix `denTensor PF PB z x`: the second arm
`x` carried past the left word forward by `PF` and back by `PB`, then the first arm `z`. It factors as
`denLeft z * denTensor PF PB 1 x` (whiskering); second maps beside a word compose when the passages match; a
conjugate on the left word moves past a second map, its passages moving to the other lifts. The codes of a node are
written `nodeCodes a c₁ c₂` (none at the node, `c₁` on the first arm of arity `a`, `c₂` on the second).

* `partDen_tensor_eq_whisker`: a tensor product is its second arm beside an identity, then its first arm beside an
  identity, at the same lifts; the codes of the first arm move behind those of the second.
* `partDen_tensor_id_comp`, `partDen_tensor_comp_id`: the interchange beside an identity.
* `partDen_tensor_comp_comp_free`: the interchange of two composites whose first map carries no prescribed code.
* `partDen_tensor_read_id`, `partDen_tensor_id_read`, `partDen_tensor_read_right`: readers beside identities and parts.
* `partDen_tensor_free_left`: a first arm with no prescribed code moves before the second arm.
* `partDen_tensor_comm_left`, `partDen_tensor_read_left`: the first arm moves before a second arm keeping the
  permutation of its words, when the first arm carried past its words commutes with the second beside them;
  `denFacK_mul_denFacM_comm_of_sum` and `kron_mul_conjugate_comm` give that commutation from maps on the register
  that pass through the passages.
* `partDen_tensor_assoc`: associativity of the tensor rule, the words read through `assocIdx`
  (`(u ++ u') ++ u'' = u ++ (u' ++ u'')`); the codes keep their order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable

section Den

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y V Y' V' W U : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
  [Fintype V'] [DecidableEq V'] [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {M M' : Type} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M']

/-- **The tensor rule at the unit**: the second map carried past the left word forward by `PF` and back by `PB`, the
first map applied after. -/
def denTensor (PF PB : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜) (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    Matrix (Λ × (V × V')) (Λ × (Y × Y')) 𝕜 :=
  Matrix.of fun p q => ∑ y₁, ∑ s, ∑ s₂, (z * PB.cinv) (p.1, p.2.1) (y₁, s₂) * x (s₂, p.2.2) (s, q.2.2) *
    PF.c (y₁, s) (q.1, q.2.1)

/-- **A map on the left factor**, the identity on the right word. -/
def denLeft (z : Matrix (Λ × V) (Λ × Y) 𝕜) : Matrix (Λ × (V × W)) (Λ × (Y × W)) 𝕜 :=
  Matrix.of fun p q => z (p.1, p.2.1) (q.1, q.2.1) * (1 : Matrix W W 𝕜) p.2.2 q.2.2

theorem tensorConjAt_eq_denTensor (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorConjAt A PF PB Z X = denTensor PF PB (atUnit A Z) (atUnit A X) := rfl

theorem denTensor_apply (PF PB : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜)
    (x : Matrix (Λ × V') (Λ × Y') 𝕜) (p₁ : Λ) (v : V) (v' : V') (q₁ : Λ) (y : Y) (y' : Y') :
    denTensor PF PB z x (p₁, (v, v')) (q₁, (y, y')) = ∑ y₁, ∑ s, ∑ s₂,
      (z * PB.cinv) (p₁, v) (y₁, s₂) * x (s₂, v') (s, y') * PF.c (y₁, s) (q₁, y) := rfl

/-- The right factor of the tensor rule at the unit: a map into `Λ × Y`, the identity on the right word. -/
def denFacR (m : Matrix M (Λ × Y) 𝕜) : Matrix (M × Y') (Λ × (Y × Y')) 𝕜 :=
  Matrix.of fun r q => m r.1 (q.1, q.2.1) * (1 : Matrix Y' Y' 𝕜) r.2 q.2.2

/-- The middle factor of the tensor rule at the unit: the second map beside the left word. -/
def denFacM (x : Matrix (Λ × V') (Λ × Y') 𝕜) : Matrix ((Y × Λ) × V') ((Y × Λ) × Y') 𝕜 :=
  Matrix.of fun r r' => (1 : Matrix Y Y 𝕜) r.1.1 r'.1.1 * x (r.1.2, r.2) (r'.1.2, r'.2)

/-- The left factor of the tensor rule at the unit: a map out of `Λ × V`, the identity on the right word. -/
def denFacL (m : Matrix (Λ × V) M 𝕜) : Matrix (Λ × (V × V')) (M × V') 𝕜 :=
  Matrix.of fun p r => m (p.1, p.2.1) r.1 * (1 : Matrix V' V' 𝕜) p.2.2 r.2

/-- A map on the first factor of a pair, the identity on the second. -/
def denFacK (m : Matrix M M' 𝕜) : Matrix (M × W) (M' × W) 𝕜 :=
  Matrix.of fun r r' => m r.1 r'.1 * (1 : Matrix W W 𝕜) r.2 r'.2

/-- **The tensor rule at the unit as a product**: the first map with the passage back, the second map beside the left
word, the passage forward. -/
theorem denTensor_eq_mul (PF PB : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜)
    (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denTensor PF PB z x = denFacL (V' := V') (z * PB.cinv) * denFacM (Y := Y) x * denFacR (Y' := Y') PF.c := by
  have hLM : ∀ p₁ v v' y₁ s y', (denFacL (V' := V') (z * PB.cinv) * denFacM (Y := Y) x) (p₁, (v, v')) ((y₁, s), y') =
      ∑ s₂, (z * PB.cinv) (p₁, v) (y₁, s₂) * x (s₂, v') (s, y') := by
    intro p₁ v v' y₁ s y'
    simp [Matrix.mul_apply, denFacL, denFacM, Fintype.sum_prod_type, Matrix.one_apply]
  ext ⟨p₁, v, v'⟩ ⟨q₁, y, y'⟩
  rw [denTensor_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hLM, denFacR, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]

theorem denFacL_mul_denFacR (m : Matrix (Λ × V) M 𝕜) (m' : Matrix M (Λ × Y) 𝕜) :
    denFacL (V' := W) m * denFacR (Y' := W) m' = denLeft (W := W) (m * m') := by
  ext ⟨p₁, v, w⟩ ⟨q₁, y, w'⟩
  simp [Matrix.mul_apply, denFacL, denFacR, denLeft, Fintype.sum_prod_type, Matrix.one_apply]

theorem denFacR_mul_denFacL (m' : Matrix M (Λ × Y) 𝕜) (m : Matrix (Λ × Y) M' 𝕜) :
    denFacR (Y' := W) m' * denFacL (V' := W) m = denFacK (W := W) (m' * m) := by
  ext ⟨r, w⟩ ⟨r', w'⟩
  simp [Matrix.mul_apply, denFacL, denFacR, denFacK, Fintype.sum_prod_type, Matrix.one_apply]

theorem denFacK_one : denFacK (W := W) (1 : Matrix M M 𝕜) = 1 := by
  ext ⟨r, w⟩ ⟨r', w'⟩
  simp only [denFacK, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem denFacM_one : denFacM (Y := Y) (1 : Matrix (Λ × W) (Λ × W) 𝕜) = 1 := by
  ext ⟨⟨y, s⟩, w⟩ ⟨⟨y', s'⟩, w'⟩
  simp only [denFacM, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem denFacM_mul (x₂ : Matrix (Λ × V') (Λ × U) 𝕜) (x₁ : Matrix (Λ × U) (Λ × Y') 𝕜) :
    denFacM (Y := Y) x₂ * denFacM (Y := Y) x₁ = denFacM (Y := Y) (x₂ * x₁) := by
  ext ⟨⟨y, s⟩, w⟩ ⟨⟨y', s'⟩, w'⟩
  simp [Matrix.mul_apply, denFacM, Fintype.sum_prod_type, Matrix.one_apply]

theorem denLeft_mul_denFacL (z : Matrix (Λ × V) (Λ × Y) 𝕜) (m : Matrix (Λ × Y) M 𝕜) :
    denLeft (W := W) z * denFacL (V' := W) m = denFacL (V' := W) (z * m) := by
  ext ⟨p₁, v, w⟩ ⟨r, w'⟩
  simp [Matrix.mul_apply, denFacL, denLeft, Fintype.sum_prod_type, Matrix.one_apply]

theorem denFacR_mul_denLeft (m : Matrix M (Λ × V) 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜) :
    denFacR (Y' := W) m * denLeft (W := W) z = denFacR (Y' := W) (m * z) := by
  ext ⟨r, w⟩ ⟨q₁, y, w'⟩
  simp [Matrix.mul_apply, denFacR, denLeft, Fintype.sum_prod_type, Matrix.one_apply]

theorem denLeft_mul (z₂ : Matrix (Λ × V) (Λ × Y) 𝕜) (z₁ : Matrix (Λ × Y) (Λ × U) 𝕜) :
    denLeft (W := W) z₂ * denLeft (W := W) z₁ = denLeft (W := W) (z₂ * z₁) := by
  ext ⟨p₁, v, w⟩ ⟨q₁, y, w'⟩
  simp [Matrix.mul_apply, denLeft, Fintype.sum_prod_type, Matrix.one_apply]

theorem denFacL_mul_denFacK (m : Matrix (Λ × V) M 𝕜) (k : Matrix M M' 𝕜) :
    denFacL (V' := W) m * denFacK (W := W) k = denFacL (V' := W) (m * k) := by
  ext ⟨p₁, v, w⟩ ⟨r, w'⟩
  simp [Matrix.mul_apply, denFacL, denFacK, Fintype.sum_prod_type, Matrix.one_apply]

theorem denFacK_mul_denFacR (k : Matrix M M' 𝕜) (m : Matrix M' (Λ × Y) 𝕜) :
    denFacK (W := W) k * denFacR (Y' := W) m = denFacR (Y' := W) (k * m) := by
  ext ⟨r, w⟩ ⟨q₁, y, w'⟩
  simp [Matrix.mul_apply, denFacR, denFacK, Fintype.sum_prod_type, Matrix.one_apply]

/-- A map on the left word commutes with a second map beside it. -/
theorem denFacK_kron_mul_denFacM (a : Matrix V Y 𝕜) (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denFacK (W := V') (a ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * denFacM (Y := Y) x
    = denFacM (Y := V) x * denFacK (W := Y') (a ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
  ext ⟨⟨v, s⟩, w⟩ ⟨⟨y, s'⟩, w'⟩
  simp only [Matrix.mul_apply, denFacM, denFacK, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.kroneckerMap_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Matrix.mul_apply, denFacM, denFacK, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply,
      mul_comm]

/-! ### The laws of the tensor rule at the unit -/

/-- With the identity on the right word and one passage both ways, the tensor rule is the first map. -/
theorem denTensor_one_right (P : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜) :
    denTensor P P z (1 : Matrix (Λ × W) (Λ × W) 𝕜) = denLeft z := by
  rw [denTensor_eq_mul, denFacM_one, Matrix.mul_one, denFacL_mul_denFacR, Matrix.mul_assoc, P.cinv_c, Matrix.mul_one]

/-- **Whiskering**: the tensor rule is the second map beside the left word, then the first map. -/
theorem denLeft_mul_denTensor_one (PF PB : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜)
    (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denLeft (W := V') z * denTensor PF PB (1 : Matrix (Λ × Y) (Λ × Y) 𝕜) x = denTensor PF PB z x := by
  rw [denTensor_eq_mul, denTensor_eq_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    denLeft_mul_denFacL]

/-- **Second maps beside the left word compose** when the passage back of the first is the passage forward of the
second. -/
theorem denTensor_one_mul (P Q R : RefPassage Λ Y 𝕜) (x₂ : Matrix (Λ × V') (Λ × U) 𝕜)
    (x₁ : Matrix (Λ × U) (Λ × Y') 𝕜) :
    denTensor Q R (1 : Matrix (Λ × Y) (Λ × Y) 𝕜) x₂ * denTensor P Q (1 : Matrix (Λ × Y) (Λ × Y) 𝕜) x₁
    = denTensor P R (1 : Matrix (Λ × Y) (Λ × Y) 𝕜) (x₂ * x₁) := by
  rw [denTensor_eq_mul, denTensor_eq_mul, denTensor_eq_mul]
  simp only [Matrix.one_mul]
  have h : denFacR (Y' := U) Q.c * denFacL (V' := U) Q.cinv = 1 := by rw [denFacR_mul_denFacL, Q.c_cinv, denFacK_one]
  rw [← denFacM_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (denFacR Q.c), h, Matrix.one_mul]

/-- **A conjugate on the left word moves past a second map beside it**, the passages of its words changing from the
lifts after the second map to those before it. -/
theorem denLeft_conjugate_mul_denTensor (QY PY : RefPassage Λ Y 𝕜) (QV PV : RefPassage Λ V 𝕜) (a : Matrix V Y 𝕜)
    (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denLeft (W := V') (conjugate PY PV a) * denTensor QY PY (1 : Matrix (Λ × Y) (Λ × Y) 𝕜) x
    = denTensor QV PV (1 : Matrix (Λ × V) (Λ × V) 𝕜) x * denLeft (W := Y') (conjugate QY QV a) := by
  rw [denLeft_mul_denTensor_one, denTensor_eq_mul, denTensor_eq_mul, Matrix.one_mul]
  have h1 : conjugate PY PV a * PY.cinv = PV.cinv * (a ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
    rw [conjugate, Matrix.mul_assoc, PY.c_cinv, Matrix.mul_one]
  have h2 : QV.c * conjugate QY QV a = (a ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * QY.c := by
    rw [conjugate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, QV.c_cinv, Matrix.one_mul]
  rw [h1, Matrix.mul_assoc (denFacL _ * denFacM x), denFacR_mul_denLeft, h2, ← denFacL_mul_denFacK,
      ← denFacK_mul_denFacR,
    Matrix.mul_assoc (denFacL _) (denFacK _), denFacK_kron_mul_denFacM]
  simp only [Matrix.mul_assoc]

/-- **A map with the register moves past a second map beside it** when, carried past its words (`PY` at its input,
`PV` at its output, each the same before and after the second map), it commutes with the second map beside the words
(`hc`). -/
theorem denTensor_eq_mul_denLeft (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜)
    (x : Matrix (Λ × V') (Λ × Y') 𝕜)
    (hc : denFacK (W := V') (PV.c * z * PY.cinv) * denFacM (Y := Y) x =
      denFacM (Y := V) x * denFacK (W := Y') (PV.c * z * PY.cinv)) :
    denTensor PY PY z x = denTensor PV PV (1 : Matrix (Λ × V) (Λ × V) 𝕜) x * denLeft (W := Y') z := by
  rw [denTensor_eq_mul, denTensor_eq_mul, Matrix.one_mul, Matrix.mul_assoc _ (denFacR PV.c), denFacR_mul_denLeft]
  have h1 : z * PY.cinv = PV.cinv * (PV.c * z * PY.cinv) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]
  have h2 : PV.c * z = (PV.c * z * PY.cinv) * PY.c := by
    rw [Matrix.mul_assoc, PY.cinv_c, Matrix.mul_one]
  rw [h2, h1, ← denFacL_mul_denFacK, ← denFacK_mul_denFacR, Matrix.mul_assoc (denFacL _), hc]
  simp only [Matrix.mul_assoc]

/-- The commutation of `denTensor_eq_mul_denLeft` from a decomposition of the carried map into products of maps on the
left word and on the register, each register part commuting with the second map. -/
theorem denFacK_mul_denFacM_comm_of_sum {ι : Type} [Fintype ι] (T : Matrix (V × Λ) (Y × Λ) 𝕜) (a : ι → Matrix V Y 𝕜)
    (b : ι → Matrix Λ Λ 𝕜) (hT : T = ∑ k, a k ⊗ₖ b k) (x : Matrix (Λ × V') (Λ × Y') 𝕜)
    (hx : ∀ k, (b k ⊗ₖ (1 : Matrix V' V' 𝕜)) * x = x * (b k ⊗ₖ (1 : Matrix Y' Y' 𝕜))) :
    denFacK (W := V') T * denFacM (Y := Y) x = denFacM (Y := V) x * denFacK (W := Y') T := by
  subst hT
  have hsum : ∀ (Z : Type) [Fintype Z] [DecidableEq Z], denFacK (W := Z) (∑ k, a k ⊗ₖ b k) =
      ∑ k, denFacK (W := Z) (a k ⊗ₖ b k) := by
    intro Z _ _
    ext r r'
    simp [denFacK, Matrix.sum_apply, Finset.sum_mul]
  have hl : ∀ k y s w y' s' w', (denFacK (W := V') (a k ⊗ₖ b k) * denFacM (Y := Y) x) ((y, s), w) ((y', s'), w') =
      a k y y' * ((b k ⊗ₖ (1 : Matrix V' V' 𝕜)) * x) (s, w) (s', w') := by
    intro k y s w y' s' w'
    simp [Matrix.mul_apply, denFacK, denFacM, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply,
      Finset.mul_sum, mul_assoc]
  have hr : ∀ k y s w y' s' w', (denFacM (Y := V) x * denFacK (W := Y') (a k ⊗ₖ b k)) ((y, s), w) ((y', s'), w') =
      a k y y' * (x * (b k ⊗ₖ (1 : Matrix Y' Y' 𝕜))) (s, w) (s', w') := by
    intro k y s w y' s' w'
    simp [Matrix.mul_apply, denFacK, denFacM, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply,
      Finset.mul_sum, mul_assoc, mul_left_comm]
  ext ⟨⟨y, s⟩, w⟩ ⟨⟨y', s'⟩, w'⟩
  rw [hsum, hsum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
  simp only [hl, hr, hx]

/-- **A conjugate commutes with a map on the register** that passes through both passages. -/
theorem kron_mul_conjugate_comm (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (f : Matrix V Y 𝕜)
    (b : Matrix Λ Λ 𝕜) (hY : PY.c * (b ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ b) * PY.c)
    (hV : PV.c * (b ⊗ₖ (1 : Matrix V V 𝕜)) = ((1 : Matrix V V 𝕜) ⊗ₖ b) * PV.c) :
    (b ⊗ₖ (1 : Matrix V V 𝕜)) * conjugate PY PV f = conjugate PY PV f * (b ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
  have hV' : (b ⊗ₖ (1 : Matrix V V 𝕜)) * PV.cinv = PV.cinv * ((1 : Matrix V V 𝕜) ⊗ₖ b) := by
    have h := congrArg (fun M : Matrix (V × Λ) (Λ × V) 𝕜 => PV.cinv * M * PV.cinv) hV
    simp only [Matrix.mul_assoc, PV.c_cinv, Matrix.mul_one] at h
    rw [← Matrix.mul_assoc PV.cinv PV.c, PV.cinv_c, Matrix.one_mul] at h
    exact h
  have hm : ((1 : Matrix V V 𝕜) ⊗ₖ b) * (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) *
      ((1 : Matrix Y Y 𝕜) ⊗ₖ b) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [conjugate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.mul_assoc PV.cinv, hm, Matrix.mul_assoc,
    Matrix.mul_assoc, ← hY]
  simp only [Matrix.mul_assoc]


/-- **Interchange with a conjugate first map**: composites in both arms, the first map of the first arm a conjugate by
the passages of its words at the lifts of the left arm. -/
theorem denTensor_mul_conjugate {W' : Type} [Fintype W'] [DecidableEq W'] (PF PY QY : RefPassage Λ Y 𝕜)
    (PV QV : RefPassage Λ V 𝕜) (zg : Matrix (Λ × W) (Λ × V) 𝕜) (a : Matrix V Y 𝕜)
    (x₂ : Matrix (Λ × W') (Λ × U) 𝕜) (x₁ : Matrix (Λ × U) (Λ × Y') 𝕜) :
    denTensor PF PY (zg * conjugate PY PV a) (x₂ * x₁) =
      denTensor QV PV zg x₂ * denTensor PF QY (conjugate QY QV a) x₁ := by
  rw [← denLeft_mul_denTensor_one PF PY (zg * conjugate PY PV a) (x₂ * x₁), ← denTensor_one_mul PF QY PY,
    ← denLeft_mul, Matrix.mul_assoc (denLeft zg), ← Matrix.mul_assoc (denLeft (conjugate PY PV a)),
    denLeft_conjugate_mul_denTensor QY PY QV PV, ← denLeft_mul_denTensor_one QV PV zg x₂,
    ← denLeft_mul_denTensor_one PF QY (conjugate QY QV a) x₁]
  simp only [Matrix.mul_assoc]

/-! ### Associativity of the tensor rule at the unit -/

/-- The passage back through a second word after the passage forward through the first, beside a map. -/
def denCab {M : Type} (m : Matrix (Λ × W) (M × Λ) 𝕜) : Matrix ((Y × Λ) × W) ((Y × M) × Λ) 𝕜 :=
  Matrix.of fun r r' => (1 : Matrix Y Y 𝕜) r.1.1 r'.1.1 * m (r.1.2, r.2) (r'.1.2, r'.2)

/-- The first map with its passage back, then the second map with its passage back. -/
def denPair {M : Type} (m₀ : Matrix (Λ × V) (Y × Λ) 𝕜) (m : Matrix (Λ × V') (M × Λ) 𝕜) :
    Matrix (Λ × (V × V')) ((Y × M) × Λ) 𝕜 :=
  Matrix.of fun p r => ∑ s, m₀ (p.1, p.2.1) (r.1.1, s) * m (s, p.2.2) (r.1.2, r.2)

theorem denFacR_mul_cable_cinv (PY : RefPassage Λ Y 𝕜) (PY' : RefPassage Λ Y' 𝕜) :
    denFacR (Y' := Y') PY.c * (PY.cable PY').cinv = denCab (Y := Y) PY'.cinv := by
  ext ⟨⟨y₀, s⟩, y₀'⟩ ⟨⟨y₁, y₁'⟩, s₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, denFacR, denCab, Matrix.of_apply, RefPassage.cable_cinv_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum, mul_ite, mul_zero, mul_one]
  have e : ∀ i : Λ, ∑ x : Λ, ∑ x₁ : Y, PY.c (y₀, s) (x, x₁) * (PY.cinv (x, x₁) (y₁, i) * PY'.cinv (i, y₀') (y₁', s₂)) =
      (PY.c * PY.cinv) (y₀, s) (y₁, i) * PY'.cinv (i, y₀') (y₁', s₂) := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x₁ _ => by ring
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [e, PY.c_cinv, Matrix.one_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
  by_cases hy : y₀ = y₁ <;> simp [hy]

theorem denFacM_mul_denCab {M : Type} [Fintype M] (x : Matrix (Λ × V') (Λ × Y') 𝕜) (m : Matrix (Λ × Y') (M × Λ) 𝕜) :
    denFacM (Y := Y) x * denCab (Y := Y) m = denCab (Y := Y) (x * m) := by
  ext ⟨⟨y₀, s⟩, w⟩ ⟨⟨y₁, t⟩, s₂⟩
  simp [Matrix.mul_apply, denFacM, denCab, Fintype.sum_prod_type, Matrix.one_apply]

theorem denFacL_mul_denCab {M : Type} [Fintype M] (m₀ : Matrix (Λ × V) (Y × Λ) 𝕜) (m : Matrix (Λ × V') (M × Λ) 𝕜) :
    denFacL (V' := V') m₀ * denCab (Y := Y) m = denPair m₀ m := by
  ext ⟨p₁, v, v'⟩ ⟨⟨y₁, t⟩, s₂⟩
  simp [Matrix.mul_apply, denFacL, denCab, denPair, Fintype.sum_prod_type, Matrix.one_apply]

/-- The tensor rule at the unit followed by the passage back through the cable of its left word with a second word. -/
theorem denTensor_mul_cable_cinv (P PB : RefPassage Λ Y 𝕜) (P' : RefPassage Λ Y' 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜)
    (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denTensor P PB z x * (P.cable P').cinv = denPair (z * PB.cinv) (x * P'.cinv) := by
  rw [denTensor_eq_mul, Matrix.mul_assoc, denFacR_mul_cable_cinv, Matrix.mul_assoc, denFacM_mul_denCab,
    denFacL_mul_denCab]

/-- **Associativity of the tensor rule at the unit**: the left word of the outer rule is the cable of the two left
words, passing forward at the lifts of the outer input and back at the lifts of the inner rule. -/
theorem denTensor_assoc {V'' Y'' : Type} [Fintype V''] [DecidableEq V''] [Fintype Y''] [DecidableEq Y'']
    (PF₃ PF PB : RefPassage Λ Y 𝕜) (PF₄ PB₄ : RefPassage Λ Y' 𝕜) (zf : Matrix (Λ × V) (Λ × Y) 𝕜)
    (zg : Matrix (Λ × V') (Λ × Y') 𝕜) (xh : Matrix (Λ × V'') (Λ × Y'') 𝕜) :
    denTensor (PF₃.cable PF₄) (PF.cable PB₄) (denTensor PF PB zf zg) xh =
      (denTensor PF₃ PB zf (denTensor PF₄ PB₄ zg xh)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc V V' V''))
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc Y Y' Y'')) := by
  ext ⟨p₁, ⟨v, v'⟩, v''⟩ ⟨q₁, ⟨y, y'⟩, y''⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.prodAssoc_apply]
  rw [denTensor_apply, denTensor_apply, denTensor_mul_cable_cinv]
  simp only [denTensor_apply, denPair, Matrix.of_apply, Fintype.sum_prod_type, RefPassage.cable_c_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun y₁' _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s₂ _ => ?_
  ring


/-- **The tensor rule at the unit read along an equivalence of the left word**, with passages read along it. -/
theorem denTensor_reindex_left {Y₂ V₂ : Type} [Fintype Y₂] [DecidableEq Y₂] [Fintype V₂] [DecidableEq V₂]
    (e : Y₂ ≃ Y) (eV : V₂ ≃ V) (PF PB : RefPassage Λ Y 𝕜) (PF₂ PB₂ : RefPassage Λ Y₂ 𝕜)
    (hF : PF₂.c = PF.c.submatrix (Equiv.prodCongr e (Equiv.refl Λ)) (Equiv.prodCongr (Equiv.refl Λ) e))
    (hB : PB₂.cinv = PB.cinv.submatrix (Equiv.prodCongr (Equiv.refl Λ) e) (Equiv.prodCongr e (Equiv.refl Λ)))
    (z : Matrix (Λ × V) (Λ × Y) 𝕜) (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denTensor PF₂ PB₂ (z.submatrix (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr (Equiv.refl Λ) e)) x =
      (denTensor PF PB z x).submatrix (Equiv.prodCongr (Equiv.refl Λ) (Equiv.prodCongr eV (Equiv.refl V')))
        (Equiv.prodCongr (Equiv.refl Λ) (Equiv.prodCongr e (Equiv.refl Y'))) := by
  have hz : z.submatrix (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr (Equiv.refl Λ) e) * PB₂.cinv =
      (z * PB.cinv).submatrix (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr e (Equiv.refl Λ)) := by
    rw [hB, Matrix.submatrix_mul_equiv]
  ext ⟨p₁, v, v'⟩ ⟨q₁, y, y'⟩
  rw [Matrix.submatrix_apply, denTensor_apply, hz, hF]
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, denTensor_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun y₁ => ∑ s, ∑ s₂, (z * PB.cinv) (p₁, eV v) (y₁, s₂) * x (s₂, v') (s, y') *
    PF.c (y₁, s) (q₁, e y))

/-- The tensor rule at the unit with the second map read along equivalences of its words. -/
theorem denTensor_reindex_right {V₂ Y₂ : Type} [Fintype Y₂] [DecidableEq Y₂] [Fintype V₂] [DecidableEq V₂]
    (eV : V₂ ≃ V') (eY : Y₂ ≃ Y') (PF PB : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜)
    (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denTensor PF PB z (x.submatrix (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr (Equiv.refl Λ) eY)) =
      (denTensor PF PB z x).submatrix (Equiv.prodCongr (Equiv.refl Λ) (Equiv.prodCongr (Equiv.refl V) eV))
        (Equiv.prodCongr (Equiv.refl Λ) (Equiv.prodCongr (Equiv.refl Y) eY)) := by
  ext ⟨p₁, v, v'⟩ ⟨q₁, y, y'⟩
  rfl
end Den

/-! ## Codes of nodes -/

section Codes

variable {d : ℕ}

/-- No prescribed code. -/
def noCodes : ℕ → Option (Fin d) := fun _ => none

/-- The prescribed codes cut off at `a`. -/
def cutCodes (a : ℕ) (c : ℕ → Option (Fin d)) : ℕ → Option (Fin d) := fun j => if j < a then c j else none

/-- **The prescribed codes of a node with two arms**: none at the node, the codes `c₁` of the first arm (of arity `a`)
at `1 + j`, those `c₂` of the second at `1 + a + j`. -/
def nodeCodes (a : ℕ) (c₁ c₂ : ℕ → Option (Fin d)) : ℕ → Option (Fin d)
  | 0 => none
  | j + 1 => if j < a then c₁ j else c₂ (j - a)

@[simp] theorem nodeCodes_zero (a : ℕ) (c₁ c₂ : ℕ → Option (Fin d)) : nodeCodes a c₁ c₂ 0 = none := rfl

theorem nodeCodes_one_add (a : ℕ) (c₁ c₂ : ℕ → Option (Fin d)) (j : ℕ) :
    nodeCodes a c₁ c₂ (1 + j) = if j < a then c₁ j else c₂ (j - a) := by
  rw [Nat.add_comm]
  rfl

@[simp] theorem cutCodes_noCodes (a : ℕ) : cutCodes a (noCodes : ℕ → Option (Fin d)) = noCodes := by
  funext j
  simp [cutCodes, noCodes]

theorem cutCodes_nodeCodes_zero (b a : ℕ) (c₁ c₂ : ℕ → Option (Fin d)) : cutCodes b (nodeCodes a c₁ c₂) 0 = none := by
  simp [cutCodes]

variable {n : ℕ} {S : CouponSignature n}

/-- The codes of the first arm of a node. -/
theorem cArmL_nodeCodes {u v : List (Fin n)} (f : Expr S u v) {a : ℕ} (ha : a = Expr.arity f)
    (c₁ c₂ : ℕ → Option (Fin d)) : cArmL f (nodeCodes a c₁ c₂) = cutCodes (Expr.arity f) c₁ := by
  subst ha
  funext j
  simp only [cArmL, cutCodes, nodeCodes_one_add]
  split_ifs <;> rfl

/-- The codes of the second arm of a node. -/
theorem cArmR_nodeCodes {u v : List (Fin n)} (f : Expr S u v) {a : ℕ} (ha : a = Expr.arity f)
    (c₁ c₂ : ℕ → Option (Fin d)) : cArmR f (nodeCodes a c₁ c₂) = c₂ := by
  subst ha
  funext j
  simp only [cArmR, show 1 + Expr.arity f + j = 1 + (Expr.arity f + j) by omega, nodeCodes_one_add]
  simp only [show ¬ Expr.arity f + j < Expr.arity f by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The codes of the first arm of a node, cut off at the arity of the node. -/
theorem cArmL_cutCodes_nodeCodes {u v : List (Fin n)} (f : Expr S u v) {a N : ℕ} (b : ℕ) (ha : a = Expr.arity f)
    (hN : N = 1 + Expr.arity f + b) (c₁ c₂ : ℕ → Option (Fin d)) :
    cArmL f (cutCodes N (nodeCodes a c₁ c₂)) = cutCodes (Expr.arity f) c₁ := by
  subst ha hN
  funext j
  simp only [cArmL, cutCodes, nodeCodes_one_add]
  split_ifs <;> first | rfl | omega

/-- The codes of the second arm of a node, cut off at the arity of the node. -/
theorem cArmR_cutCodes_nodeCodes {u v : List (Fin n)} (f : Expr S u v) {a N : ℕ} (b : ℕ) (ha : a = Expr.arity f)
    (hN : N = 1 + Expr.arity f + b) (c₁ c₂ : ℕ → Option (Fin d)) :
    cArmR f (cutCodes N (nodeCodes a c₁ c₂)) = cutCodes b c₂ := by
  subst ha hN
  funext j
  simp only [cArmR, cutCodes, show 1 + Expr.arity f + j = 1 + (Expr.arity f + j) by omega, nodeCodes_one_add]
  simp only [show ¬ Expr.arity f + j < Expr.arity f by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  by_cases hj : j < b
  · simp only [show 1 + (Expr.arity f + j) < 1 + Expr.arity f + b by omega, hj, ↓reduceIte]
  · simp only [show ¬ 1 + (Expr.arity f + j) < 1 + Expr.arity f + b by omega, hj, ↓reduceIte]

@[simp] theorem cArmL_noCodes {u v : List (Fin n)} (f : Expr S u v) :
    cArmL f (noCodes : ℕ → Option (Fin d)) = noCodes := by
  funext j
  simp [cArmL, noCodes]

@[simp] theorem cArmR_noCodes {u v : List (Fin n)} (f : Expr S u v) :
    cArmR f (noCodes : ℕ → Option (Fin d)) = noCodes := rfl

end Codes

/-! ## Interchange laws of the summed term at the unit -/

section Laws

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
  {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H] (σ : Fin n → H)
  (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
  (B : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ}
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)

include complete readers_complete

local notation "𝐃" => partDen R laws dim σ P mat B Θ code hr

omit readers_complete in
/-- The tensor rule at the unit with the summed terms at the unit of the arms. -/
theorem partDen_tensor_den (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (c : ℕ → Option (Fin d)) (h0 : c 0 = none) :
    𝐃 ρ (Expr.tensor f g) c =
      (denTensor (wordPassageAt σ P u (leftLift σ u (leftLift σ u' ρ)))
          (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
          (𝐃 (leftLift σ v' ρ) f (cArmL f c)) (𝐃 ρ g (cArmR f c))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim u u')) := by
  rw [← leftLift_append]
  exact partDen_tensor R laws dim σ P mat B Θ code hr complete ρ f g c h0

/-- An identity with no prescribed code is the identity at the unit. -/
theorem partDen_id_noCodes (ρ : H) (w : List (Fin n)) : 𝐃 ρ (Expr.id (S := S) w) noCodes = 1 :=
  partDen_free_one R laws dim σ P mat B Θ code hr complete readers_complete ρ (g := Expr.id w) rfl

omit readers_complete in
theorem partDen_comp_den (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (c : ℕ → Option (Fin d))
    (h0 : c 0 = none) : 𝐃 ρ (Expr.comp f g) c = 𝐃 ρ g (cArmR f c) * 𝐃 ρ f (cArmL f c) :=
  partDen_comp R laws dim σ P mat B Θ code hr complete ρ f g c h0

local notation "tdn" => partDen_tensor_den R laws dim σ P mat B Θ code hr complete
local notation "cdn" => partDen_comp_den R laws dim σ P mat B Θ code hr complete
local notation "idn" => partDen_id_noCodes R laws dim σ P mat B Θ code hr complete readers_complete
local notation "fdn" => partDen_free R laws dim σ P mat B Θ code hr complete readers_complete

omit complete readers_complete in
/-- The prescribed codes of a reader at its slot `i`. -/
def readCodes {a : Fin n} (i : Fin (readers a)) : ℕ → Option (Fin d) :=
  fun j => if j = 1 then some (Expr.readerLetter hr i) else none

omit readers_complete in
/-- A reader with its slot prescribed is the reader at its lift. -/
theorem partDen_read (ρ : H) (a : Fin n) (i : Fin (readers a)) (c : ℕ → Option (Fin d)) (h0 : c 0 = none)
    (h1 : c 1 = some (Expr.readerLetter hr i)) (hc : ∀ j, 1 < j → c j = none) :
    𝐃 ρ (Expr.read a) c = Θ (leftLift σ [a] ρ) a i := by
  unfold partDen
  rw [partTerm_read code hr _ dim σ P mat _ Θ complete ρ a c i h0 h1 hc, atUnit_leftExtend]

local notation "rdn" => partDen_read R laws dim σ P mat B Θ code hr complete

omit complete readers_complete in
theorem cutCodes_two_readCodes {a : Fin n} (i : Fin (readers a)) : cutCodes 2 (readCodes hr i) = readCodes hr i := by
  funext j
  by_cases hj : j < 2
  · simp [cutCodes, hj]
  · have : j ≠ 1 := by omega
    simp [cutCodes, hj, readCodes, this]

omit complete readers_complete in
/-- The index of `(u ++ u') ++ u''` read as an index of `u ++ (u' ++ u'')`. -/
def assocIdx (u u' u'' : List (Fin n)) : WordIdx dim ((u ++ u') ++ u'') ≃ WordIdx dim (u ++ (u' ++ u'')) :=
  (appendEquiv dim (u ++ u') u'').trans ((Equiv.prodCongr (appendEquiv dim u u') (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (appendEquiv dim u' u'')).symm.trans
      (appendEquiv dim u (u' ++ u'')).symm)))

/-- **(W) Whiskering**: the summed term at the unit of a tensor product is that of the second arm beside the identity
of the first input word, then the first arm beside the identity of the second output word. All lifts are kept: the
second arm at `ρ`, the first at `leftLift σ v' ρ`. The codes of the first arm move behind those of the second. -/
theorem partDen_tensor_eq_whisker (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (cf cg : ℕ → Option (Fin d)) :
    𝐃 ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf (cutCodes (Expr.arity g) cg)) =
      𝐃 ρ (Expr.comp (Expr.tensor (Expr.id u) g) (Expr.tensor f (Expr.id v')))
        (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) u) g)) (nodeCodes 1 noCodes cg)
          (nodeCodes (Expr.arity f) cf noCodes)) := by
  rw [tdn ρ f g _ rfl,
    cdn ρ _ _ _ rfl,
    cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl,
    cArmL_nodeCodes (Expr.tensor (Expr.id u) g) rfl, cArmR_nodeCodes (Expr.tensor (Expr.id u) g) rfl,
    tdn ρ f (Expr.id v') _ rfl,
    tdn ρ (Expr.id u) g _ (cutCodes_nodeCodes_zero _ _ _ _),
    cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl,
    cArmL_cutCodes_nodeCodes (Expr.id u) (a := 1) (N := Expr.arity (Expr.tensor (Expr.id (S := S) u) g))
      (Expr.arity g) rfl rfl,
    cArmR_cutCodes_nodeCodes (Expr.id u) (a := 1) (N := Expr.arity (Expr.tensor (Expr.id (S := S) u) g))
      (Expr.arity g) rfl rfl, cutCodes_noCodes,
    idn,
    idn,
    Matrix.submatrix_mul_equiv, denTensor_one_right, denLeft_mul_denTensor_one]

/-- **(1) Interchange beside an identity on the left.** The codes keep their order. -/
theorem partDen_tensor_id_comp (ρ : H) {u u' v w : List (Fin n)} (f : Expr S u' v) (g : Expr S v w)
    (cf cg : ℕ → Option (Fin d)) :
    𝐃 ρ (Expr.tensor (Expr.id u) (Expr.comp f g)) (nodeCodes 1 noCodes (nodeCodes (Expr.arity f) cf cg)) =
      𝐃 ρ (Expr.comp (Expr.tensor (Expr.id u) f) (Expr.tensor (Expr.id u) g))
        (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) u) f)) (nodeCodes 1 noCodes cf)
          (nodeCodes 1 noCodes cg)) := by
  rw [tdn ρ (Expr.id u) (Expr.comp f g) _ rfl,
    cArmL_nodeCodes (Expr.id u) (a := 1) rfl, cArmR_nodeCodes (Expr.id u) (a := 1) rfl, cutCodes_noCodes,
    cdn ρ f g _ rfl,
    cdn ρ (Expr.tensor (Expr.id u) f) (Expr.tensor (Expr.id u) g) _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl,
    cArmL_nodeCodes (Expr.tensor (Expr.id u) f) rfl, cArmR_nodeCodes (Expr.tensor (Expr.id u) f) rfl,
    tdn ρ (Expr.id u) g _ rfl,
    tdn ρ (Expr.id u) f _ (cutCodes_nodeCodes_zero _ _ _ _),
    cArmL_nodeCodes (Expr.id u) (a := 1) rfl, cArmR_nodeCodes (Expr.id u) (a := 1) rfl,
    cArmL_cutCodes_nodeCodes (Expr.id u) (a := 1) (N := Expr.arity (Expr.tensor (Expr.id (S := S) u) f))
      (Expr.arity f) rfl rfl,
    cArmR_cutCodes_nodeCodes (Expr.id u) (a := 1) (N := Expr.arity (Expr.tensor (Expr.id (S := S) u) f))
      (Expr.arity f) rfl rfl, cutCodes_noCodes]
  simp only [idn]
  rw [Matrix.submatrix_mul_equiv, denTensor_one_mul]

/-- **(2) Interchange beside an identity on the right.** The codes keep their order; both arms at
`leftLift σ u ρ`. -/
theorem partDen_tensor_comp_id (ρ : H) {u u' v w : List (Fin n)} (f : Expr S u' v) (g : Expr S v w)
    (cf cg : ℕ → Option (Fin d)) :
    𝐃 ρ (Expr.tensor (Expr.comp f g) (Expr.id u)) (nodeCodes (Expr.arity (Expr.comp f g))
        (nodeCodes (Expr.arity f) cf cg) noCodes) =
      𝐃 ρ (Expr.comp (Expr.tensor f (Expr.id u)) (Expr.tensor g (Expr.id u)))
        (nodeCodes (Expr.arity (Expr.tensor f (Expr.id (S := S) u))) (nodeCodes (Expr.arity f) cf noCodes)
          (nodeCodes (Expr.arity g) cg noCodes)) := by
  rw [tdn ρ (Expr.comp f g) (Expr.id u) _ rfl,
    cArmL_nodeCodes (Expr.comp f g) rfl, cArmR_nodeCodes (Expr.comp f g) rfl,
    cdn _ f g _ (cutCodes_nodeCodes_zero _ _ _ _),
    cArmL_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.comp f g)) (Expr.arity g) rfl rfl,
    cArmR_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.comp f g)) (Expr.arity g) rfl rfl,
    cdn ρ (Expr.tensor f (Expr.id u)) (Expr.tensor g (Expr.id u)) _ rfl,
    cArmL_nodeCodes (Expr.tensor f (Expr.id u)) rfl, cArmR_nodeCodes (Expr.tensor f (Expr.id u)) rfl,
    tdn ρ g (Expr.id u) _ rfl,
    tdn ρ f (Expr.id u) _ (cutCodes_nodeCodes_zero _ _ _ _),
    cArmL_nodeCodes g rfl, cArmR_nodeCodes g rfl,
    cArmL_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.tensor f (Expr.id (S := S) u))) 1 rfl rfl,
    cArmR_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.tensor f (Expr.id (S := S) u))) 1 rfl rfl,
    cutCodes_noCodes]
  simp only [idn, denTensor_one_right]
  rw [Matrix.submatrix_mul_equiv, denLeft_mul]

/-- **(3) Interchange with a first map carrying no prescribed code**: the codes of `g` move behind those of `f'`. -/
theorem partDen_tensor_comp_comp_free (ρ : H) {u v w u' v' w' : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (f' : Expr S u' v') (g' : Expr S v' w') (cg cf' cg' : ℕ → Option (Fin d)) :
    𝐃 ρ (Expr.tensor (Expr.comp f g) (Expr.comp f' g'))
        (nodeCodes (Expr.arity (Expr.comp f g)) (nodeCodes (Expr.arity f) noCodes cg)
          (nodeCodes (Expr.arity f') cf' cg')) =
      𝐃 ρ (Expr.comp (Expr.tensor f f') (Expr.tensor g g'))
        (nodeCodes (Expr.arity (Expr.tensor f f')) (nodeCodes (Expr.arity f) noCodes cf')
          (nodeCodes (Expr.arity g) cg cg')) := by
  rw [tdn ρ (Expr.comp f g) (Expr.comp f' g') _ rfl,
    cArmL_nodeCodes (Expr.comp f g) rfl, cArmR_nodeCodes (Expr.comp f g) rfl,
    cdn _ f g _ (cutCodes_nodeCodes_zero _ _ _ _),
    cArmL_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.comp f g)) (Expr.arity g) rfl rfl,
    cArmR_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.comp f g)) (Expr.arity g) rfl rfl,
    cutCodes_noCodes, cdn ρ f' g' _ rfl, cArmL_nodeCodes f' rfl, cArmR_nodeCodes f' rfl,
    cdn ρ (Expr.tensor f f') (Expr.tensor g g') _ rfl,
    cArmL_nodeCodes (Expr.tensor f f') rfl, cArmR_nodeCodes (Expr.tensor f f') rfl,
    tdn ρ g g' _ rfl,
    tdn ρ f f' _ (cutCodes_nodeCodes_zero _ _ _ _),
    cArmL_nodeCodes g rfl, cArmR_nodeCodes g rfl,
    cArmL_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.tensor f f')) (Expr.arity f') rfl rfl,
    cArmR_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.tensor f f')) (Expr.arity f') rfl rfl,
    cutCodes_noCodes]
  rw [show (noCodes : ℕ → Option (Fin d)) = fun _ => none from rfl,
    fdn, fdn, Matrix.submatrix_mul_equiv, denTensor_mul_conjugate]

/-- **(4a) A reader beside an identity on its right** is the reader at the lift moved past the identity, beside the
identity. -/
theorem partDen_tensor_read_id (ρ : H) (a : Fin n) (i : Fin (readers a)) (w : List (Fin n)) :
    𝐃 ρ (Expr.tensor (Expr.read a) (Expr.id w)) (nodeCodes 2 (readCodes hr i) noCodes) =
      (denLeft (W := WordIdx dim w) (Θ (leftLift σ [a] (leftLift σ w ρ)) a i)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim [a] w))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim [a] w)) := by
  rw [tdn ρ (Expr.read a) (Expr.id w) _ rfl,
    cArmL_nodeCodes (Expr.read a) (a := 2) rfl, cArmR_nodeCodes (Expr.read a) (a := 2) rfl, idn,
    rdn _ a i _ rfl rfl (fun j hj => by simp [cutCodes, readCodes]; omega),
    denTensor_one_right]

/-- **(4b) A reader beside an identity on its left** is the reader at its lift carried past the word of the
identity. -/
theorem partDen_tensor_id_read (ρ : H) (a : Fin n) (i : Fin (readers a)) (w : List (Fin n)) :
    𝐃 ρ (Expr.tensor (Expr.id w) (Expr.read a)) (nodeCodes 1 noCodes (readCodes hr i)) =
      (denTensor (wordPassageAt σ P w (leftLift σ w (leftLift σ [a] ρ)))
          (wordPassageAt σ P w (leftLift σ w (leftLift σ [a] ρ))) 1 (Θ (leftLift σ [a] ρ) a i)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim w [a]))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim w [a])) := by
  rw [tdn ρ (Expr.id w) (Expr.read a) _ rfl,
    cArmL_nodeCodes (Expr.id w) (a := 1) rfl, cArmR_nodeCodes (Expr.id w) (a := 1) rfl, cutCodes_noCodes, idn,
    rdn _ a i _ rfl rfl (fun j hj => by simp [readCodes]; omega)]

/-- **(4c) A reader on the right of a part moves onto the incoming wires**: first the reader beside the identity of the
input word of the part, at `ρ`, then the part beside the identity of the letter, at `leftLift σ [a] ρ`. -/
theorem partDen_tensor_read_right (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ce : ℕ → Option (Fin d))
    (a : Fin n) (i : Fin (readers a)) :
    𝐃 ρ (Expr.tensor e (Expr.read a)) (nodeCodes (Expr.arity e) ce (readCodes hr i)) =
      𝐃 ρ (Expr.comp (Expr.tensor (Expr.id u) (Expr.read a)) (Expr.tensor e (Expr.id [a])))
        (nodeCodes 4 (nodeCodes 1 noCodes (readCodes hr i)) (nodeCodes (Expr.arity e) ce noCodes)) := by
  have h := partDen_tensor_eq_whisker R laws dim σ P mat B Θ code hr complete readers_complete ρ e (Expr.read a) ce
      (readCodes hr i)
  rw [show Expr.arity (Expr.read (S := S) a) = 2 from rfl, cutCodes_two_readCodes] at h
  exact h

/-- **(6a) Interchange with a first arm carrying no prescribed code**: the first arm beside the identity of the second
input word, then the second arm beside the identity of the first output word. -/
theorem partDen_tensor_free_left (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (cg : ℕ → Option (Fin d)) :
    𝐃 ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) noCodes cg) =
      𝐃 ρ (Expr.comp (Expr.tensor f (Expr.id u')) (Expr.tensor (Expr.id v) g))
        (nodeCodes (Expr.arity (Expr.tensor f (Expr.id (S := S) u'))) noCodes (nodeCodes 1 noCodes cg)) := by
  rw [tdn ρ f g _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, cutCodes_noCodes,
    cdn ρ (Expr.tensor f (Expr.id u')) (Expr.tensor (Expr.id v) g) _ rfl,
    cArmL_nodeCodes (Expr.tensor f (Expr.id u')) rfl, cArmR_nodeCodes (Expr.tensor f (Expr.id u')) rfl,
    cutCodes_noCodes, tdn ρ (Expr.id v) g _ rfl,
    tdn ρ f (Expr.id u') _ rfl, cArmL_nodeCodes (Expr.id v) (a := 1) rfl,
    cArmR_nodeCodes (Expr.id v) (a := 1) rfl, cutCodes_noCodes, cArmL_noCodes, cArmR_noCodes]
  simp only [idn, denTensor_one_right]
  rw [show (noCodes : ℕ → Option (Fin d)) = fun _ => none from rfl,
    fdn, fdn, Matrix.submatrix_mul_equiv, ← denLeft_mul_denTensor_one,
    denLeft_conjugate_mul_denTensor]

/-- **(6b) The first arm moves before the second** when the second arm keeps the permutation of its words (so the
lifts of the first arm agree) and the summed term of the first arm, carried past its words, commutes with that of the
second beside the words (`hc`). -/
theorem partDen_tensor_comm_left (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (cf cg : ℕ → Option (Fin d)) (hperm : wordPerm σ u' = wordPerm σ v')
    (hc : denFacK (W := WordIdx dim v') ((wordPassageAt σ P v (leftLift σ v (leftLift σ u' ρ))).c *
          𝐃 (leftLift σ u' ρ) f (cutCodes (Expr.arity f) cf) *
          (wordPassageAt σ P u (leftLift σ u (leftLift σ u' ρ))).cinv) * denFacM (Y := WordIdx dim u) (𝐃 ρ g cg) =
        denFacM (Y := WordIdx dim v) (𝐃 ρ g cg) * denFacK (W := WordIdx dim u')
          ((wordPassageAt σ P v (leftLift σ v (leftLift σ u' ρ))).c *
            𝐃 (leftLift σ u' ρ) f (cutCodes (Expr.arity f) cf) *
            (wordPassageAt σ P u (leftLift σ u (leftLift σ u' ρ))).cinv)) :
    𝐃 ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg) =
      𝐃 ρ (Expr.comp (Expr.tensor f (Expr.id u')) (Expr.tensor (Expr.id v) g))
        (nodeCodes (Expr.arity (Expr.tensor f (Expr.id (S := S) u'))) (nodeCodes (Expr.arity f) cf noCodes)
          (nodeCodes 1 noCodes cg)) := by
  have hl : leftLift σ v' ρ = leftLift σ u' ρ := by simp [leftLift, hperm]
  rw [tdn ρ f g _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl,
    cdn ρ (Expr.tensor f (Expr.id u')) (Expr.tensor (Expr.id v) g) _ rfl,
    cArmL_nodeCodes (Expr.tensor f (Expr.id u')) rfl, cArmR_nodeCodes (Expr.tensor f (Expr.id u')) rfl,
    tdn ρ (Expr.id v) g _ rfl,
    tdn ρ f (Expr.id u') _ (cutCodes_nodeCodes_zero _ _ _ _), cArmL_nodeCodes (Expr.id v) (a := 1) rfl,
    cArmR_nodeCodes (Expr.id v) (a := 1) rfl, cutCodes_noCodes,
    cArmL_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.tensor f (Expr.id (S := S) u'))) 1 rfl rfl,
    cArmR_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.tensor f (Expr.id (S := S) u'))) 1 rfl rfl,
    cutCodes_noCodes]
  simp only [idn, denTensor_one_right, hl]
  rw [Matrix.submatrix_mul_equiv, denTensor_eq_mul_denLeft _ _ _ _ hc]

/-- **(4′) A reader on the left of a part keeping the permutation of its words moves before it** when the reader,
carried past its letter, commutes with the part beside the letter. -/
theorem partDen_tensor_read_left (ρ : H) {u' v' : List (Fin n)} (a : Fin n) (i : Fin (readers a)) (e : Expr S u' v')
    (ce : ℕ → Option (Fin d)) (hperm : wordPerm σ u' = wordPerm σ v')
    (hc : denFacK (W := WordIdx dim v') ((wordPassageAt σ P [a] (leftLift σ [a] (leftLift σ u' ρ))).c *
          Θ (leftLift σ [a] (leftLift σ u' ρ)) a i *
          (wordPassageAt σ P [a] (leftLift σ [a] (leftLift σ u' ρ))).cinv) * denFacM (Y := WordIdx dim [a]) (𝐃 ρ e ce) =
        denFacM (Y := WordIdx dim [a]) (𝐃 ρ e ce) * denFacK (W := WordIdx dim u')
          ((wordPassageAt σ P [a] (leftLift σ [a] (leftLift σ u' ρ))).c *
            Θ (leftLift σ [a] (leftLift σ u' ρ)) a i *
            (wordPassageAt σ P [a] (leftLift σ [a] (leftLift σ u' ρ))).cinv)) :
    𝐃 ρ (Expr.tensor (Expr.read a) e) (nodeCodes 2 (readCodes hr i) ce) =
      𝐃 ρ (Expr.comp (Expr.tensor (Expr.read a) (Expr.id u')) (Expr.tensor (Expr.id [a]) e))
        (nodeCodes 4 (nodeCodes 2 (readCodes hr i) noCodes) (nodeCodes 1 noCodes ce)) := by
  have h := partDen_tensor_comm_left R laws dim σ P mat B Θ code hr complete readers_complete ρ (Expr.read a) e
      (readCodes hr i) ce hperm
  rw [show Expr.arity (Expr.read (S := S) a) = 2 from rfl, cutCodes_two_readCodes,
    rdn _ a i _ rfl rfl (fun j hj => by simp [readCodes]; omega)] at h
  exact h hc

/-- **(5) Associativity of the tensor rule at the unit**, the words read through `(u ++ u') ++ u'' = u ++ (u' ++ u'')`;
the codes keep their order. -/
theorem partDen_tensor_assoc (ρ : H) {u v u' v' u'' v'' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (h : Expr S u'' v'') (cf cg ch : ℕ → Option (Fin d)) :
    𝐃 ρ (Expr.tensor (Expr.tensor f g) h) (nodeCodes (Expr.arity (Expr.tensor f g))
        (nodeCodes (Expr.arity f) cf cg) ch) =
      (𝐃 ρ (Expr.tensor f (Expr.tensor g h)) (nodeCodes (Expr.arity f) cf (nodeCodes (Expr.arity g) cg ch))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (assocIdx dim v v' v''))
        (Equiv.prodCongr (Equiv.refl _) (assocIdx dim u u' u'')) := by
  rw [tdn ρ (Expr.tensor f g) h _ rfl, cArmL_nodeCodes (Expr.tensor f g) rfl, cArmR_nodeCodes (Expr.tensor f g) rfl,
    tdn _ f g _ (cutCodes_nodeCodes_zero _ _ _ _),
    cArmL_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.tensor f g)) (Expr.arity g) rfl rfl,
    cArmR_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.tensor f g)) (Expr.arity g) rfl rfl,
    tdn ρ f (Expr.tensor g h) _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, tdn ρ g h _ rfl,
    cArmL_nodeCodes g rfl, cArmR_nodeCodes g rfl, denTensor_reindex_right]
  simp only [leftLift_append]
  rw [denTensor_reindex_left (appendEquiv dim u u') (appendEquiv dim v v')
    ((wordPassageAt σ P u (leftLift σ u (leftLift σ u' (leftLift σ u'' ρ)))).cable
      (wordPassageAt σ P u' (leftLift σ u' (leftLift σ u'' ρ))))
    ((wordPassageAt σ P u (leftLift σ u (leftLift σ u' (leftLift σ v'' ρ)))).cable
      (wordPassageAt σ P u' (leftLift σ u' (leftLift σ v'' ρ))))
    _ _ (wordPassageAt_append_c σ P u u' _ _ (wordPerm_mul_leftLift σ u _).symm)
    (wordPassageAt_append_cinv σ P u u' _ _ (wordPerm_mul_leftLift σ u _).symm), denTensor_assoc]
  simp only [Matrix.submatrix_submatrix]
  congr 1 <;> funext ⟨p, w⟩ <;> simp [assocIdx]

end Laws

end SymPlGH.Paper.Section14Record
