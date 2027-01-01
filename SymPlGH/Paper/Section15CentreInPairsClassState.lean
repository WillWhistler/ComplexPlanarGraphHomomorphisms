module

public import SymPlGH.Paper.Section15CentreInPairsClassUnit
public import SymPlGH.Paper.Section15BundlesLiftedHoms
public import SymPlGH.Paper.Section15PiecesLabelsCommute
public import SymPlGH.Paper.Section15BundlesWithProductsLaws

@[expose] public section

/-!
# Lemma 15.66: the class state is idempotent under the product of the pair

The class state `p` of the words `[Z, Z]` (the unit of the equal-labels part of `Z̲ ⊗ Z̲`) is idempotent under the
product of the pair, the products of `Z` after the exchange of the middle letters:
`(m_Z ⊗ m_Z)(1 ⊗ c_{Z,Z} ⊗ 1)(p ⊗ p) = p` (`centreClassState_idem`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)


section Algebra

variable {H H₀ : Type} [Fintype H] [DecidableEq H] [Fintype H₀] [DecidableEq H₀]

/-- The coordinates of two pairs with the middle letters grouped: `((a, b), (c, d)) ↦ (a, ((b, c), d))`. -/
def pairMidEquiv (H : Type) : (H × H) × (H × H) ≃ H × ((H × H) × H) where
  toFun x := (x.1.1, ((x.1.2, x.2.1), x.2.2))
  invFun y := ((y.1, y.2.1.1), (y.2.1.2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The exchange of the middle letters** of two pairs by a crossing `T`: `1 ⊗ T ⊗ 1`. -/
def midCross (T : Matrix (H × H) (H × H) ℂ) : Matrix ((H × H) × (H × H)) ((H × H) × (H × H)) ℂ :=
  ((1 : Matrix H H ℂ) ⊗ₖ (T ⊗ₖ (1 : Matrix H H ℂ))).submatrix (pairMidEquiv H) (pairMidEquiv H)

theorem kron_four (A B C' E : Matrix H H₀ ℂ) :
    (A ⊗ₖ B) ⊗ₖ (C' ⊗ₖ E) = (A ⊗ₖ ((B ⊗ₖ C') ⊗ₖ E)).submatrix (pairMidEquiv H) (pairMidEquiv H₀) := by
  ext ⟨⟨a, b⟩, ⟨c, e⟩⟩ ⟨⟨a', b'⟩, ⟨c', e'⟩⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, pairMidEquiv, Equiv.coe_fn_mk]
  ring

/-- **The exchange of the middle letters is natural** for a map `F` carrying one crossing to the other. -/
theorem midCross_transport (T : Matrix (H × H) (H × H) ℂ) (T₀ : Matrix (H₀ × H₀) (H₀ × H₀) ℂ) (F : Matrix H H₀ ℂ)
    (h : T * (F ⊗ₖ F) = (F ⊗ₖ F) * T₀) :
    midCross T * ((F ⊗ₖ F) ⊗ₖ (F ⊗ₖ F)) = ((F ⊗ₖ F) ⊗ₖ (F ⊗ₖ F)) * midCross T₀ := by
  rw [kron_four, midCross, midCross, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- **The product of the pair after the exchange of the middle letters carries `F ⊗ F` through**, for a map `F`
carrying the products and the crossings. -/
theorem pairProd_transport (m : Matrix H (H × H) ℂ) (m₀ : Matrix H₀ (H₀ × H₀) ℂ) (T : Matrix (H × H) (H × H) ℂ)
    (T₀ : Matrix (H₀ × H₀) (H₀ × H₀) ℂ) (F : Matrix H H₀ ℂ) (hm : m * (F ⊗ₖ F) = F * m₀)
    (hT : T * (F ⊗ₖ F) = (F ⊗ₖ F) * T₀) (v : Matrix (H₀ × H₀) Unit ℂ) :
    (m ⊗ₖ m) * midCross T * (((F ⊗ₖ F) * v) ⊗ₖ ((F ⊗ₖ F) * v)) =
      (F ⊗ₖ F) * ((m₀ ⊗ₖ m₀) * midCross T₀ * (v ⊗ₖ v)) := by
  rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (m ⊗ₖ m), midCross_transport T T₀ F hT,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hm, Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc]

end Algebra

section Sums

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem classSum_rot3 (F : α → β → γ → ℂ) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem classSum_rot4 (F : α → β → γ → δ → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_comm

theorem classSum_swap22 (F : α → β → γ → δ → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm (f := fun b c => ∑ d, F a b c d)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm (f := fun b d => F a b c d)]
  exact Finset.sum_comm

end Sums

section Words

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- The coordinates of the word `[s, s, s, s]` as two pairs. -/
def wordFourEquiv (s : σ) : F.word [s, s, s, s] ≃ ((F.code s).H × (F.code s).H) × ((F.code s).H × (F.code s).H) where
  toFun w := ((w.1, w.2.1), (w.2.2.1, w.2.2.2.1))
  invFun x := (x.1.1, (x.1.2, (x.2.1, (x.2.2, ()))))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The product of the pair after the exchange of the middle letters, on the words**: for a code with trivial
projection, `(m ⊗ m)(1 ⊗ c ⊗ 1)(p ⊗ p)` read on the words is the matrix `(m ⊗ m)(1 ⊗ T ⊗ 1)(p ⊗ p)`. -/
theorem word_pairProd_eq (s : σ) (hP : (F.code s).P = 1) (pc : Matrix ((F.code s).H × (F.code s).H) Unit ℂ) :
    HMul.hMul (HMul.hMul
        (id (wordKron (F.mulGen s) (F.mulGen s)) : Matrix (F.word [s, s]) (F.word [s, s, s, s]) ℂ)
        (id (wordKron (F.wordProj [s]) (wordKron (F.crossGen s s) (F.wordProj [s]))) :
          Matrix (F.word [s, s, s, s]) (F.word [s, s, s, s]) ℂ))
        (id (wordKron (pc.submatrix (wordTwo (fun t => (F.code t).H) s s) (fun _ : F.word [] => ()))
            (pc.submatrix (wordTwo (fun t => (F.code t).H) s s) (fun _ : F.word [] => ()))) :
          Matrix (F.word [s, s, s, s]) (F.word []) ℂ) =
      ((((F.code s).m ⊗ₖ (F.code s).m) * midCross (F.T s s)) * (pc ⊗ₖ pc)).submatrix
        (wordTwo (fun t => (F.code t).H) s s) (fun _ => ((), ())) := by
  have hA : (id (wordKron (F.mulGen s) (F.mulGen s)) : Matrix (F.word [s, s]) (F.word [s, s, s, s]) ℂ) =
      ((F.code s).m ⊗ₖ (F.code s).m).submatrix (wordTwo (fun t => (F.code t).H) s s) (wordFourEquiv F s) := by
    ext ⟨a, b, ⟨⟩⟩ ⟨a', b', c', d', ⟨⟩⟩
    simp only [id, wordKron, FrobCodeFamily.mulGen, hP, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
    rfl
  have hB : (id (wordKron (F.wordProj [s]) (wordKron (F.crossGen s s) (F.wordProj [s]))) :
      Matrix (F.word [s, s, s, s]) (F.word [s, s, s, s]) ℂ) =
      (midCross (F.T s s)).submatrix (wordFourEquiv F s) (wordFourEquiv F s) := by
    rw [wordProj_single_of_one F hP, ← Matrix.submatrix_one_equiv (wordOne (fun t => (F.code t).H) s)]
    simp only [FrobCodeFamily.crossGen, hP, Matrix.one_kronecker_one, Matrix.mul_one]
    ext ⟨a, b, c, e, ⟨⟩⟩ ⟨a', b', c', e', ⟨⟩⟩
    rfl
  have hC : (id (wordKron (pc.submatrix (wordTwo (fun t => (F.code t).H) s s) (fun _ : F.word [] => ()))
      (pc.submatrix (wordTwo (fun t => (F.code t).H) s s) (fun _ : F.word [] => ()))) : Matrix (F.word [s, s, s, s]) (F.word []) ℂ) =
      (pc ⊗ₖ pc).submatrix (wordFourEquiv F s) (fun _ => ((), ())) := by
    ext ⟨a, b, c, e, ⟨⟩⟩ ⟨⟩
    rfl
  rw [hA, hB, hC, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end Words

section Frobenius

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The right unit law of a special dagger Frobenius algebra, entrywise. -/
theorem sdf_rightUnit_entry (m : Matrix H (H × H) ℂ) (η : Matrix H Unit ℂ) (hF : SpecialDaggerFrobeniusMatrix m η 1)
    (z' c : H) : ∑ z : H, m z' (c, z) * η z () = if z' = c then 1 else 0 := by
  have k := congrFun (congrFun hF.rightUnit z') c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, insertRightUnit, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)] at k
  simpa using k

/-- **The Frobenius element is idempotent under the product of the pair**: for a special dagger Frobenius algebra
`m`, `η` with a unitary self-crossing `T` passing the product and the unit and fixing the coproduct,
`(m ⊗ m)(1 ⊗ T ⊗ 1)(Δη ⊗ Δη) = Δη`, `Δ = m^*`. -/
theorem frobElement_pairIdem (m : Matrix H (H × H) ℂ) (η : Matrix H Unit ℂ) (T : Matrix (H × H) (H × H) ℂ)
    (hF : SpecialDaggerFrobeniusMatrix m η 1) (hiso : Tᴴ * T = 1) (hco : T * Tᴴ = 1)
    (hmul : MatrixPassNatural (successiveCablePassage T T) T m) (hunit : MatrixPassNatural unitCarrierPassage T η)
    (hfix : T * mᴴ = mᴴ) :
    (m ⊗ₖ m) * midCross T * ((mᴴ * η) ⊗ₖ (mᴴ * η)) = (mᴴ * η).submatrix id (fun _ => ()) := by
  set e := mᴴ * η with he
  have hC := successiveCablePassage_unitary T T hiso hco hiso hco
  have D1 : successiveCablePassage T T * (mᴴ ⊗ₖ (1 : Matrix H H ℂ)) = ((1 : Matrix H H ℂ) ⊗ₖ mᴴ) * T := by
    have ha := congrArg Matrix.conjTranspose hmul.symm
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at ha
    calc successiveCablePassage T T * (mᴴ ⊗ₖ (1 : Matrix H H ℂ))
        = successiveCablePassage T T * ((mᴴ ⊗ₖ (1 : Matrix H H ℂ)) * Tᴴ) * T := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hiso, Matrix.mul_one]
      _ = ((1 : Matrix H H ℂ) ⊗ₖ mᴴ) * T := by
          rw [← ha, ← Matrix.mul_assoc, hC.2, Matrix.one_mul]
  have D2 : successiveCablePassage T T * (e ⊗ₖ (1 : Matrix H H ℂ)) =
      ((1 : Matrix H H ℂ) ⊗ₖ e) * unitCarrierPassage := by
    have k : e ⊗ₖ (1 : Matrix H H ℂ) = (mᴴ ⊗ₖ (1 : Matrix H H ℂ)) * (η ⊗ₖ (1 : Matrix H H ℂ)) := by
      rw [he, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hu : T * (η ⊗ₖ (1 : Matrix H H ℂ)) = ((1 : Matrix H H ℂ) ⊗ₖ η) * unitCarrierPassage := hunit
    rw [k, ← Matrix.mul_assoc, D1, Matrix.mul_assoc, hu, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have S1 : ∀ (k2 y' : H), T *ᵥ (fun q : H × H => ∑ k2' : H, T (q.2, k2) (k2', y') * e (q.1, k2') ()) =
      fun r => if r.1 = y' then e (r.2, k2) () else 0 := by
    intro k2 y'
    funext ⟨y, k1⟩
    have h := congrFun (congrFun D2 (y, (k1, k2))) ((), y')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      successiveCablePassage, passageBlock, unitCarrierPassage, Matrix.submatrix_apply, Fintype.sum_unique,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k1' _ => ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- inverting the outer crossing
  have S2 : ∀ (k1' y₁ k2 y' : H), ∑ k2' : H, T (y₁, k2) (k2', y') * e (k1', k2') () =
      ∑ k1 : H, star (T (y', k1) (k1', y₁)) * e (k1, k2) () := by
    intro k1' y₁ k2 y'
    have h := congrArg (fun v => Tᴴ *ᵥ v) (S1 k2 y')
    simp only [Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec] at h
    have h' := congrFun h (k1', y₁)
    rw [h']
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single y' (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
  -- the coproduct is fixed by the crossing: `m T^* = m`
  have hfix' : m * Tᴴ = m := by
    have k := congrArg Matrix.conjTranspose hfix
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using k
  have S3 : ∀ (x c x1 : H), ∑ a : H, ∑ c' : H, m x (a, c') * star (T (c, x1) (a, c')) = m x (c, x1) := by
    intro x c x1
    have k := congrFun (congrFun hfix' x) (c, x1)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at k
    exact k
  -- the right unit, the Frobenius law, the associativity and the speciality, entrywise
  have U1 : ∀ (z' c : H), ∑ z : H, m z' (c, z) * η z () = if z' = c then 1 else 0 := by
    intro z' c
    have k := congrFun (congrFun hF.rightUnit z') c
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, insertRightUnit, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at k
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)] at k
    simpa using k
  have Fe : ∀ (x b' c z : H), ∑ z' : H, star (m z' (x, b')) * m z' (c, z) = ∑ k : H, m x (c, k) * star (m z (k, b')) := by
    intro x b' c z
    have k := congrFun (congrFun hF.frobenius (x, b')) (c, z)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, multiplyFirstPair, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, id, Equiv.prodAssoc_symm_apply] at k
    simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, star_mul', star_one, star_zero,
      apply_ite star, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
      Finset.sum_ite_irrel] at k
    exact k
  have Ae : ∀ (z x b' d : H), ∑ i : H, m z (i, d) * m i (x, b') = ∑ j : H, m z (x, j) * m j (b', d) := by
    intro z x b' d
    have k := congrFun (congrFun hF.assoc z) (x, (b', d))
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, multiplyFirstPair, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_symm_apply] at k
    simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, star_mul', star_one, star_zero,
      apply_ite star, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
      Finset.sum_ite_irrel] at k
    exact k
  have Se : ∀ (w j : H), ∑ b' : H, ∑ d : H, m w (b', d) * star (m j (b', d)) = if w = j then 1 else 0 := by
    intro w j
    have k := congrFun (congrFun hF.special w) j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply] at k
    exact k
  have he' : ∀ i j : H, e (i, j) () = ∑ z : H, star (m z (i, j)) * η z () := by
    intro i j
    rw [he]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have F1 : ∀ (x c b' : H), ∑ x1 : H, m x (c, x1) * e (x1, b') () = star (m c (x, b')) := by
    intro x c b'
    simp only [he', Finset.mul_sum]
    rw [Finset.sum_comm]
    have k : ∀ z : H, ∑ x1 : H, m x (c, x1) * (star (m z (x1, b')) * η z ()) =
        (∑ z' : H, star (m z' (x, b')) * m z' (c, z)) * η z () := by
      intro z
      rw [Fe, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [k, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, U1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have F2 : ∀ (x b' d : H), ∑ c : H, star (m c (x, b')) * e (c, d) () = ∑ j : H, e (x, j) () * star (m j (b', d)) := by
    intro x b' d
    simp only [he', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have k := congrArg star (Ae z x b' d)
    simp only [star_sum, star_mul'] at k
    calc ∑ c : H, star (m c (x, b')) * (star (m z (c, d)) * η z ())
        = (∑ c : H, star (m z (c, d)) * star (m c (x, b'))) * η z () := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ j : H, star (m z (x, j)) * star (m j (b', d))) * η z () := by rw [k]
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have K : ∀ (x b' c : H), ∑ a : H, ∑ c' : H, m x (a, c') * ∑ b : H, T (c', b') (b, c) * e (a, b) () =
      star (m c (x, b')) := by
    intro x b' c
    simp only [S2, Finset.mul_sum]
    rw [classSum_rot3]
    rw [← F1 x c b']
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [← S3 x c k1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hM : ∀ (a c' b' d : H) (u : Unit × Unit), (midCross T * (e ⊗ₖ e)) ((a, c'), (b', d)) u =
      ∑ b : H, ∑ c : H, T (c', b') (b, c) * (e (a, b) () * e (c, d) ()) := by
    intro a c' b' d u
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, midCross, Matrix.submatrix_apply,
      pairMidEquiv, Equiv.coe_fn_mk, Matrix.one_apply]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single d (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  ext ⟨x, w⟩ ⟨u1, u2⟩
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply (M := m ⊗ₖ m), Fintype.sum_prod_type, Matrix.kroneckerMap_apply, hM,
    Matrix.submatrix_apply, id]
  rw [classSum_swap22]
  have hY : ∀ b' d : H, ∑ a : H, ∑ c' : H, m x (a, c') * m w (b', d) *
      ∑ b : H, ∑ c : H, T (c', b') (b, c) * (e (a, b) () * e (c, d) ()) =
      m w (b', d) * ∑ j : H, e (x, j) () * star (m j (b', d)) := by
    intro b' d
    rw [← F2 x b' d]
    simp only [← K x b', Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [classSum_rot4]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  simp only [hY]
  simp only [Finset.mul_sum]
  rw [classSum_rot3]
  have hS : ∀ j : H, ∑ b' : H, ∑ d : H, m w (b', d) * (e (x, j) () * star (m j (b', d))) =
      e (x, j) () * if w = j then 1 else 0 := by
    intro j
    rw [← Se w j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [hS, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Frobenius


set_option hygiene false in
local notation "U₁" => unitBundle M xfer roots conj keep positive d hpc

set_option hygiene false in
local notation "Zw" => centreWithProduct M xfer roots conj keep positive d hpc

/-- **The product of the unit object**, `𝟙 ⊗ 𝟙 → 𝟙`. -/
def unitMul₀ : Matrix (U₁).X.Xo ((U₁).juxt (U₁)).X.Xo ℂ := Matrix.of fun _ _ => 1

instance unitBundle_Xo_unique : Unique (U₁).X.Xo := inferInstanceAs (Unique Unit)

instance unitBundle_juxt_Xo_subsingleton : Subsingleton ((U₁).juxt (U₁)).X.Xo :=
  inferInstanceAs (Subsingleton (Unit × Unit))

instance unitBundle_juxt_Xo_fintype_card : Fact (Fintype.card ((U₁).juxt (U₁)).X.Xo = 1) := ⟨rfl⟩

/-- The product of the unit object is a map of `𝔉₀`. -/
theorem unitMul₀_F0 : ∃ c : ℂ, c ≠ 0 ∧ F0Map ((U₁).juxt (U₁)).X (U₁).X (c • unitMul₀ M xfer roots conj keep positive d hpc) := by
  refine ⟨1, one_ne_zero, ?_⟩
  have h := F0Map.of_raw xfer conj keep ((U₁).juxt (U₁)).X (U₁).X (FineMap.id _)
  convert h using 1
  rw [one_smul]
  ext i j
  have : Subsingleton (stringWire d ([] ++ [])) := inferInstanceAs (Subsingleton Unit)
  simp [unitMul₀, Matrix.mul_apply, Matrix.one_apply, unitBundle, unitRange, GradeZeroRange.juxt,
    Matrix.kroneckerMap_apply, Fintype.sum_unique, eq_iff_true_of_subsingleton, Finset.card_univ, Fintype.card_prod,
    Fintype.card_unique, GradeZeroRange.cross, stringCross, stringPass, insertLeftUnit, insertRightUnit,
    multiplyFirstPair]

/-- The product of the unit object is unchanged by the passage of the unit object through itself. -/
theorem unitMul₀_self : unitMul₀ M xfer roots conj keep positive d hpc * (U₁).X.cross (U₁).X =
    unitMul₀ M xfer roots conj keep positive d hpc := by
  ext i j
  have : Subsingleton (stringWire d ([] ++ [])) := inferInstanceAs (Subsingleton Unit)
  simp [unitMul₀, Matrix.mul_apply, Matrix.one_apply, unitBundle, unitRange, GradeZeroRange.juxt,
    Matrix.kroneckerMap_apply, Fintype.sum_unique, eq_iff_true_of_subsingleton, Finset.card_univ, Fintype.card_prod,
    Fintype.card_unique, GradeZeroRange.cross, stringCross, stringPass, insertLeftUnit, insertRightUnit,
    multiplyFirstPair]

/-- The product and the unit of the unit object are a special dagger Frobenius algebra. -/
theorem unitMul₀_laws : SpecialDaggerFrobeniusMatrix (unitMul₀ M xfer roots conj keep positive d hpc)
    (1 : Matrix (U₁).X.Xo (U₁).X.Xo ℂ) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext
    simp [unitMul₀, Matrix.mul_apply, Matrix.one_apply, unitBundle, unitRange, GradeZeroRange.juxt,
      Matrix.kroneckerMap_apply, Fintype.sum_unique, eq_iff_true_of_subsingleton, Finset.card_univ, Fintype.card_prod,
      Fintype.card_unique, insertLeftUnit, insertRightUnit, multiplyFirstPair]

/-- **The unit bundle with its product and unit** (Lemma 15.67). -/
def unitWithProduct :
    BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc :=
  BundleWithProduct.ofObjectLaws M xfer roots conj keep positive d hpc (U₁)
    (unitMul₀_F0 M xfer roots conj keep positive d hpc) (unitMul₀_self M xfer roots conj keep positive d hpc)
    ⟨1, one_ne_zero, by rw [one_smul]; exact F0Map_one _⟩ (unitMul₀_laws M xfer roots conj keep positive d hpc)

set_option hygiene false in
local notation "W₀" => unitWithProduct M xfer roots conj keep positive d hpc

/-- **The Frobenius element of the unit bundle**, `Δ₀ η₀ = m̲₀^* u̲₀`. -/
def unitFrobElement : Matrix ((U₁).L × (U₁).L) Unit ℂ := (W₀).code.mᴴ * (W₀).code.η

/-- **The unit of the equal-labels part through the Frobenius element of the unit bundle**:
`U (u_Z ⊗ u_Z)^♮ u_∅(𝟙) = (u_Z^♮ ⊗ u_Z^♮) Δ₀ η₀`, `Δ₀ = m̲₀^*`, `η₀ = u̲₀` the bundled product and unit of `𝟙̲`. -/
theorem centrePairUnit_adj_eq :
    (1 : Matrix (U₁).X.Xo (U₁).X.Xo ℂ)ᴴ * unitMul₀ M xfer roots conj keep positive d hpc *
        ((Zw).uᴴ ⊗ₖ (Zw).uᴴ) = (centrePairUnit M xfer roots conj keep positive d hpc)ᴴ := by
  ext i ⟨x, y⟩
  simp [unitMul₀, centrePairUnit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_unique,
    Matrix.conjTranspose_apply, eq_iff_true_of_subsingleton]
  rw [Fintype.sum_eq_single (((), ()) : (U₁).X.Xo × (U₁).X.Xo)
    (fun z hz => absurd (Subsingleton.elim (α := Unit × Unit) z ((), ())) hz)]

set_option maxHeartbeats 1000000 in
/-- **The identification `U` carries the lift of `u_Z ⊗ u_Z` to `u_Z^♮ ⊗ u_Z^♮` after the coproduct of the unit
bundle**: `U (u_Z ⊗ u_Z)^♮ = (u_Z^♮ ⊗ u_Z^♮) U₀ m₀^♮* f₀`, for any lifts `m₀^♮`, `f₀` of the product and the unit of
the unit object and the identification `U₀` of `𝟙 ⊗ 𝟙`. -/
theorem centrePairUnitLift_frob {U₀ : Matrix ((U₁).L × (U₁).L) ((U₁).juxt (U₁)).L ℂ}
    (hU₀ : IsProductLift (U₁).base (U₁).base ((U₁).juxt (U₁)).base
      (1 : Matrix ((U₁).X.Xo × (U₁).X.Xo) ((U₁).X.Xo × (U₁).X.Xo) ℂ) U₀)
    {ml₀ : Matrix (U₁).L ((U₁).juxt (U₁)).L ℂ}
    (hml₀ : IsLiftOf ((U₁).juxt (U₁)).base (U₁).base (unitMul₀ M xfer roots conj keep positive d hpc) ml₀)
    {fl₀ : Matrix (U₁).L (U₁).L ℂ} (hfl₀ : IsLiftOf (U₁).base (U₁).base 1 fl₀) :
    (Zw).U * centrePairUnitLift M xfer roots conj keep positive d hpc =
      ((Zw).fl ⊗ₖ (Zw).fl) * (U₀ * ml₀ᴴ * fl₀) := by
  have hZ := (Zw).hU
  have hℓa := isLiftOf_adjoint hpc (centrePairUnitLift_isLift M xfer roots conj keep positive d hpc)
  have hfa := isLiftOf_adjoint hpc (Zw).hfl
  have hfl₀a := isLiftOf_adjoint hpc hfl₀
  have key : HMul.hMul (centrePairUnitLift M xfer roots conj keep positive d hpc)ᴴ (Zw).Uᴴ =
      HMul.hMul (fl₀ᴴ * (ml₀ * U₀ᴴ)) ((Zw).flᴴ ⊗ₖ (Zw).flᴴ) := by
    refine liftedMixed_cancel hpc hZ ?_ ?_ ?_
    · rw [← hZ.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc (Zw).Uᴴ, hZ.1, Matrix.one_mul]
    · rw [Matrix.mul_assoc, bal_kron_lift hfa, ← Matrix.mul_assoc, Matrix.mul_assoc fl₀ᴴ,
        liftedProduct_bal hU₀ hml₀]
    · rw [one_kron_mul_split, Matrix.mul_assoc, productLift_phi_one_adj hZ, ← hℓa.2.1,
        one_kron_mul_split (fl₀ᴴ * (ml₀ * U₀ᴴ)), Matrix.mul_assoc, padProd_one_kron, ← hfa.2.1,
        ← padProd_mul_kron, ← Matrix.mul_assoc, one_kron_mul_split fl₀ᴴ, Matrix.mul_assoc _ _ (padProd _ _),
        liftedProduct_pad hU₀ hml₀, ← Matrix.mul_assoc, ← hfl₀a.2.1, Matrix.mul_assoc, ← kron_one_mul_split,
        Matrix.mul_assoc, ← kron_one_mul_split, ← Matrix.mul_assoc, centrePairUnit_adj_eq]
  have k := congrArg Matrix.conjTranspose key
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker] at k
  rw [k]

theorem centreClassCol_eq_frob : centreClassCol M xfer roots conj keep positive d hpc =
    ((Zw).fl ⊗ₖ (Zw).fl) * unitFrobElement M xfer roots conj keep positive d hpc := by
  unfold centreClassCol unitFrobElement
  rw [centrePairUnitLift_frob M xfer roots conj keep positive d hpc (W₀).hU (W₀).hml (W₀).hfl, code_eta_eq]
  simp only [BundleWithProduct.code, bundleProductMap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]


set_option quotPrecheck false

set_option hygiene false in
local notation "Fj" => pairLoopsFamily M xfer roots conj keep positive d hpc lxfer

/-- The column `(u_Z^♮ ⊗ u_Z^♮) Δ₀ η₀` of `Z̲ ⊗ Z̲`. -/
def centreFrobCol :
    Matrix ((centreWithProduct M xfer roots conj keep positive d hpc).B.L ×
      (centreWithProduct M xfer roots conj keep positive d hpc).B.L) Unit ℂ :=
  ((Zw).fl ⊗ₖ (Zw).fl) * unitFrobElement M xfer roots conj keep positive d hpc

/-- **The class state through the Frobenius element of the unit bundle**: `p = (u_Z^♮ ⊗ u_Z^♮) Δ₀ η₀`, read on the
words `[Z, Z]`. -/
theorem centreClassState_eq_frob : centreClassState M xfer roots conj keep positive d hpc lxfer =
    (centreFrobCol M xfer roots conj keep positive d hpc).submatrix
      (wordTwo (fun s => ((Fj).code s).H) centreSort centreSort) (fun _ => ()) := by
  unfold centreClassState centreFrobCol
  rw [centreClassCol_eq_frob]

/-- **The unit of the centre is a homomorphism from the unit object**: `u_Z m₀ = m_Z (u_Z ⊗ u_Z)`. -/
theorem centreUnit_mul_unitMul₀ :
    HMul.hMul (Zw).u (unitMul₀ M xfer roots conj keep positive d hpc) = HMul.hMul (Zw).m ((Zw).u ⊗ₖ (Zw).u) := by
  have laws := centreBundle_laws M xfer roots conj keep positive d hpc
  have hR : ∀ x i, ∑ z, (Zw).m x (i, z) * (Zw).u z () = if x = i then 1 else 0 :=
    sdf_rightUnit_entry _ _ laws
  ext x ⟨a, b⟩
  obtain rfl : a = () := Subsingleton.elim (α := Unit) _ _
  obtain rfl : b = () := Subsingleton.elim (α := Unit) _ _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, unitMul₀, Matrix.of_apply, mul_one]
  have e1 : ∀ i, ∑ j, (Zw).m x (i, j) * ((Zw).u i () * (Zw).u j ()) = (Zw).u i () * if x = i then 1 else 0 := by
    intro i
    rw [← hR x i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Fintype.sum_unique _

/-- The bundled product of the unit bundle, on its labels. -/
def unitMulL : Matrix (U₁).L ((U₁).L × (U₁).L) ℂ := (W₀).code.m

/-- The bundled unit of the unit bundle, on its labels. -/
def unitEtaL : Matrix (U₁).L Unit ℂ := (W₀).code.η

include lxfer in
/-- **The column `(u_Z^♮ ⊗ u_Z^♮) Δ₀ η₀` is idempotent under the product of the pair**:
`(m̲ ⊗ m̲)(1 ⊗ R̲_{Z,Z} ⊗ 1)(p ⊗ p) = p`, the Frobenius element of the unit bundle being carried by `u_Z^♮`. -/
theorem centreFrobCol_idem :
    HMul.hMul (HMul.hMul
        (bundleProductMap M xfer roots conj keep positive d hpc (Zw).B (Zw).U (Zw).ml ⊗ₖ
          bundleProductMap M xfer roots conj keep positive d hpc (Zw).B (Zw).U (Zw).ml)
        (midCross (bundleCross M xfer roots conj keep positive d (Zw).B (Zw).B)))
        (centreFrobCol M xfer roots conj keep positive d hpc ⊗ₖ centreFrobCol M xfer roots conj keep positive d hpc) =
      (centreFrobCol M xfer roots conj keep positive d hpc).submatrix id (fun _ => ()) := by
  have hm : HMul.hMul (bundleProductMap M xfer roots conj keep positive d hpc (Zw).B (Zw).U (Zw).ml)
      ((Zw).fl ⊗ₖ (Zw).fl) = HMul.hMul (Zw).fl (unitMulL M xfer roots conj keep positive d hpc) :=
    (bundleCode_hom_mul (W := W₀) (W' := Zw) (Zw).hfl
      (centreUnit_mul_unitMul₀ M xfer roots conj keep positive d hpc)).symm
  have hT : HMul.hMul (bundleCross M xfer roots conj keep positive d (Zw).B (Zw).B) ((Zw).fl ⊗ₖ (Zw).fl) =
      HMul.hMul ((Zw).fl ⊗ₖ (Zw).fl) (bundleCross M xfer roots conj keep positive d (U₁) (U₁)) :=
    bundleCross_kron_lifts M xfer roots conj keep positive d lxfer (U₁) (U₁) (Zw).B (Zw).hu (Zw).fl (Zw).hfl
      (Zw).hu (Zw).fl (Zw).hfl
  have h1 := pairProd_transport _ _ _ _ _ hm hT (unitFrobElement M xfer roots conj keep positive d hpc)
  have laws := bundleCross_frobLaws M xfer roots conj keep positive d hpc lxfer W₀ W₀
  have h2 := frobElement_pairIdem (unitMulL M xfer roots conj keep positive d hpc)
    (unitEtaL M xfer roots conj keep positive d hpc) (bundleCross M xfer roots conj keep positive d (U₁) (U₁))
    (W₀).frob laws.iso laws.coiso laws.mul laws.unit
    (bundleCross_fixesCopy M xfer roots conj keep positive d hpc lxfer W₀)
  unfold centreFrobCol
  refine h1.trans ?_
  refine (congrArg (fun A => HMul.hMul ((Zw).fl ⊗ₖ (Zw).fl) A) h2).trans ?_
  ext i j
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply]
  rfl

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.66, the class state is idempotent under the product of the pair**:
`(m_Z ⊗ m_Z)(1 ⊗ c_{Z,Z} ⊗ 1)(p ⊗ p) = p` for the class state `p` of the words `[Z, Z]`. -/
theorem centreClassState_idem :
    HMul.hMul (HMul.hMul
        (id (wordKron ((Fj).mulGen centreSort) ((Fj).mulGen centreSort)) :
          Matrix ((Fj).word [centreSort, centreSort])
            ((Fj).word [centreSort, centreSort, centreSort, centreSort]) ℂ)
        (id (wordKron ((Fj).wordProj [centreSort])
            (wordKron ((Fj).crossGen centreSort centreSort) ((Fj).wordProj [centreSort]))) :
          Matrix ((Fj).word [centreSort, centreSort, centreSort, centreSort])
            ((Fj).word [centreSort, centreSort, centreSort, centreSort]) ℂ))
        (id (wordKron (centreClassState M xfer roots conj keep positive d hpc lxfer)
            (centreClassState M xfer roots conj keep positive d hpc lxfer)) :
          Matrix ((Fj).word [centreSort, centreSort, centreSort, centreSort]) ((Fj).word []) ℂ) =
      centreClassState M xfer roots conj keep positive d hpc lxfer := by
  rw [centreClassState_eq_frob]
  refine (word_pairProd_eq (Fj) centreSort (pairLoopsFamily_P_centre M xfer roots conj keep positive d hpc lxfer)
    (centreFrobCol M xfer roots conj keep positive d hpc)).trans ?_
  exact (congrArg (fun A => Matrix.submatrix A (wordTwo (fun s => ((Fj).code s).H) centreSort centreSort)
    (fun _ : (Fj).word [] => ((), ()))) (centreFrobCol_idem M xfer roots conj keep positive d hpc lxfer)).trans rfl

end SymPlGH.Paper.Section15Steps
