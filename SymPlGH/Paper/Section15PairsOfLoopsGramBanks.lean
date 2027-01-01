module

public import SymPlGH.Paper.Section15PairsOfLoopsShoreComm
public import SymPlGH.Paper.Section15LoopsSwapPairs
public import SymPlGH.Paper.Section15LoopsPassageLaw

@[expose] public section

/-!
# Lemma 15.66 at the pairs of loops: the four Grams are realisable

The maps of Lemma 15.66 are composed of realisable maps: if the product `m`, the second product `m χ`, the
projection `P` and the unit `u` are realisable, so are the cup `w = m* u`, the bent products `B`, `B₀`, the map
`V = m B`, the map `H = (V ⊗ P) m*`, and the Grams `m m*`, `B* B`, `B₀* B₀`, `H* H`. On the string `𝖢 𝖢`, with
`P = E_J`, `m = E_J v (E_J ⊗ E_J)`, `m χ = m (E_J ⊗ E_J) c (E_J ⊗ E_J)` (`c` the passage of `𝖢 𝖢` through itself)
and `u = 𝟙`, all four are realisable.

* `bankMap_gramCupCol`, `bankMap_gramBend`, `bankMap_gramH`: the cup, the bent product and `H`.
* `gram_banks`: **the four Grams are realisable**, for realisable `P`, `m`, `m χ` and `u`.
* `bankMap_pairsMul`: **the product of pairs is realisable**, as a map from `𝖢 𝖢 ⊗ 𝖢 𝖢` to `𝖢 𝖢`.
* `pairGram_banks`, `pairGram_bankA`, `pairGram_bankB`, `pairGram_bankB₀`, `pairGram_bankH`: **the four Grams on `𝖢 𝖢`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### The maps of Lemma 15.66 on a wire -/

section Wire

variable {d} {A : BankWire X}

/-- **The cup `w = m* u` is realisable.** -/
theorem bankMap_gramCupCol {m : Matrix A.T (A.T × A.T) ℂ} {u : A.T → ℂ} (hm : BankMap (A.tens A) A m)
    (hu : BankMap (BankWire.unit d) A (Matrix.of fun k (_ : Unit) => u k)) :
    BankMap (BankWire.unit d) (A.tens A) (Matrix.of fun k (_ : Unit) => gramCup m u k) := by
  refine (hu.comp hm.adj).congr ?_
  ext k ⟨⟩
  simp [gramCup, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **The bent product `x ↦ Σ w₁ ⊗ M (w₂ ⊗ x)` is realisable.** -/
theorem bankMap_gramBend {w : A.T × A.T → ℂ} {M : Matrix A.T (A.T × A.T) ℂ}
    (hw : BankMap (BankWire.unit d) (A.tens A) (Matrix.of fun k (_ : Unit) => w k)) (hM : BankMap (A.tens A) A M) :
    BankMap A (A.tens A) (gramBend w M) := by
  have u0 := (BankMap.id A).unitOutL (d := d)
  have u1 := hw.tens (BankMap.id A)
  have u2 := (BankMap.id (A.tens (A.tens A))).assocIn'
  have u3 := (BankMap.id A).tens hM
  refine (((u0.comp u1).comp u2).comp u3).congr ?_
  ext ⟨k₁, k₂⟩ x
  simp [gramBend, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single x (fun w _ hw => by simp [hw]) (by simp)]
  rw [Finset.sum_eq_single k₁ (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  rw [Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  simp only [and_self, ↓reduceIte]
  ring

/-- **The map `H = (m B ⊗ P) m*` is realisable.** -/
theorem bankMap_gramH {P : Matrix A.T A.T ℂ} {m M : Matrix A.T (A.T × A.T) ℂ} {u : A.T → ℂ}
    (hP : BankMap A A P) (hm : BankMap (A.tens A) A m) (hM : BankMap (A.tens A) A M)
    (hu : BankMap (BankWire.unit d) A (Matrix.of fun k (_ : Unit) => u k)) :
    BankMap A (A.tens A) (gramH P m M u) :=
  hm.adj.comp (((bankMap_gramBend (bankMap_gramCupCol hm hu) hM).comp hm).tens hP)

/-- **The four Grams of Lemma 15.66 are realisable**: for realisable `P`, `m`, `m χ` and `u`, the Grams `m m*`,
`B* B`, `B₀* B₀` and `H* H` are realisable. -/
theorem gram_banks {P : Matrix A.T A.T ℂ} {m mc : Matrix A.T (A.T × A.T) ℂ} {u : A.T → ℂ}
    (hP : BankMap A A P) (hm : BankMap (A.tens A) A m) (hmc : BankMap (A.tens A) A mc)
    (hu : BankMap (BankWire.unit d) A (Matrix.of fun k (_ : Unit) => u k)) :
    BankMap A A (m * mᴴ) ∧
      BankMap A A ((gramBend (gramCup m u) mc)ᴴ * gramBend (gramCup m u) mc) ∧
      BankMap A A ((gramBend (gramCup m u) m)ᴴ * gramBend (gramCup m u) m) ∧
      BankMap A A ((gramH P m mc u)ᴴ * gramH P m mc u) := by
  have hw := bankMap_gramCupCol hm hu
  have hB := bankMap_gramBend hw hmc
  have hB₀ := bankMap_gramBend hw hm
  have hH := bankMap_gramH hP hm hmc hu
  exact ⟨hm.adj.comp hm, hB.comp hB.adj, hB₀.comp hB₀.adj, hH.comp hH.adj⟩

end Wire

/-! ### The product of pairs is realisable -/

section Pairs

theorem pairsMulBank_regroup (b : Bool) :
    (stringCross d (pairWord b) (loopWord b) ⊗ₖ
      (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
        ((stringAppendEquiv d (loopWord b ++ pairWord b) (loopWord b)).trans
          ((stringAppendEquiv d (loopWord b) (pairWord b)).prodCongr (Equiv.refl _)))
        ((stringAppendEquiv d (pairWord b ++ loopWord b) (loopWord b)).trans
          ((stringAppendEquiv d (pairWord b) (loopWord b)).prodCongr (Equiv.refl _))) =
    ((pairCrossSplit d b ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
        (pairRegroupOut _) (pairRegroupIn _)).submatrix
      ((stringAppendEquiv d (pairWord b) (pairWord b)).trans ((pairSplit d b).prodCongr (pairSplit d b)))
      ((stringAppendEquiv d (pairWord b) (pairWord b)).trans ((pairSplit d b).prodCongr (pairSplit d b))) := by
  ext ⟨x1, x2, x3, x4, x5, x6, x7, x8, ⟨⟩⟩ ⟨y1, y2, y3, y4, y5, y6, y7, y8, ⟨⟩⟩
  rfl

theorem pairsMulBank_eq (b : Bool) :
    ((loopMulJ d b ⊗ₖ loopMulJ d b).submatrix (stringAppendEquiv d (loopWord b) (loopWord b))
        (stringAppendEquiv d (pairWord b) (pairWord b)) :
        Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b ++ pairWord b)) ℂ) *
      ((crossX d (pairWord b) (loopWord b) ⊗ₖ
        (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
          (stringAppendEquiv d (loopWord b ++ pairWord b) (loopWord b))
          (stringAppendEquiv d (pairWord b ++ loopWord b) (loopWord b)) :
        Matrix (stringWire d (pairWord b ++ pairWord b)) (stringWire d (pairWord b ++ pairWord b)) ℂ) =
    (pairsMul d b).submatrix id (stringAppendEquiv d (pairWord b) (pairWord b)) := by
  have e1 : (crossX d (pairWord b) (loopWord b) ⊗ₖ
      (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
        (stringAppendEquiv d (loopWord b ++ pairWord b) (loopWord b))
        (stringAppendEquiv d (pairWord b ++ loopWord b) (loopWord b)) =
      (stringCross d (pairWord b) (loopWord b) ⊗ₖ
        (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
          ((stringAppendEquiv d (loopWord b ++ pairWord b) (loopWord b)).trans
            ((stringAppendEquiv d (loopWord b) (pairWord b)).prodCongr (Equiv.refl _)))
          ((stringAppendEquiv d (pairWord b ++ loopWord b) (loopWord b)).trans
            ((stringAppendEquiv d (pairWord b) (loopWord b)).prodCongr (Equiv.refl _))) := by
    ext x y
    rfl
  have e2 : (loopMulJ d b ⊗ₖ loopMulJ d b).submatrix (stringAppendEquiv d (loopWord b) (loopWord b))
        (stringAppendEquiv d (pairWord b) (pairWord b)) =
      (loopMul d b ⊗ₖ loopMul d b).submatrix (pairSplit d b)
        ((stringAppendEquiv d (pairWord b) (pairWord b)).trans ((pairSplit d b).prodCongr (pairSplit d b))) := by
    ext x y
    rfl
  have e3 : (pairsMul d b).submatrix id (stringAppendEquiv d (pairWord b) (pairWord b)) =
      ((loopMul d b ⊗ₖ loopMul d b) *
        (pairCrossSplit d b ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
          (pairRegroupOut _) (pairRegroupIn _)).submatrix (pairSplit d b)
        ((stringAppendEquiv d (pairWord b) (pairWord b)).trans ((pairSplit d b).prodCongr (pairSplit d b))) := by
    rw [pairsMul_eq_compose, loopPairCompose_eq]
    rfl
  rw [e1, e2, e3, pairsMulBank_regroup]
  exact Matrix.submatrix_mul_equiv _ _ _ _ _

/-- **The product of pairs is realisable**, from `𝖢 𝖢 ⊗ 𝖢 𝖢` to `𝖢 𝖢`. -/
theorem bankMap_pairsMul (b : Bool) :
    BankMap ((BankWire.string d (pairWord b)).tens (BankWire.string d (pairWord b))) (BankWire.string d (pairWord b))
      (pairsMul d b) := by
  have h0 : BankMap ((BankWire.string d (pairWord b)).tens (BankWire.string d (loopWord b)))
      ((BankWire.string d (loopWord b)).tens (BankWire.string d (pairWord b)))
      (stringCross d (pairWord b) (loopWord b)) :=
    BankMap.of_mem ((stringWireA d (loopWord b)).stringPass_mem (pairWord b))
  have h2 := bankMap_toPair d (bankMap_ofPair d h0)
  have hc : BankMap (BankWire.string d (pairWord b ++ loopWord b)) (BankWire.string d (loopWord b ++ pairWord b))
      (crossX d (pairWord b) (loopWord b)) := h2
  have hJ : BankMap (BankWire.string d (pairWord b ++ pairWord b)) (BankWire.string d (pairWord b))
      ((pairsMul d b).submatrix id (stringAppendEquiv d (pairWord b) (pairWord b))) := by
    have j1 := bankMap_juxt d hc (BankMap.id (BankWire.string d (loopWord b)))
    have j2 := bankMap_juxt d (bankMap_loopMulJ d b) (bankMap_loopMulJ d b)
    have j3 : BankMap (BankWire.string d (pairWord b ++ pairWord b)) (BankWire.string d (pairWord b ++ pairWord b))
        ((crossX d (pairWord b) (loopWord b) ⊗ₖ
          (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)).submatrix
            (stringAppendEquiv d (loopWord b ++ pairWord b) (loopWord b))
            (stringAppendEquiv d (pairWord b ++ loopWord b) (loopWord b))) := j1
    have j4 : BankMap (BankWire.string d (pairWord b ++ pairWord b)) (BankWire.string d (pairWord b))
        ((loopMulJ d b ⊗ₖ loopMulJ d b).submatrix (stringAppendEquiv d (loopWord b) (loopWord b))
          (stringAppendEquiv d (pairWord b) (pairWord b))) := j2
    exact (j3.comp j4).congr (pairsMulBank_eq d b)
  have hs := bankMap_toPair d (BankMap.id ((BankWire.string d (pairWord b)).tens (BankWire.string d (pairWord b))))
  refine (hs.comp hJ).congr ?_
  rw [Matrix.submatrix_mul_equiv _ _ _ (stringAppendEquiv d (pairWord b) (pairWord b)) _, Matrix.mul_one]
  rfl

/-- **The passage of `𝖢 𝖢` through itself is realisable.** -/
theorem bankMap_pairCross :
    BankMap ((BankWire.string d (pairWord true)).tens (BankWire.string d (pairWord true)))
      ((BankWire.string d (pairWord true)).tens (BankWire.string d (pairWord true)))
      (stringCross d (pairWord true) (pairWord true)) :=
  BankMap.of_mem ((stringWireA d (pairWord true)).stringPass_mem (pairWord true))

theorem bankMap_pairLoopsProj :
    BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true)) (pairLoopsProj d true) :=
  BankMap.of_mem (pairLoopsProj_spec d true).2.2.2.1

/-- **The product of pairs cut to `J` is realisable**: `m = E_J v (E_J ⊗ E_J)`. -/
theorem bankMap_pairsMulCut :
    BankMap ((BankWire.string d (pairWord true)).tens (BankWire.string d (pairWord true)))
      (BankWire.string d (pairWord true))
      (pairLoopsProj d true * pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true)) :=
  ((((bankMap_pairLoopsProj d).tens (bankMap_pairLoopsProj d)).comp (bankMap_pairsMul d true)).comp
    (bankMap_pairLoopsProj d)).congr (Matrix.mul_assoc _ _ _).symm

/-- **The product after the passage of `J` through itself is realisable**: `m χ = m ((E_J ⊗ E_J) c (E_J ⊗ E_J))`. -/
theorem bankMap_pairsMulCross :
    BankMap ((BankWire.string d (pairWord true)).tens (BankWire.string d (pairWord true)))
      (BankWire.string d (pairWord true))
      (pairLoopsProj d true * pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true) *
        ((pairLoopsProj d true ⊗ₖ pairLoopsProj d true) * stringCross d (pairWord true) (pairWord true) *
          (pairLoopsProj d true ⊗ₖ pairLoopsProj d true))) := by
  have hE := (bankMap_pairLoopsProj d).tens (bankMap_pairLoopsProj d)
  have hX := ((hE.comp (bankMap_pairCross d)).comp hE).congr (Matrix.mul_assoc _ _ _).symm
  exact hX.comp (bankMap_pairsMulCut d)

/-- **The vector `𝟙` of `𝖢 𝖢` is realisable.** -/
theorem bankMap_pairOnes :
    BankMap (BankWire.unit d) (BankWire.string d (pairWord true))
      (Matrix.of fun k (_ : Unit) => (fun _ : stringWire d (pairWord true) => (1 : ℂ)) k) :=
  bankMap_stringOnes d (pairWord true)

end Pairs

/-! ### The four Grams on `𝖢 𝖢` -/

section PairGrams

/-- **The four Grams of Lemma 15.66 on `𝖢 𝖢`**, at `P = E_J`, `m = E_J v (E_J ⊗ E_J)`,
`m χ = m ((E_J ⊗ E_J) c (E_J ⊗ E_J))` and `u = 𝟙`. -/
theorem pairGram_banks :
    let P := pairLoopsProj d true
    let m := pairLoopsProj d true * pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true)
    let mc := m * ((pairLoopsProj d true ⊗ₖ pairLoopsProj d true) * stringCross d (pairWord true) (pairWord true) *
      (pairLoopsProj d true ⊗ₖ pairLoopsProj d true))
    let u : stringWire d (pairWord true) → ℂ := fun _ => 1
    BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true)) (m * mᴴ) ∧
      BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
        ((gramBend (gramCup m u) mc)ᴴ * gramBend (gramCup m u) mc) ∧
      BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
        ((gramBend (gramCup m u) m)ᴴ * gramBend (gramCup m u) m) ∧
      BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
        ((gramH P m mc u)ᴴ * gramH P m mc u) :=
  gram_banks (bankMap_pairLoopsProj d) (bankMap_pairsMulCut d) (bankMap_pairsMulCross d) (bankMap_pairOnes d)

/-- The product of pairs cut to `J`, `E_J v (E_J ⊗ E_J)`. -/
abbrev gramPairMul : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true) × stringWire d (pairWord true)) ℂ :=
  pairLoopsProj d true * pairsMul d true * (pairLoopsProj d true ⊗ₖ pairLoopsProj d true)

theorem pairGram_bankA :
    BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
      ((gramPairMul d) * (gramPairMul d)ᴴ) :=
  (pairGram_banks d).1

theorem pairGram_bankB :
    BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
      ((gramBend (gramCup (gramPairMul d) fun _ => 1) ((gramPairMul d) * pairCrossJ (d := d)))ᴴ *
        gramBend (gramCup (gramPairMul d) fun _ => 1) ((gramPairMul d) * pairCrossJ (d := d))) :=
  (pairGram_banks d).2.1

theorem pairGram_bankB₀ :
    BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
      ((gramBend (gramCup (gramPairMul d) fun _ => 1) (gramPairMul d))ᴴ *
        gramBend (gramCup (gramPairMul d) fun _ => 1) (gramPairMul d)) :=
  (pairGram_banks d).2.2.1

theorem pairGram_bankH :
    BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true))
      ((gramH (pairLoopsProj d true) (gramPairMul d) ((gramPairMul d) * pairCrossJ (d := d)) fun _ => 1)ᴴ *
        gramH (pairLoopsProj d true) (gramPairMul d) ((gramPairMul d) * pairCrossJ (d := d)) fun _ => 1) :=
  (pairGram_banks d).2.2.2

end PairGrams

end SymPlGH.Paper.Section15Steps

