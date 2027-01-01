module

public import SymPlGH.Paper.Section15CentreInPairsLaws
public import SymPlGH.Paper.Section15PairsOfLoopsProductRange
public import SymPlGH.Paper.Section15PairsOfLoopsOverSummands
public import SymPlGH.Paper.Section15CutsGradeCornerF0
public import SymPlGH.Paper.Section15GradeZeroEmbedding

@[expose] public section

/-!
# Lemma 15.66: the two insertions of the centre in `J′`, through the mirror of `J` onto `J′`

`J′` is the object of the pairs of loops with the two letters in the other order. The exchange `U ⊗ U` of the two
letters of each loop carries the string of `J` onto that of `J′`, the projection `E_J` onto `E_{J′}` and the product
of pairs `v_T` onto `v_F`. Compressed to the two objects it is the mirror `w = ι_{J′}^* (U ⊗ U) ι_J`
(`pairLoopsMirror`): a unitary map of `𝔉₀` from `J` to `J′` that carries the product and the unit of `J` to those of
`J′` (`pairLoopsMirror_mul`, `pairLoopsMirror_unit`). The insertions of the centre in `J′` are the insertions in `J`
followed by the mirror, `f′ = w f` and `g′ = w g` (`centreLeftMapPrime`, `centreRightMapPrime`): nonzero multiples
of maps of `𝔉₀` and homomorphisms of the products and the units.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The exchange of the letters carries the unit of pairs of `J` to that of `J′`**: `(U ⊗ U) 𝟙 = 𝟙`. -/
theorem loopPairSwap_pairOnes : loopPairSwap d * pairOnes d true = pairOnes d false := by
  have h : ∀ x, ∑ y, loopSwap d x y = 1 := fun x => by
    have e := congrFun (congrFun (loopSwap_loopOnes d) x) ()
    simpa [Matrix.mul_apply, loopOnes] using e
  ext z u
  simp only [loopPairSwap, pairOnes, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, mul_one]
  rw [Equiv.sum_comp (pairSplit d true) (fun p => (loopSwap d ⊗ₖ loopSwap d) (pairSplit d false z) p)]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ← Finset.mul_sum, h, mul_one]

/-- `E_{J′} (U ⊗ U) = (U ⊗ U) E_J`. -/
theorem pairLoopsProj_loopPairSwap :
    pairLoopsProj d false * loopPairSwap d = loopPairSwap d * pairLoopsProj d true := by
  rw [loopPairSwap_pairLoopsProj, Matrix.mul_assoc, loopPairSwap_iso, Matrix.mul_one]

/-- `v_F (V ⊗ V) = V v_T`, `V = U ⊗ U`. -/
theorem pairsMul_false_loopPairSwap :
    pairsMul d false * (loopPairSwap d ⊗ₖ loopPairSwap d) = loopPairSwap d * pairsMul d true := by
  rw [loopPairSwap_pairsMul, Matrix.mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    loopPairSwap_iso, Matrix.one_kronecker_one, Matrix.mul_one]

end Strings

section Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The exchange of the letters is a map of `𝔉₁`** from the string of `J` to the string of `J′`: the adjoint of
the two exchanges of a letter of `F_L` with a following letter of `F_R`. -/
theorem loopPairSwap_fineMap : FineMap M d sort pc FP (pairWord true) (pairWord false) (loopPairSwap d) := by
  have h1 : FineMap M d sort pc FP (pairWord false) (loopWord true ++ loopWord false) (pairSwapFirst d) :=
    fineMap_letterSwapAt (loopWord false) []
  have h2 : FineMap M d sort pc FP (loopWord true ++ loopWord false) (pairWord true) (pairSwapSecond d) :=
    fineMap_letterSwapAt [] (loopWord true)
  have h := FineMap.adjoint (FineMap.comp h1 h2)
  rwa [letterSwap_pair, Matrix.conjTranspose_conjTranspose] at h

end Fine

section Abstract

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {ι : Matrix (stringWire d (pairWord true)) Xo ℂ} {ι' : Matrix (stringWire d (pairWord false)) Xo' ℂ}
  (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d true) (hι' : ι'ᴴ * ι' = 1)
  (hp' : ι' * ι'ᴴ = pairLoopsProj d false)

variable (d) in
/-- **The mirror** `w = ι′^* (U ⊗ U) ι` between two isometries onto `E_J` and `E_{J′}`. -/
def pairMirror (ι : Matrix (stringWire d (pairWord true)) Xo ℂ) (ι' : Matrix (stringWire d (pairWord false)) Xo' ℂ) :
    Matrix Xo' Xo ℂ :=
  ι'ᴴ * loopPairSwap d * ι

include hι hp hp' in
/-- `ι′ w = (U ⊗ U) ι` for the mirror `w = ι′^* (U ⊗ U) ι`. -/
theorem incl_mirror : ι' * (ι'ᴴ * loopPairSwap d * ι) = loopPairSwap d * ι := by
  calc ι' * (ι'ᴴ * loopPairSwap d * ι) = ι' * ι'ᴴ * loopPairSwap d * ι := by simp only [Matrix.mul_assoc]
    _ = loopPairSwap d * (ι * ιᴴ) * ι := by rw [hp', pairLoopsProj_loopPairSwap, hp]
    _ = loopPairSwap d * ι := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hι, Matrix.mul_one]

include hι hp hι' hp' in
/-- **The mirror is an isometry**: `w^* w = 1`. -/
theorem mirror_iso : (ι'ᴴ * loopPairSwap d * ι)ᴴ * (ι'ᴴ * loopPairSwap d * ι) = 1 := by
  calc (ι'ᴴ * loopPairSwap d * ι)ᴴ * (ι'ᴴ * loopPairSwap d * ι)
      = ιᴴ * ((loopPairSwap d)ᴴ * ((ι' * ι'ᴴ) * loopPairSwap d)) * ι := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = ιᴴ * (ι * ιᴴ) * ι := by
        rw [hp', pairLoopsProj_loopPairSwap, ← Matrix.mul_assoc (loopPairSwap d)ᴴ, loopPairSwap_iso, Matrix.one_mul,
          hp]
    _ = 1 := by rw [← Matrix.mul_assoc, hι, Matrix.one_mul, hι]

include hι hp hι' hp' in
/-- **The mirror is a coisometry**: `w w^* = 1`. -/
theorem mirror_coiso : (ι'ᴴ * loopPairSwap d * ι) * (ι'ᴴ * loopPairSwap d * ι)ᴴ = 1 := by
  calc (ι'ᴴ * loopPairSwap d * ι) * (ι'ᴴ * loopPairSwap d * ι)ᴴ
      = ι'ᴴ * (loopPairSwap d * (ι * ιᴴ) * (loopPairSwap d)ᴴ) * ι' := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = ι'ᴴ * (ι' * ι'ᴴ) * ι' := by rw [hp, ← loopPairSwap_pairLoopsProj, hp']
    _ = 1 := by rw [← Matrix.mul_assoc, hι', Matrix.one_mul, hι']

include hι hp hι' hp' in
/-- **The mirror carries the product of `J` to that of `J′`**: `w m₀ = m₀′ (w ⊗ w)`. -/
theorem mirror_mul :
    (ι'ᴴ * loopPairSwap d * ι) * pairsMul₀ d true ι =
      pairsMul₀ d false ι' * ((ι'ᴴ * loopPairSwap d * ι) ⊗ₖ (ι'ᴴ * loopPairSwap d * ι)) := by
  have hv := pairsMul_iota true hι hp
  have hk : ι * (ιᴴ * (pairsMul d true * (ι ⊗ₖ ι))) = pairsMul d true * (ι ⊗ₖ ι) := by
    rw [hv, ← Matrix.mul_assoc ιᴴ, hι, Matrix.one_mul]
  have hm : ι' * (ι'ᴴ * (loopPairSwap d * ι)) = loopPairSwap d * ι := by
    rw [← Matrix.mul_assoc ι'ᴴ]; exact incl_mirror hι hp hp'
  rw [pairsMul₀, pairsMul₀]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, hm, Matrix.mul_kronecker_mul, ← Matrix.mul_assoc (pairsMul d false),
    pairsMul_false_loopPairSwap, hk, Matrix.mul_assoc]

include hι hp hι' hp' in
/-- **The mirror carries the unit of `J` to that of `J′`**: `w ι^* 𝟙 = ι′^* 𝟙`. -/
theorem mirror_unit : (ι'ᴴ * loopPairSwap d * ι) * pairsUnit₀ d true ι = pairsUnit₀ d false ι' := by
  rw [pairsUnit₀, pairsUnit₀]
  calc ι'ᴴ * loopPairSwap d * ι * (ιᴴ * pairOnes d true)
      = ι'ᴴ * ((loopPairSwap d * (ι * ιᴴ)) * pairOnes d true) := by simp only [Matrix.mul_assoc]
    _ = ι'ᴴ * ((ι' * ι'ᴴ) * (loopPairSwap d * pairOnes d true)) := by
        rw [hp, ← pairLoopsProj_loopPairSwap, hp']; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← Matrix.mul_assoc ι'ᴴ (ι' * ι'ᴴ), ← Matrix.mul_assoc ι'ᴴ ι', hι', Matrix.one_mul,
          loopPairSwap_pairOnes]

end Abstract

section Bundles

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The mirror of `J` onto `J′`**: `w = ι_{J′}^* (U ⊗ U) ι_J`. -/
def pairLoopsMirror :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).B.X.Xo (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X.Xo ℂ :=
  pairMirror d (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl
    (pairLoopsBundle M xfer roots conj keep positive d hpc false).X.incl

/-- **The left insertion of the centre in `J′`**: `f′ = w f`. -/
def centreLeftMapPrime :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).B.X.Xo (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo ℂ :=
  pairLoopsMirror M xfer roots conj keep positive d hpc * centreLeftMap M xfer roots conj keep positive d hpc

/-- **The right insertion of the centre in `J′`**: `g′ = w g`. -/
def centreRightMapPrime :
    Matrix (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).B.X.Xo (centreWithProduct M xfer roots conj keep positive d hpc).B.X.Xo ℂ :=
  pairLoopsMirror M xfer roots conj keep positive d hpc * centreRightMap M xfer roots conj keep positive d hpc

theorem pairLoopsWithProduct_m_eq (b : Bool) :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).m =
      (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ))⁻¹ • pairsMul₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl := rfl

theorem pairLoopsWithProduct_u_eq (b : Bool) :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc b).u =
      (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) • pairsUnit₀ d b (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl := rfl

variable {M xfer roots conj keep positive d hpc}

theorem pairLoopsIncl_iso' (b : Bool) : (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.inclᴴ * (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl = 1 :=
  (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.iso

theorem pairLoopsIncl_range' (b : Bool) :
    (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.incl * (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.inclᴴ = pairLoopsProj d b :=
  pairLoopsRange_range xfer conj keep b

/-- **The mirror is unitary**: `w^* w = 1`. -/
theorem pairLoopsMirror_iso : (pairLoopsMirror M xfer roots conj keep positive d hpc)ᴴ * pairLoopsMirror M xfer roots conj keep positive d hpc = 1 :=
  mirror_iso (pairLoopsIncl_iso' true) (pairLoopsIncl_range' true) (pairLoopsIncl_iso' false) (pairLoopsIncl_range' false)

/-- **The mirror is unitary**: `w w^* = 1`. -/
theorem pairLoopsMirror_coiso : pairLoopsMirror M xfer roots conj keep positive d hpc * (pairLoopsMirror M xfer roots conj keep positive d hpc)ᴴ = 1 :=
  mirror_coiso (pairLoopsIncl_iso' true) (pairLoopsIncl_range' true) (pairLoopsIncl_iso' false)
    (pairLoopsIncl_range' false)

/-- **The mirror carries the product of `J` to that of `J′`**: `w m_J = m_{J′} (w ⊗ w)`. -/
theorem pairLoopsMirror_mul :
    pairLoopsMirror M xfer roots conj keep positive d hpc * (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m = (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).m * (pairLoopsMirror M xfer roots conj keep positive d hpc ⊗ₖ pairLoopsMirror M xfer roots conj keep positive d hpc) := by
  rw [pairLoopsWithProduct_m_eq, pairLoopsWithProduct_m_eq, pairLoopsScale_false, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  exact mirror_mul (pairLoopsIncl_iso' true) (pairLoopsIncl_range' true) (pairLoopsIncl_iso' false)
    (pairLoopsIncl_range' false)

/-- **The mirror carries the unit of `J` to that of `J′`**: `w u_J = u_{J′}`. -/
theorem pairLoopsMirror_unit : pairLoopsMirror M xfer roots conj keep positive d hpc * (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).u = (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).u := by
  rw [pairLoopsWithProduct_u_eq, pairLoopsWithProduct_u_eq, pairLoopsScale_false, Matrix.mul_smul]
  congr 1
  exact mirror_unit (pairLoopsIncl_iso' true) (pairLoopsIncl_range' true) (pairLoopsIncl_iso' false)
    (pairLoopsIncl_range' false)

/-- **The mirror is a map of `𝔉₀`** from `J` to `J′`: the compression of the exchange of the letters. -/
theorem pairLoopsMirror_F0 :
    F0Map (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).B.X (pairLoopsMirror M xfer roots conj keep positive d hpc) :=
  F0Map.of_raw xfer conj keep (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).B.X
    loopPairSwap_fineMap

/-- **The left insertion in `J′` is a homomorphism of the products**: `f′ m_Z = m_{J′} (f′ ⊗ f′)`. -/
theorem centreLeftMapPrime_mul :
    centreLeftMapPrime M xfer roots conj keep positive d hpc * (centreWithProduct M xfer roots conj keep positive d hpc).m =
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).m * (centreLeftMapPrime M xfer roots conj keep positive d hpc ⊗ₖ centreLeftMapPrime M xfer roots conj keep positive d hpc) := by
  rw [centreLeftMapPrime, Matrix.mul_assoc, centreLeftMap_mul, ← Matrix.mul_assoc, pairLoopsMirror_mul,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

/-- **The right insertion in `J′` is a homomorphism of the products**: `g′ m_Z = m_{J′} (g′ ⊗ g′)`. -/
theorem centreRightMapPrime_mul :
    centreRightMapPrime M xfer roots conj keep positive d hpc * (centreWithProduct M xfer roots conj keep positive d hpc).m =
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).m * (centreRightMapPrime M xfer roots conj keep positive d hpc ⊗ₖ centreRightMapPrime M xfer roots conj keep positive d hpc) := by
  rw [centreRightMapPrime, Matrix.mul_assoc, centreRightMap_mul, ← Matrix.mul_assoc, pairLoopsMirror_mul,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

/-- **The left insertion in `J′` carries the unit of the centre to the unit of `J′`.** -/
theorem centreLeftMapPrime_unit :
    centreLeftMapPrime M xfer roots conj keep positive d hpc * (centreWithProduct M xfer roots conj keep positive d hpc).u = (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).u := by
  rw [centreLeftMapPrime, Matrix.mul_assoc, centreLeftMap_unit, pairLoopsMirror_unit]

/-- **The right insertion in `J′` carries the unit of the centre to the unit of `J′`.** -/
theorem centreRightMapPrime_unit :
    centreRightMapPrime M xfer roots conj keep positive d hpc * (centreWithProduct M xfer roots conj keep positive d hpc).u = (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).u := by
  rw [centreRightMapPrime, Matrix.mul_assoc, centreRightMap_unit, pairLoopsMirror_unit]

/-- **The left insertion in `J′` is a nonzero multiple of a map of `𝔉₀`.** -/
theorem centreLeftMapPrime_F0 :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (centreWithProduct M xfer roots conj keep positive d hpc).B.X (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).B.X
      (c • centreLeftMapPrime M xfer roots conj keep positive d hpc) := by
  obtain ⟨c, hc, h⟩ := centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  refine ⟨c, hc, ?_⟩
  rw [centreLeftMapPrime, ← Matrix.mul_smul]
  exact F0Map.comp' h pairLoopsMirror_F0

/-- **The right insertion in `J′` is a nonzero multiple of a map of `𝔉₀`.** -/
theorem centreRightMapPrime_F0 :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (centreWithProduct M xfer roots conj keep positive d hpc).B.X (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).B.X
      (c • centreRightMapPrime M xfer roots conj keep positive d hpc) := by
  obtain ⟨c, hc, h⟩ := centreRightMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  refine ⟨c, hc, ?_⟩
  rw [centreRightMapPrime, ← Matrix.mul_smul]
  exact F0Map.comp' h pairLoopsMirror_F0

/-- **The count of the two insertions in `J′` is that of the two insertions in `J`**:
`u_{J′}^* m_{J′} (f′ ⊗ g′) = u_J^* m_J (f ⊗ g)`. -/
theorem centreInsertPrime_count :
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).uᴴ * (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).m *
        (centreLeftMapPrime M xfer roots conj keep positive d hpc ⊗ₖ centreRightMapPrime M xfer roots conj keep positive d hpc) =
      (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).uᴴ * (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m *
        (centreLeftMap M xfer roots conj keep positive d hpc ⊗ₖ centreRightMap M xfer roots conj keep positive d hpc) := by
  have hu : (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).uᴴ * pairLoopsMirror M xfer roots conj keep positive d hpc = (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).uᴴ := by
    rw [← pairLoopsMirror_unit, Matrix.conjTranspose_mul, Matrix.mul_assoc, pairLoopsMirror_iso, Matrix.mul_one]
  calc (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).uᴴ * (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).m *
        (centreLeftMapPrime M xfer roots conj keep positive d hpc ⊗ₖ centreRightMapPrime M xfer roots conj keep positive d hpc)
      = (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).uᴴ * ((pairLoopsWithProduct M xfer roots conj keep positive d hpc false).m * (pairLoopsMirror M xfer roots conj keep positive d hpc ⊗ₖ pairLoopsMirror M xfer roots conj keep positive d hpc)) *
          (centreLeftMap M xfer roots conj keep positive d hpc ⊗ₖ centreRightMap M xfer roots conj keep positive d hpc) := by
        rw [centreLeftMapPrime, centreRightMapPrime, Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    _ = (pairLoopsWithProduct M xfer roots conj keep positive d hpc false).uᴴ * pairLoopsMirror M xfer roots conj keep positive d hpc * (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).m *
          (centreLeftMap M xfer roots conj keep positive d hpc ⊗ₖ centreRightMap M xfer roots conj keep positive d hpc) := by
        rw [← pairLoopsMirror_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu]

end Bundles

end SymPlGH.Paper.Section15Steps
