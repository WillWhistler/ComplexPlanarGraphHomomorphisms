module

public import SymPlGH.Evaluation.Odd.Record.OuterChargedInputs
public import SymPlGH.Core.AlgebraicMatrixEntries

/-!
# The outer crossings and the charged passages have algebraic entries

Theorem 15.11 (the entries of the datum lie in a number
field).

The core `H` of a presentation is read from its field, so its entries are algebraic; the class charts are
normalised by `1/√n`, algebraic. Hence the class inclusions, the balanced partial maps, the charged and neutral
passages, the class self-passages (`restrictBetweenCurrentCharts`), the normalized sources and the transports, the
supported powers of the carrier blocks (`carrierPowerPassage`) and the crossings of the outer code family
(`outerCross`) all have algebraic entries (`outerCross_algebraic`, `outerPR_algebraic`, `outerPL_algebraic`,
`outerQL_algebraic`, `outerQR_algebraic`). So the odd record inputs exist at every support pair with no
further hypothesis on the entries (`OddSupportPair.exists_outerChargedInputData_of_cyclic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Classical Matrix Kronecker

section Algebraic

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The normalisation `1/√n` of a class chart is algebraic. -/
theorem hadamardClassScale_algebraic (D : Type) [Fintype D] : IsAlgebraic ℚ (hadamardClassScale D) := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [pow_two, hadamardClassScale_mul_self]
  exact (isAlgebraic_natCast (R := ℚ) (A := ℂ) (Fintype.card D)).inv

/-- Supported carrier powers of a matrix with algebraic entries have algebraic entries. -/
theorem supportedCarrierPower_algebraic {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (n : ℕ) : ∀ i j, IsAlgebraic ℚ (supportedCarrierPower M n i j) := by
  have hpow : ∀ m : ℕ, ∀ i j, IsAlgebraic ℚ ((M ^ m) i j) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact SymPlGH.AlgEntries.one
    | succ m ih => rw [pow_succ]; exact SymPlGH.AlgEntries.mul ih hM
  exact SymPlGH.AlgEntries.mul (hpow n)
    (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose hM) hM)

/-- Carrier power passages of a passage with algebraic entries have algebraic entries. -/
theorem carrierPowerPassage_algebraic {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc] [DecidableEq Dc]
    {T : Matrix (X × Dc) (Dc × X) ℂ} (hT : ∀ i j, IsAlgebraic ℚ (T i j)) (n : ℕ) :
    ∀ i j, IsAlgebraic ℚ (carrierPowerPassage T n i j) := fun i j =>
  supportedCarrierPower_algebraic (fun _ _ => hT _ _) n i.2 j.1

/-- The transported code passage of algebraic matrices has algebraic entries. -/
theorem transportCodePassage_algebraic {X Y Dc : Type} [Fintype X] [Fintype Dc] [DecidableEq Dc]
    {U : Matrix Y X ℂ} {T : Matrix (X × Dc) (Dc × X) ℂ} (hU : ∀ i j, IsAlgebraic ℚ (U i j))
    (hT : ∀ i j, IsAlgebraic ℚ (T i j)) : ∀ i j, IsAlgebraic ℚ (transportCodePassage U T i j) :=
  SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.kronecker hU SymPlGH.AlgEntries.one) hT)
    (SymPlGH.AlgEntries.kronecker SymPlGH.AlgEntries.one (SymPlGH.AlgEntries.conjTranspose hU))

/-- The restriction between current charts of algebraic matrices has algebraic entries. -/
theorem restrictBetweenCurrentCharts_algebraic {G Hc Dc : Type} [Fintype Hc] [Fintype Dc] [DecidableEq Dc]
    {J K : Matrix Hc G ℂ} {V : Matrix (Hc × Dc) (Dc × Hc) ℂ} (hJ : ∀ i j, IsAlgebraic ℚ (J i j))
    (hK : ∀ i j, IsAlgebraic ℚ (K i j)) (hV : ∀ i j, IsAlgebraic ℚ (V i j)) :
    ∀ i j, IsAlgebraic ℚ (restrictBetweenCurrentCharts J K V i j) :=
  SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose (SymPlGH.AlgEntries.kronecker hK SymPlGH.AlgEntries.one))
    (SymPlGH.AlgEntries.mul hV (SymPlGH.AlgEntries.kronecker SymPlGH.AlgEntries.one hJ))

/-- The normalized source of a Hadamard matrix with algebraic entries has algebraic entries. -/
theorem normalizedSource_algebraic {H : Matrix I I ℂ} (hH : ∀ i j, IsAlgebraic ℚ (H i j)) :
    ∀ i j, IsAlgebraic ℚ (MaskedDoubleHadamardForm.normalizedSource H i j) := fun i j =>
  (hadamardClassScale_algebraic I).mul (hH i j)

/-- The balanced partial map of a Hadamard matrix with algebraic entries has algebraic entries. -/
theorem balancedPartialMap_algebraic {H : Matrix I I ℂ} (hH : ∀ i j, IsAlgebraic ℚ (H i j)) (S : Finset I)
    (a b : I) : ∀ i j, IsAlgebraic ℚ (balancedPartialMap H S a b i j) := by
  have hcorr : ∀ i s j t, IsAlgebraic ℚ (balancedCorrelation H i s j t) := fun i s j t =>
    (isAlgebraic_natCast (R := ℚ) (A := ℂ) (Fintype.card I)).inv.mul
      (SymPlGH.AlgEntries.sum _ _ fun x _ =>
        (((hH x i).mul (hH x s)).mul (SymPlGH.AlgEntries.star (hH x j))).mul (SymPlGH.AlgEntries.star (hH x t)))
  intro i j
  exact (isAlgebraic_natCast (R := ℚ) (A := ℂ) S.card).inv.mul
    (SymPlGH.AlgEntries.sum _ _ fun s _ => (hcorr i s.val j a).mul (SymPlGH.AlgEntries.star (hcorr i s.val j b)))

variable {H : Matrix I I ℂ} {S : Finset I} (C : MaskedHadamardClassNumbering H S)

/-- The class inclusion has algebraic entries. -/
theorem classInclusion_algebraic : ∀ i d, IsAlgebraic ℚ (C.classInclusion i d) := fun i d => by
  rw [MaskedHadamardClassNumbering.classInclusion_apply]
  exact SymPlGH.AlgEntries.ite _ (hadamardClassScale_algebraic _) isAlgebraic_zero

/-- The compressed balanced map of an algebraic Hadamard matrix has algebraic entries. -/
theorem compressedBalancedMap_algebraic (hH : ∀ i j, IsAlgebraic ℚ (H i j)) (a b : I) :
    ∀ i j, IsAlgebraic ℚ (C.compressedBalancedMap a b i j) :=
  SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose (classInclusion_algebraic C))
    (balancedPartialMap_algebraic hH S a b)) (classInclusion_algebraic C)

/-- The charged passage of an algebraic Hadamard matrix has algebraic entries. -/
theorem chargedPassage_algebraic (hH : ∀ i j, IsAlgebraic ℚ (H i j)) :
    ∀ i j, IsAlgebraic ℚ (C.chargedPassage i j) := fun i j =>
  (compressedBalancedMap_algebraic C) hH i.1 j.2 j.1 i.2

/-- The neutral passage of an algebraic Hadamard matrix has algebraic entries. -/
theorem neutralPassage_algebraic (hH : ∀ i j, IsAlgebraic ℚ (H i j)) :
    ∀ i j, IsAlgebraic ℚ (C.neutralPassage i j) := fun i j =>
  SymPlGH.AlgEntries.mul ((compressedBalancedMap_algebraic C) hH i.1 j.2)
    (SymPlGH.AlgEntries.conjTranspose ((compressedBalancedMap_algebraic C) hH i.1 j.2)) j.1 i.2

/-- The class self-passage of an algebraic Hadamard matrix has algebraic entries. -/
theorem classSelfPassage_algebraic (hH : ∀ i j, IsAlgebraic ℚ (H i j)) :
    ∀ i j, IsAlgebraic ℚ (restrictBetweenCurrentCharts C.classInclusion C.classInclusion C.neutralPassage i j) :=
  restrictBetweenCurrentCharts_algebraic (classInclusion_algebraic C) (classInclusion_algebraic C)
    ((neutralPassage_algebraic C) hH)

end Algebraic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}

/-- The core of the presentation has algebraic entries. -/
theorem presentationCore_algebraic : ∀ i j, IsAlgebraic ℚ (core D.presentation i j) := fun _ _ =>
  isAlgebraic_complexEmbedding_record _ _

/-- The transpose of the core of the presentation has algebraic entries. -/
theorem presentationCore_transpose_algebraic : ∀ i j, IsAlgebraic ℚ ((core D.presentation)ᵀ i j) := fun _ _ =>
  isAlgebraic_complexEmbedding_record _ _

variable {S T : Finset (Fin q)} (charts : DoubleHadamardCharts D.presentation S T)

/-- **The crossings of the outer code family are algebraic.** -/
theorem outerCross_algebraic : ∀ s t x y, IsAlgebraic ℚ (outerCross (outerVL charts) (outerVR charts) s t x y) := by
  intro s t x y
  cases s <;> cases t
  · exact (classSelfPassage_algebraic charts.left) presentationCore_transpose_algebraic x y
  · exact SymPlGH.AlgEntries.submatrix SymPlGH.AlgEntries.one _ _ x y
  · exact SymPlGH.AlgEntries.submatrix SymPlGH.AlgEntries.one _ _ x y
  · exact (classSelfPassage_algebraic charts.right) presentationCore_algebraic x y

/-- The carrier power passages of the outer passage `PR` have algebraic entries. -/
theorem outerPR_algebraic (m : ℕ) : ∀ u v, IsAlgebraic ℚ (carrierPowerPassage (outerPR charts) m u v) :=
  carrierPowerPassage_algebraic ((chargedPassage_algebraic charts.right) presentationCore_algebraic) m

/-- The carrier power passages of the outer passage `PL` have algebraic entries. -/
theorem outerPL_algebraic (m : ℕ) : ∀ u v, IsAlgebraic ℚ (carrierPowerPassage (outerPL charts) m u v) :=
  carrierPowerPassage_algebraic (transportCodePassage_algebraic (normalizedSource_algebraic presentationCore_algebraic)
    ((chargedPassage_algebraic charts.right) presentationCore_algebraic)) m

/-- The carrier power passages of the outer passage `QL` have algebraic entries. -/
theorem outerQL_algebraic (m : ℕ) : ∀ u v, IsAlgebraic ℚ (carrierPowerPassage (outerQL charts) m u v) :=
  carrierPowerPassage_algebraic ((chargedPassage_algebraic charts.left) presentationCore_transpose_algebraic) m

/-- The carrier power passages of the outer passage `QR` have algebraic entries. -/
theorem outerQR_algebraic (m : ℕ) : ∀ u v, IsAlgebraic ℚ (carrierPowerPassage (outerQR charts) m u v) :=
  carrierPowerPassage_algebraic (transportCodePassage_algebraic
    (normalizedSource_algebraic presentationCore_transpose_algebraic) ((chargedPassage_algebraic charts.left)
      presentationCore_transpose_algebraic)) m

variable {period : ℕ} [NeZero period]

/-- **The data of the odd record on the charged letters at a support pair**, with no hypothesis on the
entries (Theorems 15.1 and 15.11). -/
theorem OddSupportPair.exists_outerChargedInputData_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (letterSort : Fin (2 * period) → Bool)
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin q → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y)) :
    ∃ (hL : SelfPassageLaws (outerVL charts)) (hR : SelfPassageLaws (outerVR charts))
      (V W : ℕ → (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).Carrier (Fin q))
      (n : ℕ) (sort : Fin (n + 2) → Bool) (k : ℕ)
      (Rs : (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).SlotResolution sort k)
      (rd : ∀ a, (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).Reader
        (chargedCarrier period V W a) (letterSort a)),
      (∀ m, (V m).pass true = carrierPowerPassage (outerPR charts) m ∧
        (V m).pass false = carrierPowerPassage (outerQR charts) ((period - 1) * m)) ∧
      (∀ m, (W m).pass true = carrierPowerPassage (outerPL charts) m ∧
        (W m).pass false = carrierPowerPassage (outerQL charts) ((period - 1) * m)) ∧
      (∀ a j, (rd a).proj j =
        passageBlock ((chargedCarrier period V W a).pass (letterSort a)) (outerCopiedPoint charts (letterSort a)) j) ∧
      ∃ X : ChargedInputData D period Rs V W letterSort rd,
        X.seed = seed ∧ X.L.complexEmbedding X.root = rootC ∧
        X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧ X.invRoot = rootC⁻¹ :=
  pair.exists_outerChargedInputData C finite charts conj keep roots (outerCross_algebraic charts)
    (outerPR_algebraic charts) (outerPL_algebraic charts) (outerQL_algebraic charts) (outerQR_algebraic charts)
    letterSort rootC root_ne root_algebraic seed norm seed_algebraic

end SymPlGH.Evaluation.Odd
