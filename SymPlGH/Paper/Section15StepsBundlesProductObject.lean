module

public import SymPlGH.Paper.Section15StepsBundlesPairCross
public import SymPlGH.Paper.Section15GradeZeroKeepsEveryWire
public import SymPlGH.Paper.Section15GradeZeroStringBank
public import SymPlGH.Paper.Section15GradeZeroEmbedding
public import SymPlGH.Paper.Section15GradeZeroSortedStrings
public import SymPlGH.Paper.Section15GradeZeroRealisableActual
public import SymPlGH.Paper.Section15GradeZeroOnes
public import SymPlGH.Paper.Section15StepsLiftsNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.58: the object `X ⊗ Y` and its bundle

For two objects `X`, `Y` of grade zero the juxtaposition `X ⊗ Y` is an object of grade zero: its string is the
juxtaposition `A B` of the two strings, its range is that of `E_X ⊗ E_Y` (`E_X`, `E_Y` the projections onto the two
ranges), and it is admitted by the second clause of (O2): `E_X ⊗ E_Y` lies below the part of grade zero of `A B`
(Lemma 15.29), is realisable and commutes with the passages of the letters through every wire that the fine classes pass.
At the place of `𝒪` the juxtaposition of two bundles is again a bundle.

* `stringPass_append_keeps`, `KeepsEveryWire.juxt`: a projection commuting with the passages of the letters of `A`,
  beside one commuting with those of `B`, commutes with the passages of the letters of `A B`;
* `GradeZeroRange.range_facts`: the range projection of an object of grade zero is a realisable orthogonal projection
  below the part of grade zero that commutes with the passages of the letters;
* `GradeZeroRange.juxt`, `GradeZeroRange.juxt_isJuxt`: **the object `X ⊗ Y`**;
* `BundleData.juxt`: **the bundle of `X ⊗ Y`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Keeps

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

/-- **Projections commuting with the passages of the letters of two strings, juxtaposed**: if `e` commutes with the
passage of `A` and `e'` with that of `B`, then `e ⊗ e'` commutes with the passage of `A B`, read block by block in the
order of the letters. -/
theorem stringPass_append_keeps {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) {A B : List FineLetter}
    {e : Matrix (stringWire d A) (stringWire d A) ℂ} {e' : Matrix (stringWire d B) (stringWire d B) ℂ}
    (h₁ : ((1 : Matrix Tw Tw ℂ) ⊗ₖ e) * stringPass d c A = stringPass d c A * (e ⊗ₖ (1 : Matrix Tw Tw ℂ)))
    (h₂ : ((1 : Matrix Tw Tw ℂ) ⊗ₖ e') * stringPass d c B = stringPass d c B * (e' ⊗ₖ (1 : Matrix Tw Tw ℂ))) :
    ((1 : Matrix Tw Tw ℂ) ⊗ₖ (e ⊗ₖ e').submatrix (stringAppendEquiv d A B) (stringAppendEquiv d A B)) *
        stringPass d c (A ++ B) =
      stringPass d c (A ++ B) *
        ((e ⊗ₖ e').submatrix (stringAppendEquiv d A B) (stringAppendEquiv d A B) ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
  have k₁ := (natural_iff_blocks (stringPass d c A) (stringPass d c A) e).1 h₁.symm
  have k₂ := (natural_iff_blocks (stringPass d c B) (stringPass d c B) e').1 h₂.symm
  refine ((natural_iff_blocks (stringPass d c (A ++ B)) (stringPass d c (A ++ B)) _).2 ?_).symm
  intro a' b
  set E := stringAppendEquiv d A B with hE
  have hblk : ∀ r r' : stringWire d (A ++ B), passageBlock (stringPass d c (A ++ B)) r r' =
      passageBlock (stringPass d c A) (E r).1 (E r').1 * passageBlock (stringPass d c B) (E r).2 (E r').2 := by
    intro r r'
    rw [stringPass_append_blocks c B A r r', appendSplit_eq]
  have hL : ∑ b', ((e ⊗ₖ e').submatrix E E) b' b • passageBlock (stringPass d c (A ++ B)) a' b' =
      (∑ x, e x (E b).1 • passageBlock (stringPass d c A) (E a').1 x) *
        (∑ y, e' y (E b).2 • passageBlock (stringPass d c B) (E a').2 y) := by
    rw [sum_smul_mul_sum]
    rw [← E.sum_comp (fun p => (e p.1 (E b).1 * e' p.2 (E b).2) •
      (passageBlock (stringPass d c A) (E a').1 p.1 * passageBlock (stringPass d c B) (E a').2 p.2))]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hblk]
    rfl
  have hR : ∑ a, ((e ⊗ₖ e').submatrix E E) a' a • passageBlock (stringPass d c (A ++ B)) a b =
      (∑ x, e (E a').1 x • passageBlock (stringPass d c A) x (E b).1) *
        (∑ y, e' (E a').2 y • passageBlock (stringPass d c B) y (E b).2) := by
    rw [sum_smul_mul_sum]
    rw [← E.sum_comp (fun p => (e (E a').1 p.1 * e' (E a').2 p.2) •
      (passageBlock (stringPass d c A) p.1 (E b).1 * passageBlock (stringPass d c B) p.2 (E b).2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hblk]
    rfl
  rw [hL, hR, k₁, k₂]

end Keeps

section Objects

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **Projections kept by the passages of the letters of two strings, juxtaposed, are kept by those of the
juxtaposition.** -/
theorem KeepsEveryWire.juxt {A B : List FineLetter} {e : Matrix (stringWire d A) (stringWire d A) ℂ}
    {e' : Matrix (stringWire d B) (stringWire d B) ℂ} (h₁ : KeepsEveryWire M d A e) (h₂ : KeepsEveryWire M d B e') :
    KeepsEveryWire M d (A ++ B) ((e ⊗ₖ e').submatrix (stringAppendEquiv d A B) (stringAppendEquiv d A B)) := by
  intro Y _ _ W
  exact stringPass_append_keeps W.pass (h₁ W) (h₂ W)

variable {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The range projection of an object of grade zero** is a realisable orthogonal projection below the part of grade
zero of its string, and it commutes with the passages of the letters through every wire that the fine classes pass. -/
theorem GradeZeroRange.range_facts (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X : GradeZeroRange M d sort pc FP) :
    (X.incl * X.inclᴴ)ᴴ = X.incl * X.inclᴴ ∧ (X.incl * X.inclᴴ) * (X.incl * X.inclᴴ) = X.incl * X.inclᴴ ∧
      gradeZeroProj d X.word * (X.incl * X.inclᴴ) = X.incl * X.inclᴴ ∧
      StringRealisable M d X.word X.word (X.incl * X.inclᴴ) ∧ KeepsEveryWire M d X.word (X.incl * X.inclᴴ) := by
  have hh : (X.incl * X.inclᴴ)ᴴ = X.incl * X.inclᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hi : (X.incl * X.inclᴴ) * (X.incl * X.inclᴴ) = X.incl * X.inclᴴ := by
    rw [show X.incl * X.inclᴴ * (X.incl * X.inclᴴ) = X.incl * (X.inclᴴ * X.incl) * X.inclᴴ by
      simp only [Matrix.mul_assoc], X.iso, Matrix.mul_one]
  refine ⟨hh, hi, ?_⟩
  rcases X.admitted with h | ⟨h1, h2, h3⟩
  · rw [h, X.part.eq]
    exact ⟨gradeZeroProj_idem d _, stringRealisable_gradeZeroProj xfer _,
      keepsEveryWire_of_fixed xfer conj keep _ (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)
        (stringRealisable_gradeZeroProj xfer _) (gradeZeroProj_ones d _)⟩
  · rw [X.part.eq] at h1
    exact ⟨h1, h2, h3⟩

/-- The inclusion of the juxtaposition is an isometry. -/
theorem juxt_incl_iso {A B Xa Xb : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Xa]
    [DecidableEq Xa] [Fintype Xb] [DecidableEq Xb] {W : Type} [Fintype W] [DecidableEq W] (e : W ≃ A × B)
    {I : Matrix A Xa ℂ} {J : Matrix B Xb ℂ} (hI : Iᴴ * I = 1) (hJ : Jᴴ * J = 1) :
    ((I ⊗ₖ J).submatrix e id)ᴴ * (I ⊗ₖ J).submatrix e id = 1 := by
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, hI, hJ, Matrix.one_kronecker_one, Matrix.submatrix_id_id]

/-- The range projection of the juxtaposition is `E_X ⊗ E_Y`. -/
theorem juxt_incl_proj {A B Xa Xb : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Xa]
    [DecidableEq Xa] [Fintype Xb] [DecidableEq Xb] {W : Type} [Fintype W] [DecidableEq W] (e : W ≃ A × B)
    (I : Matrix A Xa ℂ) (J : Matrix B Xb ℂ) :
    (I ⊗ₖ J).submatrix e id * ((I ⊗ₖ J).submatrix e id)ᴴ = ((I * Iᴴ) ⊗ₖ (J * Jᴴ)).submatrix e e := by
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- **The object `X ⊗ Y` of grade zero**: the juxtaposed string `A B`, the range of `E_X ⊗ E_Y`, with the part of grade
zero of `A B`, admitted by the second clause of (O2). -/
abbrev GradeZeroRange.juxt (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X Y : GradeZeroRange M d sort pc FP) : GradeZeroRange M d sort pc FP where
  word := X.word ++ Y.word
  Xo := X.Xo × Y.Xo
  incl := (X.incl ⊗ₖ Y.incl).submatrix (stringAppendEquiv d X.word Y.word) id
  iso := juxt_incl_iso _ X.iso Y.iso
  part := GradeZeroString.ofActual d _ (gradeZeroProj_actual d _)
  admitted := by
    obtain ⟨-, -, a3, a4, a5⟩ := X.range_facts xfer conj keep
    obtain ⟨-, -, b3, b4, b5⟩ := Y.range_facts xfer conj keep
    refine Or.inr ⟨?_, ?_, ?_⟩
    · show gradeZeroProj d (X.word ++ Y.word) * _ = _
      rw [juxt_incl_proj]
      have hJ : juxtProj d X.word Y.word *
          ((X.incl * X.inclᴴ) ⊗ₖ (Y.incl * Y.inclᴴ)).submatrix (stringAppendEquiv d X.word Y.word)
            (stringAppendEquiv d X.word Y.word) =
          ((X.incl * X.inclᴴ) ⊗ₖ (Y.incl * Y.inclᴴ)).submatrix (stringAppendEquiv d X.word Y.word)
            (stringAppendEquiv d X.word Y.word) := by
        rw [juxtProj, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, a3, b3]
      rw [← hJ, ← Matrix.mul_assoc, gradeZeroProj_append_juxtProj]
    · rw [juxt_incl_proj]
      exact stringRealisable_juxt_self a4 b4
    · rw [juxt_incl_proj]
      exact KeepsEveryWire.juxt a5 b5

/-- **`X ⊗ Y` is the juxtaposition of `X` and `Y`**, by the identity. -/
theorem GradeZeroRange.juxt_isJuxt (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (X Y : GradeZeroRange M d sort pc FP) :
    IsJuxt X Y (X.juxt xfer conj keep Y) (1 : Matrix (X.Xo × Y.Xo) (X.Xo × Y.Xo) ℂ) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · show (1 : Matrix (X.Xo × Y.Xo) (X.Xo × Y.Xo) ℂ)ᴴ * (1 : Matrix (X.Xo × Y.Xo) (X.Xo × Y.Xo) ℂ) = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  · show (1 : Matrix (X.Xo × Y.Xo) (X.Xo × Y.Xo) ℂ) * (1 : Matrix (X.Xo × Y.Xo) (X.Xo × Y.Xo) ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  · show (X.incl ⊗ₖ Y.incl) * (1 : Matrix (X.Xo × Y.Xo) (X.Xo × Y.Xo) ℂ) =
      ((X.incl ⊗ₖ Y.incl).submatrix (stringAppendEquiv d X.word Y.word) id).submatrix
        (stringAppendEquiv d X.word Y.word).symm id
    rw [Matrix.mul_one, Matrix.submatrix_submatrix]
    ext i j
    simp

end Objects

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}

/-- **The bundle of `X ⊗ Y`**: the juxtaposition of the two objects at the place of `𝒪`, on the range of an isometry
onto the projection of its lift. -/
abbrev BundleData.juxt (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc) :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc where
  X := B.X.juxt xfer conj keep B'.X
  hk := GradeZeroRange.keepsAll xfer conj keep _
  L := Fin (SymPlGH.Decision.Spaces.Pair.isoRank (hostPiFull pc
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) ((B.X.juxt xfer conj keep B'.X).pass [])))
  i := SymPlGH.Decision.Spaces.Pair.isoMat (hostPiFull pc
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) ((B.X.juxt xfer conj keep B'.X).pass []))
  hi := (SymPlGH.Decision.Spaces.Pair.isoMat_spec
    (hostPiFull_herm (longerHostHyps M xfer roots conj keep positive d bundleSort hpc (B.X.juxt xfer conj keep B'.X)))
    (hostPiFull_idem (longerHostHyps M xfer roots conj keep positive d bundleSort hpc
      (B.X.juxt xfer conj keep B'.X)))).1
  hii := (SymPlGH.Decision.Spaces.Pair.isoMat_spec
    (hostPiFull_herm (longerHostHyps M xfer roots conj keep positive d bundleSort hpc (B.X.juxt xfer conj keep B'.X)))
    (hostPiFull_idem (longerHostHyps M xfer roots conj keep positive d bundleSort hpc
      (B.X.juxt xfer conj keep B'.X)))).2

/-- The object of the bundle of `X ⊗ Y` is the juxtaposition of the two objects, by the identity. -/
theorem BundleData.juxt_isJuxt (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
    (keep := keep) (positive := positive) (d := d) hpc) :
    IsJuxt B.X B'.X (B.juxt B').X (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) :=
  GradeZeroRange.juxt_isJuxt xfer conj keep B.X B'.X

end Bundles

end SymPlGH.Paper.Section15Steps
