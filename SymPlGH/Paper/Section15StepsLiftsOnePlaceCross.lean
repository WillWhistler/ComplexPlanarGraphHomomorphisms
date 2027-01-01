module

public import SymPlGH.Paper.Section15StepsLiftsOnePlaceLift
public import SymPlGH.Paper.Section15StepsSymmetryCInstanceCross

/-!
# Section 15.11, Lemma 15.58 (c): at one place `c_{X,Y}` is the lift of the passage of `X` through `Y` of Step 9

* `cross_projections`: the passage of the string of `X` through that of `Y` carries the projection onto `X ⊗ Y` to
  that onto `Y ⊗ X` (Lemma 15.44(ii), proof).
* `F0Map_cross`: the passage `k^* c_{X,Y} j` of Lemma 15.44 between the juxtapositions `X ⊗ Y` and `Y ⊗ X` is a map
  of `𝔉₀`.
* `Corner.bothSides_liftCross_isLift`: **Lemma 15.58 (c)**, the statement in italics.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section F0

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **The passage of the string of `X` through that of `Y` carries `X ⊗ Y` to `Y ⊗ X`** (Lemma 15.44(ii), proof). -/
theorem cross_projections (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (X Y : GradeZeroRange M d sort pc FP) :
    stringCross d X.word Y.word * ((X.incl * X.inclᴴ) ⊗ₖ (Y.incl * Y.inclᴴ)) =
      ((Y.incl * Y.inclᴴ) ⊗ₖ (X.incl * X.inclᴴ)) * stringCross d X.word Y.word := by
  have idem : ∀ {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] (j : Matrix Z W ℂ), jᴴ * j = 1 →
      j * jᴴ * (j * jᴴ) = j * jᴴ := fun j hj => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc jᴴ, hj, Matrix.one_mul]
  have hPe : ∀ Z : GradeZeroRange M d sort pc FP, Z.part.P * (Z.incl * Z.inclᴴ) = Z.incl * Z.inclᴴ := fun Z => by
    rw [← Matrix.mul_assoc, Z.part_mul_incl]
  have heP : ∀ Z : GradeZeroRange M d sort pc FP, Z.incl * Z.inclᴴ * Z.part.P = Z.incl * Z.inclᴴ := fun Z => by
    have h := congrArg Matrix.conjTranspose (hPe Z)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Z.part.herm, Matrix.mul_assoc] using h
  exact symm_ranges (stringCross d X.word Y.word) (stringCross d Y.word X.word) Y.part.P (Y.incl * Y.inclᴴ)
    X.part.P (X.incl * X.inclᴴ) (stringCross_symm Y.word X.word Y.part X.part)
    (stringCross_symm X.word Y.word X.part Y.part) (stringCross_intertwine Y.word X.word Y.part X.part)
    (stringCross_intertwine X.word Y.word X.part Y.part)
    (stringCross_wireProj Y.word X.word Y.part X.part (Y.proj_mem lxfer) (idem Y.incl Y.iso))
    (stringCross_wireProj X.word Y.word X.part Y.part (X.proj_mem lxfer) (idem X.incl X.iso))
    (hPe Y) (heP Y) (hPe X) (heP X)

/-- The two clauses of a map of `𝔉₀` for the compressed passage, with the inclusions of the juxtapositions given as
the inclusions of the factors after `j`, `k`. -/
theorem cross_compress_clauses (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    (X Y : GradeZeroRange M d sort pc FP) {Z₁ Z₂ : Type} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]
    (incl : Matrix (stringWire d (X.word ++ Y.word)) Z₁ ℂ) (incl' : Matrix (stringWire d (Y.word ++ X.word)) Z₂ ℂ)
    (j : Matrix (X.Xo × Y.Xo) Z₁ ℂ) (k : Matrix (Y.Xo × X.Xo) Z₂ ℂ) (hjj' : j * jᴴ = 1) (hkk' : k * kᴴ = 1)
    (hI : incl = ((X.incl ⊗ₖ Y.incl) * j).submatrix (stringAppendEquiv d X.word Y.word) id)
    (hI' : incl' = ((Y.incl ⊗ₖ X.incl) * k).submatrix (stringAppendEquiv d Y.word X.word) id) :
    crossX d X.word Y.word * (incl * inclᴴ) = (incl' * incl'ᴴ) * crossX d X.word Y.word ∧
      kᴴ * X.cross Y * j = incl'ᴴ * crossX d X.word Y.word * incl := by
  have hB : ((X.incl ⊗ₖ Y.incl) * j) * ((X.incl ⊗ₖ Y.incl) * j)ᴴ = (X.incl * X.inclᴴ) ⊗ₖ (Y.incl * Y.inclᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc j, hjj', Matrix.one_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hB' : ((Y.incl ⊗ₖ X.incl) * k) * ((Y.incl ⊗ₖ X.incl) * k)ᴴ = (Y.incl * Y.inclᴴ) ⊗ₖ (X.incl * X.inclᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k, hkk', Matrix.one_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have hp : ∀ {A Z : Type} [Fintype A] [DecidableEq A] [Fintype Z] {W' : List FineLetter}
      (ee : stringWire d W' ≃ A) (Bm : Matrix A Z ℂ),
      (Bm.submatrix ee id) * (Bm.submatrix ee id)ᴴ = (Bm * Bmᴴ).submatrix ee ee := by
    intro A Z _ _ _ W' ee Bm
    ext a b
    simp [Matrix.mul_apply]
  subst hI hI'
  refine ⟨?_, ?_⟩
  · rw [hp, hp, hB, hB', crossX, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      cross_projections lxfer X Y]
  · rw [crossX, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, GradeZeroRange.cross, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker]
    simp only [Matrix.mul_assoc]

/-- **The passage of Step 9 between the juxtapositions is a map of `𝔉₀`**: for juxtapositions `X ⊗ Y` (by `j`) and
`Y ⊗ X` (by `k`), `k^* c_{X,Y} j` is the compression of the passage `c_{X.word, Y.word}` of Lemma 15.44, a map of `𝔉₁`
between the strings, which carries the one range into the other. -/
theorem F0Map_cross (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
    {X Y XY YX : GradeZeroRange M d sort pc FP} {j : Matrix (X.Xo × Y.Xo) XY.Xo ℂ}
    {k : Matrix (Y.Xo × X.Xo) YX.Xo ℂ} (hj : IsJuxt X Y XY j) (hk : IsJuxt Y X YX k) :
    F0Map XY YX (kᴴ * X.cross Y * j) := by
  obtain ⟨hjj, hjj', hw, hinc⟩ := hj
  obtain ⟨hkk, hkk', hw', hinc'⟩ := hk
  obtain ⟨w, Xo, incl, iso, part, adm⟩ := XY
  obtain ⟨w', Xo', incl', iso', part', adm'⟩ := YX
  simp only at hw hw' hinc hinc' hjj hjj' hkk hkk' ⊢
  subst hw hw'
  simp only [Equiv.cast_refl, Equiv.refl_trans] at hinc hinc'
  have hI : incl = ((X.incl ⊗ₖ Y.incl) * j).submatrix (stringAppendEquiv d X.word Y.word) id := by
    rw [hinc]; ext a b; simp
  have hI' : incl' = ((Y.incl ⊗ₖ X.incl) * k).submatrix (stringAppendEquiv d Y.word X.word) id := by
    rw [hinc']; ext a b; simp
  obtain ⟨h1, h2⟩ := cross_compress_clauses lxfer X Y incl incl' j k hjj' hkk' hI hI'
  exact ⟨crossX d X.word Y.word, fineMap_crossX X.word Y.word, h1, h2⟩

end F0

section Concrete

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces WordChart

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
  {N : ℕ} {sort : Fin (N + 1) → Bool}

namespace Corner

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

include hR hC in
/-- **Lemma 15.58 (c), the statement in italics: at one place `c_{X,Y}` is the lift of the passage of `X` through `Y`
of Step 9 (Lemma 15.44).** For objects `X`, `Y` of grade zero lifted at one place `p_c`, at the passages of
Lemma 15.39 and with the realisation of the lift of `Y` read out of its string by the readouts at the place, and the
lifts of the juxtapositions `X ⊗ Y` (by `j`) and `Y ⊗ X` (by `k`) identified with the products of the lifts over `𝒩`
by `U` and `V`, the passage `c_{X,Y}` of the two lifts, read as `V^* c_{X,Y} U`, is the lift of the passage
`k^* c_{X,Y} j` of Step 9 between the juxtapositions. -/
theorem bothSides_liftCross_isLift (lxfer : LocalToFine D period M.X hl hr)
    {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {X Y XY YX : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y₁ : Lifted X) (Y₂ : Lifted Y) (Y₃ : Lifted XY) (Y₄ : Lifted YX)
    {j : Matrix (X.Xo × Y.Xo) XY.Xo ℂ} {k : Matrix (Y.Xo × X.Xo) YX.Xo ℂ} (hj : IsJuxt X Y XY j)
    (hk : IsJuxt Y X YX k) {U : Matrix (Y₁.Λ.L × Y₂.Λ.L) Y₃.Λ.L ℂ} {V : Matrix (Y₂.Λ.L × Y₁.Λ.L) Y₄.Λ.L ℂ}
    (hU : IsProductLift Y₁ Y₂ Y₃ j U) (hV : IsProductLift Y₂ Y₁ Y₄ k V) :
    IsLiftOf Y₃ Y₄ (kᴴ * X.cross Y * j)
      (Vᴴ * liftCross Y₁ Y₂ (wordLen Y.word)
        (realOf (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) Y₂)
        (placeScale pair Y.word) * U) := by
  have h39 := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
  have hSH := bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  have hJ := bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
  let Ys := fun L : List FineLetter => (hex.2 L).some
  let B := Ys Y.word
  let Ps := fun b : Bool => Ys [(b, false)]
  obtain ⟨-, hlam0⟩ := place_legCap_gram hpc
  have hl0 : ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hlam0.ne'
  have hl0K : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t =
      ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ)) : ℂ) :=
    ⟨(pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹, by
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]; push_cast; rfl⟩
  have hJr := stringJ_realisable M xfer roots conj keep d sort positive hpc
    (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) _ hl0 hl0K Y.word
  obtain ⟨u, hu⟩ := liftedString_unit_exists hpc h39 B
  have hR0 : ∀ b, liftPassage_empty_statement (Ps b) := fun b => liftPassage_empty_of_place hpc _
  have hunitP := fun b => bothSides_letter_realUnitPow_passed M xfer roots conj keep positive d hR hC hpc hpc b (Ps b)
    (wordLen Y.word)
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc Y₂ B
  obtain ⟨hreal, hUR, -⟩ := realisation_range_holds M xfer roots conj keep d sort h39 Y₂ B il hpc hJ hil
  have hA := cross_mapRule M xfer roots conj keep sort positive lxfer hpc hSH hJ hJr B hu Ps hR0 hunitP Y₂ il hil
    hreal (X := X)
  have hB := liftCross_hostIns hpc Y₁ Y₂ (wordLen Y.word) _ _ hUR.1 (X.cross Y) hA
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y₁
  obtain ⟨-, -, hact, -⟩ := liftCross_laws Y₁ Y₂ hL4 (wordLen Y.word) _ _ hUR.1
  have h7 : ∀ b, Transparent (finePassOf ((fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [])
      b) (hostUnit M sort pc) := by
    intro b; cases b
    · exact hSH.2.2.2.2.1
    · exact hSH.2.2.2.2.2
  have ht : Transparent (X.pass []) (hostUnit M sort pc) := by
    obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := by
      obtain ⟨lnum, rnum, hl', hr', -⟩ := hpc
      have hne : lnum ≠ rnum := fun e => by rw [e, hr'] at hl'; exact Bool.noConfusion hl'
      refine ⟨N - 1, ?_⟩
      have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
      have := lnum.isLt
      have := rnum.isLt
      omega
    subst hn
    exact GradeZeroRange.pass_host_transparent hpc X h7
  have hsq := crossPhi_prod Y₁ Y₂ _ (X.cross Y) (crossPhi_eq hpc Y₁ Y₂ _ (X.cross Y) (fun η => (hact η).2) ht hB)
  obtain ⟨Fl, hFl, -⟩ := (bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc Y₃ Y₄).1 _
    (F0Map_cross lxfer hj hk)
  exact isLiftOf_of_crossPhi hpc Y₁ Y₂ Y₃ Y₄ j k hj.1 hk.1 hk.2.1 U V hU hV _ (X.cross Y) hsq Fl hFl

end Corner

end Concrete

end SymPlGH.Paper.Section15Steps
