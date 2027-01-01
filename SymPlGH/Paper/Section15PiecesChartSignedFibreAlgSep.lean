module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlg
public import SymPlGH.Paper.Section15PiecesChartSignedFibreSep
public import SymPlGH.Paper.Section15PiecesChartSignedFibreSummand
public import SymPlGH.Paper.Section15PiecesChartSignedFibreJWord
public import SymPlGH.Paper.Section15PiecesCentreSeparabilityBundle
public import SymPlGH.Paper.Section15PiecesChartSignedFibreCentre
public import SymPlGH.Paper.Section15PiecesLiftCross

/-!
# The separability diagram and the numbered summands in the fibre algebra at a cut (Lemma 15.72, Step 8)

The crossing of `[B]` with itself in the calculus at `e` is the cut of the passage `R̲_{B,B}` of the bundle through
itself (`selfCross_eq_cutOneKron`), so the separability diagram `μ (1 ⊗ μ c) α (μ^* η ⊗ 1) λ` of the algebra of the
calculus at `e` is the cut of the separability diagram of the bundled code on the words (`cutFrobData_sepDiagram`,
`codeSepWord_eq`). At the grade-zero algebra this is the lifted centre projection `Ẑ` (rule (L2): the bundled
separability diagram is the lift `D̲ = Ẑ` of `D₀ = Z_𝔄`), cut by `e` (`signedFibreData_sepDiagram`). A numbered summand
`𝔭_i`, cut by `e`, is the left multiplication `μ (𝔭_i û ⊗ 1) λ` (`signedFibreAlg_summand`), and the separability
diagram fixes `𝔭_i û`, since `Ẑ 𝔭_i û = 𝔭_i û` (`signedFibreData_sepDiagram_fix`).

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: the bundle of `Z` is read as the projection onto the span of the
units of the summands; the decomposition by the bundle of the centre at the wire numbered `i` is the multiplication by
a central even idempotent); Lemma 15.63; rule (L2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "COK" => cutOneKron M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ}

/-! ### The crossing of a one-letter word with itself -/

/-- **The passage of a bundle through itself on the words**, `R̲_{B,B} ⊗ 1_∅ : [B, B] → [B, B]`. -/
def selfCrossWord (B : LO) : Matrix (WL [B, B]) (WL [B, B]) ℂ :=
  (bundleCross M xfer roots conj keep positive d B B ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)).submatrix
    (Equiv.prodAssoc B.L B.L (strType q [])).symm (Equiv.prodAssoc B.L B.L (strType q [])).symm

/-- **The crossing of the calculus at the cut is the cut of the passage of the bundle through itself.** -/
theorem selfCross_eq_cutOneKron (B : LO) :
    (CL e).cross [B] [B] = COK e (selfCrossWord M xfer roots conj keep positive d hpc B) := by
  show Lf ([B] ++ [B]) e * liftWordCross M xfer roots conj keep positive d hpc [B] [B] = _
  rw [liftWordCross_single_eq]
  rfl

theorem selfCross_mem (B : LO) : (CL e).cross [B] [B] ∈ (CL e).maps ([B] ++ [B]) ([B] ++ [B]) :=
  Submodule.subset_span ⟨_, isWordLiftMap_liftWordCross_single M xfer roots conj keep positive d lxfer hpc hper R B B,
    rfl⟩

theorem rightOneKron_mul {U U' U'' : List LO} (X : Matrix (WL U') (WL U) ℂ) (Y : Matrix (WL U'') (WL U') ℂ)
    (V : List LO) :
    rightOneKron M xfer roots conj keep positive d hpc (Y * X) V =
      rightOneKron M xfer roots conj keep positive d hpc Y V * rightOneKron M xfer roots conj keep positive d hpc X V
          := by
  unfold rightOneKron
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem rightOneKron_conjTranspose {U U' : List LO} (X : Matrix (WL U') (WL U) ℂ) (V : List LO) :
    rightOneKron M xfer roots conj keep positive d hpc Xᴴ V = (rightOneKron M xfer roots conj keep positive d hpc X
        V)ᴴ := by
  unfold rightOneKron
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-! ### The separability diagram of the algebra of the calculus at the cut -/

section Data

variable (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
  (hc : RegAlgCentral (frobRegAlg R) e) (hC : ∀ W : List LO, Rt W e = Lf W e)
  {ω : CutSignedCoords (CL e)} {B : LO} {μw : Matrix (WL [B]) (WL [B, B]) ℂ} {ηw : Matrix (WL [B]) (WL []) ℂ}
  (L : WordFrobLaws M xfer roots conj keep positive d lxfer hpc hper R B μw ηw e)
  (coh : SplitCoherent ω [B] [] (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)) (o : ω.S []) (ho : ∀ s, s = o)
  (hpar : ∀ i, ω.par [] i = 0)

/-- **The pieces of the separability diagram are maps of the calculus at the cut.** -/
theorem cutFrobData_sepMems :
    (cutFrobData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC L coh o ho hpar).SepMems := by
  have hI := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B]
  have hX := selfCross_mem M xfer roots conj keep positive d lxfer hpc hper R (e := e) B
  have hμH := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hs L.hμ
  have hμc := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hX L.hμ
  have hcup := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he L.hη hμH
  have hmid := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC hI hμc
  have hcupI := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC hcup hI
  have h1 := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hmid L.hμ
  have h2 := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he
    (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [B, B, B]) h1
  have h3 := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hcupI h2
  exact ⟨hX, hμc, hcup, hmid, hcupI, h1, h2, h3⟩

/-- **The separability diagram of the algebra of the calculus at the cut is the cut of that on the words**:
`μ (1 ⊗ μ c) α (μ^* η ⊗ 1) λ = L_e (1 ⊗ μ̲ (1 ⊗ μ̲ c̲)(μ̲ ⊗ 1)^* (η̲ ⊗ 1))`. -/
theorem cutFrobData_sepDiagram :
    (cutFrobData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC L coh o ho hpar).sepDiagram =
      COK e (μw * mulRightW M xfer roots conj keep positive d hpc B (μw * selfCrossWord M xfer roots conj keep
          positive d hpc B) *
        (mulLeftW M xfer roots conj keep positive d hpc B μw)ᴴ * unitLeftW M xfer roots conj keep positive d hpc B
            ηw) := by
  have hgr : ∀ w, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (μwᴴ * ηw)) * Rt [] w =
      Rt [B, B] w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (μwᴴ * ηw)) := fun w => by
    rw [← wordOneKron_mul_wordOneKron, Matrix.mul_assoc, L.hgrη w, ← Matrix.mul_assoc, L.hgrμH w, Matrix.mul_assoc]
  unfold SignedFrobData.sepDiagram SignedFrobData.sepMid SignedFrobData.sepCup
  dsimp only [cutFrobData, liftFrame]
  erw [selfCross_eq_cutOneKron M xfer roots conj keep positive d lxfer hpc hper R B]
  erw [cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he (selfCrossWord M xfer roots conj keep
    positive d hpc B) μw]
  erw [liftWordProd_idm_cutOneKron M xfer roots conj keep positive d lxfer hpc R he hc hC B
    (μw * selfCrossWord M xfer roots conj keep positive d hpc B)]
  erw [cutOneKron_adj M xfer roots conj keep positive d lxfer hpc R hs μw,
    cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he ηw μwᴴ]
  erw [liftWordProd_cutOneKron_idm M xfer roots conj keep positive d lxfer hpc R he hc hC [B] (μwᴴ * ηw) hgr]
  erw [cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he _ μw]
  erw [cutOneKron_mul_idm M xfer roots conj keep positive d lxfer hpc R he]
  erw [cutOneKron_mul_cutOneKron M xfer roots conj keep positive d lxfer hpc R he]
  erw [cutOneKron_mul_idm M xfer roots conj keep positive d lxfer hpc R he]
  rw [rightOneKron_mul, rightOneKron_conjTranspose]
  congr 1
  simp only [Matrix.mul_assoc]

end Data

/-! ### The separability diagram of a code on the words -/

section CodeSep

variable (B : LO) (m : Matrix B.L (B.L × B.L) ℂ) (c : Matrix (B.L × B.L) (B.L × B.L) ℂ) (η : Matrix B.L Unit ℂ)

/-- A passage of a bundle through itself on the words. -/
abbrev codeCrossWord : Matrix (WL [B, B]) (WL [B, B]) ℂ :=
  (c ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)).submatrix (Equiv.prodAssoc B.L B.L (strType q [])).symm
    (Equiv.prodAssoc B.L B.L (strType q [])).symm

theorem codeCrossWord_eq : codeCrossWord M xfer roots conj keep positive d hpc B c =
    c.submatrix (wordEquiv2 M xfer roots conj keep positive d hpc B) (wordEquiv2 M xfer roots conj keep positive d
        hpc B) := by
  have : Subsingleton (WL []) := inferInstanceAs (Subsingleton Unit)
  ext ⟨a, b, u⟩ ⟨a', b', v⟩
  simp [wordEquiv2, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_iff_true_of_subsingleton]

theorem pairOneKron_codeWord (X : Matrix B.L (B.L × B.L) ℂ) :
    mulRightW M xfer roots conj keep positive d hpc B
        (X.submatrix (wordEquiv1 M xfer roots conj keep positive d hpc B) (wordEquiv2 M xfer roots conj keep positive
            d hpc B)) =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ X).submatrix (wordEquiv2 M xfer roots conj keep positive d hpc B)
        (wordEquiv3 M xfer roots conj keep positive d hpc B) := by
  ext ⟨a, b, u⟩ ⟨c, f, g, v⟩
  simp [mulRightW, pairOneKron, wordEquiv1, wordEquiv2, wordEquiv3, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **The separability diagram of a code, on the words**, is the separability diagram of the code read on `[B]`. -/
theorem codeSepWord_eq :
    codeMulWord M xfer roots conj keep positive d hpc B m *
        mulRightW M xfer roots conj keep positive d hpc B
          (codeMulWord M xfer roots conj keep positive d hpc B m * codeCrossWord M xfer roots conj keep positive d
              hpc B c) *
        (mulLeftW M xfer roots conj keep positive d hpc B (codeMulWord M xfer roots conj keep positive d hpc B m))ᴴ *
        unitLeftW M xfer roots conj keep positive d hpc B (codeUnitWord M xfer roots conj keep positive d hpc B η) =
      (sepDiagramMat m c (mᴴ * η)).submatrix (wordEquiv1 M xfer roots conj keep positive d hpc B)
        (wordEquiv1 M xfer roots conj keep positive d hpc B) := by
  rw [mulLeftW_eq, unitLeftW_eq, codeCrossWord_eq, codeMulWord_eq, Matrix.submatrix_mul_equiv, pairOneKron_codeWord,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, sepDiagramMat_eq_sepCore, sepCore, multiplyFirstPair, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

end CodeSep

/-- The algebra of the cut product beside the identity. -/
theorem cut_mul_aux {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {A : Matrix α α ℂ} {Mw : Matrix α β ℂ}
    {C : Matrix β β ℂ} {X : Matrix β γ ℂ} {A' : Matrix γ γ ℂ} {P : Matrix α γ ℂ} (hAA : A * A = A) (hCC : C * C = C)
    (hXl : X * A' = C * X) (hMC : Mw * C = A * Mw) (hP : P = Mw * X) :
    A * P = A * Mw * (C * X) * A' := by
  rw [Matrix.mul_assoc (A * Mw), Matrix.mul_assoc C, hXl, ← Matrix.mul_assoc C C, hCC, Matrix.mul_assoc A,
    ← Matrix.mul_assoc Mw, hMC, Matrix.mul_assoc A, ← Matrix.mul_assoc A A, hAA, hP]

/-! ### At the grade-zero algebra -/

section Fibre

variable (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
  (hc : RegAlgCentral (frobRegAlg R) e) (hC : ∀ W : List LO, Rt W e = Lf W e)
  (ω : CutSignedCoords (CL e))

/-- **The pieces of the separability diagram of `𝔄` at the cut are maps of the calculus.** -/
theorem signedFibreData_sepMemsCut :
    (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).SepMems :=
  cutFrobData_sepMems M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC
    (zeroWordFrobLaws M xfer roots conj keep positive d lxfer hpc hper R e) (CutSignedCoords.splitCoherent_refl ω (BA)) _ _ _

/-- The lifted centre projection on the word `[𝔄]`. -/
abbrev centreProjWord : Matrix (WL [BA]) (WL [BA]) ℂ :=
  (zeroAlgCentreProjL M xfer roots conj keep positive d hpc).submatrix
    (wordEquiv1 M xfer roots conj keep positive d hpc (BA)) (wordEquiv1 M xfer roots conj keep positive d hpc (BA))

/-- **The separability diagram of `𝔄` at the cut is the cut of the lifted centre projection** (Lemma 15.72, Step 8;
rule (L2): the bundled separability diagram is the lift `D̲ = Ẑ` of `D₀ = Z_𝔄`). -/
theorem signedFibreData_sepDiagram :
    (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).sepDiagram =
      COK e (centreProjWord M xfer roots conj keep positive d hpc) := by
  have hreal := zeroAlgSepD₀_realisable M xfer roots conj keep positive d hpc
  have e1 := codeSepWord_eq M xfer roots conj keep positive d hpc (BA) (zeroAlgCode M xfer roots conj keep positive d
      hpc).m
    (bundleCross M xfer roots conj keep positive d (BA) (BA)) (zeroAlgCode M xfer roots conj keep positive d hpc).η
  rw [← zeroAlgSepL_eq_sepDiagramMat M xfer roots conj keep positive d lxfer hpc hreal,
    zeroAlgSepL_eq_centreProjL M xfer roots conj keep positive d hpc hreal] at e1
  unfold signedFibreData
  rw [cutFrobData_sepDiagram]
  exact congrArg (COK e) e1

/-- **A numbered summand cut by `e` is a left multiplication of the algebra of the calculus** (Lemma 15.72, Step 8):
`L_e 𝔭_i = μ (L_e 𝔭_i η ⊗ 1) λ`, from `𝔭_i = m̲ (𝔭_i û ⊗_𝒩 1)`. -/
theorem signedFibreAlg_summand (i : Cs.X centreSortJ) :
    summandCut M xfer roots conj keep positive d lxfer hpc R e i =
      (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).μ *
        (liftFrame M xfer roots conj keep positive d lxfer hpc R).prodMap
          (summandCut M xfer roots conj keep positive d lxfer hpc R e i *
            (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).η)
          ((CL e).idm [BA]) *
        (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).lu := by
  have hW := zeroAlgSummandWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R i
  have hL := zeroWordFrobLaws M xfer roots conj keep positive d lxfer hpc hper R e
  have hPm := zeroAlgSummandWord_eq_mul_unit M xfer roots conj keep positive d lxfer hpc R i
  set P := zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i with hPdef
  set U := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroUnitCol M xfer roots conj keep positive d hpc with hUdef
  have hgr : ∀ w, (P * U) * Rt [] w = Rt [BA] w * (P * U) := fun w => by
    rw [Matrix.mul_assoc, hL.hgrη w, ← Matrix.mul_assoc, hW.2.2.1 w, Matrix.mul_assoc]
  have hPUl : ∀ z, (P * U) * Lf [] z = Lf [BA] z * (P * U) := fun z => by
    rw [Matrix.mul_assoc, ← wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R z, ← Matrix.mul_assoc,
      hW.2.1 z, Matrix.mul_assoc]
  have hph : summandCut M xfer roots conj keep positive d lxfer hpc R e i *
      (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).η = Lf [BA] e * (P * U)
          := by
    show Lf [BA] e * P * (Lf [BA] e * U) = Lf [BA] e * (P * U)
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Lf [BA] e) P, hW.2.1 e, ← Matrix.mul_assoc,
      wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he, Matrix.mul_assoc]
  have hX := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R he hc hC (U := []) (U' := [BA]) (V := [BA])
    (V' := [BA]) (g := P * U) (g' := 1) hgr
  rw [Matrix.mul_one] at hX
  have hXl := liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R (f := P * U)
    (g := (1 : Matrix (LL k [BA]) (LL k [BA]) ℂ)) hPUl hgr (fun z => by rw [Matrix.one_mul, Matrix.mul_one]) e
  rw [hph]
  dsimp only [liftFrame, cutLiftCalc, signedFibreData, cutFrobData]
  erw [hX]
  unfold cutOneKron summandCut
  exact cut_mul_aux (wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [BA])
    (wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he ([BA] ++ [BA])) hXl
    (wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e
      (zeroMulWord M xfer roots conj keep positive d hpc)).symm hPm

/-- The lifted centre projection fixes a numbered summand applied to the unit, on the words:
`(1 ⊗ Ẑ) 𝔭_i (1 ⊗ û) = 𝔭_i (1 ⊗ û)`. -/
theorem centreProjWord_summand_unit (i : Cs.X centreSortJ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ centreProjWord M xfer roots conj keep positive d hpc) *
        (zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroUnitCol M xfer roots conj keep positive d hpc)) =
      zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroUnitCol M xfer roots conj keep positive d hpc) := by
  set cs := chartSingleLift M xfer roots conj keep positive d hpc k (BA)
  have e0 : ∀ p : Fin k × WL [], (p.1, ()) = (p.1, ()) := fun _ => rfl
  have hZ : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ centreProjWord M xfer roots conj keep positive d hpc) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgCentreProjL M xfer roots conj keep positive d hpc).submatrix cs cs := by
    ext ⟨a, x, u⟩ ⟨b, y, v⟩
    rfl
  have hU : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroUnitCol M xfer roots conj keep positive d hpc) =
      (zeroAlgUnitBeside M xfer roots conj keep positive d hpc (k := k)).submatrix cs (fun p => (p.1, ())) := by
    ext ⟨a, x, u⟩ ⟨b, w⟩
    rfl
  have h := zeroAlgCentreProjL_summand_unit M xfer roots conj keep positive d lxfer hpc R i
  rw [hZ, hU]
  unfold zeroAlgSummandWord
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

theorem cut_fix_aux {α β : Type} [Fintype α] {A Z : Matrix α α ℂ} {Y : Matrix α β ℂ} (hAA : A * A = A)
    (hZA : Z * A = A * Z) (hZY : Z * Y = Y) : A * Z * (A * Y) = A * Y := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z, hZA, Matrix.mul_assoc, hZY, ← Matrix.mul_assoc, hAA]

/-- **The separability diagram fixes a numbered summand applied to the unit** (Lemma 15.72, Step 8): in the
calculus at the cut, `D (𝔭_i η) = 𝔭_i η`, since `D = L_e (1 ⊗ Ẑ)` and `Ẑ 𝔭_i û = 𝔭_i û`. -/
theorem signedFibreData_sepDiagram_summand (i : Cs.X centreSortJ) :
    (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).sepDiagram *
        (summandCut M xfer roots conj keep positive d lxfer hpc R e i *
          (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).η) =
      summandCut M xfer roots conj keep positive d lxfer hpc R e i *
        (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).η := by
  have hW := zeroAlgSummandWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R i
  have hph : summandCut M xfer roots conj keep positive d lxfer hpc R e i *
      (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).η =
        Lf [BA] e * (zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroUnitCol M xfer roots conj keep positive d hpc)) := by
    show Lf [BA] e * zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i *
      (Lf [BA] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroUnitCol M xfer roots conj keep positive d hpc)) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Lf [BA] e), hW.2.1 e, ← Matrix.mul_assoc,
      wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he, Matrix.mul_assoc]
  rw [hph, signedFibreData_sepDiagram]
  unfold cutOneKron
  exact cut_fix_aux (wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [BA])
    (wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e
      (centreProjWord M xfer roots conj keep positive d hpc)).symm
    (centreProjWord_summand_unit M xfer roots conj keep positive d lxfer hpc R i)

/-- **The reading of the fixed summand** (Lemma 15.72, Step 8; the input of `evenCentral_of_sepDiagram_fix`):
`ω(D) ω(L_e 𝔭_i) ω(η) = ω(L_e 𝔭_i) ω(η)`. -/
theorem signedFibreData_sepDiagram_fix (i : Cs.X centreSortJ) :
    ω.ω [BA] [BA] (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).sepDiagram *
        ω.ω [BA] [BA] (summandCut M xfer roots conj keep positive d lxfer hpc R e i) *
        ω.ω [] [BA] (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).η =
      ω.ω [BA] [BA] (summandCut M xfer roots conj keep positive d lxfer hpc R e i) *
        ω.ω [] [BA] (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).η := by
  set D := signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω
  have hS := signedFibreData_sepMemsCut M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω
  have hP := summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i
  have hPη := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he D.mη hP
  have hD : D.sepDiagram ∈ (CL e).maps [BA] [BA] :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he D.mlu hS.c3
  have h := congrArg (ω.ω [] [BA])
    (signedFibreData_sepDiagram_summand M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i)
  rw [ω.comp _ _ hPη hD, ω.comp _ _ D.mη hP] at h
  exact (Matrix.mul_assoc _ _ _).trans h

/-- **The separability operator of the fibre algebra at the cut is the reading of the cut centre projection.** -/
theorem signedFibreAlg_sep :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).sep =
      (ω.ω [BA] [BA] (COK e (centreProjWord M xfer roots conj keep positive d hpc))).submatrix
        (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm
        (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm := by
  have h := (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).sep_eq_sepDiagram
    (signedFibreData_sepMemsCut M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω)
  have hc1 : (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).c = 1 := rfl
  rw [hc1, signedFibreData_sepDiagram] at h
  simp only [inv_one, star_one, mul_one, one_smul] at h
  exact h

/-- **The element of a numbered summand**: `p_i = ω(L_e 𝔭_i) u` in the fibre algebra. -/
def summandElt (i : Cs.X centreSortJ) :
    Fin (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).N → ℂ :=
  (ω.ω [BA] [BA] (summandCut M xfer roots conj keep positive d lxfer hpc R e i)).submatrix
      (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm
      (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm *ᵥ
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).u

/-- **A numbered summand cut by `e` is read as the left multiplication by its element** in the fibre algebra. -/
theorem signedFibreAlg_summand_leftMat (i : Cs.X centreSortJ) :
    (ω.ω [BA] [BA] (summandCut M xfer roots conj keep positive d lxfer hpc R e i)).submatrix
        (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm
        (fibreE M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).symm =
      (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).leftMat
        (summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i) := by
  set D := signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω
  have hP := summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i
  have hPη := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he D.mη hP
  have hm := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC hPη D.mI
  have hmμ := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hm D.mμ
  exact D.reading_leftMul hPη hm hmμ
    (signedFibreAlg_summand M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i)

/-- **The element of a numbered summand is even and central** (Lemma 15.72, Step 8: the decomposition of the bundle of
`𝔄` by the bundle of the centre at the wire numbered `i` is the multiplication by a central even element). -/
theorem summandElt_evenCentral (i : Cs.X centreSortJ) :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).EvenCentral
      (summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i) :=
  (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).evenCentral_of_sepDiagram_fix
    (signedFibreData_sepMemsCut M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω) rfl
    (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i)
    (signedFibreData_sepDiagram_fix M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i)

end Fibre

end SymPlGH.Paper.Section15Steps
