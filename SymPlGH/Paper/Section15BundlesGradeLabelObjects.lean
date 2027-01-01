module

public import SymPlGH.Paper.Section15BundlesObjectsOfProjections
public import SymPlGH.Paper.Section15GradeLabelColumns
public import SymPlGH.Paper.Section15GradeZeroAnchoredKeeps
public import SymPlGH.Paper.Section15GradeZeroRealisableMaps
public import SymPlGH.Paper.Section15GradeZeroSortedStrings

@[expose] public section

/-!
# Section 15.11, Lemma 15.67 (5c): the label wires of the grades and the grade-zero algebra as objects of grade zero

* **The label wire of the grades of a side** (Lemma 15.27(iii)) lies in `End(F) = F ⊗ F^∨`: it is the range of the
  realisable projection onto the algebra `𝒜` of the side (`gradeLabelProj`), read on the string `F F^∨`. This
  projection lies below the part of grade zero of the string (`gradeZero_mul_gradeLabelProj`), fixes the cup of the
  letter and its dual, which every wire that the fine classes pass passes unchanged, and so commutes with the passages
  of the letters through every such wire (`keepsEveryWire_of_anchor`): an object of grade zero of the kind (O2)
  (`gradeLabelRange`), whose range is spanned by the vectors of the minimal projections `P_γ`.
* **The grade-zero algebra** `𝔄 = P₀ F_R ⊗ P₀ F_L` (Lemma 15.63) is the part of grade zero of the string `F_R F_L`,
  an object of grade zero of the kind (O1) (`gradeZeroAlgRange`); its part of grade zero is the product of the parts
  of grade zero of its two letters (`gradeZeroAlgRange_part`).
* At the place of `𝒪` they have bundles (Lemma 15.57): `gradeLabelBundle`, `gradeZeroAlgBundle`.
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

section Realisable

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}

/-- The projection onto the label wire of `𝒜` fixes the cup of the letter and its dual. -/
theorem gradeLabelProj_mulVec_cup (b : Bool) :
    gradeLabelProj d b *ᵥ letterCupVec d b = letterCupVec d b := by
  have e := gradeLabelProj_cup (d := d) b
  funext p
  have e1 := congrFun (congrFun e p) ()
  simp only [Matrix.mul_apply, Fintype.univ_unit, Finset.sum_singleton] at e1
  have hc : ∀ r, letterCupCol d b r () = letterCupVec d b r := fun r => by
    rw [letterCupCol_apply]
    try rfl
  simp only [hc] at e1
  exact e1

theorem gradeLabelProj_ne_zero (b : Bool) : gradeLabelProj d b ≠ 0 := by
  intro h
  have e := gradeLabelProj_cup (d := d) b
  rw [h, Matrix.zero_mul] at e
  have : Nonempty (fineWire d b) := FineCodeData.nonempty d b
  obtain ⟨z⟩ := this
  have e1 := congrFun (congrFun e (z, (z, ()))) ()
  rw [letterCupCol_apply, if_pos rfl] at e1
  exact one_ne_zero e1.symm

/-- **The projection onto the label wire of `𝒜` is realisable** on the string `F F^∨`: it is the code of the side
read on the string. -/
theorem gradeLabelProj_actual (b : Bool) :
    gradeLabelProj d b ∈ X.palette.currentCodeMapBank (stringWord d [(b, false), (b, true)])
      (stringWord d [(b, false), (b, true)]) 0 0 (stringChart d [(b, false), (b, true)])
      (stringChart d [(b, false), (b, true)]) := by
  have h0 : BankMap ((BankWire.fine d b).tens (BankWire.fine d b)) ((BankWire.fine d b).tens (BankWire.fine d b))
      (d.D b).commutantChannel := BankMap.of_mem (d.code b)
  have h2 := ((h0.unitInR (d := d)).unitOutR (d := d)).assocIn.assocOut
  have hs : gradeLabelProj d b ∈ X.palette.ScaledMem (stringWord d [(b, false), (b, true)])
      (stringWord d [(b, false), (b, true)]) 0 0 (stringChart d [(b, false), (b, true)])
      (stringChart d [(b, false), (b, true)]) := by
    refine (h2.congr ?_ : BankMap ((BankWire.fine d b).tens ((BankWire.fine d b).tens (BankWire.unit d)))
      ((BankWire.fine d b).tens ((BankWire.fine d b).tens (BankWire.unit d))) (gradeLabelProj d b))
    ext ⟨x, y, u⟩ ⟨x', y', u'⟩
    rfl
  exact X.palette.currentCodeMapBank_of_scaled_idem (stringChart_isometry d _) hs (gradeLabelProj_idem b)
    (gradeLabelProj_ne_zero b)

end Realisable

section Objects

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

theorem gradeLabelProj_realisable (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr) (b : Bool) :
    StringRealisable M d [(b, false), (b, true)] [(b, false), (b, true)] (gradeLabelProj d b) :=
  SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (gradeLabelProj_actual b)

/-- **The projection onto the label wire of `𝒜` commutes with the passages of the letters of `F F^∨` through every
wire that the fine classes pass**: it fixes the cup, which every such wire passes unchanged. -/
theorem gradeLabelProj_keeps (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) : KeepsEveryWire M d [(b, false), (b, true)] (gradeLabelProj d b) :=
  keepsEveryWire_of_anchor xfer conj keep _ (gradeLabelProj_herm b) (gradeLabelProj_idem b)
    (gradeLabelProj_realisable xfer b) (letterCupVec_ne b) (gradeLabelProj_mulVec_cup b)
    (letterCup_passesEveryWire b)

variable (M d sort pc FP) in
/-- **The label wire of the grades of the side `b` as an object of grade zero** (Lemma 15.27(iii), Lemma 15.67):
the range of the projection onto the algebra `𝒜` of the side on the string `F F^∨ = End(F)`, of the kind (O2), read
in the basis `e_γ = r^{-1/2} vec P_γ` of its labels. -/
abbrev gradeLabelRange (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) : GradeZeroRange M d sort pc FP :=
  GradeZeroRange.ofIso M d sort pc FP [(b, false), (b, true)] (gradeLabelIso d b) (gradeLabelIso_iso b)
    (gradeLabelProj d b) (gradeLabelIso_proj b) (gradeZero_mul_gradeLabelProj b) (gradeLabelProj_realisable xfer b)
    (gradeLabelProj_keeps xfer conj keep b)

/-- **The range of the label wire of the grades is the algebra `𝒜`**: `ι ι^* = Σ_γ r⁻¹ vec P_γ (vec P_γ)^*`, the
projection onto the span of the vectors of the minimal projections of `𝒜`. -/
theorem gradeLabelRange_range (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) :
    ((gradeLabelRange M d sort pc FP xfer conj keep b).incl * (gradeLabelRange M d sort pc FP xfer conj keep b).inclᴴ :
      Matrix (fineWire d b × (fineWire d b × Unit)) (fineWire d b × (fineWire d b × Unit)) ℂ) =
      ∑ x : Fin (fineCount d b), (((fineRank d b : ℕ) : ℂ))⁻¹ • (gradeLabelCol d b x * (gradeLabelCol d b x)ᴴ) :=
  (gradeLabelIso_proj b).trans (gradeLabelProj_eq b)

/-- The string of the label wire of the grades is `F F^∨`. -/
theorem gradeLabelRange_word (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) : (gradeLabelRange M d sort pc FP xfer conj keep b).word = [(b, false), (b, true)] :=
  rfl

variable (M d sort pc FP) in
/-- **The grade-zero algebra `𝔄 = P₀ F_R ⊗ P₀ F_L` as an object of grade zero** (Lemma 15.63): the part of grade
zero of the string `F_R F_L`, of the kind (O1). -/
def gradeZeroAlgRange : GradeZeroRange M d sort pc FP where
  word := [(true, false), (false, false)]
  Xo := Fin (SymPlGH.Decision.Spaces.Pair.isoRank (gradeZeroProj d [(true, false), (false, false)]))
  incl := SymPlGH.Decision.Spaces.Pair.isoMat (gradeZeroProj d [(true, false), (false, false)])
  iso := (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).1
  part := GradeZeroString.ofActual d _ (gradeZeroProj_actual d _)
  admitted := Or.inl (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).2

/-- **The grade-zero algebra is the product of the parts of grade zero of its two letters**:
`P_{F_R F_L} = P_{F_R} ⊗ P_{F_L}`, so its range is `P₀ F_R ⊗ P₀ F_L`. -/
theorem gradeZeroAlgRange_part :
    (gradeZeroAlgRange M d sort pc FP).incl * (gradeZeroAlgRange M d sort pc FP).inclᴴ =
      (gradeZeroProj d [(true, false)] ⊗ₖ gradeZeroProj d [(false, false)]).submatrix
        (appendSplit d [(true, false)] [(false, false)]) (appendSplit d [(true, false)] [(false, false)]) :=
  (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).2.trans
    (gradeZeroProj_sorted (d := d) [(true, false)] [(false, false)] (by simp) (by simp))

end Objects

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The bundle of the label wire of the grades of the side `b`** (Lemma 15.67). -/
abbrev gradeLabelBundle (hpc : IsPlace M bundleSort pc) (b : Bool) :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc :=
  BundleData.ofObject (gradeLabelRange M d bundleSort pc
    (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep b)

/-- **The bundle of the grade-zero algebra** (Lemma 15.67). -/
abbrev gradeZeroAlgBundle (hpc : IsPlace M bundleSort pc) :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc :=
  BundleData.ofObject (gradeZeroAlgRange M d bundleSort pc
    (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))

end Bundles

end SymPlGH.Paper.Section15Steps
