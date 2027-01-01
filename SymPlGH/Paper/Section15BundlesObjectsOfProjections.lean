module

public import SymPlGH.Paper.Section15BundlesNormalizedRealisation
public import SymPlGH.Paper.Section15StepsBundlesProductObject
public import SymPlGH.Paper.Section15StepsBundlesUnitObject

@[expose] public section

/-!
# Section 15.10, (O2), and Section 15.11, Lemma 15.57: objects of grade zero given by projections, and their bundles

An object of grade zero of the kind (O2) is the range of a realisable orthogonal projection `e` on a string of fine
classes, below the part of grade zero of the string, that commutes with the passages of the letters through every wire
that the fine classes pass. Such a projection, read on the range of an isometry onto it, is an object of grade zero
(`GradeZeroRange.ofProj`); a realisable orthogonal projection below the part of grade zero that fixes `𝟙` is one
(`GradeZeroRange.ofFixedProj`, by (15.keeps)). At the place of `𝒪` every object of grade zero has a bundle
(`BundleData.ofObject`, Lemma 15.57): the lift over `𝒪` on the range of an isometry onto the projection of its lift.

* `GradeZeroRange.ofProj`, `GradeZeroRange.ofProj_range`, `GradeZeroRange.ofProj_word`: the object of a projection;
* `GradeZeroRange.ofFixedProj`: the object of a realisable projection fixing `𝟙`;
* `BundleData.ofObject`, `BundleData.ofObject_X`: **the bundle of an object of grade zero**.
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

variable (M d sort pc FP) in
/-- **The object of grade zero of a projection** (O2): the range of a realisable orthogonal projection `e` on the
string `L`, below its part of grade zero, commuting with the passages of the letters through every wire that the fine
classes pass; read on the range of an isometry onto `e`. -/
def GradeZeroRange.ofProj (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) (hh : eᴴ = e)
    (hi : e * e = e) (hP : gradeZeroProj d L * e = e) (hr : StringRealisable M d L L e)
    (hk : KeepsEveryWire M d L e) : GradeZeroRange M d sort pc FP where
  word := L
  Xo := Fin (SymPlGH.Decision.Spaces.Pair.isoRank e)
  incl := SymPlGH.Decision.Spaces.Pair.isoMat e
  iso := (SymPlGH.Decision.Spaces.Pair.isoMat_spec hh hi).1
  part := GradeZeroString.ofActual d L (gradeZeroProj_actual d L)
  admitted := by
    rw [(SymPlGH.Decision.Spaces.Pair.isoMat_spec hh hi).2]
    exact Or.inr ⟨hP, hr, hk⟩

variable (M d sort pc FP) in
/-- **The object of grade zero of a projection, read on a given isometry onto it** (O2): an isometry `ι` with
`ι ι^* = e` for a realisable orthogonal projection `e` below the part of grade zero that commutes with the passages
of the letters through every wire that the fine classes pass. -/
abbrev GradeZeroRange.ofIso (L : List FineLetter) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (incl : Matrix (stringWire d L) Xo ℂ) (iso : inclᴴ * incl = 1) (e : Matrix (stringWire d L) (stringWire d L) ℂ)
    (he : incl * inclᴴ = e) (hP : gradeZeroProj d L * e = e) (hr : StringRealisable M d L L e)
    (hk : KeepsEveryWire M d L e) : GradeZeroRange M d sort pc FP where
  word := L
  Xo := Xo
  incl := incl
  iso := iso
  part := GradeZeroString.ofActual d L (gradeZeroProj_actual d L)
  admitted := by
    rw [he]
    exact Or.inr ⟨hP, hr, hk⟩

/-- The string of the object of a projection. -/
theorem GradeZeroRange.ofProj_word (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ)
    (hh : eᴴ = e) (hi : e * e = e) (hP : gradeZeroProj d L * e = e) (hr : StringRealisable M d L L e)
    (hk : KeepsEveryWire M d L e) : (GradeZeroRange.ofProj M d sort pc FP L e hh hi hP hr hk).word = L :=
  rfl

/-- **The range of the object of a projection is the range of the projection**: `ι ι^* = e`. -/
theorem GradeZeroRange.ofProj_range (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ)
    (hh : eᴴ = e) (hi : e * e = e) (hP : gradeZeroProj d L * e = e) (hr : StringRealisable M d L L e)
    (hk : KeepsEveryWire M d L e) :
    (GradeZeroRange.ofProj M d sort pc FP L e hh hi hP hr hk).incl *
      (GradeZeroRange.ofProj M d sort pc FP L e hh hi hP hr hk).inclᴴ = e :=
  (SymPlGH.Decision.Spaces.Pair.isoMat_spec hh hi).2

variable (M d sort pc FP) in
/-- **The object of grade zero of a realisable projection fixing `𝟙`**, below the part of grade zero: by (15.keeps)
it commutes with the passages of the letters through every wire that the fine classes pass, so it is of the kind
(O2). -/
def GradeZeroRange.ofFixedProj (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) (hh : eᴴ = e) (hi : e * e = e)
    (hP : gradeZeroProj d L * e = e) (hr : StringRealisable M d L L e)
    (h1 : e *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) : GradeZeroRange M d sort pc FP :=
  GradeZeroRange.ofProj M d sort pc FP L e hh hi hP hr (keepsEveryWire_of_fixed xfer conj keep L hh hi hr h1)

/-- The range of the object of a realisable projection fixing `𝟙` is the range of the projection. -/
theorem GradeZeroRange.ofFixedProj_range (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) (hh : eᴴ = e) (hi : e * e = e)
    (hP : gradeZeroProj d L * e = e) (hr : StringRealisable M d L L e)
    (h1 : e *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    (GradeZeroRange.ofFixedProj M d sort pc FP xfer conj keep L e hh hi hP hr h1).incl *
      (GradeZeroRange.ofFixedProj M d sort pc FP xfer conj keep L e hh hi hP hr h1).inclᴴ = e :=
  GradeZeroRange.ofProj_range L e hh hi hP hr (keepsEveryWire_of_fixed xfer conj keep L hh hi hr h1)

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

/-- **The bundle of an object of grade zero** at the place of `𝒪` (Lemma 15.57): the object, with an isometry onto
the projection of its lift and the admissibility of the object read over the longer lists. -/
abbrev BundleData.ofObject (X : BundleObject xfer roots conj keep positive d hpc) :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc where
  X := X
  hk := GradeZeroRange.keepsAll xfer conj keep _
  L := Fin (SymPlGH.Decision.Spaces.Pair.isoRank (hostPiFull pc
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])))
  i := normIso M xfer roots conj keep positive d hpc X
  hi := (normIso_spec M xfer roots conj keep positive d hpc X).1
  hii := (normIso_spec M xfer roots conj keep positive d hpc X).2

/-- The object of the bundle of an object of grade zero is the object. -/
theorem BundleData.ofObject_X (X : BundleObject xfer roots conj keep positive d hpc) :
    (BundleData.ofObject X).X = X :=
  rfl

end Bundles

end SymPlGH.Paper.Section15Steps
