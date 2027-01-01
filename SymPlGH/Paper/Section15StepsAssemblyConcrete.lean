module

public import SymPlGH.Paper.Section15StepsLiftsFinePasses39Host
public import SymPlGH.Paper.Section15StepsLiftsConcatRuleShore
public import SymPlGH.Paper.Section15StepsLiftsCrossStatements
public import SymPlGH.Paper.Section15StepsLiftsOnesPass
public import SymPlGH.Paper.Section15StepsLiftsWireCross
public import SymPlGH.Paper.Section15StepsLiftsStringRealisations

/-!
# Section 15.11: the lemmas on the lifts at the passages of Lemma 15.39

At a place `p_c` of a list of numbers of both kinds, the passages of the fine classes of rows and of columns through
the strings returning to the place (`bothSidesPasses`, Lemma 15.39) are the passages `FPc` that the lemmas on the lifts
take. Read on the padded strings they have the properties `FinePasses39` (Lemma 15.43, `finePasses39_bothSides`), and
they carry their seeds and the passage of the host (`bothSidesFP_seedHost`). This file states the lemmas on the lifts
for these passages:

* `bothSidesFP`, `bothSidesFP_seedHost`: the passages of Lemma 15.39 at a place, with their seeds and host;
* `bothSides_rule_L1`, `bothSides_rule_L1_string`, `bothSides_rule_L2`: the rules (L1) and (L2) (Lemmas 15.43, 15.50);
* `bothSides_stringNatural`, `bothSides_F0Map_pass_natural`: the maps of `𝔉₁` and of `𝔉₀` commute with the passages
  (15.passingnat);
* `bothSides_cutStringThrough_ones`, `bothSides_pass_ones`: the vector `𝟙` passes every padded string;
* `bothSides_liftCross_natural`: Lemma 15.49, naturality in the first argument;
* `bothSides_wireCross_pass_natural`: Lemma 15.54 (PR2);
* `bothSides_letter_isRealisation`: Lemma 15.46 for the string of one letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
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

namespace Corner

/-- **The passages of Lemma 15.39 at a place**: the fine classes of rows and of columns pass every string returning
to the place `p_c`. -/
abbrev bothSidesFP {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T :=
  fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T

/-- **Lemma 15.39 with its seeds and host, at a place**: the passages `bothSidesFP` have the seeds `w̃_T`, pass the
lists by the inverse of the passages of the lists through the fine classes, and for `V Vᵛ` the passage of the rows
is that of the host and the unit of the host is transparent for both sides. -/
theorem bothSidesFP_seedHost {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) :
    FinePassesSeedHost M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  exact ⟨fun T => rfl, fun T => ⟨rfl, rfl⟩, hostCutChartAt_coiso M hpc,
    rowsPass_host M xfer roots conj keep positive d hfin sort hpc,
    rowsPass_unit M xfer roots conj keep positive d hfin sort hpc,
    colsPass_unit M xfer roots conj keep positive d hfinC sort hpc⟩

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))
  {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)

include hR hC in
/-- **Rule (L1)** (Lemma 15.43) at the passages of Lemma 15.39: the passage of the lift of an object of grade zero
through a concatenation is made letter by letter. -/
theorem bothSides_rule_L1
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : rule_L1 Y :=
  rule_L1_shore xfer conj keep hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) Y

include hR hC in
/-- **Rule (L1) for the strings of fine classes** (Lemmas 15.43, 15.50) at the passages of Lemma 15.39. -/
theorem bothSides_rule_L1_string {L : List FineLetter}
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L) : rule_L1 Y :=
  rule_L1_string hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) Y

include hR hC in
/-- **Rule (L2)** (Lemma 15.43) at the passages of Lemma 15.39: the lifted maps between objects of grade zero commute
with the passages through every string of legs. -/
theorem bothSides_rule_L2
    {X X' : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) (Y' : Lifted X') : rule_L2 Y Y' :=
  rule_L2_shore xfer conj keep hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) Y Y'

include hR hC in
/-- **A map of `𝔉₁` commutes with the passages through every padded string** (15.passingnat), at the passages of
Lemma 15.39. -/
theorem bothSides_stringNatural {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ}
    (hg : FineMap M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L L' g) :
    StringNatural M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L L' g :=
  FineMap.stringNatural (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) hg

include hR hC in
/-- **A map of `𝔉₀` commutes with the passages through every padded string** (15.passingnat), at the passages of
Lemma 15.39. -/
theorem bothSides_F0Map_pass_natural
    {X X' : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (hk : X.KeepsAll) {f : Matrix X'.Xo X.Xo ℂ} (hf : F0Map X X' f) (T : List Bool) :
    X'.pass T * (f ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q (padded T))
        ((shoreFamily M).Tup sort × strType q (padded T)) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup sort × strType q (padded T))
        ((shoreFamily M).Tup sort × strType q (padded T)) ℂ) ⊗ₖ f) * X.pass T :=
  F0Map.pass_natural (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) hk hf T

include hR hC in
/-- **The vector `𝟙` of a string passes every padded string** at the passages of Lemma 15.39:
`c_{L, T⁺} (𝟙 ⊗ s) = E s ⊗ 𝟙`. -/
theorem bothSides_cutStringThrough_ones (L : List FineLetter) (T : List Bool)
    (s : (shoreFamily M).Tup sort × strType q (padded T) → ℂ) :
    cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc)
        (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) T L *ᵥ
        (fun p : stringWire d L × ((shoreFamily M).Tup sort × strType q (padded T)) => s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 :=
  cutStringThrough_ones (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) L T s

include hR hC in
/-- **The vector `𝟙` of an object of grade zero passes every padded string** at the passages of Lemma 15.39. -/
theorem bothSides_pass_ones
    (X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
    (hk : X.KeepsAll) (T : List Bool) (s : (shoreFamily M).Tup sort × strType q (padded T) → ℂ) :
    X.pass T *ᵥ (fun p : X.Xo × ((shoreFamily M).Tup sort × strType q (padded T)) =>
        (X.inclᴴ *ᵥ fun _ => (1 : ℂ)) p.1 * s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 * (X.inclᴴ *ᵥ fun _ => (1 : ℂ)) r.2 :=
  GradeZeroRange.pass_ones (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) X hk T s

include hR hC in
/-- **Lemma 15.49, naturality in the first argument**, at the passages of Lemma 15.39: for every map `f : X → X₁`
of `𝔉₀` with its lift `f^♮`, `c_{X₁,Y} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Y}`. -/
theorem bothSides_liftCross_natural {pc' : (shoreFamily M).Tup sort → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' FP'} (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') (n : ℕ)
    (ρ₂ : Matrix ((shoreFamily M).Tup sort × strType q (realPow n)) Y₂.Λ.L ℂ) (ν₂ : ℝ) :
    liftCross_natural_statement Y Y₁ Y₂ n ρ₂ ν₂ :=
  liftCross_natural_holds xfer conj keep hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc)
    Y Y₁ Y₂ n ρ₂ ν₂

include hR hC in
/-- **Lemma 15.54 (PR2)** at the passages of Lemma 15.39: the passage through a lift is natural for the lifted maps
of `𝔉₁` of the strings that pass, `c_{X',Q} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Q}`. -/
theorem bothSides_wireCross_pass_natural {pc' : (shoreFamily M).Tup sort → ℂ} {Yo : Type} [Fintype Yo]
    [DecidableEq Yo]
    {cY : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q (padded T)) × Yo)
      (Yo × ((shoreFamily M).Tup sort × strType q (padded T))) ℂ}
    (Qw : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow 1)) Qw.Λ.L ℂ) (ν : ℝ) (L L' : List FineLetter)
    (Y : LiftedString (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L)
    (Y' : LiftedString (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L')
    (f : Matrix (stringWire d L') (stringWire d L) ℂ) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ)
    (hf : FineMap M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) L L' f)
    (hfl : IsLiftOf Y Y' f fl) :
    liftCross Y' Qw 1 ρ ν * (fl ⊗ₖ (1 : Matrix Qw.Λ.L Qw.Λ.L ℂ)) =
      ((1 : Matrix Qw.Λ.L Qw.Λ.L ℂ) ⊗ₖ fl) * liftCross Y Qw 1 ρ ν :=
  wireCross_pass_natural hpc (finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc) Qw ρ ν L L'
    Y Y' f fl hf hfl

/-- **Lemma 15.46 for the string of one letter**, at the passages of Lemma 15.39: `ρ = J_{[l]} A` is a realisation
of every lift of `[l]` with `ν = k λ₀`. -/
theorem bothSides_letter_isRealisation (l : FineLetter)
    (Y : LiftedString (M := M) (d := d) (sort := sort) (pc := pc)
      (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)) [l]) :
    IsRealisation Y (wordLen [l]) (letterString M d sort pc l * liftEncoding Y)
      (stringNu (pair := pair) ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) [l]) :=
  letter_isRealisation (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (d := d) (sort := sort)
    positive hpc (bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc) l Y

end Corner

end SymPlGH.Paper.Section15Steps
