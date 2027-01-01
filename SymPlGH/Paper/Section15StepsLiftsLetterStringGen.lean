module

public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsStringPassagesProofBase
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLetterActionsGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsStringReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, group D8: the readout of the string of one letter (Lemma 15.46), for charts with either leg

The declarations of `Section15StepsLiftsLetterString` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)), whose legs obey the laws at the place (`LegPlaceLaws`). Each name carries the suffix `Gen`.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) (d : FineCodeData M.X charts.right charts.left) (jl : (b : Bool) → Matrix (strType q [true, false]) (fineWire d b) ℂ)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (L : LegPlaceLaws K sort pc)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => K

/-- **A place is an idempotent central element, and the legs are self-adjoint idempotents.** -/
theorem isPlace_letterFactsGen (hpc : IsPlace M sort pc) :
    (shoreFamily M).frameProd sort pc pc = pc ∧
    (∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc) ∧
    (legHs K sort pc)ᴴ = legHs K sort pc ∧
    legHs K sort pc * legHs K sort pc = legHs K sort pc ∧
    (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc ∧
    legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  refine ⟨?_, place_central sort fa fb, adjRight_place_herm sort _ fa fb, adjRight_place_idem sort _ fa fb,
    adjLeft_place_herm sort fa fb, adjLeft_place_idem sort fa fb⟩
  have hL := listLeft_place sort fa fb
  have hLL : listLeft (shoreFamily M) sort (place (shoreFamily M) sort lnum rnum a b) *
      listLeft (shoreFamily M) sort (place (shoreFamily M) sort lnum rnum a b) =
      listLeft (shoreFamily M) sort (place (shoreFamily M) sort lnum rnum a b) := by
    rw [hL, placeInd_idem]
  have h1 : ∀ η : G → ℂ, listLeft (shoreFamily M) sort η *ᵥ (shoreFamily M).frameUnit sort = η := by
    intro η; funext z
    simp only [Matrix.mulVec, dotProduct, CodeFamily.frameUnit, mul_one]
    exact listLeft_rowSum sort η z
  have e := congrArg (fun A => A *ᵥ (shoreFamily M).frameUnit sort) hLL
  simp only [← Matrix.mulVec_mulVec, h1] at e
  rw [← listLeft_mulVec]
  exact e

/-- **The product of one realised unit is the realised unit**: `𝗎_c^{⊗ 1} = 𝗎_c`. -/
theorem realUnitPow_oneGen : realUnitPowGen (K := K) M sort pc 1 = realUnit Ks sort pc := by
  have h0 : realUnitPowGen (K := K) M sort pc 0 *ᵥ (shoreFamily M).frameUnit sort = fun _ => 1 := by
    funext c
    simp [realUnitPowGen, Matrix.mulVec, dotProduct, CodeFamily.frameUnit, Finset.sum_ite_eq']
  ext ⟨g, t⟩ η
  have e := concatNil_mulVec_apply Ks sort realString (fun p => realUnit Ks sort pc p η) g t
  change (∑ b, ∑ c, strConcat Ks sort realString (realPow 0) (g, t) (b, c) * realUnit Ks sort pc b η *
    (realUnitPowGen (K := K) M sort pc 0 *ᵥ (shoreFamily M).frameUnit sort) c) = _
  rw [h0]
  simp only [mul_one]
  have e2 : (strConcat Ks sort realString [] *ᵥ fun p => realUnit Ks sort pc p.1 η) (g, t) =
      ∑ b, ∑ c, strConcat Ks sort realString (realPow 0) (g, t) (b, c) * realUnit Ks sort pc b η := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rfl
  rw [← e2, e]
  obtain ⟨a, b, c, e', u⟩ := t
  rfl

variable {M d sort pc}

/-- **The realisation of the lift of the string `[l]` commutes with the left action.** -/
theorem letterString_adjLeftGen (l : FineLetter) {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × stringWire d [l])
      (stringWire d [l] × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) (stringWire d [l]) cX)
    (hpc : IsPlace M sort pc)
    (hmorita : ∀ x : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) (stringWire d [l]) (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          x p.1 * ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * x p.2.2))
    (η : G → ℂ) :
    letterStringGen (K := K) (jl := jl) M d sort pc l * liftEncodingGen (K := K) Y * Y.Λ.bim.l η =
      adjLeft (Y := strType q (realPow (wordLen [l]))) Fs sort η * (letterStringGen (K := K) (jl := jl) M d sort pc l * liftEncodingGen (K := K) Y) := by
  obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFactsGen (K := K) M sort pc hpc
  exact letterReal_adjLeftGen (K := K) (jl := jl) M d sort pc Y l _ hP hPh hmorita η

theorem letterString_adjRightGen (l : FineLetter) {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × stringWire d [l])
      (stringWire d [l] × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) (stringWire d [l]) cX)
    (hpc : IsPlace M sort pc) (η : G → ℂ) :
    letterStringGen (K := K) (jl := jl) M d sort pc l * liftEncodingGen (K := K) Y * Y.Λ.bim.r η =
      adjRight Fs sort ((Ks).strCarrier (realPow (wordLen [l]))) η * (letterStringGen (K := K) (jl := jl) M d sort pc l * liftEncodingGen (K := K) Y) := by
  obtain ⟨-, -, -, -, -, hP⟩ := isPlace_letterFactsGen (K := K) M sort pc hpc
  exact letterReal_adjRightGen (K := K) (jl := jl) M d sort pc Y l _ hP η

include L in
/-- **Lemma 15.46 for the string `[l]`: the realisation carries the lifted unit to `𝗎_c^{⊗1}`.** -/
theorem letterString_unitGen (l : FineLetter) {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × stringWire d [l])
      (stringWire d [l] × (G × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) (stringWire d [l]) cX)
    (hjl : ∀ (b : Bool) (w : strType q [true, false]), ∑ φ, jl b w φ = if w.1 = w.2.1 then 1 else 0) (hpc : IsPlace M sort pc)
    (hmorita : ∀ x : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) (stringWire d [l]) (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          x p.1 * ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap K sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * x p.2.2))
    (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVectorGen (K := K) Y (fun _ => 1) u) :
    letterStringGen (K := K) (jl := jl) M d sort pc l * liftEncodingGen (K := K) Y * u = ((1 : ℝ) : ℂ) • realUnitPowGen (K := K) M sort pc (wordLen [l]) := by
  obtain ⟨hp, hc, hQh, -, hPh, hP⟩ := isPlace_letterFactsGen (K := K) M sort pc hpc
  rw [Complex.ofReal_one, one_smul]
  exact (letterReal_unitGen (K := K) (L := L) (jl := jl) M d sort pc Y l _ hjl hp hc hQh hP hPh hmorita u hu).trans
    (realUnitPow_oneGen (K := K) M sort pc).symm

end Shores

end SymPlGH.Paper.Section15Steps
