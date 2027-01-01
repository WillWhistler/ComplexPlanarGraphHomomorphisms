module

public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsStringPassagesProofBase

/-!
# Section 15.11, group D8: the readout of the string of one letter (Lemma 15.46)

The string `[l]` of one fine letter has the wire `D ⊗ ∅` and the realised string `(Vᵛ V Vᵛ V)^1`; its readout
is the readout of the letter, read through `D ⊗ ∅ = D` (`letterString`). The product of one realised unit is
the realised unit (`realUnitPow_one`), so the realisation of the lift of `[l]` carries the lifted unit to
`𝗎_c` (`letterString_unit`), and it commutes with the two actions.

* `isPlace_letterFacts`: a place `p_c` is an idempotent central element, and the legs `H`, `M` are
  self-adjoint idempotents.
* `concatNil_mulVec_apply`: the concatenation with the empty string.
* `realUnitPow_one`: `𝗎_c^{⊗1} = 𝗎_c`.
* `letterString`, `letterString_adjLeft`, `letterString_adjRight`, `letterString_unit`.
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

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- **The concatenation with the empty string**, beside the unit of the list algebra. -/
theorem concatNil_mulVec_apply (S : List Bool) (A : F.Tup sort × strType q S → ℂ) (g : F.Tup sort)
    (t : strType q (S ++ [])) :
    (strConcat K sort S [] *ᵥ fun p => A p.1) (g, t) = A (g, (strAppendEquiv S [] t).1) := by
  have h0 := strConcat_mulVec_apply K sort S [] (fun p => A p.1) g t
  refine h0.trans ?_
  have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)
  have hs : ∑ a' : F.Tup sort, (adjRight F sort (K.strCarrier S) (Pi.single a' (1 : ℂ) : F.Tup sort → ℂ) *ᵥ A) =
      adjRight F sort (K.strCarrier S) (F.frameUnit sort) *ᵥ A := by
    rw [hr.expand (F.frameUnit sort), Matrix.sum_mulVec]
    simp [CodeFamily.frameUnit]
  rw [hr.unit, Matrix.one_mulVec] at hs
  have hs' := congrFun hs (g, (strAppendEquiv S [] t).1)
  rw [Finset.sum_apply] at hs'
  exact hs'

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M

/-- **A place is an idempotent central element, and the legs are self-adjoint idempotents.** -/
theorem isPlace_letterFacts (hpc : IsPlace M sort pc) :
    (shoreFamily M).frameProd sort pc pc = pc ∧
    (∀ η, (shoreFamily M).frameProd sort pc η = (shoreFamily M).frameProd sort η pc) ∧
    (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc ∧
    legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc ∧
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
theorem realUnitPow_one : realUnitPow M sort pc 1 = realUnit Ks sort pc := by
  have h0 : realUnitPow M sort pc 0 *ᵥ (shoreFamily M).frameUnit sort = fun _ => 1 := by
    funext c
    simp [realUnitPow, Matrix.mulVec, dotProduct, CodeFamily.frameUnit, Finset.sum_ite_eq']
  ext ⟨g, t⟩ η
  have e := concatNil_mulVec_apply Ks sort realString (fun p => realUnit Ks sort pc p η) g t
  change (∑ b, ∑ c, strConcat Ks sort realString (realPow 0) (g, t) (b, c) * realUnit Ks sort pc b η *
    (realUnitPow M sort pc 0 *ᵥ (shoreFamily M).frameUnit sort) c) = _
  rw [h0]
  simp only [mul_one]
  have e2 : (strConcat Ks sort realString [] *ᵥ fun p => realUnit Ks sort pc p.1 η) (g, t) =
      ∑ b, ∑ c, strConcat Ks sort realString (realPow 0) (g, t) (b, c) * realUnit Ks sort pc b η := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rfl
  rw [← e2, e]
  obtain ⟨a, b, c, e', u⟩ := t
  rfl

/-- **The readout of the string of one letter**: the readout of the letter, read through `D ⊗ ∅ = D`. -/
def letterString (l : FineLetter) :
    Matrix (G × strType q (realPow (wordLen [l])))
      ((G × strType q [false]) × (stringWire d [l] × (G × strType q [true]))) ℂ :=
  letterReadoutAt M d sort pc (Xo := stringWire d [l]) l (Equiv.prodPUnit (fineWire d l.1))

variable {M d sort pc}

/-- **The realisation of the lift of the string `[l]` commutes with the left action.** -/
theorem letterString_adjLeft (l : FineLetter) {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × stringWire d [l])
      (stringWire d [l] × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) (stringWire d [l]) cX)
    (hpc : IsPlace M sort pc)
    (hmorita : ∀ x : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) (stringWire d [l]) (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          x p.1 * ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * x p.2.2))
    (η : G → ℂ) :
    letterString M d sort pc l * liftEncoding Y * Y.Λ.bim.l η =
      adjLeft (Y := strType q (realPow (wordLen [l]))) Fs sort η * (letterString M d sort pc l * liftEncoding Y) := by
  obtain ⟨-, -, -, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  exact letterReal_adjLeft M d sort pc Y l _ hP hPh hmorita η

theorem letterString_adjRight (l : FineLetter) {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × stringWire d [l])
      (stringWire d [l] × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) (stringWire d [l]) cX)
    (hpc : IsPlace M sort pc) (η : G → ℂ) :
    letterString M d sort pc l * liftEncoding Y * Y.Λ.bim.r η =
      adjRight Fs sort ((Ks).strCarrier (realPow (wordLen [l]))) η * (letterString M d sort pc l * liftEncoding Y) := by
  obtain ⟨-, -, -, -, -, hP⟩ := isPlace_letterFacts M sort pc hpc
  exact letterReal_adjRight M d sort pc Y l _ hP η

/-- **Lemma 15.46 for the string `[l]`: the realisation carries the lifted unit to `𝗎_c^{⊗1}`.** -/
theorem letterString_unit (l : FineLetter) {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × stringWire d [l])
      (stringWire d [l] × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) (stringWire d [l]) cX)
    (had : (core D.presentation).IsHadamard) (positive : 0 < q) (hpc : IsPlace M sort pc)
    (hmorita : ∀ x : Y.Λ.L → ℂ,
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ Y.Λ.φ) *
          ((Y.Λ.ψ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
            (Equiv.prodAssoc (G × strType q [false]) (stringWire d [l]) (G × strType q [true])).symm
            (Equiv.prodAssoc Y.Λ.L (G × strType q [false]) (G × strType q [true])).symm)) *ᵥ
        (fun p : Y.Λ.L × ((G × strType q [false]) × (G × strType q [true])) =>
          x p.1 * ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) p.2) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ (Y.Λ.φ * Y.Λ.φᴴ)) *ᵥ
        (fun p : (G × strType q [false]) × ((G × strType q [true]) × Y.Λ.L) =>
          ((legCap (shoreKindCharts M) sort pc)ᴴ *ᵥ (shoreFamily M).frameUnit sort) (p.1, p.2.1) * x p.2.2))
    (u : Matrix Y.Λ.L G ℂ) (hu : IsLiftedVector Y (fun _ => 1) u) :
    letterString M d sort pc l * liftEncoding Y * u = ((1 : ℝ) : ℂ) • realUnitPow M sort pc (wordLen [l]) := by
  obtain ⟨hp, hc, hQh, -, hPh, hP⟩ := isPlace_letterFacts M sort pc hpc
  rw [Complex.ofReal_one, one_smul]
  exact (letterReal_unit M d sort pc Y l _ had positive hp hc hQh hP hPh hmorita u hu).trans
    (realUnitPow_one M sort pc).symm

end Shores

end SymPlGH.Paper.Section15Steps
