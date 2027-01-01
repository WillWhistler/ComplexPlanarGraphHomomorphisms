module

public import SymPlGH.Paper.Section15CarriedTransfer
public import SymPlGH.Paper.Section15CarriedVacuum
public import SymPlGH.Paper.Section15FineCutGram
public import SymPlGH.Evaluation.Odd.Fine.FineCutCarried

/-!
# The cut refined by the centre code carries the structure maps of the fine cut (Lemma 15.17, step 15.p.4)

Adjoining a numbering of the centre to the reference of the fine cut carries the fine cut along a realization of
words (`FineCut.Bridge`, `FineCut.carriedStrands`, `FineCut.carriedCrossings`), and its vacuum to the carried vacuum
(`carriedVacuum`). Every structure map at the refined cut is then the realization of the plain one:

* `carriedVacuum_data`: the carried vacuum has the realized host product, host cable, projection, unit and product,
  with the same scales;
* `FineCut.carried_loopProjH`, `FineCut.carried_jUncutRange`, `FineCut.carried_pairMulRaw`: the loop projection of the
  whole host, the range `J′` of the comparison code before the end cuts and the product (2) before scaling at the
  refined cut are the realizations of those at the fine cut;
* `RNatCell.carried_jGram`: **the Gram of the product of the comparison code is kept**: at the refined cut of the fine
  cut of the cell, `ν^* ν = n J′` with the number `n = Y.jCutLawInputsOf.n` of the cell;
* `RNatCell.refined_jGram_of_eq`: the same for any cut, crossings and vacuum equal to the carried ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

section Bridge

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} {A' : L → BimCat F'}
  {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}
  (B : WordBridge A A' R R') {K : CutStrands R} (Cr : CutCrossings K)
  (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit) (hpR : ∀ a, B.Nat (K.KR.proj a))
  (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit) (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ)
  (hlp : ∀ p l, B.Nat (Cr.toCutCrossingsCore.toCutDetectors.pass p (letterObj A l)))
  (hscalar : ∀ z : 𝟙_ (BalObj A') ⟶ 𝟙_ (BalObj A'),
      (∀ p, ((B.letterPassages K hmR huR hpR hmL huL hpL hτ
        (SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages Cr) hlp).detector p).Natural z) →
        ∃ a : ℂ, z = a • 𝟙 _)
  (W : CutVacuumCentre Cr.toCutCrossingsCore)

/-- **The carried vacuum has the realized structure maps**: host product, host cable, projection, unit and product
are the realizations, the scales `k` and `d_B` are kept. -/
theorem carriedVacuum_data :
    CarriedVacuumData B K hmR huR hpR hmL huL hpL hτ W (carriedVacuum B hmR huR hpR hmL huL hpL hτ hlp hscalar W) where
  natMul := nat_hostMul B hmR hmL hτ
  hostMul := carried_hostMul B hmR huR hpR hmL huL hpL hτ
  natCable := nat_hostCable B Cr hlp
  hostCable := carried_hostCable B Cr hmR huR hpR hmL huL hpL hτ hlp hscalar
  e := rfl
  unit := rfl
  mul := rfl
  k := rfl
  dB := rfl

end Bridge

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ}
  {r' : ℕ} {V' : Matrix Y (Fin r') ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV' : CornerData (regularAlg m laws) V'} {hp' : V' * V'ᴴ ∈ regularAlg m laws}
  {Dl : Bool → OpenedLetterData laws std hV' hp'} {hk' : 0 < (cornerRefFrobenius hV').k}

namespace FineCut

variable {c : FineCut d} {B : c.Bridge Dl hk'} (hB : c.Realizable B)
  (hmin : ∀ z, PassingProj m η laws (fun j => (Dl j).c) z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0)

include hmin in
/-- The scalar closed arrows at the refined cut (the minimality of the corner among the passing projections). -/
theorem carried_scalar : ∀ z : 𝟙_ (BalObj (openedLetters Dl)) ⟶ 𝟙_ (BalObj (openedLetters Dl)),
    (∀ p, ((B.letterPassages c.strands hB.mulR hB.unitR hB.projR hB.mulL hB.unitL hB.projL hB.tau
      (SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages c.crossings) hB.pass).detector p).Natural z) →
      ∃ a : ℂ, z = a • 𝟙 _ :=
  cutLetter_scalar (B.letterPassages c.strands hB.mulR hB.unitR hB.projR hB.mulL hB.unitL hB.projL hB.tau
    (SymPlGH.Evaluation.Odd.Fine.CutCrossings.letterPassages c.crossings) hB.pass) id
    (FineCut.carriedStrands_obj hB) hmin

/-- **The vacuum of the fine cut carried to the refined cut.** -/
abbrev carriedVacuum : CutVacuumCentre (FineCut.carriedCrossings hB hmin).toCutCrossingsCore :=
  Section15.carriedVacuum B (Cr := c.crossings) hB.mulR hB.unitR hB.projR hB.mulL hB.unitL hB.projL hB.tau hB.pass
    (carried_scalar hB hmin) c.vacuum

/-- The carried vacuum of the fine cut has the realized structure maps. -/
theorem carriedVacuum_data :
    CarriedVacuumData B c.strands hB.mulR hB.unitR hB.projR hB.mulL hB.unitL hB.projL hB.tau c.vacuum
      (carriedVacuum hB hmin) :=
  Section15.carriedVacuum_data B (Cr := c.crossings) hB.mulR hB.unitR hB.projR hB.mulL hB.unitL hB.projL hB.tau hB.pass
    (carried_scalar hB hmin) c.vacuum

/-- **The loop projection of the whole host at the refined cut is the realization of the one at the fine cut.** -/
theorem carried_loopProjH :
    (carriedVacuum hB hmin).whole.loopProjH =
      B.map c.vacuum.whole.loopProjH (carriedVacuum_data hB hmin).nat_loopProjH :=
  (carriedVacuum_data hB hmin).loopProjH

/-- **The range `J′` before the end cuts at the refined cut is the realization of the one at the fine cut.** -/
theorem carried_jUncutRange :
    (carriedVacuum hB hmin).jUncutRange =
      B.map c.vacuum.jUncutRange (carriedVacuum_data hB hmin).nat_jUncutRange :=
  (carriedVacuum_data hB hmin).jUncutRange

/-- **The product (2) before scaling at the refined cut is the realization of the one at the fine cut.** -/
theorem carried_pairMulRaw :
    (FineCut.carriedCrossings hB hmin).toCutCrossingsCore.pairMulRaw =
      B.map c.crossings.toCutCrossingsCore.pairMulRaw (carriedVacuum_data hB hmin).nat_pairMulRaw :=
  (carriedVacuum_data hB hmin).pairMulRaw

/-- **The product of the comparison code at the refined cut is the realization of the one at the fine cut.** -/
theorem carried_jMul :
    (carriedVacuum hB hmin).jMul = B.map c.vacuum.jMul (carriedVacuum_data hB hmin).nat_jMul :=
  (carriedVacuum_data hB hmin).jMul

end FineCut

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ}
  {r' : ℕ} {V' : Matrix Y (Fin r') ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV' : CornerData (regularAlg m laws) V'} {hp' : V' * V'ᴴ ∈ regularAlg m laws}
  {Dl : Bool → OpenedLetterData laws std hV' hp'} {hk' : 0 < (cornerRefFrobenius hV').k}
  {B : Yc.jFineCut.Bridge Dl hk'} (hB : Yc.jFineCut.Realizable B)
  (hmin : ∀ z, PassingProj m η laws (fun j => (Dl j).c) z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0)

/-- **Adjoining the numbering of the centre keeps the Gram of the comparison code** (Lemma 15.17, step 15.p.4): at
the fine cut of the cell carried to a refined corner, the product `ν` of the comparison code on the range `J′`
before the end cuts has the Gram `ν^* ν = n J′`, with the number `n = Y.jCutLawInputsOf.n` of the cell. -/
theorem carried_jGram :
    (BalObj.monoidalDagger (openedLetters Dl)).adjoint (FineCut.carriedVacuum hB hmin).jMul ≫
        (FineCut.carriedVacuum hB hmin).jMul =
      (Yc.jCutLawInputsOf.n : ℂ) • (FineCut.carriedVacuum hB hmin).jUncutRange :=
  (FineCut.carriedVacuum_data hB hmin).j_gram (jFineCut_jGram Yc)

/-- **The Gram of the comparison code at any cut equal to the refined one** is `n J′`, with the number `n` of the
cell: for strands, crossings and vacuum equal to the carried ones. -/
theorem refined_jGram_of_eq {Ks : CutStrands (balPositiveRead (openedLetters Dl) hk')} {Cr : CutCrossingsCore Ks}
    (Wr : CutVacuumCentre Cr) (hKs : Ks = FineCut.carriedStrands hB)
    (hCr : HEq Cr (FineCut.carriedCrossings hB hmin).toCutCrossingsCore)
    (hW : HEq Wr (FineCut.carriedVacuum hB hmin)) :
    (BalObj.monoidalDagger (openedLetters Dl)).adjoint Wr.jMul ≫ Wr.jMul = (Yc.jCutLawInputsOf.n : ℂ) • Wr.jUncutRange := by
  subst hKs
  cases eq_of_heq hCr
  cases eq_of_heq hW
  exact carried_jGram Yc hB hmin

end RNatCell

end SymPlGH.Paper.Section15
