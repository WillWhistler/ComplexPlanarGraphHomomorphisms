module

public import SymPlGH.Paper.Section15CutsTestCutStrandCell
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRuleSummand

/-!
# Section 15.12, clause (T0) at the cell: the projection rule of the carried strand of the test

Lemma 15.16 (the passages of a total-zero lift through the words natural for a map whose realization its word
passages are natural for), Lemma 15.17 (the summands of the pairs), clause (T0) of Theorem 15.20.

At the cell, for the test `testCutStrand b` of a side `b`, the rule of the maps of words of all the shores is the
naturality of the word passages of the total-zero lift `P_DD` of the shore of the side (`copyTestLift b`), which holds
at the idempotent multiples of the actual maps (`copyTestRule`):

* `testCutStrand_copyPass_natural`: **the carried passages of the test are natural for a map of words of all the shores
  whose realization the word passages of the lift are natural for** (`copyTestPass_natural`);
* `testCopyOld_rule_of_compress_range`, `testPairsSummand_rule_of_summand`, `testPairsSummand_rule_proj_summand`:
  **the old cable of the carried strand of the test is natural for an idempotent multiple of a member of the opened
  bank on the range of the realization of the word, and for the summands of the pairs**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.passcY_2 Notation.BBY
  Notation.jFY_FDagY_etc Notation.K_Pab Notation.Wab

/-- **The carried passages of the test of a side as a cut strand of the cell are natural for a map of words of all
the shores whose realization the word passages of the lift `P_DD` of the shore of the side are natural for**
(Lemma 15.16, clause (T0)). -/
theorem testCutStrand_copyPass_natural (b : Bool) {U U' : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U')
    (hf : WordNatural (Y.copyTestLift b).wordPassage ((FAlphY).realize f.hom)) :
    ((Y.testCutStrand b).copyObj ◁ f) ≫ (Y.testCutStrand b).copyPass U' =
      (Y.testCutStrand b).copyPass U ≫ (f ▷ (Y.testCutStrand b).copyObj) :=
  Y.copyTestPass_natural b f hf

/-- **The rule clause of the laws of the carried strand of the test of a side** (Lemma 15.16, clause (T0)): the
carried passages of the test are natural for every map of words of all the shores whose realization satisfies the
rule of the word passages of the lift `P_DD` of the shore of the side, a rule holding at the idempotent multiples of the
actual maps of the words; the last clause of `StrandCopyLaws` at `testCutStrand b`. -/
theorem testCutStrand_copyRuleClause (b : Bool) :
    ∃ Pn : ∀ {T : List Bool}, ((FExtY).wordObj T ⟶ (FExtY).wordObj T) → Prop,
      (∀ {T : List Bool} {B : (FExtY).wordObj T ⟶ (FExtY).wordObj T}, B ∈ (FActY).actual → ∀ t : ℂ,
        (t • B) ≫ (t • B) = t • B → Pn (t • B)) ∧
      ∀ {U : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U), Pn ((FAlphY).realize f.hom) →
        ((Y.testCutStrand b).copyObj ◁ f) ≫ (Y.testCutStrand b).copyPass U =
          (Y.testCutStrand b).copyPass U ≫ (f ▷ (Y.testCutStrand b).copyObj) :=
  ⟨fun A => WordNatural (Y.copyTestLift b).wordPassage A, fun hB t idem => Y.copyTestRule b hB t idem,
    fun f hf => Y.testCutStrand_copyPass_natural b f hf⟩

/-- **The old cable of the carried strand of the test of a side through a word of all the shores is natural for an
idempotent multiple of a member of the opened bank on the range of the realization of the word** (Section 15,
clause (T0)): `strandCopyOld_rule_of_compress_range` with the rule of the word passages of the lift `P_DD` of the
shore of the side (`copyTestRule`, `testCutStrand_copyPass_natural`). -/
theorem testCopyOld_rule_of_compress_range (b : Bool)
    {U : Detectors.Alpha.AWords (FObjY)} {x : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) U)) (t : ℂ) (hidem : (t • x) * (t • x) = t • x)
    (hJU : (FJCY) ((FExtY).wordObj ((FAlphY).rword U)))
    {G : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hG : t • BimCat.mat (OpenedCarrierData.cmpHom
      (D₁ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      (D₂ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      x hx.1) = G)
    (hEG : CopyRangeFixed Y U G) :
    strandCopyOld Y (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyPass U *
        ((1 : Matrix FYw[(Y.testCutStrand b).copyObj] FYw[(Y.testCutStrand b).copyObj] ℂ) ⊗ₖ G) =
      (G ⊗ₖ (1 : Matrix FYw[(Y.testCutStrand b).copyObj] FYw[(Y.testCutStrand b).copyObj] ℂ)) *
        strandCopyOld Y (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyPass U :=
  strandCopyOld_rule_of_compress_range Y (fun A => WordNatural (Y.copyTestLift b).wordPassage A)
    (fun hA t idem => Y.copyTestRule b hA t idem) (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyPass
    (fun f hf => Y.testCutStrand_copyPass_natural b f hf) hx t hidem hJU hG hEG

/-- **The rule for a summand of the pairs presented by another merged member, for the old cable of the carried strand
of the test of the side `σ`** (Section 15, clause (T0)): `strandPairsSummand_rule_of_summand` with the rule of the
word passages of the lift `P_DD` of the shore of the side. -/
theorem testPairsSummand_rule_of_summand (σ : Bool)
    {U : Detectors.Alpha.AWords (FObjY)}
    {a b : Word (ShoreCharged ⊕ Bool)} (e : Wab ≃ Fine.wordTy (YB) ((FBaseY) U))
    (hc : S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Pab) Y.O.sort Y.O.res.ι).submatrix (e.prodCongr (Equiv.refl (Fin Y.O.k))).symm
        ((Equiv.refl (Fin Y.O.k)).prodCongr e).symm)
    (hbank : ∀ M ∈ (BBY).mem (.tensor a b) (.tensor a b),
      Matrix.reindex ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e) ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e)
        M ∈ (BBY).mem ((FBaseY) U) ((FBaseY) U))
    {J : Type} [Fintype J] [DecidableEq J] {eJ : J ≃ Fin (Fintype.card J)}
    (X X₀ : Matrix ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b)
      ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b) ℂ)
    (cp : J → PositionPair S.outer Y.O)
    (hL : ∀ y : S.outer.Tup (K′) → ℂ,
      ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
        X₀ * ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hB : (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
      X₀ * (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hR : ∀ y : S.outer.Tup (K′) → ℂ,
      X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) =
        ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) *
          X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
    (s : ℂ) (hs : s ≠ 0)
    (hM : s • pairsRaw S.outer Y.O J eJ X₀ cp ∈ (BBY).mem (.tensor a b) (.tensor a b))
    (hEq : pairsSummand S.outer Y.O J eJ X cp = pairsSummand S.outer Y.O J eJ X₀ cp)
    (hJ : pairsSummand S.outer Y.O J eJ X cp * pairsSummand S.outer Y.O J eJ X cp = pairsSummand S.outer Y.O J eJ X cp)
    (hEG : CopyRangeFixed Y U (copySummandRead Y e J eJ X cp)) {Z : Type} [Fintype Z] [DecidableEq Z]
    (F : Z ≃ FYw[(Y.testCutStrand σ).copyObj]) :
    (strandCopyOld Y (Y.testCutStrand σ).copyObj (Y.testCutStrand σ).copyPass U).submatrix
      (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ pairsSummand S.outer Y.O J eJ X cp) =
      (pairsSummand S.outer Y.O J eJ X cp ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (strandCopyOld Y (Y.testCutStrand σ).copyObj (Y.testCutStrand σ).copyPass U).submatrix
          (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) :=
  strandPairsSummand_rule_of_summand Y (fun A => WordNatural (Y.copyTestLift σ).wordPassage A)
    (fun hA t idem => Y.copyTestRule σ hA t idem) (Y.testCutStrand σ).copyObj (Y.testCutStrand σ).copyPass
    (fun f hf => Y.testCutStrand_copyPass_natural σ f hf) e hc hbank X X₀ cp hL hB hR s hs hM hEq hJ hEG F

/-- **The rule for the summand of `X′` carried into the word through a partial isometry, for the old cable of the
carried strand of the test of the side `σ`** (Section 15, clause (T0)): `strandPairsSummand_rule_proj_summand` with
the rule of the word passages of the lift `P_DD` of the shore of the side. -/
theorem testPairsSummand_rule_proj_summand (σ : Bool)
    {U : Detectors.Alpha.AWords (FObjY)}
    {a b : Word (ShoreCharged ⊕ Bool)} (e : Wab ≃ Fine.wordTy (YB) ((FBaseY) U))
    (hc : S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) U)) Y.O.sort Y.O.res.ι =
      (S.outer.compPass (Pab) Y.O.sort Y.O.res.ι).submatrix (e.prodCongr (Equiv.refl (Fin Y.O.k))).symm
        ((Equiv.refl (Fin Y.O.k)).prodCongr e).symm)
    (hbank : ∀ M ∈ (BBY).mem (.tensor a b) (.tensor a b),
      Matrix.reindex ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e) ((Equiv.refl (S.outer.Tup Y.O.sort)).prodCongr e)
        M ∈ (BBY).mem ((FBaseY) U) ((FBaseY) U))
    {J : Type} [Fintype J] [DecidableEq J] {eJ : J ≃ Fin (Fintype.card J)}
    {A' : Type} [Fintype A'] [DecidableEq A'] (V : Matrix (Fine.wordTy (YB) a) A' ℂ)
    (X' : Matrix ((S.outer.Tup (K′) × A') × Fine.wordTy (YB) b) ((S.outer.Tup (K′) × A') × Fine.wordTy (YB) b) ℂ)
    (X₀ : Matrix ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b)
      ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b) ℂ)
    (cp : J → PositionPair S.outer Y.O)
    (hL : ∀ y : S.outer.Tup (K′) → ℂ,
      ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
        X₀ * ((leftMulM (S.outer.frameMul (K′)) y ⊗ₖ (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hB : (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)) * X₀ =
      X₀ * (((adjoinedIota S.outer Y.O J eJ * (adjoinedIota S.outer Y.O J eJ)ᴴ) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) a) (Fine.wordTy (YB) a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))
    (hR : ∀ y : S.outer.Tup (K′) → ℂ,
      X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) =
        ((S.outer.framePassage (Pab) (K′))ᴴ * ((1 : Matrix (Wab) (Wab) ℂ) ⊗ₖ
            rightMulM (S.outer.frameMul (K′)) y) * S.outer.framePassage (Pab) (K′)) *
          X₀.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
    (s : ℂ) (hs : s ≠ 0)
    (hM : s • pairsRaw S.outer Y.O J eJ X₀ cp ∈ (BBY).mem (.tensor a b) (.tensor a b))
    (hEq : pairsSummand S.outer Y.O J eJ (isoWordConj V X') cp = pairsSummand S.outer Y.O J eJ X₀ cp)
    (hJ : pairsSummand S.outer Y.O J eJ X' cp * pairsSummand S.outer Y.O J eJ X' cp =
      pairsSummand S.outer Y.O J eJ X' cp)
    (hl : ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        ((Vᴴ * V) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) *
        pairsSummand S.outer Y.O J eJ X' cp = pairsSummand S.outer Y.O J eJ X' cp)
    (hr : pairsSummand S.outer Y.O J eJ X' cp * ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
        ((Vᴴ * V) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))) =
        pairsSummand S.outer Y.O J eJ X' cp)
    (hEG : CopyRangeFixed Y U (copySummandRead Y e J eJ (isoWordConj V X') cp)) {Z : Type} [Fintype Z] [DecidableEq Z]
    (F : Z ≃ FYw[(Y.testCutStrand σ).copyObj]) :
    ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ ⊗ₖ
        (1 : Matrix Z Z ℂ)) * (strandCopyOld Y (Y.testCutStrand σ).copyObj (Y.testCutStrand σ).copyPass U).submatrix
        (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))))) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ pairsSummand S.outer Y.O J eJ X' cp) =
      (pairsSummand S.outer Y.O J eJ X' cp ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
          (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) *
          (strandCopyOld Y (Y.testCutStrand σ).copyObj (Y.testCutStrand σ).copyPass U).submatrix
            (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) *
          ((1 : Matrix Z Z ℂ) ⊗ₖ ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
            (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))))) :=
  strandPairsSummand_rule_proj_summand Y (fun A => WordNatural (Y.copyTestLift σ).wordPassage A)
    (fun hA t idem => Y.copyTestRule σ hA t idem) (Y.testCutStrand σ).copyObj (Y.testCutStrand σ).copyPass
    (fun f hf => Y.testCutStrand_copyPass_natural σ f hf) e hc hbank V X' X₀ cp hL hB hR s hs hM hEq hJ hl hr hEG F


end RNatCell

end SymPlGH.Evaluation.Odd.Record
