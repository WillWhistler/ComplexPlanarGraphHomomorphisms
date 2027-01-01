module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeAt
public import SymPlGH.Evaluation.Odd.Fine.ChainPlainMaps
public import SymPlGH.Evaluation.Odd.Record.ReaderCorner
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized cups of the letters of the cell

Lemma 15.16 (the cups and caps of the wire), Section 15 (the cups pass
the reference), Lemma 13.25 (cofree completion).

A map out of the empty word of the cell whose transport acts only on the word coordinates, `1 ⊗ M`, is realized as
the opened cup of a letter when `M` is the record cup of the letter in the coordinates of the record word
(`realNatAt_eq_ocup`): both are left extensions, the realization of `1 ⊗ M` along the chain is `1 ⊗ M`
(`RefChain.realizeMat_one_kron`), and the cup at the unit is `1 ⊗ cup` (`atUnit_ocup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **The realization along a chain of a map acting only on the word coordinates**: for `f = 1 ⊗ M` with `M` the
values of `G` in the coordinates `eu`, `ev`, the realization on the opened words is `1_R ⊗ G`. -/
theorem recordWordRealizeMatAt_one_kron {L : ExactFieldPresentation} {Rr : RecordDatum L} {σ : Type} [Fintype σ]
    [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
    {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ} {η' : Matrix (Fin Rr.rdim) Unit ℂ}
    (C : RefChain R m' η') {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {u v : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} {M : Matrix Z Y ℂ} (hf : f = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M)
    (G : WordIdx Rr.letterDim v → WordIdx Rr.letterDim u → L.K)
    (hG : ∀ a b, L.complexEmbedding (G a b) = M (ev a) (eu b)) :
    recordWordRealizeMatAt C eu ev f =
      (Matrix.of fun (p : Rr.Reg × WordIdx Rr.letterDim v) (q : Rr.Reg × WordIdx Rr.letterDim u) =>
        (if p.1 = q.1 then 1 else 0) * G p.2 q.2).map L.complexEmbedding := by
  subst hf
  unfold recordWordRealizeMatAt
  rw [RefChain.realizeMat_one_kron]
  ext p q
  simp only [wordWire, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, wordOpenEquiv,
    Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id_eq, map_mul, hG]
  simp only [Prod.ext_iff, ite_and, Fintype.sum_prod_type, mul_comm]
  by_cases h : p.1 = q.1
  · simp [h, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq]
  · simp [h, Ne.symm h]

end RecordDatum


open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Z1

/-- The realization of an actual map at the unit is its realization along the chain in the record coordinates. -/
theorem atUnit_realNatAt {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    (atUnit ((Rn).regAlgebra (RLaws)) (realNatAt Y N R' X E hK hO g hg ex ey)).map X.L.complexEmbedding =
      RecordDatum.recordWordRealizeMatAt (Cfc) ex ey ((CTY) g) :=
  RecordDatum.atUnit_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK (oldUnitCol_overL Y N R' X hO)
    (realNat_overL Y N R' X hO hg)

/-- **A map out of the empty word whose transport acts only on the words is realized as the opened cup** of a letter
whose record cup it is. -/
theorem realNatAt_eq_ocup {W : Detectors.Alpha.AWords (LObjY)} {g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (c : Fin (Rn).letters)
    (ey : WordIdx (Rn).letterDim [c, (Rn).dual c] ≃ Fine.wordTy (YB) ((CBaseY) W))
    {M : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) (𝟙_ (Detectors.Alpha.AWords (LObjY))))) ℂ}
    (hCT : (CTY) g = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ M)
    (hM : ∀ v w, X.L.complexEmbedding ((Rn).cup c v w) = M (ey v) (Z1 w)) :
    realNatAt Y N R' X E hK hO g hg Z1 ey = RecordDatum.ocup (RLaws) c := by
  refine RecordDatum.eq_of_atUnit (RLaws) ((Rn).leftLinear_leftExtend (RLaws) _)
    (RecordDatum.obimod_ocup (RLaws) c).1 ?_
  apply Matrix.map_injective X.L.complexEmbedding.injective
  refine (atUnit_realNatAt Y N R' X E hK hO g hg Z1 ey).trans ?_
  refine Eq.trans ?_ (congrArg (fun M => M.map X.L.complexEmbedding) (RecordDatum.atUnit_ocup (RLaws) c)).symm
  have h := RecordDatum.recordWordRealizeMatAt_one_kron (Cfc) Z1 ey hCT ((Rn).cup c) hM
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
