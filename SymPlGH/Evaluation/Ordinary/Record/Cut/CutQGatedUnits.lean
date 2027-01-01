module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQGaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.PhysMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The gated roles of the physical family carry the units through their implementers at the type-Q cut

Section 17 (the gated roles carry the units through the implementers of their gates),
Lemma 17.27 (Clifford summands).

At the type-Q cut the matrix units are even (`CutRecordCore.hupar2`), so the unit laws of the inputs at the edges, the
line exchanges, the fields and the odd leaves (`CutRecordCore.hmEdge`, `hmExch`, `hmEvenField`, `hmOddField`,
`hmOddLeaf`) carry no sign and no parity operator. In a coherent matrix-unit gauge of type Q they become the laws of the
fibre family of the atoms with the units of the gauge conjugated through the implementers (`cutQ_hFedge`,
`cutQ_hFexch`, `cutQ_hFevenField`, `cutQ_hFoddField`, `cutQ_hFoddLeaf`): the hypotheses `hF1`, `hF2` of the tables of
the gated roles at the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

variable {K₀ : ℕ}
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin K₀}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ} {Mq : QMultCoords K₀}


open scoped Notation.GG_3 Notation.PΦ_3 Notation.RdF_3

set_option hygiene false in
local notation "FamZ" z:max k:max refs:max a:max c:max =>
  (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) PΦ RdF z
    (Fin.castAdd (physTables T R).letters ((PRo).coupon k), refs) a c)

set_option hygiene false in
local notation "WO" k:max => ((withReaders (physTables T R).signature).output
  (Fin.castAdd (physTables T R).letters ((PRo).coupon k)))

set_option hygiene false in
local notation "WI" k:max => ((withReaders (physTables T R).signature).input
  (Fin.castAdd (physTables T R).letters ((PRo).coupon k)))

set_option hygiene false in
local notation "FCm" => physFam_comm_gauge T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary)
  (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF

set_option hygiene false in
local notation "FIn" => physFam_in_gauge T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary)
  (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) RdF

set_option hygiene false in
local notation "GQ" => CutGaugeQ PRo I.Pp PσL (cutLB T R) I.mL I.mR (I.Tf (cutL .even)) (I.ιA (cutL .even)) I.blkOf
  (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA lX rX GrX Mq

/-- **An edge of the physical family at the type-Q cut carries the units of its input to the units of its output
through the implementers of its gate** (the hypotheses `hF1`, `hF2` of `edge_table_cut_impl`). -/
theorem cutQ_hFedge (hμ : I.μ = 2) (hQ : GQ) (o : Bool) (z : List (Fin I.D)) (refs : TagRefs) (a c : I.J₀)
    (i : I.Blk) (r r' : Fin I.B) :
    (FamZ z (.edge o) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mR i r' r) (WI (.edge o)) 0 a c =
      shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.edgeΨ o a c) I.mL) i r r') (WO (.edge o)) 0 a c *
        FamZ z (.edge o) refs a c) ∧
    (FamZ z (.edge o) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mL i r' r) (WI (.edge o)) 0 a c =
      shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.edgeΦ o a c) I.mR) i r r') (WO (.edge o)) 0 a c *
        FamZ z (.edge o) refs a c) :=
  ⟨(FCm (fun x => unitConjF (I.impl.edgeΨ o a c) I.mL (PL x) i r r') (fun x => I.mR (PL x) i r' r) 0 0 (.edge o)
      z refs a c (fun h => (I.hmEdge_even (I.hupar2 hμ) R o h i r r' a c).1)).symm,
    (FCm (fun x => unitConjF (I.impl.edgeΦ o a c) I.mR (PL x) i r r') (fun x => I.mL (PL x) i r' r) 0 0 (.edge o)
      z refs a c (fun h => (I.hmEdge_even (I.hupar2 hμ) R o h i r r' a c).2)).symm⟩

/-- **A line exchange of the physical family at the type-Q cut carries the units of the letter after its line in its
input to those of its output through the implementers of its gate** (the hypotheses `hF1`, `hF2` of
`exch_table_cut_impl`). -/
theorem cutQ_hFexch (hμ : I.μ = 2) (hQ : GQ) (ℓ : LineLetter Lf.period) (o : Bool) (z : List (Fin I.D))
    (refs : TagRefs) (a c : I.J₀) (i : I.Blk) (r r' : Fin I.B) :
    (shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.exchL ℓ o a c) I.mL) i r r') (WO (.exch ℓ o)) 0 a c *
        FamZ z (.exch ℓ o) refs a c =
      FamZ z (.exch ℓ o) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mL i r r') (WI (.exch ℓ o)) 1 a c) ∧
    (shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.exchR ℓ o a c) I.mR) i r r') (WO (.exch ℓ o)) 0 a c *
        FamZ z (.exch ℓ o) refs a c =
      FamZ z (.exch ℓ o) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mR i r r') (WI (.exch ℓ o)) 1 a c) := by
  refine ⟨FCm (fun x => unitConjF (I.impl.exchL ℓ o a c) I.mL (PL x) i r r') (fun x => I.mL (PL x) i r r') 0 1
      (.exch ℓ o) z refs a c (fun h => ?_),
    FCm (fun x => unitConjF (I.impl.exchR ℓ o a c) I.mR (PL x) i r r') (fun x => I.mR (PL x) i r r') 0 1
      (.exch ℓ o) z refs a c (fun h => ?_)⟩
  · have e := (I.hmExch R ℓ o h i r r' a c).1
    simp only [I.parPow_even (I.hupar2 hμ), Matrix.one_mul] at e
    exact e
  · have e := (I.hmExch R ℓ o h i r r' a c).2
    simp only [I.parPow_even (I.hupar2 hμ), Matrix.one_mul] at e
    exact e

/-- **An even field of the physical family at the type-Q cut carries the units of the letter after its line in its
input to those of its output through the implementers of its gate** (the hypotheses `hF1`, `hF2` of
`evenField_table_cut_impl`). -/
theorem cutQ_hFevenField (hμ : I.μ = 2) (hQ : GQ) (r₀ : Fin Lf.period) (z : List (Fin I.D)) (refs : TagRefs)
    (a c : I.J₀) (i : I.Blk) (r r' : Fin I.B) :
    (shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.evenFieldL r₀ a c) I.mL) i r r') (WO (.evenField r₀)) 0 a c *
        FamZ z (.evenField r₀) refs a c =
      FamZ z (.evenField r₀) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mL i r r') (WI (.evenField r₀)) 1 a c) ∧
    (shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.evenFieldR r₀ a c) I.mR) i r r') (WO (.evenField r₀)) 0 a c *
        FamZ z (.evenField r₀) refs a c =
      FamZ z (.evenField r₀) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mR i r r') (WI (.evenField r₀)) 1 a c) := by
  refine ⟨FCm (fun x => unitConjF (I.impl.evenFieldL r₀ a c) I.mL (PL x) i r r') (fun x => I.mL (PL x) i r r') 0 1
      (.evenField r₀) z refs a c (fun h => ?_),
    FCm (fun x => unitConjF (I.impl.evenFieldR r₀ a c) I.mR (PL x) i r r') (fun x => I.mR (PL x) i r r') 0 1
      (.evenField r₀) z refs a c (fun h => (I.hmEvenField R r₀ h i r r' a c).2)⟩
  have e := (I.hmEvenField R r₀ h i r r' a c).1
  simp only [I.parPow_even (I.hupar2 hμ), Matrix.one_mul] at e
  exact e

/-- **An odd field of the physical family at the type-Q cut carries the units of the letter after its line in its
input to those of its output through the implementers of its gate** (the hypotheses `hF1`, `hF2` of
`oddField_table_cut_impl`). -/
theorem cutQ_hFoddField (hμ : I.μ = 2) (hQ : GQ) (r₀ : Fin Lf.period) (o : Bool) (z : List (Fin I.D))
    (refs : TagRefs) (a c : I.J₀) (i : I.Blk) (r r' : Fin I.B) :
    (shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.oddFieldL r₀ o a c) I.mL) i r r') (WO (.oddField r₀ o)) 0 a c *
        FamZ z (.oddField r₀ o) refs a c =
      FamZ z (.oddField r₀ o) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mL i r r') (WI (.oddField r₀ o)) 1 a c) ∧
    (shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.oddFieldR r₀ o a c) I.mR) i r r') (WO (.oddField r₀ o)) 0 a c *
        FamZ z (.oddField r₀ o) refs a c =
      FamZ z (.oddField r₀ o) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mR i r r') (WI (.oddField r₀ o)) 1 a c) := by
  refine ⟨FCm (fun x => unitConjF (I.impl.oddFieldL r₀ o a c) I.mL (PL x) i r r') (fun x => I.mL (PL x) i r r') 0 1
      (.oddField r₀ o) z refs a c (fun h => ?_),
    FCm (fun x => unitConjF (I.impl.oddFieldR r₀ o a c) I.mR (PL x) i r r') (fun x => I.mR (PL x) i r r') 0 1
      (.oddField r₀ o) z refs a c (fun h => (I.hmOddField R r₀ o h i r r' a c).2)⟩
  have e := (I.hmOddField R r₀ o h i r r' a c).1
  simp only [I.parPow_even (I.hupar2 hμ), Matrix.one_mul] at e
  exact e

/-- **An odd leaf of the physical family at the type-Q cut identifies, after it, the units of the letter after its line
through the implementer of its gate with the right units** (the hypothesis `hF1` of `oddLeaf_table_cut_impl`). -/
theorem cutQ_hFoddLeaf (hμ : I.μ = 2) (hQ : GQ) (r₀ : Fin Lf.period) (o : Bool) (z : List (Fin I.D))
    (refs : TagRefs) (a c : I.J₀) (i : I.Blk) (r r' : Fin I.B) :
    FamZ z (.oddLeaf r₀ o) refs a c *
        shapeAt PΦ PL (gUnits GG PσL (unitConjF (I.impl.oddLeaf r₀ o a c) I.mL) i r r') (WI (.oddLeaf r₀ o)) 1 a c =
      FamZ z (.oddLeaf r₀ o) refs a c * shapeAt PΦ PL (gUnits GG PσL I.mR i r r') (WI (.oddLeaf r₀ o)) 1 a c := by
  refine FIn (fun x => unitConjF (I.impl.oddLeaf r₀ o a c) I.mL (PL x) i r r') (fun x => I.mR (PL x) i r r') 1 1
    (.oddLeaf r₀ o) z refs a c (fun h => ?_)
  have e := I.hmOddLeaf R r₀ o h i r r' a c
  simp only [I.parPow_even (I.hupar2 hμ), Matrix.one_mul] at e
  exact e

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
