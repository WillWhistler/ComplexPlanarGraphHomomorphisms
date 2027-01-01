module

public import SymPlGH.Even.Direct.Route.RouteEnvWalks

/-!
# The programs of the parts of an entry of the route

Lemmas 14.34 and 14.37. The environment of an entry of the route on the input (`routeEnvIn`) is
`routeEnvInP` at the programs of the route and the tables of the entry; the programs of the parts of the entry, read
off the input with the tuple aside, are named here: the expression (`routeEnvExprP`), the compressed program
(`routeEnvPcP`), its address map (`routeEnvPhiP`), the positions with sharing (`routeEnvSharedP`), the origin tables of
the turns and of the inputs (`routeEnvOrigTP`, `routeEnvOrigIP`) and the typing marks (`routeEnvMarksP`); with them
`routeEnvIn` is `routeEnvInP` (`routeEnvIn_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)
open SymPlGH.Record.Direct.KeyRuns (KeySLP keySLPBits compactDecoW phiTableW slpChains)
open SymPlGH.Record.Direct.TrackW (derivedExprTables)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps letterBits permsBits swBits colBits eBits TDBase envLInBits)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "RT" => routeTDatum X
local notation "TLr" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
local notation "HV" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The program of the expression of the parts of an entry of the route** on the input, the tuple aside
(Lemmas 14.34 and 14.37). -/
def routeEnvExprP :=
  (routeExprFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeRailP X) (routeNTPrograms X).listOne
    (kdOfTagProgram (routeEnvTagProgram X)) (routeTable X (routeTyping X)).transportLabel
    (routeTableXt X (routeReaders_pos X (routeML X))) (routeTableBw X) (routeLeafBound X) (routeEnvStsProgram X)
    (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).comp
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (RT)))))

/-- **The program of the compressed program of an entry of the route** on the input, the tuple aside
(Lemmas 14.34 and 14.37). -/
def routeEnvPcP :=
  (routePcFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2).comp
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (RT)))))

/-- **The program of the address map of the compressed program of an entry of the route** on the input, the tuple aside
(Lemmas 14.34 and 14.37). -/
def routeEnvPhiP :=
  (routePhiFP (routeEnvO X) (routeEnvKeyProgram X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2).comp
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (RT)))))

/-- **The program of the positions with sharing of an entry of the route** on the input, the tuple aside
(Lemmas 14.34 and 14.37). -/
def routeEnvSharedP :=
  (positionsFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
    (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
    (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X))
    (routeTable X (routeTyping X)).transportLabel (routeTableXt X (routeReaders_pos X (routeML X))) (routeTableBw X)
    (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2).comp
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (RT)))))

/-- **The program of the origin table of the turns of an entry of the route** on the input, the tuple aside
(Lemmas 14.34 and 14.37). -/
def routeEnvOrigTP :=
  (routeOrigTFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
    (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
    (routeNTPrograms X).listOne (routeNTPrograms X).listOne (kdOfTagProgram (routeEnvTagProgram X))
    (routeTable X (routeTyping X)).transportLabel (routeTableXt X (routeReaders_pos X (routeML X))) (routeTableBw X)
    (routeLeafBound X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2).comp
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (RT)))))

/-- **The program of the origin table of the inputs of an entry of the route** on the input, the tuple aside
(Lemmas 14.34 and 14.37). -/
def routeEnvOrigIP :=
  (routeOrigIFP (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (couponBound X) (routeEnvNsProgram X) (routeEnvRsProgram X)
    (routeEnvCutsRP X) (routeEnvLegsRP X) slsProgram (routeEnvTtProgram X) (routeEnvTbProgram X) (routeRailP X) (routeEnvPiecesProgram X)
    (routeNTPrograms X).listOne (routeNTPrograms X).listOne (routeTable X (routeTyping X)).transportLabel
    (routeTableBw X) (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2).comp
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (RT)))))

/-- **The program of the typing marks of an entry of the route** on the input, the tuple aside
(Lemmas 14.34 and 14.37). -/
def routeEnvMarksP :=
  (routeTypingMarksFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X) (routeNTPrograms X).readLetter
    (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvLegsRP X) (routeEnvNslProgram X) (routeEnvTtProgram X)
    (routeEnvTbProgram X) (routeNTPrograms X).listOne (InputBits D) (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1
    (routeEnvCE X d Cp finite).2).comp
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding (textLabelCount (RT)))))

/-- **The environment of an entry of the route is `routeEnvInP` at the programs of its parts**
(Lemmas 14.34 and 14.37): `routeEnvIn` unfolded through `routeEnvFP`. -/
theorem routeEnvIn_eq (ET : RouteEnvTables X) :
    letI := ET.instΛ
    routeEnvIn X d Cp finite ET =
      routeEnvInP ET.Tb ET.LB ET.Gl (textLabelCode (RT)) ET.trProgram ET.leafP ET.LK ET.cupFbP ET.capFbP ET.clP ET.trFbP
        ET.FbW ET.Ks ET.K TLr (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (routeEx X)
        (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) 𝐭𝐥 ET.tlP ET.htl
        (copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X) (routeSort_full X)))
        ET.slot0 ET.loProgram (routeRailP X) (routeRailProgram_dual X) ET.leafFlagP (InputBits D) (routeEnvExprP X d Cp finite)
        (routeEnvPcP X d Cp finite) (routeEnvPhiP X d Cp finite) (routeEnvSharedP X d Cp finite)
        (routeEnvOrigTP X d Cp finite) (routeEnvOrigIP X d Cp finite) (routeEnvMarksP X d Cp finite)
        (routeTable X (routeTyping X)).transportLabel
        (routeStripLP (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) ET.c₀ :=
  rfl

end Route

end SymPlGH.Record.Direct
