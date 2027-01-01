module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleProg
public import SymPlGH.Paper.Section14RecordPlusEntryBaseOraclesAt

/-!
# The oracles of the walk of an entry of `D⁺` at a tuple (Lemma 14.37)

The walk of an entry of `D⁺` reads two oracles off the base of the walk. The turn oracle `Or` is the oracle of the base
of the route on the expansion of `D⁺` with the table `tbl` and the rail `rail` (`routeOracleExt`), the leaves flagged by
the leaf program of the base: the typed oracle at the lifts of the turn coordinates at the offsets of the word nodes,
the typed terms of the oracle table above them. The input oracle `Ir` is the typed term of the table of the inputs
(`mixSel`) at the lifts of the inputs of the word nodes. The oracle table of the turn slots of the base holds `Or` at
every offset when the table entries off the leaves read one run, the leaves read their leaf lifts, and the turn slots
fit the word nodes (`plusTupOr_turns`); the table of the inputs holds `Ir` at every offset (`plusTupIr_inputs`); and
neither has a repeated reference: `PlusTupOr`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.UnitEquation
  SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)
  (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
  (rail : Letter → Bool)
  {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X R ex).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X R ex Gx, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram) (cOf : Ctx → CExpr (plusRD X R ex).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X R ex).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail
    tbl).letterOf x).val)

set_option quotPrecheck false
set_option hygiene false




/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X R ex
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐗" => datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail tbl
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X R ex Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X R ex Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X R ex Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X R ex) 𝐡𝐝₀ rail tbl)
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭)
    (plusTwist X R ex) ρ k) exprDecoP

variable
  (islP : Program (WEnvL 𝐓𝐛 (plusGl X R) (plusRD X R ex) 𝐇 𝐝 × (WFrame (LiftSt 𝐇 𝐑𝐓.Perms) (List (Tok 𝐑𝐓 × (𝐇 × 𝐇))) ×
      List (Tok 𝐑𝐓 × (𝐇 × 𝐇)))) (Fin (plusML X R ex).blocks → 𝐓𝐛.Entry)
    (prodBitEncoding (wenvLBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) 𝐇 𝐝)
      (prodBitEncoding (wgFrBits (liftStBits 𝐑𝐓 𝐇) (aToksBits 𝐑𝐓 𝐇)) (aToksBits 𝐑𝐓 𝐇)))
    (colBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)))
  (tabOP : Program (WEnvL 𝐓𝐛 (plusGl X R) (plusRD X R ex) 𝐇 𝐝 × WFrame (LiftSt 𝐇 𝐑𝐓.Perms) (List (Tok 𝐑𝐓 × (𝐇 × 𝐇))))
    (List (Tok 𝐑𝐓 × (𝐇 × 𝐇)))
    (prodBitEncoding (wenvLBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) (plusRD X R ex) 𝐇 𝐝)
      (wgFrBits (liftStBits 𝐑𝐓 𝐇) (aToksBits 𝐑𝐓 𝐇))) (aToksBits 𝐑𝐓 𝐇))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin (plusRD X R ex).signature.coupons → Bool)
  (stripL closeL localL leafL : ℕ → Bool)

section Open

attribute [local irreducible] plusCore plusTD

/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X R).names (routePerm X)
/-- The program of the typed letters. -/
local notation "𝐭𝐥𝐏" => routeTypedLetterProgram (routeKeyData X R).names (routePerm X)
/-- The leaf program of the tables. -/
local notation "𝐥𝐟𝐏" => routeLeafTDP (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)
/-- The carrying coupons of the typed datum. -/
local notation "𝐜𝐫" => plusCarriesT X R ex (plusCarries X R ex) (plusSmT X R ex)
/-- The leaves of the typed datum. -/
local notation "𝐥𝐟" => plusLeafTD X R ex 𝐓𝐛
/-- The fallback of the read cups. -/
local notation "𝐜𝐮𝐩𝐅" => plusCupFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex)
  (plusSmT X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ _ _ => none)
/-- The fallback of the read caps. -/
local notation "𝐜𝐚𝐩𝐅" => plusCapFbP X R ex (𝐓𝐛) (EvenProg.scalarLedgerOps Γ k) (plusCarriesT X R ex (plusCarries X R ex)
  (plusSmT X R ex)) (plusTD X R ex).lo ((plusTD X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (plusTD_capsForced X R ex)
  (fun _ _ _ => none)
/-- The fallback of the transports. -/
local notation "𝐭𝐫𝐅" => plusTrFbStrandP X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusStateTpS X R ex)
  (plusStateTpS_input X R ex) (plusStateTpS_output X R ex) (plusCouponOutS X R ex) 𝐜𝐫 𝐥𝐟
/-- The weight of the fallbacks. -/
local notation "𝐅𝐖" => plusFbStrandW X R ex 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusStateTpS X R ex)
  (plusStateTpS_input X R ex) (plusStateTpS_output X R ex) (plusCouponOutS X R ex) 𝐜𝐫 𝐥𝐟 (plusTD_capsForced X R ex)
/-- The base program of the walk at the programs of the values, twists, marks, oracle tables and leaf flags. -/
local notation "𝐁𝐏" => plusBaseP 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) 𝐜𝐨𝐝𝐞 (plusTrStrandP X R) 𝐥𝐟𝐏
  (routeLeafTDLK (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅 (plusClStrandP X R ex) 𝐭𝐫𝐅 𝐅𝐖 Ks
    KB 𝐓𝐋𝐔 𝐡𝐫 𝐗 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run (routeKeyData X R).names (routePerm X)
      (routeDatumAt X R) y l) (plusAct X R ex) slot0 loProgram cb exprDecoP vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP

/-- **The turn oracle of the walk of an entry of `D⁺` at a tuple**: the oracle of the base of the route on the
expansion with the table `tbl` and the rail `rail` (`routeOracleExt`), over the word program of the decorated program
of the input, at its expression, the listed oracle of `turnsProgram` with its member values given by `tvP`, the leaves
flagged by `leafFP`. -/
def plusTupOr (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X R ex) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X R ex) NB))))
    (tvP : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB) (x : Ctx) (ys : List (Fin 𝐝)) : ℕ → DecoSel 𝐑𝐓 𝐑𝐓.Perms :=
  routeOracleExt (plusCore X R ex) 𝐟 𝐜 rail tbl 𝐓𝐋𝐔 𝐡𝐫 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).2
    (turnsProgram.run (x, ys)) (fun k => (tvP.run (x, ys)).getD k 1) (fun l => leafFP.run l) (exprDecoP.run x).1

/-- **The input oracle of the walk of an entry of `D⁺` at a tuple**: the typed term (`mixSel`) of the listed inputs of
`insP` with their member values given by `ivProgram`, at the lifts of the inputs of the word nodes. -/
def plusTupIr (insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X R ex) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X R ex) NB))))
    (ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (x : Ctx) (ys : List (Fin 𝐝)) : ℕ → DecoSel 𝐑𝐓 𝐑𝐓.Perms :=
  mixSel 𝐓𝐋𝐔 𝐗.letterOf 𝐡𝐫 (exprDecoP.run x).2
    ((insP.run (x, ys)).map fun p => (p.1, p.2.map fun k => (ivProgram.run (x, ys)).getD k 1))
    (wordInOffsets 𝐓𝐋𝐔 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1) []

set_option maxHeartbeats 2000000 in
/-- **The premises of the data of an entry of `D⁺` at a tuple, beyond the oracles of the walk**: `PlusTupProg` at the
turn oracle `plusTupOr` and the input oracle `plusTupIr`, which the two oracle tables of the base hold at every offset
(`otAt_plusBaseP_routeOracle`, `otAt_plusBaseP_inputs`) and which have no repeated reference, when no leaf is a strip,
the entries of the table off the leaves read one run and the leaves read their leaf lifts, the decorated program of the
input has an expansion, the letters of the oracle table fit the word nodes, and every table node off the strips refers
to one letter. -/
def PlusTupOr (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ) (Ks KB : ℕ)
    (hKs : 1 ≤ Ks)
    (slot0 : (a : Fin (plusRD X R ex).letters) → Fin ((plusRD X R ex).readerCount a)) (loProgram : _) (hlo : _) (vzP : _)
    (kappaP : _) (marksProgram : _)
    (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X R ex) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X R ex) NB))))
    (insP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X R ex) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X R ex) NB))))
    (tvP ivProgram : Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (permsBits (R := 𝐑𝐓))))
    (leafFP : Program ℕ Bool NB BB)
    (vals₀ : ℕ → (plusRD X R ex).Perms) (hexpP0 : _) (x : Ctx) (ys : List (Fin 𝐝))
    (Qn Qb Qo : CExpr (plusRD X R ex).signature → List (Fin 𝐝) → ℕ → 𝐇 → Prop) (hy : _)
    (isIslandC : CExpr (plusRD X R ex).signature → Bool) (hHO : _)
    (tableP : _) (Qr : _) (KP : ℕ) (LH : _) (SH : _) (PH : _) (HPA : _) (hinPP : _) (houtPP : _) (hK : _)
    (hdisj : _) (htop : _) (hcf : _) (hbrP : _) (hisl : _) (TL : _)
    (hout : _) (hC0 : _) (hLWout : _) (hLWtab : _) (hLWstrip : _)
    (hleafS : ∀ l, leafFP.run l = true → stripL l = false)
    (htab : ∀ l u v e, tbl l u v = some e → (leafFP.run l = false → ReadsInRunAt 𝐓𝐋𝐔 e) ∧
      (leafFP.run l = true → ∃ Z, LeafReads 𝐓𝐋𝐔 𝐗.letterOf e Z))
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (eraseDecorated (exprDecoP.run x).2) (exprDecoP.run x).1 = some (E, ps))
    (hlet : _) (hone : _)
    (hislLeaf : _) (hrtP : _) (hislP : _) (hCw : _) (hew : _) (hbank : _) (hCwB : _) (ho : _) (hQn : _)
    (hQo : _) (hlay : _) (hntT : _) (stripLP : _) (stripOP : _) (kfOP : _) (hstripLP : _) (htabP : _) (hstripOT : _)
    (hkfOT : _) :=
  PlusTupProg X R ex tbl rail Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokProgram carriesC
    stripL closeL localL leafL s₀ KT Cw ew Ks KB hKs slot0 loProgram hlo vzP kappaP marksProgram turnsProgram insP tvP ivProgram leafFP vals₀
    hexpP0 x ys (plusTupOr X R ex tbl rail cb exprDecoP turnsProgram tvP leafFP x ys)
    (plusTupIr X R ex tbl rail cb exprDecoP insP ivProgram x ys) Qn Qb Qo hy isIslandC hHO tableP Qr KP LH SH PH HPA hinPP
    houtPP hK hdisj htop hcf hbrP hisl TL hout hC0 hLWout hLWtab hLWstrip
    (fun off => otAt_plusBaseP_inputs X R ex rail tbl 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) 𝐇 𝐜𝐨𝐝𝐞
      (plusTrStrandP X R) 𝐥𝐟𝐏 (routeLeafTDLK (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅
      (plusClStrandP X R ex) 𝐭𝐫𝐅 𝐅𝐖 Ks KB 𝐓𝐋𝐔 𝐡𝐫 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run
        (routeKeyData X R).names (routePerm X) (routeDatumAt X R) y l) (plusAct X R ex) slot0 loProgram cb exprDecoP vzP
      kappaP marksProgram turnsProgram insP tvP ivProgram leafFP (x, ys) off)
    (fun off => noDupRef_routeOracleExt _ _ _ _ _ _ _ _ _ _ _ _ _ off)
    hislLeaf hrtP hislP hCw hew
    (fun off => otAt_plusBaseP_routeOracle X R ex rail tbl 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X R) 𝐇 𝐜𝐨𝐝𝐞
      (plusTrStrandP X R) 𝐥𝐟𝐏 (routeLeafTDLK (𝐓𝐛) (plusWL X R ex) (EvenProg.scalarLedgerOps Γ k)) 𝐜𝐮𝐩𝐅 𝐜𝐚𝐩𝐅
      (plusClStrandP X R ex) 𝐭𝐫𝐅 𝐅𝐖 Ks KB 𝐓𝐋𝐔 𝐡𝐫 letterP letter_run 𝐭𝐥 𝐭𝐥𝐏 (fun y l => routeTypedLetterProgram_run
        (routeKeyData X R).names (routePerm X) (routeDatumAt X R) y l) (plusAct X R ex) slot0 loProgram cb exprDecoP vzP
      kappaP marksProgram turnsProgram insP tvP ivProgram leafFP stripL hleafS (plusWord_hmate X R ex) htab (x, ys) hE hlet hone off)
    hbank hCwB ho hQn hQo hlay hntT stripLP stripOP kfOP hstripLP htabP hstripOT hkfOT

end Open

end SymPlGH.Paper.Section14Record
