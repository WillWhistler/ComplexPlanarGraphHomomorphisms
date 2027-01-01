module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupPrograms
public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafBaseP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValueListP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivMarksKappaP

/-!
# The value programs of the data of an entry of `D⁺` at a tuple (Section 14.10, Lemma 14.47; Lemma 14.37)

From a program printing the values read by the oracle of the private expression (`Record.privValues`, by
`valListP_privValues`), the data of an entry at a tuple read: the permutation parts of the values of the base of leaves
at that list as the values of the decorations (`privTupVzP`, `leftValsP`), the same after the first `M` addresses as the
members of the oracle table (`privTupTvP`, `leftValsShiftP`), the first marked lifts of the typing table at the twists
of those values (`privTupKappaP`, `kappaTwP` at `rightValsP`), the start marks of the variables (`privTupMarksP`,
`privMarksP`), and the unit values of the untyped reading (`privTupVals₀`, read through the typed values only).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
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
  (B : KitBlocks X) (V : KitBanks B)
  {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X (routeTyping X) (kitExtra X B V)).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X B V) Gx,
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram)
  (cOf : Ctx → CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
    ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)).letterOf x).val)

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X B V
/-- The core kinds of the island labels of the route. -/
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel




/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐱)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐱)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐗" => datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X B V)
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X 𝐑 𝐱 Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X 𝐑 𝐱 Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X 𝐑 𝐱 Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X) (plusIslandTableI X B V))
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭)
    (plusTwist X 𝐑 𝐱) ρ k) exprDecoP


/-- The values of the base of leaves. -/
local notation "𝐕𝐕" => (𝐑𝐓).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul] 𝐇

/-- **The values of the decorations at a tuple**: the permutation parts of the values of the base of leaves at the
printed list of values. -/
def privTupVzP (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕))) :
    Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))) :=
  leftValsP (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul LvP

theorem privTupVzP_getD (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (listBitEncoding (valB 𝐕𝐕)))
    (z : Ctx × List (Fin 𝐝)) (h : ℕ) :
    ((privTupVzP X B V cb LvP).run z).getD h 1 =
      (pairValue (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (leafBase (LvP.run z).length)
        (leafOfList (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (LvP.run z)) h).left :=
  leftValsP_getD _ _ LvP z h

/-- **The member values of the oracle table at a tuple**: the permutation parts of the values after the first `M`
addresses. -/
def privTupTvP (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (MP : Program (Ctx × List (Fin 𝐝)) ℕ (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) NB) :
    Program (Ctx × List (Fin 𝐝)) (List 𝐑𝐓.Perms) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (EvenProg.permsBits (R := 𝐑𝐓))) :=
  leftValsShiftP (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul LvP MP

theorem privTupTvP_getD (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (listBitEncoding (valB 𝐕𝐕)))
    (MP : Program (Ctx × List (Fin 𝐝)) ℕ (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) NB)
    (z : Ctx × List (Fin 𝐝)) (off : ℕ) :
    ((privTupTvP X B V cb LvP MP).run z).getD off 1 =
      (pairValue (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (leafBase (LvP.run z).length)
        (leafOfList (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (LvP.run z)) (off + MP.run z)).left :=
  leftValsShiftP_getD _ _ LvP MP z off

/-- **The twists of the values of the base of leaves at a tuple.** -/
def privTupTwP (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕))) :
    Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)) :=
  rightValsP (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul LvP

theorem privTupTwP_getD (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (listBitEncoding (valB 𝐕𝐕)))
    (z : Ctx × List (Fin 𝐝)) (h : ℕ) :
    ((privTupTwP X B V cb LvP).run z).getD h 1 =
      (pairValue (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (leafBase (LvP.run z).length)
        (leafOfList (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul (LvP.run z)) h).right :=
  rightValsP_getD _ _ LvP z h

/-- **The start marks of the variables at a tuple**, from the tokens of the expression. -/
def privTupMarksP (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding ctokenBits)) :
    Program (Ctx × List (Fin 𝐝)) (List ((ℕ × ℕ) × ℕ)) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)) :=
  privMarksP tokP

theorem privTupMarksP_run (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (listBitEncoding ctokenBits))
    (c : CExpr (plusRD X 𝐑 𝐱).signature) (z : Ctx × List (Fin 𝐝)) (htok : tokP.run z = c.tokens) :
    (privTupMarksP X B V cb tokP).run z = varMarks (nVars c) :=
  privMarksP_run tokP c z htok

/-- **The twists of the decorations at a tuple**: the first marked lifts of the typing table at the start readers of
the marks and the twists of the values of the base of leaves. -/
def privTupKappaP (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (valB 𝐕𝐕)))
    (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding ctokenBits))
    (wsP : Program (Ctx × List (Fin 𝐝)) WordProgram (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding wordNodeBits))
    (pdP : Program (Ctx × List (Fin 𝐝)) DecoProgram (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      decoProgramBits) :
    Program (Ctx × List (Fin 𝐝)) (List 𝐇) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (liftBits 𝐇)) :=
  kappaTwP 𝐓𝐋𝐔 𝐗 letterP letter_run tokP wsP (privTupTwP X B V cb LvP) pdP (privTupMarksP X B V cb tokP)

theorem privTupKappaP_getD (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕)
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (listBitEncoding (valB 𝐕𝐕)))
    (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken) (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding ctokenBits))
    (wsP : Program (Ctx × List (Fin 𝐝)) WordProgram (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding wordNodeBits))
    (pdP : Program (Ctx × List (Fin 𝐝)) DecoProgram (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      decoProgramBits)
    (c : CExpr (plusRD X 𝐑 𝐱).signature) (mk : StartMarks) (z : Ctx × List (Fin 𝐝)) (htok : tokP.run z = c.tokens)
    (hmk : varMarks (nVars c) = mk.1) (i : ℕ) :
    ((privTupKappaP X B V cb letterP letter_run LvP tokP wsP pdP).run z).getD i 1 =
      (kappaList (typesTab 𝐓𝐋𝐔 𝐗 (routeStart 𝐓𝐋𝐔 𝐗 (wsP.run z) c mk (labelDefault 𝐗 (pdP.run z)))
        (fun h => ((privTupTwP X B V cb LvP).run z).getD h 1) (pdP.run z))).getD i 1 :=
  kappaTwP_getD 𝐓𝐋𝐔 𝐗 letterP letter_run tokP wsP _ pdP _ c mk z htok
    ((privTupMarksP_run X B V cb tokP c z htok).trans hmk) i

/-- **The values of the untyped reading of the marks**: the unit, the decorations being read through the typed
values. -/
def privTupVals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms := fun _ => 1

end SymPlGH.Paper.Section14Record
