module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesChains
public import SymPlGH.Paper.Section14RecordPlusEntryTupleOracles

/-!
# The turn tuple of the turn oracle of a tuple at the values of the decorations (Section 14.10, Lemma 14.47;
Lemma 14.37)

The turn oracle of the walk of an entry of `D⁺` at a tuple (`plusTupOr`), read at the typed decorated program of the
input with the values of the decorations, the twists and the start marks printed from a list of values and the tokens of
the expression (`privTupVzP`, `privTupTvP`, `privTupKappaP`, `privTupMarksP`), reads a turn tuple at the values of the
products of the members and the decorations of its slots, at the variables of the labels of its data, every reference
slot accepted (`plusTupOr_turnValuesAt`): `turnValuesAt_routeOracleExt_slots` at the values of the base of leaves of the
printed list (`leafBase`, `leafOfList`), when the tuple is in range at the variables of the labels, there is one datum
per turn coordinate, and every reference datum is labelled by a variable and typed at its start.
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

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

variable {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (Pd : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms) (isLeaf : ℕ → Bool)
  (c : CExpr (C.datum f conj).signature)

/-- **The oracle of the base of the route that fits an expression over a word program has one datum per turn
coordinate of that program**, its members shifted by `M`: the turn data of the shifted table at the lifts of the
turn coordinates are `nTurns` many. -/
theorem length_turnDataL_shift_of_fits {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (tl : Letter → G → Letter)
    (D : DecoReading RT) (ws' : WordProgram)
    (Q : CExpr (C.datum f conj).signature → (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd) D).Sel → Prop) (M : ℕ)
    (hfit : OracleFits (turnCoords (𝒳) (𝒸) ws') (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd) D)
      (routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns val isLeaf c) Q c 0) :
    (turnDataL TL (𝒳).letterOf tl hreaders₀ (renameMembers (· + M) turns)
      (routeSlotLifts C f conj rail table TL ws c) Pd c 0).length = nTurns (𝒳) ws' (𝒸) c := by
  have hfit' := oracleFits_congr c 0 (fun k _ hk => routeOracleExt_of_lt C f conj rail table TL hreaders₀ ws Pd turns
    val isLeaf c (by omega)) hfit
  have hv : tableOracle turns val = tableOracle (renameMembers (· + M) turns) (fun k => val (k - M)) := by
    rw [← tableOracle_renameMembers]
    congr 1
    funext k
    simp
  rw [hv] at hfit'
  exact length_turnDataL_of_fits hr hreaders₀ Pd D _ _ _ (𝒳) ws' _ Q c hfit'

end Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)
  {Ctx : Type} (cb : BitEncoding Ctx)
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
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐱)
/-- The expansion of the route with the island table. -/
local notation "𝒳" => (plusCore X 𝐑 𝐱).routeExpansion 𝐟 𝐜 (routeRail X) (plusIslandTableI X B V)
/-- The typed letters. -/
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X 𝐑).names (routePerm X)
/-- The twists of the slots. -/
local notation "𝐡𝛕" => plusSlotTwist X 𝐑 𝐱
/-- The values of the base of leaves. -/
local notation "𝐕𝐕" => (𝐑𝐓).Perms ⋊[actHom (plusSlotTwist X 𝐑 𝐱).act (plusSlotTwist X 𝐑 𝐱).mul] 𝐇
/-- The pairs of the input and a tuple. -/
local notation "𝐂𝐘" => prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))

/-- **A typed letter of the expansion has the sort of the typed letter of its dual.** -/
theorem plusTD_sort_dualLetter (y : Letter) :
    (𝐑𝐓).letterSort ((plusTD X 𝐑 𝐱).lo (dualLetter y)) = (𝐑𝐓).letterSort ((plusTD X 𝐑 𝐱).lo y) := by
  rw [(plusTD X 𝐑 𝐱).lo_dual]
  exact ((plusTD X 𝐑 𝐱).letterSort_dual _).symm

set_option maxHeartbeats 4000000 in
/-- **The turn tuple of the turn oracle of a tuple is at the values of the decorations** (Lemma 14.47): at an input printing the expression `c` with the decorated program `Pd`, the turn oracle of the
tuple `ys` (`plusTupOr`) over the oracle table `turns` with the member values `privTupTvP` after `M` addresses, read at
the typed decorated program with the values of the decorations `privTupVzP`, the twists `privTupKappaP` and the marks
`privTupMarksP` printed from the list of values `Lv` and the tokens of `c`, reads a turn tuple at the values `turnValue`
of the base of leaves of `Lv`, at the variables of the labels of its data and the kinds of the closed expansion of `c`,
with every reference slot accepted, when the tuple is in range at the variables of the labels, there is one datum per
turn coordinate, and every reference datum is labelled `(v, 0)` by a variable `v` of `c` and typed at its start by the
values of the base of leaves. -/
theorem plusTupOr_turnValuesAt
    (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) 𝐂𝐘 (listBitEncoding (valB 𝐕𝐕)))
    (MP : Program (Ctx × List (Fin 𝐝)) ℕ 𝐂𝐘 NB)
    (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken) 𝐂𝐘 (listBitEncoding ctokenBits))
    (wsP : Program (Ctx × List (Fin 𝐝)) WordProgram 𝐂𝐘 (listBitEncoding wordNodeBits))
    (pdP : Program (Ctx × List (Fin 𝐝)) DecoProgram 𝐂𝐘 decoProgramBits)
    (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ)) 𝐂𝐘
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (leafFP : Program ℕ Bool NB BB)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝))
    {c : CExpr (plusRD X 𝐑 𝐱).signature} {Pd : DecoProgram} (hrun : exprDecoP.run x = (c, Pd))
    {turns : List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ)} (hturns : turnsProgram.run (x, ys) = turns)
    {Lv : List 𝐕𝐕} (hLv : LvP.run (x, ys) = Lv) {M : ℕ} (hM : MP.run (x, ys) = M)
    (htok : tokP.run (x, ys) = c.tokens) (hws : wsP.run (x, ys) = eraseDecorated Pd)
    (hpd : pdP.run (x, ys) = Pd)
    {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (𝒳) (eraseDecorated Pd) c = some (⟨[], [], E⟩, ps)) (wc : List ℕ)
    (hrange : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫)
        (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0)[m]? = some (.inl dl) → RangeAt c ys dl.2.2.1.1)
    (hlen : (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫) (renameMembers (· + M) turns)
      (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
      Pd c 0).length = wc.length)
    (hslot : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫)
        (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0)[m]? = some (.inl dl) →
      dl.2.2.1.2 = 0 ∧ (∃ x₀, (x₀, dl.2.2.1.1) ∈ varLetters c 0 0) ∧
        SlotSort (𝐓𝐋𝐔) (plusTD X 𝐑 𝐱).lo (𝐡𝛕)
          (routeStart (𝐓𝐋𝐔) (𝒳) (eraseDecorated Pd) c (varMarks (nVars c), []) (labelDefault (𝒳) Pd))
          (pairValue (𝐡𝛕).act (𝐡𝛕).mul (leafBase Lv.length) (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv)) Pd dl) :
    TurnValuesAt (TurnRefOK (fun _ => true) (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫) (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0)) (fun j => ((𝐓𝐋𝐔).liftKinds 1 E).getD j .unit) wc ps
      (svOf (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫) (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0))
      (turnValue 𝐇 (plusTau X 𝐑 𝐱) (leafBase Lv.length) Pd (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫)
        (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0) (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv))
      (turnLit (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫) (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0)) ys
      (oracleTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a)
        (decoAlg (typedDecoProgram (𝐓𝐋𝐔) (plusLo X 𝐑 𝐱) (𝐭𝐥) (exprDecoP.run x).2)
          (tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 ((privTupMarksP X B V cb tokP).run (x, ys)) ys vals₀)
            (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱)
            (fun h => ((privTupVzP X B V cb LvP).run (x, ys)).getD h 1) (exprDecoP.run x).2 (plusAct X 𝐑 𝐱)
            (fun i => ((privTupKappaP X B V cb letterP letter_run LvP tokP wsP pdP).run (x, ys)).getD i 1)))
        (plusTupOr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP turnsProgram (privTupTvP X B V cb LvP MP)
          leafFP x ys) c 0) := by
  have hmk : varMarks (nVars c) = ((varMarks (nVars c), []) : StartMarks).1 := rfl
  have hmarks : (privTupMarksP X B V cb tokP).run (x, ys) = varMarks (nVars c) :=
    privTupMarksP_run X B V cb tokP c (x, ys) htok
  have hvz : (fun h => ((privTupVzP X B V cb LvP).run (x, ys)).getD h 1) =
      fun h => (pairValue (𝐡𝛕).act (𝐡𝛕).mul (leafBase Lv.length) (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv) h).left := by
    funext h
    rw [privTupVzP_getD, hLv]
  have htv : (fun k => ((privTupTvP X B V cb LvP MP).run (x, ys)).getD k 1) =
      fun k => (pairValue (𝐡𝛕).act (𝐡𝛕).mul (leafBase Lv.length) (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv) (k + M)).left := by
    funext k
    rw [privTupTvP_getD, hLv, hM]
  have htw : (fun h => ((privTupTwP X B V cb LvP).run (x, ys)).getD h 1) =
      fun h => (pairValue (𝐡𝛕).act (𝐡𝛕).mul (leafBase Lv.length) (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv) h).right := by
    funext h
    rw [privTupTwP_getD, hLv]
  have hκ : (fun i => ((privTupKappaP X B V cb letterP letter_run LvP tokP wsP pdP).run (x, ys)).getD i 1) =
      fun i => (kappaList (typesTab (𝐓𝐋𝐔) (𝒳)
        (routeStart (𝐓𝐋𝐔) (𝒳) (eraseDecorated Pd) c (varMarks (nVars c), []) (labelDefault (𝒳) Pd))
        (fun h => (pairValue (𝐡𝛕).act (𝐡𝛕).mul (leafBase Lv.length) (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv) h).right)
        Pd)).getD i 1 := by
    funext i
    rw [privTupKappaP_getD X B V cb letterP letter_run LvP tokP wsP pdP c (varMarks (nVars c), []) (x, ys) htok rfl i,
      hws, hpd, htw]
    rfl
  unfold plusTupOr
  rw [hmarks, hvz, htv, hκ, hturns, hrun]
  exact turnValuesAt_routeOracleExt_slots (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔)
    (𝐡𝐫) (eraseDecorated Pd) Pd turns (fun l => leafFP.run l) c (𝐡𝛕) (fun a => readerCount_le_textLabelCount 𝐑𝐓 a)
    (plusRD_readerCount_pos X 𝐑 𝐱) (plusWord_hlo X 𝐑 𝐱) (plusWord_hdual X 𝐑 𝐱) (plusTD_sort_dualLetter X B V)
    (plusWord_hmate X 𝐑 𝐱) slot0 vals₀ (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱) (leafBase Lv.length)
    rfl (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv) M (varMarks (nVars c), []) rfl hE wc ys hrange hlen hslot

set_option maxHeartbeats 4000000 in
/-- **The turn tuple of the turn oracle of a tuple is at the values of the decorations, from the chains of its
slots** (Lemma 14.47): `plusTupOr_turnValuesAt` when the word program of the decorated
program extends a program `ws'` holding the ports of `c`, and at every reference slot the label is `(v, 0)` for a
variable `v` of `c` and a bijection following the value of the slot (`turnValue`) carries a typed letter of the leaf
of the reader of `v` over `ws'` to a typed letter of the sort of the letter of the slot (`slotChain_of_follows`,
`slotSort_of_slotChain`, the start readers over `ws'` being those over the longer program, `routeStart_append`). -/
theorem plusTupOr_turnValuesAt_follows
    (LvP : Program (Ctx × List (Fin 𝐝)) (List 𝐕𝐕) 𝐂𝐘 (listBitEncoding (valB 𝐕𝐕)))
    (MP : Program (Ctx × List (Fin 𝐝)) ℕ 𝐂𝐘 NB)
    (tokP : Program (Ctx × List (Fin 𝐝)) (List CToken) 𝐂𝐘 (listBitEncoding ctokenBits))
    (wsP : Program (Ctx × List (Fin 𝐝)) WordProgram 𝐂𝐘 (listBitEncoding wordNodeBits))
    (pdP : Program (Ctx × List (Fin 𝐝)) DecoProgram 𝐂𝐘 decoProgramBits)
    (turnsProgram : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ)) 𝐂𝐘
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (leafFP : Program ℕ Bool NB BB)
    (slot0 : (a : Fin (plusRD X 𝐑 𝐱).letters) → Fin ((plusRD X 𝐑 𝐱).readerCount a))
    (vals₀ : ℕ → (plusRD X 𝐑 𝐱).Perms) (x : Ctx) (ys : List (Fin 𝐝))
    {c : CExpr (plusRD X 𝐑 𝐱).signature} {Pd : DecoProgram} (hrun : exprDecoP.run x = (c, Pd))
    {turns : List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ)} (hturns : turnsProgram.run (x, ys) = turns)
    {Lv : List 𝐕𝐕} (hLv : LvP.run (x, ys) = Lv) {M : ℕ} (hM : MP.run (x, ys) = M)
    (htok : tokP.run (x, ys) = c.tokens) (hws : wsP.run (x, ys) = eraseDecorated Pd)
    (hpd : pdP.run (x, ys) = Pd)
    {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    {ws' more : WordProgram} (hwsm : eraseDecorated Pd = ws' ++ more) (hc : c.PortsBelow ws'.length)
    (hE : CExpr.expandVars (𝒳) ws' c = some (⟨[], [], E⟩, ps)) (wc : List ℕ)
    (hrange : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫)
        (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0)[m]? = some (.inl dl) → RangeAt c ys dl.2.2.1.1)
    (hlen : (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫) (renameMembers (· + M) turns)
      (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
      Pd c 0).length = wc.length)
    (hfol : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫)
        (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0)[m]? = some (.inl dl) →
      dl.2.2.1.2 = 0 ∧ ∃ (x₀ : ℕ × ℕ) (a a' : Fin (𝐑𝐓).letters) (φ : Equiv.Perm ℕ),
        (x₀, dl.2.2.1.1) ∈ varLetters c 0 0 ∧
        LeafEntry (𝐓𝐋𝐔) (EvenProg.inPC (𝐓𝐋𝐔) (𝒳) ws') (EvenProg.outPC (𝐓𝐋𝐔) (𝒳) ws') (𝒳) ws' 1 c 0 x₀ a ∧
        Follows φ (turnValue 𝐇 (plusTau X 𝐑 𝐱) (leafBase Lv.length) Pd (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫)
          (renameMembers (· + M) turns)
          (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd)
            c) Pd c 0) (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv) m) a a' ∧
        (𝐑𝐓).letterSort a' = (𝐑𝐓).letterSort ((plusTD X 𝐑 𝐱).lo dl.2.1)) :
    TurnValuesAt (TurnRefOK (fun _ => true) (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫) (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0)) (fun j => ((𝐓𝐋𝐔).liftKinds 1 E).getD j .unit) wc ps
      (svOf (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫) (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0))
      (turnValue 𝐇 (plusTau X 𝐑 𝐱) (leafBase Lv.length) Pd (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫)
        (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0) (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv))
      (turnLit (turnDataL (𝐓𝐋𝐔) (𝒳).letterOf (𝐭𝐥) (𝐡𝐫) (renameMembers (· + M) turns)
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (eraseDecorated Pd) c)
        Pd c 0)) ys
      (oracleTurns (fun a => readerCount_le_textLabelCount 𝐑𝐓 a)
        (decoAlg (typedDecoProgram (𝐓𝐋𝐔) (plusLo X 𝐑 𝐱) (𝐭𝐥) (exprDecoP.run x).2)
          (tdReading (marksReading (plusLo X 𝐑 𝐱) slot0 ((privTupMarksP X B V cb tokP).run (x, ys)) ys vals₀)
            (plusTD X 𝐑 𝐱).lo (routeUntyped X 𝐑) (plusUntyped_readerCountT X 𝐑 𝐱)
            (fun h => ((privTupVzP X B V cb LvP).run (x, ys)).getD h 1) (exprDecoP.run x).2 (plusAct X 𝐑 𝐱)
            (fun i => ((privTupKappaP X B V cb letterP letter_run LvP tokP wsP pdP).run (x, ys)).getD i 1)))
        (plusTupOr X 𝐑 𝐱 (plusIslandTableI X B V) (routeRail X) cb exprDecoP turnsProgram (privTupTvP X B V cb LvP MP)
          leafFP x ys) c 0) := by
  have hE' : CExpr.expandVars (𝒳) (eraseDecorated Pd) c = some (⟨[], [], E⟩, ps) := by
    rw [hwsm, expandVars_append (𝒳) ws' more c hc]; exact hE
  refine plusTupOr_turnValuesAt X B V cb exprDecoP letterP letter_run LvP MP tokP wsP pdP turnsProgram leafFP slot0 vals₀ x ys
    hrun hturns hLv hM htok hws hpd hE' wc hrange hlen fun m dl hm => ?_
  obtain ⟨h0, hch⟩ := hfol m dl hm
  have hsc := slotChain_of_follows (hτ := 𝐡𝛕) (leafBase Lv.length) rfl (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv) _ hm hch
  obtain ⟨x₀, -, -, -, hv, -, -, -⟩ := hsc
  refine ⟨h0, ⟨x₀, hv⟩, ?_⟩
  have hs := slotSort_of_slotChain (plusRD_readerCount_pos X 𝐑 𝐱) hE (varMarks (nVars c), []) rfl
    (labelDefault (𝒳) Pd) h0
    (slotChain_of_follows (hτ := 𝐡𝛕) (leafBase Lv.length) rfl (leafOfList (𝐡𝛕).act (𝐡𝛕).mul Lv) _ hm hch)
  rw [hwsm, routeStart_append (𝐓𝐋𝐔) (𝒳) more c hc]
  exact hs

end SymPlGH.Paper.Section14Record
