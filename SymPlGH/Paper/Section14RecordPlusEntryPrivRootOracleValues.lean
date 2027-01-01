module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootTurnValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowReached
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleHyps

/-!
# The turn tuple of the oracle of a private entry at the values of the group words (Section 14.10,
Lemma 14.47; Lemma 14.37)

The oracle of the base of the route (`routeOracleExt`) whose members and decorations take the values of the group words
at the leaves of the tuple at the lifts (`pairValue` at `liftLeaf`), with the twists of the typing table
(`routeKappaL`), reads a turn tuple at the values of the products of the members and the decorations of its slots
(`turnsAtValues_routeOracleExt`, from `turnsAtValues_route`). The oracle table of the evaluation expression
(`privTurns`) has no explicit letter (`noLitSel_privTurnAt`), so no turn slot is explicit (`turnLit_privTurns_plain`). At the
kit the turn tuple of that oracle is then the flow of a family of chains with share steps whose starts are read
unsummed (`privRoot_hO_values`): the hypothesis `ht` of `privRoot_hO` holds at the oracle, with every reference slot
accepted.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The oracle of the route at the values of the group words -/

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

variable {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (Pd : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (isLeaf : ℕ → Bool)
  (c : CExpr (C.datum f conj).signature)
  {loT : Letter → Fin RT.letters} {A : G → Matrix RT.Reg RT.Reg L.K}
  {act : G → RT.Perms → RT.Perms} {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist TL A act (C.datum f conj).readerCount hreaders₀ τ)

/-- **The turn tuple of the oracle of the base of the route at the values of the group words at the leaves of the
tuple is at the values of the products of the members and the decorations of its slots** (Lemma 14.47): `turnsAtValues_route` for `routeOracleExt`, the members and the decorations taking the values of the
group words `words` at the leaves of the tuple `y` at the lifts, the decorations typed by the twists of the typing
table. -/
theorem turnsAtValues_routeOracleExt [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (hpos : ∀ a, 0 < (C.datum f conj).readerCount a) {tl : Letter → G → Letter}
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((𝒳).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading (C.datum f conj))
    (untyped : Fin RT.letters → Fin (C.datum f conj).letters)
    (hcount : ∀ a, (C.datum f conj).readerCount (untyped a) = RT.readerCount a)
    (code : RT.Perms ↪ Fin d) (mk : StartMarks) (words : List GroupWordNode) (hbase : words[0]? = some .one)
    (htyped : TypedRefsL TL (𝒳).letterOf (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd))
      (routeWordTw TL (𝒳) ws c words) Pd turns (routeSlotLifts C f conj rail table TL ws c) c)
    (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (y : List (Fin d))
    (hlen : (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd (turnCoords (𝒳) (𝒸) ws)).length = wc.length)
    (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd (turnCoords (𝒳) (𝒸) ws))[m]? =
        some (.inl dl) → refOff dl = true →
      kind (ps.getD (turnStartVar mk.1 (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd
          (turnCoords (𝒳) (𝒸) ws)) m) 0) =
          .reader (TL.lo (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd) dl.2.2.1).1
            (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd) dl.2.2.1).2) ∧
        (y[turnStartVar mk.1 (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd (turnCoords (𝒳) (𝒸) ws)) m]?).map
          Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val)
    {vz val : ℕ → RT.Perms} {κ : ℕ → G}
    (hvz : vz = fun h => (pairValue hτ.act hτ.mul words (liftLeaf TL code (EvenProg.outPC TL (𝒳) ws) c y) h).left)
    (hκ : κ = routeKappaL TL (𝒳) ws c mk words Pd)
    (hval : val = fun m => (pairValue hτ.act hτ.mul words (liftLeaf TL code (EvenProg.outPC TL (𝒳) ws) c y) m).left) :
    TurnValuesAt (TurnRefOK refOff (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd (turnCoords (𝒳) (𝒸) ws))) kind wc
      ps (turnStartVar mk.1 (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd (turnCoords (𝒳) (𝒸) ws)))
      (turnValue G τ words Pd (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd (turnCoords (𝒳) (𝒸) ws))
        (liftLeaf TL code (EvenProg.outPC TL (𝒳) ws) c y))
      (turnLit (routeTurnData TL tl (𝒳) ws hreaders₀ c turns Pd (turnCoords (𝒳) (𝒸) ws))) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd)
          (tdReading D₀ loT untyped hcount vz Pd act κ))
        (routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns val isLeaf c) c 0) := by
  subst hvz hκ hval
  rw [oracleTurns_routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns isLeaf c hr]
  exact turnsAtValues_route hτ (𝒳) ws hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount code c mk words turns Pd
    (turnCoords (𝒳) (𝒸) ws) hbase htyped kind wc ps y hlen refOff hstart

/-- **As `turnsAtValues_routeOracleExt`, the members of the oracle table shifted by `M` past the decorations**: the oracle
reads the table `turns` at the member values `val`, the value of the member `m` being the value of the group words at
`m + M` (`tableOracle_renameMembers`); the turn data and the typing are those of the shifted table
`renameMembers (· + M) turns`. -/
theorem turnsAtValues_routeOracleExt_shift [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
    (hpos : ∀ a, 0 < (C.datum f conj).readerCount a) {tl : Letter → G → Letter}
    (hlo : ∀ x l, loT (tl x l) = TL.lo l ((𝒳).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading (C.datum f conj))
    (untyped : Fin RT.letters → Fin (C.datum f conj).letters)
    (hcount : ∀ a, (C.datum f conj).readerCount (untyped a) = RT.readerCount a)
    (code : RT.Perms ↪ Fin d) (M : ℕ) (mk : StartMarks) (words : List GroupWordNode) (hbase : words[0]? = some .one)
    (htyped : TypedRefsL TL (𝒳).letterOf (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd))
      (routeWordTw TL (𝒳) ws c words) Pd (renameMembers (· + M) turns) (routeSlotLifts C f conj rail table TL ws c) c)
    (kind : ℕ → LabShape RT.letters) (wc ps : List ℕ) (y : List (Fin d))
    (hlen : (routeTurnData TL tl (𝒳) ws hreaders₀ c (renameMembers (· + M) turns) Pd (turnCoords (𝒳) (𝒸) ws)).length = wc.length)
    (refOff : ℕ × DecoLetter → Bool)
    (hstart : ∀ m dl, (routeTurnData TL tl (𝒳) ws hreaders₀ c (renameMembers (· + M) turns) Pd (turnCoords (𝒳) (𝒸) ws))[m]? =
        some (.inl dl) → refOff dl = true →
      kind (ps.getD (turnStartVar mk.1 (routeTurnData TL tl (𝒳) ws hreaders₀ c (renameMembers (· + M) turns) Pd
          (turnCoords (𝒳) (𝒸) ws)) m) 0) =
          .reader (TL.lo (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd) dl.2.2.1).1
            (routeStart TL (𝒳) ws c mk (labelDefault (𝒳) Pd) dl.2.2.1).2) ∧
        (y[turnStartVar mk.1 (routeTurnData TL tl (𝒳) ws hreaders₀ c (renameMembers (· + M) turns) Pd (turnCoords (𝒳) (𝒸) ws)) m]?).map
          Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val)
    {vz val : ℕ → RT.Perms} {κ : ℕ → G}
    (hvz : vz = fun h => (pairValue hτ.act hτ.mul words (liftLeaf TL code (EvenProg.outPC TL (𝒳) ws) c y) h).left)
    (hκ : κ = routeKappaL TL (𝒳) ws c mk words Pd)
    (hval : val = fun m => (pairValue hτ.act hτ.mul words (liftLeaf TL code (EvenProg.outPC TL (𝒳) ws) c y)
      (m + M)).left) :
    TurnValuesAt (TurnRefOK refOff (routeTurnData TL tl (𝒳) ws hreaders₀ c (renameMembers (· + M) turns) Pd (turnCoords (𝒳) (𝒸) ws))) kind wc
      ps (turnStartVar mk.1 (routeTurnData TL tl (𝒳) ws hreaders₀ c (renameMembers (· + M) turns) Pd (turnCoords (𝒳) (𝒸) ws)))
      (turnValue G τ words Pd (routeTurnData TL tl (𝒳) ws hreaders₀ c (renameMembers (· + M) turns) Pd (turnCoords (𝒳) (𝒸) ws))
        (liftLeaf TL code (EvenProg.outPC TL (𝒳) ws) c y))
      (turnLit (routeTurnData TL tl (𝒳) ws hreaders₀ c (renameMembers (· + M) turns) Pd (turnCoords (𝒳) (𝒸) ws))) y
      (oracleTurns hr (decoAlg (typedDecoProgram TL (𝒳).letterOf tl Pd)
          (tdReading D₀ loT untyped hcount vz Pd act κ))
        (routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns val isLeaf c) c 0) := by
  subst hvz hκ hval
  rw [oracleTurns_routeOracleExt C f conj rail table TL hreaders₀ ws Pd turns isLeaf c hr]
  have hv : (fun m => (pairValue hτ.act hτ.mul words (liftLeaf TL code (EvenProg.outPC TL (𝒳) ws) c y) (m + M)).left) =
      (fun m => (pairValue hτ.act hτ.mul words (liftLeaf TL code (EvenProg.outPC TL (𝒳) ws) c y) m).left) ∘ (· + M) :=
    rfl
  rw [hv, tableOracle_renameMembers]
  exact turnsAtValues_route hτ (𝒳) ws hr hpos hreaders₀ hlo hdual hsd D₀ untyped hcount code c mk words
    (renameMembers (· + M) turns) Pd (turnCoords (𝒳) (𝒸) ws) hbase htyped kind wc ps y hlen refOff hstart

end Route

/-! ## The oracle table of the evaluation expression has no explicit letter -/

section NoLit

variable {L' : ExactFieldPresentation} {S₀ : RecordDatum L'} (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ)
  (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)

/-- **The value of the oracle table of the evaluation expression at a word node has no explicit letter.** -/
theorem noLitSel_privTurnAt (base off : ℕ) (J : CExpr S₀.signature) :
    NoLitSel (privTurnAt (R₀ := S₀) ws rail trL slL dlL cb base off J) := by
  cases J with
  | cup q => exact noLitSel_wordTurnAt ws trL base off (.cup q)
  | cap q =>
      simp only [privTurnAt]
      split_ifs
      · rfl
      · exact noLitSel_wordTurnAt ws trL base off (.cap q)
  | table l s t =>
      simp only [privTurnAt]
      split_ifs
      · trivial
      · unfold stripSelN
        split_ifs
        · exact ⟨rfl, trivial, trivial, rfl⟩
        · exact ⟨⟨trivial, rfl⟩, trivial, rfl⟩
      · refine noLitSel_catAll _ fun x hx => ?_
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
        obtain ⟨k, -, hx⟩ := hx
        rcases hx with rfl | rfl | rfl | rfl <;> trivial
      · rfl
  | _ => rfl

/-- **Every value of the oracle table of the evaluation expression has no explicit letter.** -/
theorem noLitSel_lookup_privTurns (base : ℕ) (c : CExpr S₀.signature) (k : ℕ) :
    NoLitSel (((privTurns (R₀ := S₀) ws rail trL slL dlL cb base c).lookup k).getD (.lit [])) := by
  cases h : (privTurns (R₀ := S₀) ws rail trL slL dlL cb base c).lookup k with
  | none => rfl
  | some σ =>
      obtain ⟨p, hp, rfl⟩ := exists_mem_of_lookup _ h
      unfold privTurns at hp
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
      exact noLitSel_privTurnAt ws rail trL slL dlL cb base e.1 e.2.2

variable {RT' : RecordDatum L'} {H' : Type} [Group H'] [Fintype H'] (T' : LiftedLetters RT' S₀.letters H')
  (lo' : Letter → Fin S₀.letters) (tl' : Letter → H' → Letter)
  (hr' : ∀ l a, RT'.readerCount (T'.lo l a) = S₀.readerCount a) (P' : DecoProgram)

/-- **No turn slot of the oracle table of the evaluation expression is explicit.** -/
theorem turnLit_privTurns_plain (base : ℕ) (c' : CExpr S₀.signature) (lifts : List (List H')) (c : CExpr S₀.signature) (m : ℕ) :
    turnLit (turnDataL T' lo' tl' hr' (privTurns (R₀ := S₀) ws rail trL slL dlL cb base c') lifts P' c 0) m = none :=
  turnLit_none T' lo' tl' hr' P' _ lifts (noLitSel_lookup_privTurns ws rail trL slL dlL cb base c') c m

end NoLit

/-! ## At the kit -/

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐑" => routeTyping X


variable (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
  (ws : WordProgram)


set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws

open Classical in
/-- **The turn tuple of the oracle of the evaluation expression is the flow of chains with share steps at the kit**
(Lemmas 14.46 and 14.47; the hypothesis `hO` of the root data): `privRoot_hO` at the oracle
of the base of the route with the oracle table of the evaluation expression (`privTurns`, its members shifted by `M` past
the decorations), its members and decorations
at the values of the group words at the leaves of the tuple at the lifts and the twists of the typing table
(`turnsAtValues_routeOracleExt`): no turn slot is explicit (`turnLit_privTurns`) and every reference slot is accepted. -/
theorem privRoot_hO_values [(plusTDatum X 𝐑 𝐱).PrincipalReaders] {A : Equiv.Perm 𝐕 → Matrix (plusTDatum X 𝐑 𝐱).Reg
      (plusTDatum X 𝐑 𝐱).Reg (routeLetters X).K.K} {act : Equiv.Perm 𝐕 → (plusTDatum X 𝐑 𝐱).Perms →
      (plusTDatum X 𝐑 𝐱).Perms}
    {τ : Equiv.Perm 𝐕 → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    (hτ : SlotTwist (𝐓𝐋𝐔) A act (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) τ)
    (hrT : ∀ a, (plusTDatum X 𝐑 𝐱).readerCount a ≤ d) (c : CExpr (plusRD X 𝐑 𝐱).signature)
    (htyp : LetTyped (𝐗) ws c)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      (𝐏𝐒) l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐓𝐓) c x x' → ∀ a,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x a →
        ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x' a' ∧
          (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort a)
    {kind : ℕ → LabShape (plusTDatum X 𝐑 𝐱).letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    {Vl : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    (hwc : wc.length = nTurns (𝐗) ws (𝐜𝐮) c) (y : List (Fin d))
    (Pd : DecoProgram) (M : ℕ) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ) (base : ℕ) (c' : CExpr (plusRD X 𝐑 𝐱).signature)
    (isLeaf : ℕ → Bool) {tl : Letter → Equiv.Perm 𝐕 → Letter} {loT : Letter → Fin (plusTDatum X 𝐑 𝐱).letters}
    (hlo : ∀ x l, loT (tl x l) = (𝐓𝐋𝐔).lo l ((𝐗).letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) ((𝐓𝐋𝐔).σ ((𝐗).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, (plusTDatum X 𝐑 𝐱).letterSort (loT (dualLetter y)) = (plusTDatum X 𝐑 𝐱).letterSort (loT y))
    (D₀ : DecoReading (plusRD X 𝐑 𝐱)) (untyped : Fin (plusTDatum X 𝐑 𝐱).letters → Fin (plusRD X 𝐑 𝐱).letters)
    (hcount : ∀ a, (plusRD X 𝐑 𝐱).readerCount (untyped a) = (plusTDatum X 𝐑 𝐱).readerCount a)
    (mk : StartMarks) (words : List GroupWordNode) (hbase : words[0]? = some .one)
    (htyped : TypedRefsL (𝐓𝐋𝐔) (𝐗).letterOf (routeStart (𝐓𝐋𝐔) (𝐗) ws c mk (labelDefault (𝐗) Pd))
      (routeWordTw (𝐓𝐋𝐔) (𝐗) ws c words) Pd (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c'))
      (slotLiftsC (𝐓𝐋𝐔) (𝐗) ws (turnCoords (𝐗) (𝐜𝐮) ws) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) 1 c) c)
    (hlen : (routeTurnData (𝐓𝐋𝐔) tl (𝐗) ws (𝐡𝐫𝐝) c (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c')) Pd
      (turnCoords (𝐗) (𝐜𝐮) ws)).length = wc.length)
    (hstart : ∀ m dl, (routeTurnData (𝐓𝐋𝐔) tl (𝐗) ws (𝐡𝐫𝐝) c (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c')) Pd
        (turnCoords (𝐗) (𝐜𝐮) ws))[m]? = some (.inl dl) →
      kind (ps.getD (sv m) 0) = .reader ((𝐓𝐋𝐔).lo (routeStart (𝐓𝐋𝐔) (𝐗) ws c mk (labelDefault (𝐗) Pd) dl.2.2.1).1
          (routeStart (𝐓𝐋𝐔) (𝐗) ws c mk (labelDefault (𝐗) Pd) dl.2.2.1).2) ∧
        (y[sv m]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val)
    {vz val : ℕ → (plusTDatum X 𝐑 𝐱).Perms} {κ : ℕ → Equiv.Perm 𝐕}
    (hvz : vz = fun h => (pairValue hτ.act hτ.mul words (liftLeaf (𝐓𝐋𝐔) code (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) c y)
      h).left)
    (hκ : κ = routeKappaL (𝐓𝐋𝐔) (𝐗) ws c mk words Pd)
    (hval : val = fun m => (pairValue hτ.act hτ.mul words (liftLeaf (𝐓𝐋𝐔) code (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) c y)
      (m + M)).left)
    (hsv : sv = turnStartVar mk.1 (routeTurnData (𝐓𝐋𝐔) tl (𝐗) ws (𝐡𝐫𝐝) c
      (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c')) Pd (turnCoords (𝐗) (𝐜𝐮) ws)))
    (hVl : Vl = turnValue (Equiv.Perm 𝐕) τ words Pd (routeTurnData (𝐓𝐋𝐔) tl (𝐗) ws (𝐡𝐫𝐝) c
      (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c')) Pd (turnCoords (𝐗) (𝐜𝐮) ws))
      (liftLeaf (𝐓𝐋𝐔) code (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) c y))
    (hcoord : ∀ m < wc.length,
      (∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin (plusTDatum X 𝐑 𝐱).letters)
        (is : Fin ((plusTDatum X 𝐑 𝐱).readerCount xs)), (x₀, sv m) ∈ varLetters c 0 0 ∧
          LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c x₀ s x ∧
          (x, m) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) c 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
          (y[sv m]?).map Fin.val = some is.val ∧
          (plusTDatum X 𝐑 𝐱).letterSort a = (plusTDatum X 𝐑 𝐱).letterSort xs ∧
          Follows (chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c y s) (Vl m)
            a a') ∨
      ∃ (o : ℕ) (J : CExpr (plusRD X 𝐑 𝐱).signature) (k : ℕ) (s : List (Option FlowStep × Bool))
        (xs : Fin (plusTDatum X 𝐑 𝐱).letters) (is : Fin ((plusTDatum X 𝐑 𝐱).readerCount xs)),
        (o, J) ∈ leavesFrom c 0 ∧
        (∀ l s' t, J = .table l s' t → coreStripL (𝐤) l = false → coreLeafL (𝐤) l = true →
          k < (portWordAt ws t).length ∧ (𝐏𝐒) l s' t k) ∧
        islWalk ws (coreStripL (𝐤)) (coreLeafL (𝐤)) c o J k = some (sv m, s) ∧
        Vl m = listHom hτ.act hτ.mul (chainStepsVal (𝐓𝐋𝐔) hτ code (𝐗) ws c y s) ∧
        (islLetter ws o J k, m) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) c 0 0 ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
        ∀ x₀ a, (x₀, sv m) ∈ varLetters c 0 0 →
          LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x₀ a →
          (plusTDatum X 𝐑 𝐱).letterSort a = (plusTDatum X 𝐑 𝐱).letterSort xs)
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → plusSm X 𝐑 𝐱 a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐱 a = false) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool),
      ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c Ch ∧ StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) c Ch ∧
      oracleTurns hrT (decoAlg (typedDecoProgram (𝐓𝐋𝐔) (𝐗).letterOf tl Pd) (tdReading D₀ loT untyped hcount vz Pd act κ))
          (routeOracleExt (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (𝐡𝐫𝐝) ws Pd
            (privTurns ws (routeRail X) trL slL dlL cb base c') val isLeaf c) c 0 =
        flowTurnsS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) 1 c Ch y := by
  subst hsv hVl
  have ht := turnsAtValues_routeOracleExt_shift (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔)
    (𝐡𝐫𝐝) ws Pd (privTurns ws (routeRail X) trL slL dlL cb base c') isLeaf c hτ hrT
    (plusRD_readerCount_pos X 𝐑 𝐱) hlo hdual hsd D₀ untyped hcount code M mk words hbase htyped kind wc ps y hlen
    (fun _ => true) (fun m dl hm _ => hstart m dl hm) hvz hκ hval
  exact privRoot_hO X B V code ws hτ hrT c htyp hcross hshare
    (fun m => turnLit_privTurns ws (routeRail X) trL slL dlL cb (𝐡𝐫𝐝) Pd M base c' c _ m) hwc y _
    (fun m dl _ => rfl) ht hcoord hread hsel

end Kit

end SymPlGH.Paper.Section14Record
