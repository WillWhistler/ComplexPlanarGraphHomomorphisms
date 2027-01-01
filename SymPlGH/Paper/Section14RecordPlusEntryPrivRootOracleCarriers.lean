module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootCarrierChains

/-!
# The turn tuple of the oracle of a private entry as the flow of chains reaching every carrier (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

`privRoot_hO_carriers` at the oracle of the base of the route with the oracle table of the evaluation expression, its
decorations at the values of a list of group words at given leaves and its members at the values past the decorations
(`privRoot_hO_values_carriers`): the hypotheses `ht`, `hlit` and `href` hold at the oracle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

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
/-- **The turn tuple of the oracle of the evaluation expression is the flow of chains reaching every carrier at the
kit** (the hypothesis `hO` of the root data, with the chains of the carriers of the gate): `privRoot_hO_carriers` at the
oracle of the base of the route with the oracle table of the evaluation expression (`privTurns`), its decorations at the
values of the group words `words` at the leaves `leaf` and its members at the values past the decorations at `M`
(`turnValuesAt_routeOracleExt`): no turn slot is explicit (`turnLit_privTurns`) and every reference slot is accepted. -/
theorem privRoot_hO_values_carriers [(plusTDatum X 𝐑 𝐱).PrincipalReaders] {A : Equiv.Perm 𝐕 → Matrix (plusTDatum X 𝐑 𝐱).Reg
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
    (st : ℕ × ℕ → Equiv.Perm 𝐕 × Fin (plusRD X 𝐑 𝐱).letters)
    (words : List GroupWordNode) (hbase : words[0]? = some .one) (leaf : ℕ → (plusTDatum X 𝐑 𝐱).Perms × Equiv.Perm 𝐕)
    (κ : ℕ → Equiv.Perm 𝐕)
    (hκ : ∀ i u, TypesNode (𝐓𝐋𝐔) (𝐗).letterOf st (fun h => (pairValue hτ.act hτ.mul words leaf h).right) Pd i u →
      TypesNode (𝐓𝐋𝐔) (𝐗).letterOf st (fun h => (pairValue hτ.act hτ.mul words leaf h).right) Pd i (κ i))
    (htyped : TypedRefsL (𝐓𝐋𝐔) (𝐗).letterOf st (fun h => (pairValue hτ.act hτ.mul words leaf h).right) Pd
      (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c'))
      (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) ws c) c)
    (hlen : (turnDataL (𝐓𝐋𝐔) (𝐗).letterOf tl (𝐡𝐫𝐝) (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c'))
      (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) ws c) Pd c 0).length =
        wc.length)
    (hstart : ∀ m dl, (turnDataL (𝐓𝐋𝐔) (𝐗).letterOf tl (𝐡𝐫𝐝)
        (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c'))
        (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) ws c) Pd c 0)[m]? =
          some (.inl dl) →
      kind (ps.getD (sv m) 0) = .reader ((𝐓𝐋𝐔).lo (st dl.2.2.1).1 (st dl.2.2.1).2) ∧
        (y[sv m]?).map Fin.val = some (D₀.start dl.2.2.1 (untyped (loT dl.2.1))).val)
    {vz val : ℕ → (plusTDatum X 𝐑 𝐱).Perms}
    (hvz : vz = fun h => (pairValue hτ.act hτ.mul words leaf h).left)
    (hval : val = fun k => (pairValue hτ.act hτ.mul words leaf (k + M)).left)
    (hVl : Vl = turnValue (Equiv.Perm 𝐕) τ words Pd (turnDataL (𝐓𝐋𝐔) (𝐗).letterOf tl (𝐡𝐫𝐝)
      (renameMembers (· + M) (privTurns ws (routeRail X) trL slL dlL cb base c'))
      (routeSlotLifts (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) ws c) Pd c 0) leaf)
    (hcoord : ∀ m < wc.length, IslCoordCarriers (T := 𝐓𝐋𝐔) (code := code) (X := 𝐗) (ws := ws)
      (sm := plusSm X 𝐑 𝐱) (letterCup := 𝐜𝐮) (tabTurns := 𝐓𝐓) hτ (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐏𝐒) c kind ps
      sv Vl y m)
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → plusSm X 𝐑 𝐱 a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐱 a = false) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool),
      ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c Ch ∧ StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) c Ch ∧
      oracleTurns hrT (decoAlg (typedDecoProgram (𝐓𝐋𝐔) (𝐗).letterOf tl Pd) (tdReading D₀ loT untyped hcount vz Pd act κ))
          (routeOracleExt (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔) (𝐡𝐫𝐝) ws Pd
            (privTurns ws (routeRail X) trL slL dlL cb base c') val isLeaf c) c 0 =
        flowTurnsS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) 1 c Ch y ∧
      ∀ x k, k < wc.length → (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) c 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) c x →
        ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c x₀ s x ∧
          chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c y s =
            chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c y (Ch k).2 := by
  subst hvz hval hVl
  have ht := turnValuesAt_routeOracleExt (plusCore X 𝐑 𝐱) (𝐟) (𝐜) (routeRail X) (plusIslandTableI X B V) (𝐓𝐋𝐔)
    (𝐡𝐫𝐝) ws Pd (privTurns ws (routeRail X) trL slL dlL cb base c') isLeaf c hτ st hrT
    (plusRD_readerCount_pos X 𝐑 𝐱) hlo hdual hsd D₀ untyped hcount words hbase leaf M κ hκ htyped kind wc ps sv y hlen
    (fun _ => true) (fun m dl hm _ => hstart m dl hm)
  exact privRoot_hO_carriers X B V code ws hτ hrT c htyp hcross hshare
    (fun m => turnLit_privTurns ws (routeRail X) trL slL dlL cb (𝐡𝐫𝐝) Pd M base c' c _ m) hwc y _
    (fun m dl _ => rfl) ht hcoord hread hsel

end Kit

end SymPlGH.Paper.Section14Record
