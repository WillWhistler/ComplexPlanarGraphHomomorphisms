module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubStart

/-!
# The private root kit from the public chains, starts inside holes included (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

As `privRoot_hO_ctx`, the start reader of the public chain of a public coordinate standing in a common subterm or
inside a hole (`privRoot_hO_ctxS`, through `pubBranch_ctx_turnsInS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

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

variable {Xp : CompressedExpansion (plusRD X 𝐑 𝐱).signature} {wsp : WordProgram}
  {letterCupP : ∀ a : Letter, OExpr (plusRD X 𝐑 𝐱).signature [] [Xp.letterOf a, Xp.letterOf (dualLetter a)]}
  {couponOutL : Equiv.Perm 𝐕 → Fin (plusRD X 𝐑 𝐱).signature.coupons → (plusTDatum X 𝐑 𝐱).Perms →
    TSel (plusRD X 𝐑 𝐱).readerCount → TSel (plusRD X 𝐑 𝐱).readerCount}
  {carries : Fin (plusRD X 𝐑 𝐱).signature.coupons → Bool}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin d) → TSel (plusRD X 𝐑 𝐱).readerCount →
    TSel (plusRD X 𝐑 𝐱).readerCount}
  {yp tp t' : List (Fin d)} {passesP : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {tabTurnsP : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {σ : TSel (plusRD X 𝐑 𝐱).readerCount}

open Classical in
/-- **The turn tuple at the values is the flow of chains reaching every carrier at the private expression of the kit,
from the public chains** (Lemmas 14.46 and 14.47; the wiring of `privRoot_hO_carriers`):
the private expression being the second filling of a context matched along the public flow with a public expression
whose tables name the letters of their turn slots, a turn coordinate with a carrier at a common subterm takes the
public branch (`pubBranch_ctx_turnsIn`, from the public chain of its public coordinate `hpub`), every other one the
coordinate data `hisl` (a strip in the public form at its far letter, a leaf by its island walk); the start reader of a public chain in a common subterm or inside a hole
(`pubBranch_ctx_turnsInS`, the chains inside the holes from their letters to their boundary letters `hsegS`). -/
theorem privRoot_hO_ctxS [(plusTDatum X 𝐑 𝐱).PrincipalReaders] {A : Equiv.Perm 𝐕 → Matrix (plusTDatum X 𝐑 𝐱).Reg
      (plusTDatum X 𝐑 𝐱).Reg (routeLetters X).K.K} {act : Equiv.Perm 𝐕 → (plusTDatum X 𝐑 𝐱).Perms →
      (plusTDatum X 𝐑 𝐱).Perms}
    {τ : Equiv.Perm 𝐕 → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    (hτ : SlotTwist (𝐓𝐋𝐔) A act (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) τ)
    (hrT : ∀ a, (plusTDatum X 𝐑 𝐱).readerCount a ≤ d) (K : SiteCtx (plusRD X 𝐑 𝐱).signature)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps₀ : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws K.fillR = some (E, ps₀))
    (htyp : LetTyped (𝐗) ws K.fillR)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom K.fillR 0 → j < (portWordAt ws t).length →
      (𝐏𝐒) l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐓𝐓) K.fillR x x' → ∀ a,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 K.fillR 0 x a →
        ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 K.fillR 0 x' a' ∧
          (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort a)
    {kind : ℕ → LabShape (plusTDatum X 𝐑 𝐱).letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    {Vl : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    {lit : ℕ → Option (Σ a : Fin (plusTDatum X 𝐑 𝐱).letters, Fin ((plusTDatum X 𝐑 𝐱).readerCount a))}
    (hlit : ∀ m, lit m = none) (hwc : wc.length = nTurns (𝐗) ws (𝐜𝐮) K.fillR) (y t : List (Fin d))
    {refOK : ℕ → Prop} (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv Vl lit y t)
    (hloP : (𝐗).letterOf = Xp.letterOf)
    (hM : CtxMatch (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act couponOutL carries Xp (𝐗) wsp ws letterCupP (𝐜𝐮) tabF tabF' yp y tp t' K
      0 0 0 0 1 σ)
    (hcrossP : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      PortsEq wsp ws (CExpr.table l s t : CExpr (plusRD X 𝐑 𝐱).signature) → passesP l s t j →
      (𝐏𝐒) l s t j ∧ tableCont ws s (portWordAt ws s).length j = tableCont wsp s (portWordAt wsp s).length j)
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin (plusRD X 𝐑 𝐱).letters), K.OffAt 0 z.1 →
      (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 → (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
    (hseg : ∀ (e e' : CExpr (plusRD X 𝐑 𝐱).signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (𝐓𝐋𝐔) Xp wsp K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd wsp e oE bu ju = some u → holeBnd wsp e oE bv jv = some v →
        holeBnd ws e' oE' bu ju = some u' → holeBnd ws e' oE' bv jv = some v' →
        LetterChainIn (ws := wsp) (passes := passesP) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ s', LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) K.fillR u' s' v' ∧
          (holeCorr (𝐓𝐋𝐔) code act (𝐗) ws ρE e' vbE' y bv jv)⁻¹ *
              chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 K.fillR y s' *
              holeCorr (𝐓𝐋𝐔) code act (𝐗) ws ρE e' vbE' y bu ju =
            (holeCorr (𝐓𝐋𝐔) code act Xp wsp ρE e vbE yp bv jv)⁻¹ *
              chainTransport (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) Xp wsp) (outPC (𝐓𝐋𝐔) Xp wsp) Xp wsp 1 K.fillL yp s *
              holeCorr (𝐓𝐋𝐔) code act Xp wsp ρE e vbE yp bu ju)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr (plusRD X 𝐑 𝐱).signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (𝐓𝐋𝐔) Xp wsp K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd wsp e oE bv jv = some v → holeBnd ws e' oE' bv jv = some v' →
        LetterChainIn (ws := wsp) (passes := passesP) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) K.fillR u' s' v' ∧
          (holeCorr (𝐓𝐋𝐔) code act (𝐗) ws ρE e' vbE' y bv jv)⁻¹ *
              chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 K.fillR y s' =
            (holeCorr (𝐓𝐋𝐔) code act Xp wsp ρE e vbE yp bv jv)⁻¹ *
              chainTransport (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) Xp wsp) (outPC (𝐓𝐋𝐔) Xp wsp) Xp wsp 1 K.fillL yp s)
    (htab : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL 0 → (𝐓𝐓) l s t = tabTurnsP l s t)
    (hinjL : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      ∀ q q', q ∈ tabTurnsP l s t → q' ∈ tabTurnsP l s t → q.2 = q'.2 → q.1 = q'.1)
    (hpub : ∀ m < wc.length, ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 →
      (x, m₀) ∈ turnLetters Xp wsp letterCupP tabTurnsP K.fillL 0 0 →
      K.turnMap Xp (𝐗) wsp ws letterCupP (𝐜𝐮) 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (v : ℕ) (xs a a' : Fin (plusTDatum X 𝐑 𝐱).letters)
        (is : Fin ((plusTDatum X 𝐑 𝐱).readerCount xs)), LetterChainOK wsp passesP K.fillL x₀ s x ∧
        ((K.OffAt 0 x₀.1 ∧ (x₀, v) ∈ varLetters K.fillL 0 0 ∧ sv m = K.varMap 0 0 0 x₀.1 v) ∨
          (∃ (e e' : CExpr (plusRD X 𝐑 𝐱).signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
            CtxHole (𝐓𝐋𝐔) Xp wsp K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' ∧ oE ≤ x₀.1 ∧ x₀.1 < oE + leafCount e ∧
            ∀ u', StartCorr x₀ u' → (u', sv m) ∈ varLetters K.fillR 0 0)) ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧
        (plusTDatum X 𝐑 𝐱).letterSort a = (plusTDatum X 𝐑 𝐱).letterSort xs ∧
        Follows (chainTransport (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) Xp wsp) (outPC (𝐓𝐋𝐔) Xp wsp) Xp wsp 1 K.fillL yp s) (Vl m)
          a a')
    (hisl : ∀ m < wc.length, (¬ ∃ x', K.OffAtR 0 x'.1 ∧ (x', m) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) K.fillR 0 0 ∧
        CarrierAt (𝐗) ws (𝐜𝐮) K.fillR x') →
      IslCoordCarriers (T := 𝐓𝐋𝐔) (code := code) (X := 𝐗) (ws := ws) (sm := plusSm X 𝐑 𝐱) (letterCup := 𝐜𝐮)
        (tabTurns := 𝐓𝐓) hτ (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐏𝐒) K.fillR kind ps sv Vl y m)
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom K.fillR 0 → plusSm X 𝐑 𝐱 a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom K.fillR 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐱 a = false) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool),
      ChainsOKS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) K.fillR Ch ∧
      StartsUnsummedS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) K.fillR Ch ∧
      t = flowTurnsS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) 1 K.fillR Ch y ∧
      ∀ x k, k < wc.length → (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) K.fillR 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) K.fillR x →
        ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters K.fillR 0 0 ∧
          LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) K.fillR x₀ s x ∧
          chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 K.fillR y s =
            chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 K.fillR y (Ch k).2 := by
  have hT := privTurnsIn_carriers (X := X) (B := B) (V := V) (routeRail X) ws K.fillR K.fillR 0 0 hE (fun e he => he)
  refine privRoot_hO_carriers X B V code ws hτ hrT K.fillR htyp hcross hshare hlit hwc y t href ht
    (fun m hm => ?_) hread hsel
  by_cases hp : ∃ x', K.OffAtR 0 x'.1 ∧ (x', m) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) K.fillR 0 0 ∧
      CarrierAt (𝐗) ws (𝐜𝐮) K.fillR x'
  · obtain ⟨x', hx', hturn', hcar⟩ := hp
    exact Or.inl (pubBranch_ctx_turnsInS (sm := plusSm X 𝐑 𝐱) (passes' := 𝐏𝐒) hloP hM hcrossP hfree hseg htab hinjL hT
      StartCorr hsegS hx' hturn' hcar (hpub m hm))
  · exact hisl m hm hp

end Kit

end SymPlGH.Paper.Section14Record
