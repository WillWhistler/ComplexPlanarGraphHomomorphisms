module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootKitStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootPremises
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubDataL

/-!
# The private root kit assembled from the public data (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

`privRoot_hO_ctxS` with its premises on the tables, the free selections and the letters discharged at a context of
`D⁺` (`privCtx_premises`, `privLetterOf_eq`) and its public branch from the data of the turn slots of the two
oracles (`hpub_of_data`): `privRoot_hO_assembly`.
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

variable {wsp : WordProgram}
  {couponOutL : Equiv.Perm 𝐕 → Fin (plusRD X 𝐑 𝐱).signature.coupons → (plusTDatum X 𝐑 𝐱).Perms →
    TSel (plusRD X 𝐑 𝐱).readerCount → TSel (plusRD X 𝐑 𝐱).readerCount}
  {carries : Fin (plusRD X 𝐑 𝐱).signature.coupons → Bool}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin d) → TSel (plusRD X 𝐑 𝐱).readerCount →
    TSel (plusRD X 𝐑 𝐱).readerCount}
  {yp tp t' : List (Fin d)} {σ : TSel (plusRD X 𝐑 𝐱).readerCount}

open Classical in
/-- **The turn tuple at the values is the flow of chains reaching every carrier at the private expression of the kit,
assembled** (Lemmas 14.46 and 14.47; Lemma 14.37): `privRoot_hO_ctxS` at a context
whose first filling is an expression of `D⁺` with an expansion, the private program extending its program and the
second sides of its sites no atoms (`privCtx_premises`), the public coordinates of common subterms reached by the
public chains with the values and the start variables of the data of the turn slots (`hpub_of_data`). -/
theorem privRoot_hO_assembly [(plusTDatum X 𝐑 𝐱).PrincipalReaders] {A : Equiv.Perm 𝐕 → Matrix (plusTDatum X 𝐑 𝐱).Reg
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
    (hM : CtxMatch (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act couponOutL carries (plusX X 𝐑 𝐱) (𝐗) wsp ws (𝐜𝐮) (𝐜𝐮) tabF tabF' yp y tp t' K
      0 0 0 0 1 σ)
    (more : WordProgram) (hws : ws = wsp ++ more) {Ep : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {psp : List ℕ}
    (hEp : CExpr.expandVars (plusX X 𝐑 𝐱) wsp K.fillL = some (Ep, psp)) (hNA : K.HolesNotAtoms)
    (hseg : ∀ (e e' : CExpr (plusRD X 𝐑 𝐱).signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd wsp e oE bu ju = some u → holeBnd wsp e oE bv jv = some v →
        holeBnd ws e' oE' bu ju = some u' → holeBnd ws e' oE' bv jv = some v' →
        LetterChainIn (ws := wsp) (passes := (plusPasses wsp)) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ s', LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) K.fillR u' s' v' ∧
          (holeCorr (𝐓𝐋𝐔) code act (𝐗) ws ρE e' vbE' y bv jv)⁻¹ *
              chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 K.fillR y s' *
              holeCorr (𝐓𝐋𝐔) code act (𝐗) ws ρE e' vbE' y bu ju =
            (holeCorr (𝐓𝐋𝐔) code act (plusX X 𝐑 𝐱) wsp ρE e vbE yp bv jv)⁻¹ *
              chainTransport (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp) (outPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp) (plusX X 𝐑 𝐱) wsp 1 K.fillL yp s *
              holeCorr (𝐓𝐋𝐔) code act (plusX X 𝐑 𝐱) wsp ρE e vbE yp bu ju)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr (plusRD X 𝐑 𝐱).signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd wsp e oE bv jv = some v → holeBnd ws e' oE' bv jv = some v' →
        LetterChainIn (ws := wsp) (passes := (plusPasses wsp)) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) K.fillR u' s' v' ∧
          (holeCorr (𝐓𝐋𝐔) code act (𝐗) ws ρE e' vbE' y bv jv)⁻¹ *
              chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 K.fillR y s' =
            (holeCorr (𝐓𝐋𝐔) code act (plusX X 𝐑 𝐱) wsp ρE e vbE yp bv jv)⁻¹ *
              chainTransport (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp) (outPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp) (plusX X 𝐑 𝐱) wsp 1 K.fillL yp s)
    (Nq Np : ℕ) (leafQ leafP : ℕ → (plusTDatum X 𝐑 𝐱).Perms × Equiv.Perm 𝐕) (hq0 : leafQ 0 = (1, 1))
    (hp0 : leafP 0 = (1, 1)) (Pq Pp : DecoProgram) {srcs : List (Option ℕ)}
    {kindP : ℕ → LabShape (plusTDatum X 𝐑 𝐱).letters} {psP : List ℕ} {tl tl' : Letter → Equiv.Perm 𝐕 → Letter}
    {turns turns' : List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ)} {lifts lifts' : List (List (Equiv.Perm 𝐕))}
    (hN : K.NodesRel (𝐓𝐋𝐔) (plusX X 𝐑 𝐱).letterOf (𝐗).letterOf tl tl' (𝐡𝐫𝐝) turns turns' lifts lifts' Pp Pq
      (ValRel (Equiv.Perm 𝐕) Nq Np leafQ leafP Pq Pp (Record.privVarOf srcs)) 0 0 0 0)
    (hfL : ∀ e ∈ wordNodesFrom K.fillL 0 0, (nodeData (𝐓𝐋𝐔) (plusX X 𝐑 𝐱).letterOf tl (𝐡𝐫𝐝) turns lifts Pp e).length =
      nTurns (plusX X 𝐑 𝐱) wsp (𝐜𝐮) e.2.2)
    (hfR : ∀ e ∈ wordNodesFrom K.fillR 0 0, (nodeData (𝐓𝐋𝐔) (𝐗).letterOf tl' (𝐡𝐫𝐝) turns' lifts' Pq e).length =
      nTurns (𝐗) ws (𝐜𝐮) e.2.2)
    (hTp : TurnsIn (plusX X 𝐑 𝐱) wsp (𝐜𝐮) plusTabTurns (fun _ => True) K.fillL 0 0)
    (hinl : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 →
      (x, m₀) ∈ turnLetters (plusX X 𝐑 𝐱) wsp (𝐜𝐮) plusTabTurns K.fillL 0 0 →
      ∃ dl, (turnDataL (𝐓𝐋𝐔) (plusX X 𝐑 𝐱).letterOf tl (𝐡𝐫𝐝) turns lifts Pp K.fillL 0)[m₀]? = some (.inl dl))
    (hsvD : ∀ m, sv m = svOf (turnDataL (𝐓𝐋𝐔) (𝐗).letterOf tl' (𝐡𝐫𝐝) turns' lifts' Pq K.fillR 0) m)
    (hVD : ∀ m, Vl m = turnValue (Equiv.Perm 𝐕) τ (leafBase Nq) Pq
      (turnDataL (𝐓𝐋𝐔) (𝐗).letterOf tl' (𝐡𝐫𝐝) turns' lifts' Pq K.fillR 0) leafQ m)
    (hch : ∀ m < wc.length, ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 →
      (x, m₀) ∈ turnLetters (plusX X 𝐑 𝐱) wsp (𝐜𝐮) plusTabTurns K.fillL 0 0 →
      K.turnMap (plusX X 𝐑 𝐱) (𝐗) wsp ws (𝐜𝐮) (𝐜𝐮) 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin (plusTDatum X 𝐑 𝐱).letters)
        (is : Fin ((plusTDatum X 𝐑 𝐱).readerCount xs)),
        (x₀, svOf (turnDataL (𝐓𝐋𝐔) (plusX X 𝐑 𝐱).letterOf tl (𝐡𝐫𝐝) turns lifts Pp K.fillL 0) m₀) ∈
          varLetters K.fillL 0 0 ∧ LetterChainOK wsp (plusPasses wsp) K.fillL x₀ s x ∧
        kindP (psP.getD (svOf (turnDataL (𝐓𝐋𝐔) (plusX X 𝐑 𝐱).letterOf tl (𝐡𝐫𝐝) turns lifts Pp K.fillL 0) m₀) 0) =
          .reader xs ∧
        (yp[svOf (turnDataL (𝐓𝐋𝐔) (plusX X 𝐑 𝐱).letterOf tl (𝐡𝐫𝐝) turns lifts Pp K.fillL 0) m₀]?).map Fin.val =
          some is.val ∧
        (plusTDatum X 𝐑 𝐱).letterSort a = (plusTDatum X 𝐑 𝐱).letterSort xs ∧
        Follows (chainTransport (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp) (outPC (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp)
            (plusX X 𝐑 𝐱) wsp 1 K.fillL yp s)
          (turnValue (Equiv.Perm 𝐕) τ (leafBase Np) Pp
            (turnDataL (𝐓𝐋𝐔) (plusX X 𝐑 𝐱).letterOf tl (𝐡𝐫𝐝) turns lifts Pp K.fillL 0) leafP m₀) a a')
    (hkind : ∀ m < wc.length, ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 →
      (x, m₀) ∈ turnLetters (plusX X 𝐑 𝐱) wsp (𝐜𝐮) plusTabTurns K.fillL 0 0 →
      K.turnMap (plusX X 𝐑 𝐱) (𝐗) wsp ws (𝐜𝐮) (𝐜𝐮) 0 0 0 x.1 m₀ = m →
      kind (ps.getD (sv m) 0) =
        kindP (psP.getD (svOf (turnDataL (𝐓𝐋𝐔) (plusX X 𝐑 𝐱).letterOf tl (𝐡𝐫𝐝) turns lifts Pp K.fillL 0) m₀) 0))
    (hyD : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 → y[Record.privVarOf srcs v]? = yp[v]?)
    (hsrc : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 → K.OffAt 0 x₀.1 →
      srcs[K.varMap 0 0 0 x₀.1 v]? = some (some v) ∧ ∀ i, srcs[i]? = some (some v) → i = K.varMap 0 0 0 x₀.1 v)
    (hhole : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 →
      ∀ (e e' : CExpr (plusRD X 𝐑 𝐱).signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (𝐓𝐋𝐔) (plusX X 𝐑 𝐱) wsp K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', Record.privVarOf srcs v) ∈ varLetters K.fillR 0 0)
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
  obtain ⟨htab, hinjL, hcrossP, hfree⟩ := privCtx_premises X B V ws K wsp more hws hEp hNA
  exact privRoot_hO_ctxS X B V code ws (Xp := plusX X 𝐑 𝐱) (wsp := wsp) (passesP := plusPasses wsp)
    (tabTurnsP := plusTabTurns) hτ hrT K hE htyp hcross hshare hlit hwc y t href ht (privLetterOf_eq X B V) hM hcrossP hfree hseg
    StartCorr hsegS htab hinjL
    (fun m hm => hpub_of_data hτ.act hτ.mul Nq Np leafQ leafP hq0 hp0 Pq Pp StartCorr hN hfL hfR hTp hinl hsvD hVD m
      (hch m hm) (hkind m hm) hyD hsrc hhole) hisl hread hsel

end Kit

end SymPlGH.Paper.Section14Record
