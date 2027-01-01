module

public import SymPlGH.Paper.Section14RecordZstarGatePrivKept
public import SymPlGH.Paper.Section14RecordZstarGateKeptRoot
public import SymPlGH.Paper.Section14RecordZstarGateTurnCarriersKit

/-!
# The gate of the private expression gives a compatible reading at the kit of the route (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At the kit of the route, at the starts of the runs, on a closed expansion of the evaluation expression of a covered
record with backward words, at a labelling consistent at the lift `1` reading the text tuple `y` and the turn tuple
`t` of the oracle at the values of the group words, the gate `ZsGateOK src w y` of the sources `src` of the sites of
the comparison with `D⁺` makes the turn tuple compatible with the text tuple (`privCompatible_kit`): the turn tuple is
the flow of chains reaching every carrier (`privRoot_turnCarriers`), and every kept reader has a root
(`kit_hkept_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐜𝐏" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) (Record.runStarts 𝐂𝐚𝐭 K r)) r).2
set_option hygiene false in
local notation "𝐓𝐂" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws
  (d := d)
set_option hygiene false in
local notation "𝐓𝐅" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) ws (d := d)
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐈𝐏" => EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws
set_option hygiene false in
local notation "𝐎𝐏" => EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws


/-- **The gate of the private expression gives a compatible reading at the kit of the route** (Lemmas 14.46 and
14.47; Lemma 14.37): at the starts of the runs, on a closed expansion of the evaluation
expression of a covered record with backward words, at a labelling consistent at the lift `1` reading the text tuple
`y` and the turn tuple `t`, when the leaf tables of the expression are on the words of the leaves, `t` is the turn
tuple of the oracle at the values of the group words whose coordinates are carried by chains (`IslCoordCarriers`),
and every added reader of the sources `src` of the sites of the comparison with `D⁺` is reached from a kept reader by
a chain moving its slot to the printed value, the gate `ZsGateOK src w y` makes the turn tuple compatible with the
text tuple. -/
theorem privCompatible_kit (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record)
    (hb : Backward r.program) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
    {e : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars (𝐗) ws (𝐜𝐏) = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐱).Perms (fun a => (plusRD X 𝐑 𝐱).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) 𝐚𝐜𝐭
      (plusRD X 𝐑 𝐱).readerCount 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y)
    (hw : Agrees code hr e ℓ (wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) (𝐜𝐏)) t)
    (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X (routeBlocks X)) ws (𝐜𝐏))
    [(plusTDatum X 𝐑 𝐱).PrincipalReaders] {A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X 𝐑 𝐱).Reg
      (plusTDatum X 𝐑 𝐱).Reg (routeLetters X).K.K}
    {τ : Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    (hτ : SlotTwist (𝐓𝐋𝐔) A 𝐚𝐜𝐭 (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) τ)
    (hrT : ∀ a, (plusTDatum X 𝐑 𝐱).readerCount a ≤ d)
    {kind : ℕ → LabShape (plusTDatum X 𝐑 𝐱).letters} {wc ps' : List ℕ} {sv : ℕ → ℕ}
    {Vl : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    {lit : ℕ → Option (Σ a : Fin (plusTDatum X 𝐑 𝐱).letters, Fin ((plusTDatum X 𝐑 𝐱).readerCount a))}
    (hlit : ∀ m, lit m = none) (hwc : wc.length = nTurns (𝐗) ws (𝐜𝐮) (𝐜𝐏)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps' sv Vl lit y t)
    (hcoord : ∀ m < wc.length, IslCoordCarriers (T := 𝐓𝐋𝐔) (code := code) (X := 𝐗) (ws := ws)
      (sm := plusSm X 𝐑 𝐱) (letterCup := 𝐜𝐮) (tabTurns := 𝐓𝐓) hτ (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐏𝐒) (𝐜𝐏) kind
      ps' sv Vl y m)
    {cpub : CExpr (plusRD X 𝐑 𝐱).signature}
    (hcpub : ((𝐂𝐚𝐭).plusFrom r.program ((𝐂𝐚𝐭).stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) (Record.runStarts 𝐂𝐚𝐭 K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some cpub)
    (hEpub : (CExpr.expandVars (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program)
      cpub).isSome)
    (L : ℕ → Prop) (c₁ : Fin d) (w : List (Fin d))
    (hgate : ZsGateOK (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program) L
      (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁) cpub (𝐜𝐏)).1 w y)
    (hadd : ∀ j, (∃ x, (x, j) ∈ varLetters (𝐜𝐏) 0 0) →
      (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program) L
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁) cpub (𝐜𝐏)).1[j]? = some none →
      ∃ (j₀ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)),
      (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program) L
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁) cpub (𝐜𝐏)).1[j₀]? ≠ some none ∧
      (x₀, j₀) ∈ varLetters (𝐜𝐏) 0 0 ∧
      LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) x₀ s x₁ ∧ (x₁, j) ∈ varLetters (𝐜𝐏) 0 0 ∧
      (w[j]?).map Fin.val = some (chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y s (slotVal y j₀))) :
    (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂)
      (𝐓𝐅) 1 (𝐜𝐏) y t [] := by
  have hrail : ∀ a, routeRail X a = true → plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 a) = true :=
    fun a ha => plusSm_of_routeRail X 𝐑 𝐱 a ha
  obtain ⟨hread, hsel⟩ := leaves_unsummed_of_sumBlindC (𝐜𝐏) 0
    (privSumBlindC_kit X (routeBlocks X) (routeBanks X) K r hcov hold hin _ _ ws hws h)
  obtain ⟨Ch, hCht, hk, hCh⟩ := privRoot_turnCarriers X (routeBlocks X) (routeBanks X) code ws hτ hrT (𝐜𝐏)
    (letTyped_of_expandVars (𝐗) ws (𝐜𝐏) h) h (privCross_kit (routeRail X) ws (𝐜𝐏) h)
    (privShare_kit (routeRail X) ws hrail (𝐜𝐏) h) hlit hwc y t href ht hcoord hread hsel
  have hkept : ∀ (j : ℕ) (x : ℕ × ℕ),
      (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program) L
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁) cpub (𝐜𝐏)).1[j]? ≠ some none →
      (x, j) ∈ varLetters (𝐜𝐏) 0 0 → ∃ e, KKeptAt (routeRail X) ws (𝐜𝐏) e x := by
    obtain ⟨m, rfl⟩ := hws
    obtain ⟨m', hm'⟩ := evalProgram_eq_append 𝐂𝐚𝐭 𝐄𝐯 K r
    rw [hm', List.append_assoc] at h ⊢
    have e0 : (𝐜𝐏) = ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r)
        (Record.runStarts 𝐂𝐚𝐭 K r)) r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).getD
        (.identity ((𝐂𝐚𝐭).emptyAddr r.program, false)) := rfl
    rw [e0] at h ⊢
    cases hcv : (evalFrom 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 K r) (Record.runStarts 𝐂𝐚𝐭 K r)) r
        (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
    | none =>
        intro j x _ hx
        simp [varLetters] at hx
    | some c' =>
        rw [hcv] at h
        simp only [Option.getD_some] at h ⊢
        exact kit_hkept_root X K hK r hb hcov (m' ++ m) L c₁ hcpub hcv hEpub h
  exact privCompatible_of_zsGate_kept X (routeBlocks X) (routeBanks X) K r hcov hold hin _ _ ws hws code hr h ℓ y t
    hc hy hw hLN Ch hCht hk hCh _ w hgate hadd hkept

end SymPlGH.Paper.Section14Record
