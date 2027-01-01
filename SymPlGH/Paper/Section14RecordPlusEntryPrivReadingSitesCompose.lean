module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeArms

/-!
# The private reading at a reached island site (Section 14.10; proof of Lemma 14.23)

At an island site of the evaluation expression reached from the roots along the public flow, the private subterm is
reached along the private flow (`privSubFlow_reachT_sites`), so its tables ask the private table clause at the reading
of the private root (`islandSlots_privSite`); the private reading is then a reading of the evaluation of the detached
node at its offsets (`flowHypsL_islandEval`) and at its slices (`flowHypsL_local`): the clause (R0) of the readings at
a detached site (`islandR0_reach`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey) (rail : Letter → Bool)
  (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐦𝐚𝐭𝐞" => tablePerm_dual D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail tbl
set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)


variable {X R ex rail tbl}

variable (hU : ∀ l us vs e, tbl l us vs = some e → Expr.Untwisted (𝐓𝐋𝐔).σ e)
  (hFo : ∀ l us vs e, tbl l us vs = some e → ForcedRBy (𝐋𝐍) e)

include hU hFo in
/-- **The clause (R0) at a reached island site**: at a pair reached from the roots (the private root read at the lift
`1` from the empty input) whose private subterm is the evaluation of a detached node (the island core after the leg of
the bank wire beside the identity of the empty word), the private reading is a reading of the private subterm at its
slices, with the private table clause, when the private root has a consistent labelling agreeing with the turn tuple
of an oracle fitting the turn coordinates under the strip condition, the reached sites keep their letters, the reached
private composites are not local tensors read at once, the tables of the private subterm ask the strip and leaf
conditions, and the private subterm is typed and valued with its base facts. -/
theorem islandR0_reach [(plusTDatum X R ex).PrincipalReaders] {d : ℕ}
    (code : (plusTDatum X R ex).Perms ↪ Fin d) (hr : ∀ a, (plusRD X R ex).readerCount a ≤ d)
    (hrT : ∀ a, (plusTDatum X R ex).readerCount a ≤ d)
    (leafL stripL : ℕ → Bool) (ws : WordProgram) (c : CExpr (plusRD X R ex).signature)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws c = some (E, ps))
    (A : SelAlg (plusTDatum X R ex)) (O : ℕ → A.Sel) (Q' : CExpr (plusRD X R ex).signature → A.Sel → Prop)
    (hfit : OracleFits (turnCoords (𝐗) (𝐜𝐮) ws) A O
      (fun g σ => StripPairW (S := (plusRD X R ex).signature) ws stripL g (A.den σ) ∧ Q' g σ) c 0)
    (y : List (Fin d)) (ℓ : Expr.Labels (plusTDatum X R ex).Perms (fun a => (plusRD X R ex).readerCount a) E.2.2)
    (hc : (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) 𝐚𝐜𝐭
      (fun a => (plusRD X R ex).readerCount a) 1 E.2.2 ℓ)
    (hw : Agrees code hr E.2.2 ℓ (wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) c) (oracleTurns hrT A O c 0))
    {act' : Equiv.Perm 𝐕 → (plusTDatum X R ex).Perms → (plusTDatum X R ex).Perms}
    {couponOutL : Equiv.Perm 𝐕 → Fin (plusRD X R ex).signature.coupons → (plusTDatum X R ex).Perms →
      TSel (fun a => (plusRD X R ex).readerCount a) → TSel (fun a => (plusRD X R ex).readerCount a)}
    {X₀ : CompressedExpansion (plusRD X R ex).signature} {ws₀ : WordProgram}
    {letterCup₀ : ∀ a : Letter, OExpr (plusRD X R ex).signature [] [X₀.letterOf a, X₀.letterOf (dualLetter a)]}
    {tabF₀ tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin d) →
      TSel (fun a => (plusRD X R ex).readerCount a) → TSel (fun a => (plusRD X R ex).readerCount a)}
    {y₀ t₀ : List (Fin d)} {spec : ℕ → Bool}
    {Site : CExpr (plusRD X R ex).signature → CExpr (plusRD X R ex).signature → Prop}
    {c₀ : CExpr (plusRD X R ex).signature} {G G' : List CToken}
    {carries : Fin (plusRD X R ex).signature.coupons → Bool}
    (hlo : (𝐗).letterOf = X₀.letterOf)
    (hroot : ∀ e ∈ wordNodesFrom c₀ 0 0, SameOK X₀ (𝐗) ws₀ ws letterCup₀ (𝐜𝐮) tabF₀ tabF e.2.2)
    (hsiteL : ∀ {e e' : CExpr (plusRD X R ex).signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ}
        {ρ : Equiv.Perm 𝐕} {σ : TSel (fun a => (plusRD X R ex).readerCount a)},
      PairReachT (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act' couponOutL X₀ (𝐗) ws₀ ws letterCup₀ (𝐜𝐮) tabF₀ y₀ t₀ spec Site c₀ G c G' 1 []
        e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ →
      Site e e' → inLettersC (𝐗) ws e' = inLettersC X₀ ws₀ e ∧ outLettersC (𝐗) ws e' = outLettersC X₀ ws₀ e)
    (hnt : ∀ {f g f' g' : CExpr (plusRD X R ex).signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : Equiv.Perm 𝐕} {σ : TSel (fun a => (plusRD X R ex).readerCount a)},
      PairReachT (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act' couponOutL X₀ (𝐗) ws₀ ws letterCup₀ (𝐜𝐮) tabF₀ y₀ t₀ spec Site c₀ G c G' 1 []
        (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      (occReadNode carries f' g' || occReadLeg carries f' g') = false)
    {e₀ e : CExpr (plusRD X R ex).signature} {Ae Ae' : List CToken} {vb₀ vb tb₀ tb ob₀ ob lo₀ lo : ℕ}
    {ρ : Equiv.Perm 𝐕} {σ₀ : TSel (fun a => (plusRD X R ex).readerCount a)}
    (hp : PairReachT (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act' couponOutL X₀ (𝐗) ws₀ ws letterCup₀ (𝐜𝐮) tabF₀ y₀ t₀ spec Site c₀ G c G' 1 []
      e₀ Ae e Ae' vb₀ vb tb₀ tb ob₀ ob lo₀ lo ρ σ₀)
    (h3 : TablesAtV (𝐗) ws (𝐜𝐮) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws)
      (fun _ _ _ l s _ => stripL l = true → (portWordAt ws s).length = 3) ρ e vb tb)
    (hL : TablesAtV (𝐗) ws (𝐜𝐮) (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (fun _ vb tb l s t' => LeafCondAt (X := 𝐗) (ws := ws)
      (letterCup := 𝐜𝐮) (leafL := leafL) (y := y) (t := oracleTurns hrT A O c 0) vb tb l s t') ρ e vb tb)
    {inProgram : CExpr (plusRD X R ex).signature → Equiv.Perm 𝐕}
    (hactOne : ∀ t, act' t 1 = 1) (I : IslandPorts (plusRD X R ex).signature)
    (hDl : ∀ Z, leafL (I.labDl Z) = true) (hSl : ∀ Y, leafL (I.labSl Y) = false) (hDp : leafL I.labDp = false)
    (hCl : leafL I.labCl = false) (hCu : leafL I.labCu = false)
    (hdec : ∀ l kd, I.dec l = some kd → (plusRD X R ex).signature.input kd = [] ∧ carries kd = false)
    (hcap : turnCoords (𝐗) (𝐜𝐮) ws (.cap I.aV) = []) (haV : (portWordAt ws I.aV).length = 1)
    (hEm : portWordAt ws I.empty = []) (ha : (portWordAt ws (I.a, false)).length = 1)
    {pN : ℕ × Bool} {g : GTree} {core : CExpr (plusRD X R ex).signature} (hcore : islandCore I pN g = some core)
    (leg : CExpr (plusRD X R ex).signature)
    (hleg : (∃ a, leg = .read a) ∨ (∃ a, leg = .select [a]) ∨ ∃ q, leg = .identity q)
    (pE pE' : ℕ × Bool) (hpE : portWordAt ws pE = [])
    (he : e = .tensor (.identity pE) (.comp (.tensor leg (.identity pE')) core))
    (couponLettersL : ∀ (ρ : Equiv.Perm 𝐕) k (g : (plusTDatum X R ex).Perms)
      (tu : TSel (fun a => (plusRD X R ex).readerCount a)),
      tu.letters = (plusRD X R ex).signature.input k → (couponOutL ρ k g tu).letters = (plusRD X R ex).signature.output k)
    (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    (occVal : ℕ → Fin d) (σ : TSel (fun a => (plusRD X R ex).readerCount a))
    (htyp : LetTyped (𝐗) ws e)
    (hTV : TablesValL (𝐗) ws (𝐜𝐮) (privTabC X R ex rail tbl leafL stripL ws) tabF tabOrig tabSteps e)
    (hB : FlowBase (𝐗) ws (𝐜𝐮) y (oracleTurns hrT A O c 0) occVal e vb tb σ)
    (hpos : nVars leg = 1 → σ.pos 0 = slotVal y vb) :
    (𝐓𝐋𝐔).FlowHypsL (𝐡𝐫𝐝) code act' inProgram (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) couponOutL carries
      (privTabC X R ex rail tbl leafL stripL ws) tabF (fun i => occVal (vb + i)) ρ e 0 0 ((y.drop vb).take (nVars e))
      (((oracleTurns hrT A O c 0).drop tb).take (nTurns (𝐗) ws (𝐜𝐮) e)) σ := by
  obtain ⟨σ', hsub⟩ := privSubFlow_reachT_sites (tabF' := tabF) (carries' := carries) (y' := y)
    (t' := oracleTurns hrT A O c 0) hlo hroot hsiteL hnt hp
  have hS := islandSlots_privSite hU hFo code hr hrT leafL stripL ws c hE A O Q' hfit y ℓ hc hw hsub h3 hL
  subst he
  exact flowHypsL_local (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act' inProgram (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) couponOutL carries
    (privTabC X R ex rail tbl leafL stripL ws) tabF y (oracleTurns hrT A O c 0) occVal
    (flowHypsL_islandEval (𝐓𝐋𝐔) (𝐡𝐫𝐝) code act' inProgram (EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) couponOutL carries
      (privTabC X R ex rail tbl leafL stripL ws) tabF leafL y (oracleTurns hrT A O c 0) occVal couponLettersL tabOrig
      tabSteps hactOne I hDl hSl hDp hCl hCu hdec hcap haV hEm ha hcore leg hleg pE pE' hpE ρ vb tb σ htyp hTV hB hS
      hpos)

end SymPlGH.Paper.Section14Record
