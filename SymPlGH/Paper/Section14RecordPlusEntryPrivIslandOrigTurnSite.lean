module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnKitClosed
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigSite

/-!
# (R2) and the flow at a detached site from the second cups (Section 14.10; proof of Lemma 14.23)

At the kit, at a detached site read at tuples matched on the island sites with the bank start and at turn tuples in the
agreement of the second cups of the node (`kitIslandCupTA`), the links between the turn slots of the expansion holding
at the public tuple, the private origin of every output letter whose public origin is a turn slot is a turn slot of the
same value (`kit_island_R2_cup`, (R2) of Lemma 14.43's private ledger), so the outputs of the expansion of the node and
of its island core are equal when the readings are related by (R0)–(R1) (`kit_island_siteFlow_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X 𝐁 𝐕)

set_option maxHeartbeats 4000000 in
/-- **(R2) at a detached site**: at tuples matched on the island sites with the bank start and at turn tuples in the
agreement of the turn tuples of the node, the private origin of every output letter whose public origin is a turn slot is a turn slot of
the same value. -/
theorem kit_island_R2
    {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
    (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (rail : Letter → Bool)
    (hlo : (𝐗).letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
    (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
    (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
    (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)
    (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more)
    (env : ℕ → Option (CExpr 𝐐.R.signature)) {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝐂).NodeCovered r.program K (.detached t w))
    {dP dE : CExpr 𝐐.R.signature}
    (hdP : (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) env i (.detached t w) = some dP)
    (hdE : evalIsland (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r i t w =
      some dE)
    (htyp : LetTyped 𝐐.X ((𝐂).plusProgram r.program) dP)
    (letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    (ys ys' ts ts' : List (Fin d)) (hys : ys.length = nVars dP) (hys' : ys'.length = nVars dE)
    (hts : ts.length = nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup dP)
    (hts' : ts'.length = nTurns (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' dE)
    (hTA : kitIslandTA X rail letterCup letterCup' K r i t w dE ts ts')
    (hok : ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).2 ys)
    (hsrc : SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).1 ys ys')
    (hTS : TablesShape 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps dP)
    (hTS' : TablesShape (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
      (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) tabSteps' dE)
    (hTE : TabEntries (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) dE) (ρ : H) :
    ∀ k < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) dP).length, ∀ i,
      (outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) dP 0 0).getD k
        .occOut = .turn i →
      ∃ i', (outOrigins (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
        (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) dE 0 0).getD k .occOut = .turn i' ∧
        slotVal ts' i' = slotVal ts i := by
  intro k hk j hj
  have hC := kit_island_oCorrR X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r hb more hmore
    env hi hcov hdP hdE htyp letterCup letterCup' tabSteps tabSteps' ys ys' ts ts' hys hys' hts hts' hTA hok hsrc
    hTS hTS' hTE ρ k hk
  have e₁ := fst_getD_outFlowL (T := TL) (code := code) (act := act)
    (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program))
    (X := 𝐐.X) (ws := ((𝐂).plusProgram r.program)) (letterCup := letterCup)
    (tabOrig := plusTabOrig ((𝐂).plusProgram r.program)) ρ dP 0 0 ys k
  have e₂ := fst_getD_outFlowL (T := TL) (code := code) (act := act)
    (inProgram := inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (outP := outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r))
    (X := (𝐗)) (ws := (Record.evalProgram (𝐂) 𝐄 K r)) (letterCup := letterCup')
    (tabOrig := privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) ρ dE 0 0 ys' k
  obtain ⟨i', h1, -, h3⟩ := hC.turn_val (by rw [e₁]; exact hj)
  refine ⟨i', e₂.symm.trans h1, ?_⟩
  simp only [slotVal, h3]

set_option maxHeartbeats 4000000 in
/-- **(R2) at a detached site from the second cups**: at tuples matched on the island sites with the bank start and at
turn tuples in the agreement of the second cups of the node, the links between the turn slots of the expansion holding
at the public tuple, the private origin of every output letter whose public origin is a turn slot is a turn slot of
the same value. -/
theorem kit_island_R2_cup
    {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
    (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (rail : Letter → Bool)
    (hlo : (𝐗).letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
    (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
    (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
    (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)
    (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more)
    (env : ℕ → Option (CExpr 𝐐.R.signature)) {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝐂).NodeCovered r.program K (.detached t w))
    {dP dE : CExpr 𝐐.R.signature}
    (hdP : (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) env i (.detached t w) = some dP)
    (hdE : evalIsland (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r i t w =
      some dE)
    (htyp : LetTyped 𝐐.X ((𝐂).plusProgram r.program) dP)
    (letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    (carries : Fin 𝐐.R.signature.coupons → Bool)
    (ys ys' ts ts' : List (Fin d)) (hys : ys.length = nVars dP) (hys' : ys'.length = nVars dE)
    (hts : ts.length = nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup dP)
    (hts' : ts'.length = nTurns (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' dE)
    (hCup : kitIslandCupTA X rail letterCup letterCup' K r i t w dE ts ts')
    (hok : ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).2 ys)
    (hsrc : SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).1 ys ys')
    (hTS : TablesShape 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps dP)
    (hTS' : TablesShape (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
      (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) tabSteps' dE)
    (hTE : TabEntries (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) dE) (ρ : H)
    (hCl : ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ dP 0 0 ys ts) :
    ∀ k < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) dP).length, ∀ i,
      (outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) dP 0 0).getD k
        .occOut = .turn i →
      ∃ i', (outOrigins (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
        (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) dE 0 0).getD k .occOut = .turn i' ∧
        slotVal ts' i' = slotVal ts i := by
  intro k hk j hj
  have hC := kit_island_oCorrR_cup X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r hb more hmore
    env hi hcov hdP hdE htyp letterCup letterCup' tabSteps tabSteps' carries ys ys' ts ts' hys hys' hts hts' hCup hok hsrc
    hTS hTS' hTE ρ hCl k hk
  have e₁ := fst_getD_outFlowL (T := TL) (code := code) (act := act)
    (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program))
    (X := 𝐐.X) (ws := ((𝐂).plusProgram r.program)) (letterCup := letterCup)
    (tabOrig := plusTabOrig ((𝐂).plusProgram r.program)) ρ dP 0 0 ys k
  have e₂ := fst_getD_outFlowL (T := TL) (code := code) (act := act)
    (inProgram := inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (outP := outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r))
    (X := (𝐗)) (ws := (Record.evalProgram (𝐂) 𝐄 K r)) (letterCup := letterCup')
    (tabOrig := privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) ρ dE 0 0 ys' k
  obtain ⟨i', h1, -, h3⟩ := hC.turn_val (by rw [e₁]; exact hj)
  refine ⟨i', e₂.symm.trans h1, ?_⟩
  simp only [slotVal, h3]

set_option maxHeartbeats 4000000 in
/-- **The island core computes the flow of a detached site from the second cups** (S2 of Lemma 14.43's private
ledger): at the arriving right lift and input of a detached site read at tuples matched on the island sites with the
bank start, when the public reading is valued along its strands with the origins of the tables of `D⁺`, the private
reading is valued along its strands with the origins read at the leaves and the strips first, the readings are related
by (R0)–(R1), and the turn tuples are in the agreement of the second cups of the node, the outputs of the expansion of
the node and of its island core are equal; (R2) holds by the agreement. -/
theorem kit_island_siteFlow_cup
    {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
    (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (rail : Letter → Bool)
    (hlo : (𝐗).letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
    (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
    (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
    (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)
    (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more)
    (env : ℕ → Option (CExpr 𝐐.R.signature)) {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝐂).NodeCovered r.program K (.detached t w))
    {dP dE : CExpr 𝐐.R.signature}
    (hdP : (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) env i (.detached t w) = some dP)
    (hdE : evalIsland (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r i t w =
      some dE)
    (htyp : LetTyped 𝐐.X ((𝐂).plusProgram r.program) dP)
    (letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

    (hreaders : ∀ l a, RT.readerCount (TL.lo l a) = 𝐐.R.readerCount a)
    (couponOutL : H → Fin 𝐐.R.signature.coupons → RT.Perms → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount)
    (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel 𝐐.R.readerCount),
      tu.letters = 𝐐.R.signature.input k → (couponOutL ρ k g tu).letters = 𝐐.R.signature.output k)
    (carries carries' : Fin 𝐐.R.signature.coupons → Bool)
    (tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount)
    (tabC' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel 𝐐.R.readerCount → Prop) (occVal' : ℕ → Fin d)
    (ρ : H) (σ : TSel 𝐐.R.readerCount) (ys ys' ts ts' : List (Fin d)) (hys : ys.length = nVars dP)
    (hys' : ys'.length = nVars dE) (hts : ts.length = nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup dP)
    (hts' : ts'.length = nTurns (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' dE)
    (hok : ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).2 ys)
    (hsrc : SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).1 ys ys')
    (hV : FlowValL TL hreaders code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup couponOutL
      carries tabF (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ dP 0 0 ys ts σ)
    (hTS : TablesShape 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps dP)
    {E : Σ u v, OExpr 𝐐.R.signature u v} {ps : List ℕ} (hE : CExpr.expandVars (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) dE = some (E, ps))
    (hTV' : TablesValL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' tabC' tabF' (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) (fun _ _ _ => []) dE)
    (hFH : TL.FlowHypsL hreaders code act (inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
      couponOutL carries' tabC' tabF' occVal' ρ dE 0 0 ys' ts' σ)
    (hOcc : ∀ k < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) dP).length,
      (outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) dP 0 0).getD k .occOut = .occOut →
      𝐐.R.posOf (TL.flowCL hreaders code act (inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' couponOutL tabF'
        ρ dE ys' ts' σ) k =
      𝐐.R.posOf (TL.flowCL hreaders code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup couponOutL tabF
        ρ dP ys ts σ) k)
    (hCup : kitIslandCupTA X rail letterCup letterCup' K r i t w dE ts ts') :
    TL.flowCL hreaders code act (inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' couponOutL tabF' ρ dE
        ys' ts' σ =
      TL.flowCL hreaders code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup couponOutL tabF ρ dP
        ys ts σ := by
  have hR2 := kit_island_R2_cup X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r hb more hmore
    env hi hcov hdP hdE htyp letterCup letterCup' tabSteps (fun _ _ _ => []) carries ys ys' ts ts' hys hys' hts hts' hCup
    hok hsrc hTS (tablesShape_of_tablesValL _ _ _ _ _ _ _ dE hTV') (tabEntries_of_expandVars _ _ dE hE) ρ
    (closedTurns_of_flowValL hV)
  exact kit_island_siteFlow X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r hb more hmore env
    hi hcov hdP hdE htyp letterCup letterCup' tabSteps tabSteps' hreaders couponOutL couponLettersL carries carries' tabF tabF'
    tabC' occVal' ρ σ ys ys' ts ts' hys hys' hts hts' hok hsrc hV hTS hE hTV' ⟨hFH, hOcc, hR2⟩

end Kit

end SymPlGH.Paper.Section14Record
