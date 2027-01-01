module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandFlowSite

/-!
# The flow at a detached site from the origins of the island core (Section 14.10; proof of Lemma 14.23)

At the kit, at a detached site read at tuples matched on the island sites with the bank start, every output letter of
the expansion of the node in `D⁺` whose origin is not the output of an occurrence has in the island core a private
origin, not the output of an occurrence, with the same framed value (`kit_island_hOM`): a variable of the same value
with the same bijection, or a turn slot with the same bijection whose value is that of the public slot by (R2). At a
letter whose public origin is the output of an occurrence, the private origin is an unframed variable
(`kit_island_occOut_var`). So the two outputs are equal (`kit_island_siteFlow`), the private reading valued along its
strands with the origins of the private tables read at the leaves and the strips first (`privTablesValL_L_kit`).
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

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (rail : Letter → Bool)
  (hlo : (𝐗).letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
  (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
  (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)


include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 4000000 in
/-- **At a letter whose public origin is the output of an occurrence, the private origin is an unframed variable**: at
tuples matched on the island sites with the bank start, every output letter of the expansion of the node whose public
origin is the output of an occurrence (a letter written by an identity leg of a listed readout) has in the island core
as framed origin a variable with the identity (a read of the decoder of the leaf). -/
theorem kit_island_occOut_var (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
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
    (ys ys' : List (Fin d)) (hys : ys.length = nVars dP) (hys' : ys'.length = nVars dE)
    (hok : ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).2 ys)
    (hsrc : SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).1 ys ys')
    (hTS : TablesShape 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps dP)
    (hTS' : TablesShape (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
      (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) tabSteps' dE)
    (hTE : TabEntries (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) dE) (ρ : H) (k : ℕ)
    (hk : k < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) dP).length)
    (ho : (outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) dP 0 0).getD
      k .occOut = .occOut) :
    ∃ iv, (outFlowL TL code act (inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r))
      (outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
      (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) ρ dE 0 0 ys').getD k FOrig.dflt =
        (.var iv, 1) := by
  have hC := kit_island_oCorr X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r hb more hmore env hi hcov hdP hdE htyp letterCup letterCup' tabSteps tabSteps' ys ys' hys
    hys' hok hsrc hTS hTS' hTE ρ k hk
  have e₁ := fst_getD_outFlowL (T := TL) (code := code) (act := act)
    (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program))
    (X := 𝐐.X) (ws := (𝐂).plusProgram r.program) (letterCup := letterCup)
    (tabOrig := plusTabOrig ((𝐂).plusProgram r.program)) ρ dP 0 0 ys k
  rcases hC with ⟨-, h⟩ | ⟨i, i', v, h1, -⟩ | ⟨i, i', h1, -⟩
  · exact h
  · rw [e₁, ho] at h1; cases h1
  · rw [e₁, ho] at h1; cases h1

include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 4000000 in
/-- **The origins of the outputs of a detached site match** (the hypothesis `hOM` of `siteFlow_of_origins`): at tuples
matched on the island sites with the bank start, every output letter of the expansion of the node whose public origin
is not the output of an occurrence has a private origin, not the output of an occurrence, with the same framed value,
when the turn slots of public turn origins have the values of the private ones (R2). -/
theorem kit_island_hOM (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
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
    (ys ys' ts ts' : List (Fin d)) (σ : TSel 𝐐.R.readerCount) (hys : ys.length = nVars dP)
    (hys' : ys'.length = nVars dE)
    (hok : ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).2 ys)
    (hsrc : SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).1 ys ys')
    (hTS : TablesShape 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps dP)
    (hTS' : TablesShape (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
      (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) tabSteps' dE)
    (hTE : TabEntries (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) dE) (ρ : H)
    (hR2 : ∀ k < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) dP).length, ∀ i,
      (outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) dP 0 0).getD k
        .occOut = .turn i →
      ∃ i', (outOrigins (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
        (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) dE 0 0).getD k .occOut = .turn i' ∧
        slotVal ts' i' = slotVal ts i) :
    ∀ k < (outLettersC 𝐐.X ((𝐂).plusProgram r.program) dP).length,
      (outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) dP 0 0).getD k
        .occOut ≠ .occOut →
      (outOrigins (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
        (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) dE 0 0).getD k .occOut ≠ .occOut ∧
      FOrig.val (R := 𝐐.R) ys' ts' σ
          ((outFlowL TL code act (inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r))
            (outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
            (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) ρ dE 0 0 ys').getD k FOrig.dflt) =
        FOrig.val (R := 𝐐.R) ys ts σ
          ((outFlowL TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
            (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup
            (plusTabOrig ((𝐂).plusProgram r.program)) ρ dP 0 0 ys).getD k FOrig.dflt) := by
  intro k hk ho
  have hC := kit_island_oCorr X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r hb more hmore env hi hcov hdP hdE htyp letterCup letterCup' tabSteps tabSteps' ys ys' hys
    hys' hok hsrc hTS hTS' hTE ρ k hk
  have e₁ := fst_getD_outFlowL (T := TL) (code := code) (act := act)
    (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program))
    (X := 𝐐.X) (ws := (𝐂).plusProgram r.program) (letterCup := letterCup)
    (tabOrig := plusTabOrig ((𝐂).plusProgram r.program)) ρ dP 0 0 ys k
  have e₂ : ((outFlowL TL code act (inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r))
      (outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
      (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) ρ dE 0 0 ys').getD k FOrig.dflt).1 =
      (outOrigins (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup'
        (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) dE 0 0).getD k .occOut :=
    fst_getD_outFlowL ρ dE 0 0 ys' k
  rcases hC with ⟨h, -⟩ | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3⟩
  · rw [e₁] at h; exact absurd h ho
  · refine ⟨by rw [← e₂, h2]; exact PosSrc.noConfusion, ?_⟩
    unfold FOrig.val
    rw [h1, h2, h5]
    simp only [PosSrc.val, slotVal, h3, h4]
  · obtain ⟨i'', hi'', hv⟩ := hR2 k hk i (by rw [← e₁]; exact h1)
    rw [← e₂, h2] at hi''
    obtain rfl := PosSrc.turn.inj hi''
    refine ⟨by rw [← e₂, h2]; exact PosSrc.noConfusion, ?_⟩
    unfold FOrig.val
    rw [h1, h2, h3]
    simp only [PosSrc.val]
    rw [hv]

omit hσ in
/-- **The tables of the island core of a detached site have their values at the origins read at the leaves and the
strips first**, when the island core has an expansion and its leaf tables are on the words of the leaves. -/
theorem privTablesValL_L_kit (K : RecordKit) (r : Record) {dE : CExpr 𝐐.R.signature}
    (cr : Fin 𝐐.R.signature.coupons → Bool) {E : Σ u v, OExpr 𝐐.R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) dE = some (E, ps))
    (hLN : LeafNodesAt (coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
      (plusIslandI_Zs X 𝐁) (Record.evalProgram (𝐂) 𝐄 K r) dE) :
    TablesValL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) (letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
        ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)))
      (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X 𝐁 𝐕)
        (coreLeafL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
        (coreStripL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (Record.evalProgram (𝐂) 𝐄 K r)
        (d := d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X 𝐁 𝐕) (Record.evalProgram (𝐂) 𝐄 K r)) (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r))
      (fun _ _ _ => []) dE :=
  privTablesValL_L rail _ cr dE hE (privTablesPassL_kit rail _ cr dE hE hLN) hLN

include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 4000000 in
/-- **The island core computes the flow of a detached site** (S2 of Lemma 14.43's private ledger): at the arriving
right lift and input of a detached site read at tuples matched on the island sites with the bank start, when the
public reading is valued along its strands with the origins of the tables of `D⁺`, the private reading is valued along
its strands with the origins read at the leaves and the strips first, and the readings are related by (R0)–(R2), the
outputs of the expansion of the node and of its island core are equal. -/
theorem kit_island_siteFlow (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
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
    (hIR : IslandReadings TL hreaders code act couponOutL 𝐐.X (𝐗) ((𝐂).plusProgram r.program) (Record.evalProgram (𝐂) 𝐄 K r) letterCup letterCup' carries' tabC' tabF
      tabF' (plusTabOrig ((𝐂).plusProgram r.program)) (privIslandTabOrigL X 𝐁 𝐕 rail (Record.evalProgram (𝐂) 𝐄 K r)) occVal' ρ σ dP dE ys ys' ts ts') :
    TL.flowCL hreaders code act (inPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (outPC TL (𝐗) (Record.evalProgram (𝐂) 𝐄 K r)) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' couponOutL tabF' ρ dE
        ys' ts' σ =
      TL.flowCL hreaders code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup couponOutL tabF ρ dP
        ys ts σ := by
  have hV' := flowValL_of_hyps (tabSteps := fun _ _ _ => []) couponLettersL ys' ts' dE ρ 0 0 σ
    (letTyped_of_expandVars _ _ dE hE) hTV' hIR.1
  have hout := (kit_island_topCL X TL code act (𝐗) hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r hb more hmore
    env hi hcov hdP hdE htyp).2.1
  exact siteFlow_of_origins hys hys' hts hts' hV hV' hout hIR.2.1
    (kit_island_hOM X TL code act rail hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K hK r hb more hmore env hi hcov
      hdP hdE htyp letterCup letterCup' tabSteps (fun _ _ _ => []) ys ys' ts ts' σ hys hys' hok hsrc hTS
      (tablesShape_of_tablesValL _ _ _ _ _ _ _ dE hTV') (tabEntries_of_expandVars _ _ dE hE) ρ hIR.2.2)

end Kit

end SymPlGH.Paper.Section14Record
