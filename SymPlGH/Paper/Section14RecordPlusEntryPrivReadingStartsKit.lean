module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingStarts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLiftsKit
public import SymPlGH.Paper.Section14RecordPlusEntryKitForcedAdded
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksKit
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitReads
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# The start readers of the translated labels at the kit (Section 14.10, Lemma 14.47; Lemma 14.37)

At the kit of the route, the label of the start of a run of `D⁺` read as the label of the private copy of its variable
has in the evaluation expression the start datum of the public variable (`kit_varStart_privVarOf_startLabel`): the
inclusions and the equality tensors are forced, no listed readout is, the decoders face the listed readouts, and the
island cores keep the start data of the readers (`kit_island_pairLifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ} (c₁ : Fin d)
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hσ in
/-- **The translated label of a start reads the public start datum at the kit**: for a start `x` of a run of `D⁺`
carrying a variable, the label of the private copy of its variable has in the evaluation expression the letter and
the lift of the public variable in `D⁺`. -/
theorem kit_varStart_privVarOf_startLabel (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more) (Lt : ℕ → Prop)
    (hwt : r.WellTyped K) (hcov : r.Covered (𝐂) K)
    (hc : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r)).isSome)
    {x : ℕ × ℕ} (hx : Record.isVarLetter (𝐂) K r x = true) (a₀ : Fin 𝐐.R.letters) (k : ℕ) :
    varStart TL (outPC TL 𝐐.X ((𝐂).plusProgram r.program ++ more)) a₀
        (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2
        (Record.privVarOf (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
          (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1
          (Record.startLabel (𝐂) K r x), k) =
      varStart TL (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) a₀ (Record.plusD (𝐂) K r)
        (Record.startLabel (𝐂) K r x, k) := by
  have hmemi : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w → (𝐂).NodeCovered r.program K (.detached t w) := by
    intro i t w hi
    have hlt : i < r.exprs.length := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
      cases hi
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  refine varStart_privVarOf_startLabel (𝐂) 𝐄 K r TL (kitForced X 𝐁 𝐕) c₁ more Lt hwt hcov hK
    (fun m k hm h => kitForced_inclusion_letter X 𝐁 𝐕 m k hm h)
    (fun s k h => by
      rcases h with h | h | h
      · exact kitForced_eqOne X 𝐁 𝐕 s h
      · exact kitForced_eqDup X 𝐁 𝐕 s h
      · exact kitForced_eqTwo X 𝐁 𝐕 s h)
    (fun s k kk h => kit_readout_not_forced X 𝐁 𝐕 s k kk h)
    (fun s k => plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕 s k)
    (fun env i t w incl rest r₁ tcl core hi hnode heval =>
      kit_readsAligned_detached X K r hb (Record.runStarts (𝐂) K r) (startsAux_runStarts (𝐂) K r) env i t w incl rest
        r₁ tcl core hi (hmemi i t w hi) hnode heval)
    ?_ hc hc' hE hx a₀ k
  intro i t w env c c'' hi h1 h2 hEc
  obtain ⟨⟨Ec, pc⟩, hEc'⟩ := Option.isSome_iff_exists.mp hEc
  exact kit_island_pairLifts X TL c₁ hσ K hK r hb more hmore env hi (hmemi i t w hi) h1 h2
    (letTyped_of_expandVars 𝐐.X ((𝐂).plusProgram r.program) c hEc')

end Kit

end SymPlGH.Paper.Section14Record
