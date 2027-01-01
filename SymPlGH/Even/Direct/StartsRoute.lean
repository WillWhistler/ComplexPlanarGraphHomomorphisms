module

public import SymPlGH.Even.Direct.LegsRoute

/-!
# The letters and the starts at the listed starting ends of the route

See Lemma 14.34. The letter and the
start at every listed starting end are computed from its representative (`slsProgram`, the program of the letter and the
start mapped over the list). At the route, with the cuts of the circles and the free legs listed with the
representatives of their strands (`cutsRP`, `legsRP`), the program gives at every listed start the letter and the
start of the decorated replay (`slsP_route`): at the starts of the coupon nodes and the reads at the owners by their
places on the ribbons, at the cuts and the legs by the representatives of their strands.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)

/-- **The letters and the starts at a list of starting ends with representatives** as a program, input
`(state, list)`. -/
def slsProgram : Program (MacroState × List (CutGraph.CEnd × CutGraph.StartRep)) CutGraph.SLT
    (prodBitEncoding macroStateBits CutGraph.cERLB) CutGraph.sLetB :=
  mapWithProgram (projectSecond macroStateBits CutGraph.cERLB)
    (CutGraph.startLettersProgram.comp ((inProgram (projectFirst macroStateBits CutGraph.cERLB)).fanout
      (entProgram CutGraph.cERB)))

/-- Running the program `slsProgram` on `(p, l)` returns `l.map fun sr => CutGraph.startLettersProgram.run
(p, sr)`. -/
theorem slsProgram_run (p : MacroState) (l : List (CutGraph.CEnd × CutGraph.StartRep)) :
    slsProgram.run (p, l) = l.map fun sr => CutGraph.startLettersProgram.run (p, sr) := by
  simp only [slsProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, inProgram_run, entProgram_run, projectFirst_run,
    projectSecond_run]

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB)
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)

/-- **The letters and the starts at the listed starting ends of the route** (Lemma 14.34): with the cuts of
the circles and the free legs listed with the representatives of their strands, the program gives at every listed
start the letter and the start of the decorated replay. -/
theorem slsP_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hL : ∀ l, listOneP.run l = LO l) (TP : TablePieces LO TS)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hr_p : ∀ a, railP.run a = routeRail X a)
    {I : OrbitIds LO TS (routeRail X)} (O : OrbitIdPrograms I) {B : List Unit} (ns : List StrandStart)
    (hB : (circleCuts LO TS (routeRail X) (respellState p)).length ≤ B.length) :
    slsProgram.run (respellState p, CutGraph.startsRepList ns (respellState p) ((cutsRP piecesP listOneP O).run
        (B, respellState p))
      ((legsRP piecesP listOneP (routeArgProgram X listOneP) railP (CutGraph.legWindow X) (TT).transportLabel).run
        (respellState p))) =
      (CutGraph.startsRepList ns (respellState p) ((cutsRP piecesP listOneP O).run (B, respellState p))
        ((legsRP piecesP listOneP (routeArgProgram X listOneP) railP (CutGraph.legWindow X) (TT).transportLabel).run
          (respellState p))).map fun sr =>
        ((CutGraph.endLetter (routeDeco X p) (respellState p) sr.1).1,
          (CutGraph.endLetter (routeDeco X p) (respellState p) sr.1).2.1) := by
  rw [slsProgram_run]
  refine List.map_congr_left fun sr hsr => ?_
  unfold CutGraph.startsRepList at hsr
  rcases List.mem_append.mp hsr with hsr | hlegs
  · rcases List.mem_append.mp hsr with hports | hcuts
    · rw [CutGraph.startLettersProgram_run (respellState p) sr.1 sr.2
        fun y hy => absurd hy (CutGraph.rep_port_of_mem _ hports y)]
      exact CutGraph.startLetterOf_portStarts_route X hT hprobes typed hlabels hLC hports
    · obtain ⟨cr, hcr, rfl⟩ := List.mem_map.mp hcuts
      dsimp only
      obtain ⟨ha, hb⟩ := (cutsRP_route piecesP listOneP X hT hprobes typed hlabels hL TP hP O hB).2 cr hcr
      rw [CutGraph.startLettersProgram_run (respellState p) _ _ ha]
      exact hb
  · obtain ⟨ha, hb⟩ :=
      (legsRP_route piecesP listOneP railP X hT hprobes typed hlabels hLC hL TP hP hr_p).2 sr hlegs
    rw [CutGraph.startLettersProgram_run (respellState p) _ _ ha]
    exact hb

end Route

end StrandProg

end SymPlGH.Record.Direct
