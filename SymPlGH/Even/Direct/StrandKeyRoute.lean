module

public import SymPlGH.Even.Direct.StrandKeyProgram
public import SymPlGH.Even.Direct.StrandArg
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.CircleCutsProgram

/-!
# The searches of a strand at the route

See Lemma 14.34. At the respelled terminal states of the route, whose owners are typed for their circles
(`routeOwner_circleTyped`), the programs compute at every letter of an owner recipe the first place of the target on
its strand, the first letter of its strand, its direction under the labelling of the owner and its key
(`portIndexProgram_route`, `strandRepProgram_route`, `ownerDirProgram_route`, `letterKeyProgram_route`); the transports
are read as the tables of list `1` with the label of the transport (`routeArgProgram`, `routeArgProgram_spec`), the only tables of
the route shifting their letters by one (`letterSrcAt_shift_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB eqP andP andP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)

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

/-- **The test of the transports of the route**: a table of list `1` with the label of the transport. -/
def routeArgProgram (listOneP : Program ℕ Bool NB BB) : Program ℕ Bool NB BB :=
  andP listOneP (eqP (Program.identity NB) (natProgram (routeTable X (routeTyping X)).transportLabel))

/-- **The test of the transports reads the tables of list `1` shifting their letters by one.** -/
theorem routeArgProgram_spec (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = LO l) (l : ℕ) :
    (routeArgProgram X listOneP).run l = true ↔ LO l = true ∧ ∀ n m j, TS l n m j = if j = 0 then none else some (j - 1) := by
  rw [letterSrcAt_shift_iff]
  simp only [routeArgProgram, andP_run, eqP, Program.comp_run, Program.fanout_run, equal_run, Program.identity_run, natProgram_run,
    hL, Bool.and_eq_true, decide_eq_true_eq]

/-- **The owners of a respelled terminal state of the route are typed for their circles.** -/
theorem routeOwner_circleTyped {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped (respellState p).1.1 LO TS :=
  circleTyped_of_segFacts (route_seg_facts X hT hprobes typed hlabels)
    (respellState_tablesOnce _ _ p hT.wellFormed.recipes
      (tablesOnce_of_shaped _ _ _ typed.2.2.2 (routeCoreNodup X (routeTyping X))))

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB)

/-- **The key of a letter of an owner recipe at the route** (Lemma 14.34). -/
theorem letterKeyProgram_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hL : ∀ l, listOneP.run l = LO l) (TP : TablePieces LO TS)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2)
    {r : Expr} (hr : v.1 = .inr r) {x : ℕ × ℕ} (hx : x ∈ r.addresses.flatMap (Expr.posWord (respellState p).1.1)) :
    (letterKeyProgram listOneP piecesP (routeArgProgram X listOneP)).run (respellState p, x) =
      letterKey LO TS (respellState p) v r x :=
  letterKeyProgram_run listOneP piecesP (routeArgProgram X listOneP) TP hL hP (routeArgProgram_spec X listOneP hL)
    (route_seg_facts X hT hprobes typed hlabels) hv hr (routeOwner_circleTyped X hT hprobes typed hlabels v hv r hr) hx

end Route

end StrandProg

end SymPlGH.Record.Direct
