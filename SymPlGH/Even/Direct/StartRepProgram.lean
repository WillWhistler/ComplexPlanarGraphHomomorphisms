module

public import SymPlGH.Even.Direct.StartRepKey
public import SymPlGH.Even.Direct.CircleCutsComp

/-!
# The representatives of the strands as programs and the cuts of the circles with them

See Lemma 14.34. The
representative of the strand of a letter of an owner (`keyRep`) is computed from the first place of the target on the
strand and the first letter of the strand (`repOfProgram`, `repOfProgram_run`): the place of the target is found on the
ribbon of its port by the walk over the ports (`getD_flatMap_portPlaces`). The cuts of the circles, computed within a
unary bound (`circleCutsProgram`), are paired with the representatives of their strands (`cutsRP`): at the route their
first entries are the cuts and, at the end of each cut, the letter and the start read from its representative are
those of the decorated replay (`cutsRP_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-- **The places of the ports of a node at a place of its target**: the place on the ribbon of the port, reflected at a
dual port. -/
theorem getD_flatMap_portPlaces (p : MacroState) (qs : List (ℕ × Bool)) (k : ℕ)
    (hk : k < (qs.map (CutGraph.portLen p)).sum) :
    (qs.flatMap (portPlaces p)).getD k (0, 0) =
      if (portPos (CutGraph.portLen p) qs k).1.2 then
        ((portPos (CutGraph.portLen p) qs k).1.1,
          CutGraph.portLen p (portPos (CutGraph.portLen p) qs k).1 - 1 - (portPos (CutGraph.portLen p) qs k).2)
      else ((portPos (CutGraph.portLen p) qs k).1.1, (portPos (CutGraph.portLen p) qs k).2) := by
  have hL : ∀ q ∈ qs, (portPlaces p q).length = CutGraph.portLen p q := by
    intro q _
    unfold portPlaces CutGraph.portLen
    split_ifs <;> simp
  rw [getD_flatMap_portPos (portPlaces p) (CutGraph.portLen p) (0, 0) qs hL k hk]
  obtain ⟨-, hi⟩ := portPos_lt (CutGraph.portLen p) qs k hk
  generalize portPos (CutGraph.portLen p) qs k = pp at hi ⊢
  obtain ⟨⟨e, b⟩, i⟩ := pp
  simp only at hi ⊢
  have hlen : (macroWord p.1 e).length = CutGraph.portLen p (e, b) := rfl
  unfold portPlaces
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hi)]
    simp
  · simp only [↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hi), List.getElem_reverse]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, hlen]

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB RB optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- **The representative at a letter of a recipe word** as a program. -/
def virtRepProgram (y : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) :
    Program I CutGraph.StartRep eI CutGraph.startRepBits :=
  Program.ofEncodedWord CutGraph.startRepBits ((encodeAsBits CutGraph.repSumB).comp ((sumInr _ _).comp y))
    (fun i => .virt (y.run i)) fun _ => rfl

/-- Running the program `virtRepProgram y` on `i` returns `.virt (y.run i)`. -/
@[simp] theorem virtRepProgram_run (y : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (i : I) :
    (virtRepProgram y).run i = .virt (y.run i) := rfl

end Generic

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB)

/-- **The representative of the strand of a letter of an owner** as a program, input `(state, letter)`: the place of
the first place of the target on the strand, on the ribbon of its port, or the first letter of the strand. -/
def repOfProgram : Program KIn CutGraph.StartRep KInB CutGraph.startRepBits :=
  let res : Program (ℕ × KIn) ((ℕ × ℕ) × Bool) JB CutGraph.EndB :=
    portEndP (inProgram sctxProgram) (inProgram ((projectSecond _ RB).comp vertProgram)) (entProgram NB)
  optCase (portIndexProgram piecesP listOneP) 0
    (CutGraph.portRepProgram ((projectFirst NB NB).comp ((projectFirst _ BB).comp res))
      ((projectSecond NB NB).comp ((projectFirst _ BB).comp res)))
    (virtRepProgram (strandRepProgram piecesP listOneP))

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)

/-- **The program computes the representative of the strand of a letter of an owner** (Lemma 14.34). -/
theorem repOfProgram_run (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) {p : MacroState} (hF : SegFacts listOne tsrc p) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Expr} (hr : v.1 = .inr r) (hct : r.CircleTyped p.1.1 listOne tsrc) {x : ℕ × ℕ}
    (hx : x ∈ r.addresses.flatMap (Expr.posWord p.1.1)) :
    (repOfProgram piecesP listOneP).run (p, x) = CutGraph.keyRep listOne tsrc p v r x := by
  have hw := (mem_addresses_of_mem hx).1
  have hav := addrVertex_eq hF.nodup hv hr hw
  unfold repOfProgram CutGraph.keyRep
  rw [optCase_run, portIndexProgram_run piecesP listOneP TP hP hL hF hv hr hct hx]
  cases hk : portIndex listOne tsrc p.1.1 r x with
  | none =>
      simp only
      rw [virtRepProgram_run, strandRepProgram_run piecesP listOneP TP hP hL hF hv hr hct hx]
  | some k =>
      simp only
      obtain ⟨y, b, hyb, -⟩ := portIndex_some hk
      have hk1 : k < (v.2.map (CutGraph.portLen p)).sum := by
        rw [← tgtEnds_length_eq hF hv hr, Expr.tgtEnds, List.length_map]
        exact (List.getElem?_eq_some_iff.mp hyb).1
      simp only [CutGraph.portRepProgram_run, Program.comp_run, projectFirst_run, projectSecond_run]
      rw [portEndP_run (inProgram sctxProgram) (inProgram ((projectSecond _ RB).comp vertProgram)) (entProgram NB) (k, (p, x)) (p := p) (v := v)
          (by simp) (by simp [hav]) (by simpa using hk1), getD_flatMap_portPlaces p v.2 k hk1]
      simp only [entProgram_run]
      by_cases hb : (portPos (CutGraph.portLen p) v.2 k).1.2 = true <;> simp only [hb, ↓reduceIte, Bool.false_eq_true]

/-- **The cuts of the circles with the representatives of their strands** as a program, input `(B, state)` with `B` a
unary bound of the number of cuts. -/
def cutsRP {rail : Letter → Bool} {I : OrbitIds listOne tsrc rail} (O : OrbitIdPrograms I) :
    Program (List Unit × MacroState) (List ((ℕ × ℕ) × CutGraph.StartRep)) circleInB
      (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) CutGraph.startRepBits)) :=
  mapWithProgram (circleCutsProgram O) ((entProgram (prodBitEncoding NB NB)).fanout
    ((repOfProgram piecesP listOneP).comp ((inProgram (projectSecond CompileProg.UB CompileProg.MSB)).fanout
      (entProgram (prodBitEncoding NB NB)))))

/-- Running the cuts program returns the circle cuts with their representatives. -/
theorem cutsRP_run {rail : Letter → Bool} {I : OrbitIds listOne tsrc rail} (O : OrbitIdPrograms I) (B : List Unit)
    (p : MacroState) :
    (cutsRP piecesP listOneP O).run (B, p) =
      ((circleCutsProgram O).run (B, p)).map fun c => (c, (repOfProgram piecesP listOneP).run (p, c)) := by
  simp only [cutsRP, mapWithProgram_run, Program.fanout_run, Program.comp_run, entProgram_run, inProgram_run, projectSecond_run]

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

/-- **The representative at an end of a letter of an owner at the route** (Lemma 14.34): computed by the
program, a first letter of the representative is a letter of a recipe word, and the letter and the start read from it
are those of the decorated replay. -/
theorem repOfProgram_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hL : ∀ l, listOneP.run l = LO l) (TP : TablePieces LO TS)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2)
    {r : Expr} (hr : v.1 = .inr r) {x : ℕ × ℕ} (hx : x ∈ Expr.positions (respellState p).1.1 r) (b : Bool) :
    (∀ y, (repOfProgram piecesP listOneP).run (respellState p, x) = .virt y →
        y.1 ∈ recipeAddrs (respellState p) ∧ y.2 < ((respellState p).1.1.word y.1).length) ∧
      CutGraph.startLetterOf (respellState p) (.own x b) ((repOfProgram piecesP listOneP).run (respellState p, x)) =
        ((CutGraph.endLetter (routeDeco X p) (respellState p) (.own x b)).1,
          (CutGraph.endLetter (routeDeco X p) (respellState p) (.own x b)).2.1) := by
  have hF := route_seg_facts X hT hprobes typed hlabels
  rw [repOfProgram_run piecesP listOneP TP hP hL hF hv hr (routeOwner_circleTyped X hT hprobes typed hlabels v hv r hr)
    hx]
  exact ⟨fun y hy => CutGraph.keyRep_virt hv hr hx hy,
    CutGraph.startLetterOf_keyRep (NT := (routeTableSide X).NT) (rail := routeRail X) hF hv hr hx b⟩

/-- **The cuts of the circles with their representatives at the route** (Lemma 14.34): within a unary bound
of their number, the first entries are the cuts of the circles, and at the end of each cut a first letter of its
representative is a letter of a recipe word and the letter and the start read from the representative are those of
the decorated replay. -/
theorem cutsRP_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hL : ∀ l, listOneP.run l = LO l) (TP : TablePieces LO TS)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) {I : OrbitIds LO TS (routeRail X)}
    (O : OrbitIdPrograms I) {B : List Unit}
    (hB : (circleCuts LO TS (routeRail X) (respellState p)).length ≤ B.length) :
    (∀ y, y ∈ ((cutsRP piecesP listOneP O).run (B, respellState p)).map Prod.fst ↔
        y ∈ circleCuts LO TS (routeRail X) (respellState p)) ∧
      ∀ cr ∈ (cutsRP piecesP listOneP O).run (B, respellState p),
        (∀ y, cr.2 = .virt y → y.1 ∈ recipeAddrs (respellState p) ∧ y.2 < ((respellState p).1.1.word y.1).length) ∧
        CutGraph.startLetterOf (respellState p) (.own cr.1 false) cr.2 =
          ((CutGraph.endLetter (routeDeco X p) (respellState p) (.own cr.1 false)).1,
            (CutGraph.endLetter (routeDeco X p) (respellState p) (.own cr.1 false)).2.1) := by
  have hcuts := circleCutsProgram_run O (routeRail_dual X) (routeOwner_circleTyped X hT hprobes typed hlabels) hB
  rw [cutsRP_run, hcuts]
  refine ⟨fun y => by simp [List.map_map], fun cr hcr => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcr
  obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc
  unfold nodeCircleCuts at hcv
  split at hcv
  · simp at hcv
  · rename_i r hr
    have hx := Expr.capLetters_sub_positions _ _ ((Expr.mem_circleCutsOf _ _ _ _).mp hcv).1
    have h := repOfProgram_route piecesP listOneP X hT hprobes typed hlabels hL TP hP hv hr hx false
    dsimp only
    exact h

end Route

end StrandProg

end SymPlGH.Record.Direct
