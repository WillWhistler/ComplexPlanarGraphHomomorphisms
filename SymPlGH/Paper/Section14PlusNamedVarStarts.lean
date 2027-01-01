module

public import SymPlGH.Paper.Section14PlusTableRead
public import SymPlGH.Even.Direct.Route.RouteDomainFrame
public import SymPlGH.Paper.Section14PlusNamedCtxChecks

/-!
# The starts of the variables of the text of `D⁺` as a program (proof of Lemma 14.36)

A tuple of the table of the closed text of `D⁺` is the concatenation of the blocks of its variables, the block of the
variable `j` of the width `textWidth j` of its kind at the lifts. The kinds of the variables are a program on the input
(`plusKDP`), so the starts of the blocks are a program (`plusVarStartsP`): at the outcome, the start of the variable
`j` is the sum of the widths of the variables before it (`plusVarStartsP_run`), and the position `i` of the block of
`j` is its start plus `i` (`plusVarStartsP_pos`); the start of a variable with a nonempty block lies inside the tuple
(`plusVarStartsP_lt_arity`). A list of pairs of sides whose positions are indices of variables is moved to the starts of
their blocks by a program (`pairsAtStartsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

/-- The code legs of the slots of the expansion. -/
local notation "𝐂𝐋𝐒" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))

/-- The widths of the blocks of the variables of a closed text of the expansion of a record. -/
local notation "𝐖" => (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).textWidth
  (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X))
    (runWs X Cp r) hE)

/-- **The starts of the blocks of the variables of the text of `D⁺`**, as a program on the input. -/
def plusVarStartsP : Program (Input D) (List ℕ) (InputBits D) (listBitEncoding natBitEncoding) :=
  (blockStartsProgram (𝐂𝐋𝐒).kindWidth).comp (plusKDP X S)

/-- **At the outcome the start of the variable `j` is the sum of the widths of the variables before it.** -/
theorem plusVarStartsP_run {x : Input D} {r : Record} {root : ℕ} (hout : (S.pieces.run x).outcome = some (r, root))
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) :
    (plusVarStartsP X S).run x = List.ofFn fun j : Fin ps.length => SymPlGH.Evaluation.Summation.blockStart 𝐖 j := by
  rw [plusVarStartsP, Program.comp_run, plusKDP_run X S x r root hout hE, blockStartsProgram_run,
    blockStartsOf_ofFn]
  rfl

/-- **The position `i` of the block of the variable `j`** is the start of `j` printed by the program plus `i`. -/
theorem plusVarStartsP_pos {x : Input D} {r : Record} {root : ℕ} (hout : (S.pieces.run x).outcome = some (r, root))
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) (j : Fin ps.length) (i : Fin (𝐖 j)) :
    ((plusVarStartsP X S).run x).getD j 0 + i = (finSigmaFinEquiv (⟨j, i⟩ : (j : Fin ps.length) × Fin (𝐖 j)) : Fin (∑ j, 𝐖 j)).val := by
  rw [plusVarStartsP_run X S hout hE, SymPlGH.Evaluation.Summation.finSigmaFinEquiv_val,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- **The start of a variable with a nonempty block lies inside the tuple of the input.** -/
theorem plusVarStartsP_lt_arity {x : Input D} {r : Record} {root : ℕ}
    (hout : (S.pieces.run x).outcome = some (r, root))
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) {j : ℕ} (hj : j < ps.length) (hw : 0 < 𝐖 ⟨j, hj⟩) :
    ((plusVarStartsP X S).run x).getD j 0 < plusFoldArity X S x := by
  have h := plusVarStartsP_pos X S hout hE ⟨j, hj⟩ ⟨0, hw⟩
  have hlt := (finSigmaFinEquiv (⟨⟨j, hj⟩, ⟨0, hw⟩⟩ : (j : Fin ps.length) × Fin (𝐖 j)) : Fin (∑ j, 𝐖 j)).isLt
  show _ < plusTextArity X (plusFoldText X S x)
  rw [plusFoldText_eq X S hout hE]
  simp only [Nat.add_zero] at h
  exact h ▸ hlt

/-! ## Sides at the starts of variables -/

section Starts

variable {C : Type} {bits : BitEncoding C} {d : ℕ}

/-- A side whose position is the index of a variable, moved to the start of the block of the variable. -/
def sideAtStarts (starts : List ℕ) (e : CtxSide d) : CtxSide d := (e.1, starts.getD e.2.1 0, e.2.2)

variable (bits)

/-- A side read at the starts printed by `startsP`, as a program on the side and the context. -/
def sideAtStartsP (startsP : Program C (List ℕ) bits (listBitEncoding natBitEncoding)) :
    Program (CtxSide d × C) (CtxSide d) (prodBitEncoding (ctxSideBits d) bits) (ctxSideBits d) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout
    ((EvenProg.getDP ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
      (startsP.comp (projectSecond _ _)) 0).fanout
      ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))))

theorem sideAtStartsP_run (startsP : Program C (List ℕ) bits (listBitEncoding natBitEncoding)) (e : CtxSide d)
    (x : C) : (sideAtStartsP bits startsP).run (e, x) = sideAtStarts (startsP.run x) e := by
  simp [sideAtStartsP, sideAtStarts, EvenProg.getDP_run]

/-- **The pairs of sides at the starts of their variables**, as a program. -/
def pairsAtStartsP (startsP : Program C (List ℕ) bits (listBitEncoding natBitEncoding))
    (varPairsP : Program C (List (CtxSide d × CtxSide d)) bits (listBitEncoding (ctxPairBits d))) :
    Program C (List (CtxSide d × CtxSide d)) bits (listBitEncoding (ctxPairBits d)) :=
  SymPlGH.Record.Direct.CoreProg.mapWithProgram varPairsP
    (((sideAtStartsP bits startsP).comp (((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _))).fanout
      ((sideAtStartsP bits startsP).comp (((projectSecond _ _).comp (projectFirst _ _)).fanout (projectSecond _ _))))

theorem pairsAtStartsP_run (startsP : Program C (List ℕ) bits (listBitEncoding natBitEncoding))
    (varPairsP : Program C (List (CtxSide d × CtxSide d)) bits (listBitEncoding (ctxPairBits d))) (x : C) :
    (pairsAtStartsP bits startsP varPairsP).run x =
      (varPairsP.run x).map fun e => (sideAtStarts (startsP.run x) e.1, sideAtStarts (startsP.run x) e.2) := by
  simp only [pairsAtStartsP, SymPlGH.Record.Direct.CoreProg.mapWithProgram_run, Program.fanout_run,
    Program.comp_run, projectFirst_run, projectSecond_run, sideAtStartsP_run]

end Starts

end SymPlGH.Paper.Section14Record
