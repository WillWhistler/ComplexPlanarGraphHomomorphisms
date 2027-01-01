module

public import SymPlGH.Even.Direct.Route.RouteEnvWalks
public import SymPlGH.Even.Direct.Route.RouteTextExpand
public import SymPlGH.Even.Direct.Route.RouteTextDomainFrame
public import SymPlGH.Even.Direct.Route.RouteFinalLeaves

/-!
# The text of the route and the expression of the walk have one expansion

Lemmas 14.34 and 14.36.

The arity of the record of the text is read off any expression with the expansion of the text
(`textBlockArity_of_expand`). At every input the text of the route at its cuts, at the respelled final state, and the
expression of an entry over the compressed program of the walk have one expansion (`routeEnv_hexp`:
`routeText_expandVars_route`, the port addresses moving to the compressed program with their words by
`routeCompactDecoWP_ports`), so the arity of the record of the text is the number of legs of the blocks of the
variables of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The arity of the record of the text -/

section Arity

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
  (X : CompressedExpansion (C₀.datum f conj).signature) (wsOf : MacroState → WordProgram)
  (cOf : MacroState → CExpr (C₀.datum f conj).signature)

/-- **The arity of the record of the text is read off an expression with the expansion of the text**: the sum of the
widths of the kinds at the lifts of its variables. -/
theorem textBlockArity_of_expand (p : MacroState) {ws : WordProgram} {c : CExpr (C₀.datum f conj).signature}
    {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hexp : CExpr.expandVars X (wsOf p) (cOf p) = CExpr.expandVars X ws c)
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e₀⟩, ps)) :
    textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf p =
      ∑ j, (routeLiftedU C f conj s C₀).textWidth laws hq e₀ (CExpr.selectOf X ws hE) j :=
  textBlockArity_eq C C₀ s laws hq X wsOf cOf p (hexp.trans hE)

end Arity

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg
open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

set_option quotPrecheck false

local notation "LO" => (routeTableSide X).NT.listOne
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "PF" x:max => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "PFf" => fun x => ((routeDesignAt X d Cp finite).replay.run x).1
local notation "HP" => routeReaders_pos X (routeML X)
local notation "TPr" => letterSrcTablePieces (transportLabel := TL) (coreOf := CO) LO

/-- **The text of the route and the expression of the walk at an input have one expansion**
(Lemma 14.34): `routeText_expandVars_route` at the compressed program of the cut graph and the table of its
address map, the port addresses moving with their words (`routeCompactDecoWP_ports`). -/
theorem routeEnv_hexp (x : Input D) :
    CExpr.expandVars (routeCompileX X) (EvenDatumCore.routeWordsC (routeCutsOf X) (respellState (PF x)))
        (routeCompileC X (routeCutsOf X) (respellState (PF x))) =
      CExpr.expandVars (routeCompileX X)
        (eraseDecorated (routeFamPf X PFf HP (fun _ => TPr) (routeEnvSs X d Cp finite) (routeEnvRd X d Cp finite)
          (routeEnvS X d Cp finite) x))
        (routeFamCf X PFf HP (routeEnvS X d Cp finite) x) := by
  have hSk := routeEnvS_ok X d Cp finite x (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
  have hBk := routeEnvS_budget X d Cp finite x (routeFinal_terminal X d Cp finite x)
    (routeFinal_probes X d Cp finite x) (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
  have hrun := KeyRuns.routeCompactDecoWP_run X (routeEnvKeyProgram X) (routeEnvBd X d Cp finite x) hSk hBk
  refine routeText_expandVars_route X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_leafHistory X d Cp finite x) HP _ (fun a ha => ?_)
  have h := KeyRuns.routeCompactDecoWP_ports X (routeFinal_terminal X d Cp finite x) (routeFinal_probes X d Cp finite x)
    (routeFinal_typed X d Cp finite x) (routeFinal_ownerLabels X d Cp finite x)
    (routeFinal_labelComponents X d Cp finite x) (routeEnvKeyProgram X) (routeEnvBd X d Cp finite x) hSk hBk a ha
  simp only [KeyRuns.compactPcWP, KeyRuns.compactPhiWP, Program.comp_run, projectFirst_run, projectSecond_run,
    hrun] at h
  exact h

end Route

end SymPlGH.Record.Direct
