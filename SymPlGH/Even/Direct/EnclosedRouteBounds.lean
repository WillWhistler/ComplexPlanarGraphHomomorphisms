module

public import SymPlGH.Even.Direct.EnclosedRouteAt
public import SymPlGH.Even.Direct.EnclosedPetals
public import SymPlGH.Even.Direct.Route.RouteTag4
public import SymPlGH.Even.Direct.TerminalRange

/-!
# The enclosed strands, the letters keyed by their own copies and the circle cuts of the route

Lemmas 14.23, 14.34, 14.36 and 14.37
(Lemma 14.34: every strand has a chosen start, at an end or at a cut of a circle; the starts are
polynomially many).

The cores of tags 0, 1 and 2 add no enclosed strand, and the cores of tags 3 and 4 at most `tag3EnclosedBound` and
`tag4EnclosedBound` (`routeEnclosedHalf_tag3`, `routeEnclosedHalf_tag4`), bounds polynomial in the size of the input.
So the enclosed strands of the replay at the route are polynomially many, from the cores of the five tags at a design
with the invariant of the route whose seed has polynomially many (`routeEnclosedPolynomial_cores`), and at the design
of the route at its constants (`routeEnclosedAt`). The respelled final states carry the facts of the terminal
segments, so the letters keyed by their own copies are polynomially many (`routeRepLettersPolynomial_cores`,
`routeRepLettersAt`), covered by the unary bound of a budget program of the input (`routeRepLettersBudgetAt`); so are
the circle cuts of every rail (`routeCircleCutsAtRail`), the cut list without a rail among them
(`routeNoRailCutsBudgetAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner
open scoped NumberField BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-! ## From the cores of the five tags -/

section Cores

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {kG d : ℕ}

end Cores

/-! ## At the design of the route -/

section At

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The enclosed strands of the respelled final states of the route are polynomially many** (Lemmas 14.23 and 14.34):
the seed has polynomially many, the retirement adds at most six times the bound on the encoded length of the good
states, the cores of tags 0, 1 and 2 add none and those of tags 3 and 4 at most `tag3EnclosedBound` and
`tag4EnclosedBound`, polynomial bounds. -/
theorem routeEnclosedAt :
    EnclosedPolynomial (routeDesignAt X d Cp finite) (routeCutListOne X) (routeCutTsrc X) := by
  have halves := route_core_halves_at X d Cp finite
  have htab := (routeTableInputs X).fuseTables_correct (fixed := X.fixed) (finite := X.finite) (route_fd X)
    (routeTyping X) rfl
  obtain ⟨FR, vacOne, vacTypes⟩ := routeFusionFacts X
  have hn : PolynomiallyBoundedBy (inputMeasure fun x : Input D => dartShore x) (InputBits D).size :=
    (polynomiallyBoundedBy_refl _).add (polynomiallyBounded_inputDarts _)
  have hH := (PolynomiallyBoundedBy.const 2).mul (polynomiallyBounded_traceLength (D := D))
  have hS := (polynomiallyBounded_seed (routeDesignAt X d Cp finite).seed).1
  have once : ∀ x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active), cut.physicalTag = 3 →
      ∀ s, routeGood X (routeΛ X) (routeC X d) (fun x => dartShore x) (routeDesignAt X d Cp finite) x clock s →
      StateDenotes (routeTable X (routeTyping X)) ((routeDesignAt X d Cp finite).seed.run x).1
        (liveMapAt (fun x => dartShore x) x clock) s.1 →
      ∀ v ∈ s.1.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1.1 (routeCutListOne X) (routeCutTsrc X) :=
    fun _ _ _ _ _ _ good _ => tablesOnce_of_shaped _ _ (routeCutListOne X) good.typed.2.2.2
      (routeCoreNodup X (routeTyping X))
  exact routeEnclosedAt_of_halves X d Cp finite
    (polynomiallyBounded_tag3EnclosedBound (T := routeTable X (routeTyping X)) (InputBits D).size (routeC X d) _ _ _
      hn hH hS)
    (polynomiallyBounded_tag4EnclosedBound (T := routeTable X (routeTyping X)) (InputBits D).size (routeC X d) _ _ _
      hn hH hS)
    (routeEnclosedHalf_tag3 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ htab
      (routeReplayLedger X d).correct FR vacOne vacTypes
      (fun s step => replayDesign_core3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s step) once)
    (routeEnclosedHalf_tag4 X (routeTableInputs X).fuseTables (routeReplayLedger X d).lt _ htab
      (routeReplayLedger X d).correct FR vacOne vacTypes (routeTyping_decTyped X rfl rfl)
      (fun s step => tag4CP_run _ _ _ s step) (halves 4))

/-- **The letters keyed by their own copies of the respelled final states of the route are polynomially many**
(Lemma 14.34): each is a start of an enclosed strand. -/
theorem routeRepLettersAt :
    PolynomiallyBoundedBy (fun x => (KeyRuns.repLetters (routeCutListOne X) (routeCutTsrc X)
      (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length) (InputBits D).size :=
  repLettersPolynomial_of_enclosed (routeEnclosedAt X d Cp finite) (routeFinal_segFacts X d Cp finite)

/-- **The unary bound of a budget program of the input covers the letters keyed by their own copies of the respelled
final states of the route** (Theorem 14.1 and Lemma 14.37). -/
theorem routeRepLettersBudgetAt :
    ∃ c e : ℕ, ∀ x, (KeyRuns.repLetters (routeCutListOne X) (routeCutTsrc X)
      (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
        ((budgetProgram (InputBits D) c e).run x).length :=
  repLetters_le_budget (InputBits D) (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1)
    (routeRepLettersAt X d Cp finite)

/-- **The circle cuts of every rail of the respelled final states of the route are polynomially
many** (Lemmas 14.23, 14.34, 14.36 and 14.37): each is a start of an enclosed strand. The rail of
the route and the cut list without a rail
are among them. -/
theorem routeCircleCutsAtRail (rail : Letter → Bool) :
    CircleCutsPolynomial (routeDesignAt X d Cp finite) (routeCutListOne X) (routeCutTsrc X) rail :=
  circleCutsPolynomial_of_enclosed rail (routeEnclosedAt X d Cp finite) (routeFinal_within X d Cp finite)

/-- **The cut list without a rail of the respelled final states of the route is covered by the unary bound of a budget
program of the input** (Theorem 14.1 and Lemmas 14.36 and 14.37). -/
theorem routeNoRailCutsBudgetAt :
    ∃ c e : ℕ, ∀ x, (circleCuts (routeCutListOne X) (routeCutTsrc X) (fun _ => false)
      (respellState ((routeDesignAt X d Cp finite).replay.run x).1)).length ≤
        ((budgetProgram (InputBits D) c e).run x).length :=
  circleCuts_le_budgetProgram (fun _ => false) (InputBits D)
    (fun x => respellState ((routeDesignAt X d Cp finite).replay.run x).1)
    (routeCircleCutsAtRail X d Cp finite (fun _ => false))

end At

end SymPlGH.Record.Direct
