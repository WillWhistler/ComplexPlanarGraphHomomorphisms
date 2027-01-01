module

public import SymPlGH.Even.Direct.Cut.CutPositionsRouteP
public import SymPlGH.Even.Direct.BandIdPrograms
public import SymPlGH.Even.Direct.EndRoute
public import SymPlGH.Even.Direct.Cut.CutOwnerTablesRoute
public import SymPlGH.Even.Direct.DerivedExprTables

/-!
# The program of the positions with sharing of the route on its tables

See Lemmas 14.34 and 14.37. The programs of the
tables of the route enter the program of the positions with sharing (`positionsRouteW`): the rails of the route by one
comparison (`routeRailP`), list `1` by the node tables, the kinds of the cores by a program of their tags with their
codes (`kdOfTagProgram`), the pieces of the letter sources by `letterSrcPiecesProgram`,
the identifiers of the orbits of the doubled ends by the band systems at the rails (`routeRailIdPrograms`) and the
letters read by the node tables. At the route its output holds the compact form of the instrumented elimination
(`positionsRouteW_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms ifProgram ifProgram_run sSB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct.TrackW (TrackNodeTables trackNodeTablesBits NodeWindowPrograms ExprTables RecipeTablesOK
  derivedExprTables derivedExprTables_of derivedExprTables_vertexOK)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The code of the kind of a core from its tag -/

/-- **The code of the kind of a core from its tag**: `1` at a strip, `2` at a leaf, `0` otherwise. -/
def kdOfTagProgram (tagP : Program ℕ ℕ NB NB) : Program ℕ ℕ NB NB :=
  ifProgram (isNatProgram tagP 1) (natProgram 1) (ifProgram (isNatProgram tagP 4) (natProgram 2) (natProgram 0))

/-- Under `htag`, running the program `kdOfTagProgram tagP` on `l` returns `coreKindCode (coreOf l)`. -/
theorem kdOfTagProgram_run {tagP : Program ℕ ℕ NB NB} {coreOf : ℕ → Option CoreKind}
    (htag : ∀ l, tagP.run l = JoinProg.coreTag (coreOf l)) (l : ℕ) :
    (kdOfTagProgram tagP).run l = coreKindCode (coreOf l) := by
  simp only [kdOfTagProgram, ifProgram_run, isNatProgram_run, natProgram_run, htag]
  rcases coreOf l with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

/-! ## At the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The rails of the route as a program** (Lemma 14.24): the two letters after the letters of the route. -/
def routeRailP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB :=
  ifProgram (isNatProgram (projectFirst _ _) (routeLetters X).letterCount) (constant _ BB true)
    (isNatProgram (projectFirst _ _) ((routeLetters X).letterCount + 1))

/-- Running the program `routeRailP X` on `a` returns `routeRail X a`. -/
theorem routeRailProgram_run (a : Letter) : (routeRailP X).run a = routeRail X a := by
  have h1 : (projectFirst NB BB).run a = a.1 := projectFirst_run _ _ _
  simp only [routeRailP, ifProgram_run, isNatProgram_run, constant_run, routeRail]
  rw [h1]
  by_cases h : a.1 = (routeLetters X).letterCount
  · simp [h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact decide_eq_decide.mpr (or_iff_right h).symm

/-- The node tables of the route read the letters of its expansion. -/
theorem readLetter_run_route {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (x : Letter) :
    P.readLetter.run x = ((XE).letterOf x).val := by
  rw [P.readLetter_run]
  rfl

/-- **The orbit identifier programs of the route at its rails** (Lemma 14.34): the band systems of the doubled ends with
the pieces of the letter sources, the rails read by `routeRailP`, list `1` by the node tables and the kinds of the
cores by `tagP`. -/
def routeRailIdPrograms {b : ℕ} (P : NodeTablePrograms (routeTableSide X).NT b) (tagP : Program ℕ ℕ NB NB)
    (htag : ∀ l, tagP.run l = JoinProg.coreTag (CO l)) : OrbitIdPrograms (routeOrbitIds TL CO LO (routeRail X)) := by
  have h : (routeRailP X).run = routeRail X := funext (routeRailProgram_run X)
  exact h ▸ JoinProg.routeIdPrograms TL tagP CO (routeRailP X) P.listOne P.listOne_run htag

/-- **The facts of the tables at the leaves of the owners of the route, at the tables of the decorated replay**: at the
respelled terminal state, at the finite table `routeTableXt` with the bounds `routeTableBw` and `routeLeafBound`, and at
the tables of the word nodes and of the input words read off the tables of the expressions of the decorated replay,
when the coupons of list `1` of the owners are transports, COPY or island cores at the words of their kinds and no
owner holds COPY. -/
theorem keySegFacts_derived_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hs : routeShapes X p) (hpos : ∀ a, 0 < (RD).readerCount a) {b : ℕ}
    (P : NodeTablePrograms (routeTableSide X).NT b) (hb : 1 ≤ b)
    (hcases : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      c.1 ∈ routeCoreListOne TT (TT).transportLabel (TT).islandLabel →
      c.1 = (TT).transportLabel ∨ (c.1 = (TT).L.copy ∧ (respellState p).1.1.word c.2.1 = [] ∧
        OnOneStrand TT (routeTyping X).rail ((respellState p).1.1.word c.2.2)) ∨
      ∃ k, CO c.1 = some k ∧ coreShapeAt TT (routeTypes TT (routeKeyData X (routeTyping X)).couponType
        (routeKeyData X (routeTyping X)).extraTypes) (TT).islandLabel k
          ((respellState p).1.1.word c.2.1, (respellState p).1.1.word c.2.2))
    (hnocopy : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 ≠ (TT).L.copy) :
    ∀ v r, (vertexAt (respellState p) v).1 = .inr r →
      KeySegFacts XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (respellState p) (routeTableXt X hpos)
        (routeTableBw X) (routeLeafBound X)
        (wcTabW (routeTableSide X).NT b (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p))
        (iwTabW (routeTableSide X).NT (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p))
          (respellState p)) r := by
  intro v r hr
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hg := derivedExprTables_of (routeTableSide X).NT (fun _ => routeRecipeDatum X p) b (respellState p)
  have hok : ∀ v r, (vertexAt (respellState p) v).1 = .inr r → RecipeTablesOK b (routeDeco X p) (respellState p)
      (derivedExprTables (fun _ => routeRecipeDatum X p) b (respellState p)) r := fun v r hr => by
    have h := derivedExprTables_vertexOK (routeTableSide X).NT (fun _ => routeRecipeDatum X p) b (respellState p)
      (vertexAt_mem _ (lt_of_vertexAt_inr hr))
    unfold ExprTables.VertexOK at h
    rw [hr] at h
    exact h
  obtain ⟨hcaps, hcp⟩ := wcTabW_facts P hb hg hSF.ports.addrs hok hr
  exact KeySegFacts.of0 (keySegFacts0_route X hT typed hs hpos hcases hnocopy v r hr)
    (fun a ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).1)
    (fun a ha => (recipeWords_route X hT hprobes typed hlabels hLC hr ha).2) hcaps hcp
    (iwTabW_facts hg hSF.ports.addrs hok hr)

end Route

end CutGraph

end SymPlGH.Record.Direct
