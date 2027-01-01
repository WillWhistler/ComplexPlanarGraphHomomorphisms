module

public import SymPlGH.Even.Direct.Route.RouteCutRail
public import SymPlGH.Even.Direct.BandIdPrograms

/-!
# The cut test of the route as a program

Lemma 14.34 (in replay only old letters are retained, and a start
reader is applied directly on the indicated letter) and Lemma 14.34 (the interval calculation on the doubled ends).

The circles of the route are cut at old letters only (`routeCutRail`), and the old letters are the letters below the
number of the letters of the route (`routeCutRail_eq`), so the cut test is one comparison (`routeCutRailP`,
`routeCutRailP_route`), closed under the dual (`routeCutRailProgram_dual`). With it the orbit identifier programs of the
route (`JoinProg.routeIdPrograms`) give the first read cap letters of the identifiers of the circles of the route cut at
its old letters (`routeCutIdPrograms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (leP leP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)

/-- **The cut test as a program** (Section 12): the letter `a` is free of cuts iff its number is at least `n`;
one comparison. -/
def routeCutRailP (n : ℕ) : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB :=
  leP (natProgram n) (projectFirst _ _)

/-- Running the program `routeCutRailP n` on `a` returns `decide (n ≤ a.1)`. -/
@[simp] theorem routeCutRailProgram_run (n : ℕ) (a : Letter) : (routeCutRailP n).run a = decide (n ≤ a.1) := by
  simp [routeCutRailP]

/-- The cut test is closed under the dual: the dual letter keeps the name. -/
theorem routeCutRailProgram_dual (n : ℕ) (a : Letter) :
    (routeCutRailP n).run (dualLetter a) = (routeCutRailP n).run a := by
  simp

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The cut test of the route is the program at the number of its letters** (Section 12). -/
theorem routeCutRailP_route : (routeCutRailP (routeLetters X).letterCount).run = routeCutRail X :=
  funext fun a => by rw [routeCutRailProgram_run, routeCutRail_eq]

/-- **The orbit identifier programs of the route at its cut test** (Lemma 14.34): the band systems of the doubled ends
with the pieces of the letter sources, the cut test read by `routeCutRailP`, list `1` by `listOneP` and the kinds of
the cores by `tagP`. -/
def routeCutIdPrograms (transportLabel : ℕ) (tagP : Program ℕ ℕ NB NB) (coreOf : ℕ → Option CoreKind)
    {listOne : ℕ → Bool} (listOneP : Program ℕ Bool NB BB) (hL : ∀ l, listOneP.run l = listOne l)
    (htag : ∀ l, tagP.run l = JoinProg.coreTag (coreOf l)) :
    OrbitIdPrograms (routeOrbitIds transportLabel coreOf listOne (routeCutRailP (routeLetters X).letterCount).run) :=
  JoinProg.routeIdPrograms transportLabel tagP coreOf (routeCutRailP (routeLetters X).letterCount) listOneP hL htag

end Route

end SymPlGH.Record.Direct
