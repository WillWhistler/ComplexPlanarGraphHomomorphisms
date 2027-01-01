module

public import SymPlGH.Evaluation.Odd.Phase.CornerCoords
public import SymPlGH.Evaluation.Odd.Phase.CheckEntries
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep

/-!
# The compressed corner tables of a word of pieces

Lemma 15.24 (a basis of `D_I T_I` made of projected ambient basis
vectors is kept, with the ordinary matrix `M_0 := (D u)(D v)^*` on the compressed right module; a polynomial list
of pairs `(A_j, B_j)`, `A_j` realised on `D T` and `B_j` on `ω(D)(…)`, spans the graph of the change of
coordinates on the neutral states of `D H_T D`, a linear combination using the same coefficients on both
sides; the ordinary matrix `P_0 := (D u)(D u)^*` on the compressed right module is the
neutral state `D P D` in the physical chart).

The tables of Steps 2–3 at a word of pieces `U` are read in a *physical chart*: an `ι`-semilinear map
`Φ` from the operators of the physical word `U.map base` to vectors of a length `E` over `L′` (the
entries of the compressed matrices on `D T`). A neutral state `f` of the corner acts on `T` by
`act f`; the chart of this action determines the realized image `ω′ f` linearly over `L′` (a map `Ψ`,
the change of coordinates of Step 3). `CornerTablesAt` states that a table is: the chart rows of the
actions of the members of the canonical family cut by the corner projection `D`, in the order of
`familyIndex`; the chart rows of the block components `M_α` (physical operators, not states); the
charts of the actions of the two cut densities.

`cornerTables_rows`: from such a table, when the cut members are corner states and the two cut densities
lie in their span over the record field (Step 3), the rows are the table of explicit vectors of Step 4
and they satisfy the transfer hypothesis and the two density systems of `Solve.phaseSolveProgram_exact`
for any two checking functionals (`CornerCoords.transfer`, `CornerCoords.solution_of_mem_span`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open SymPlGH.Evaluation.Odd.Phase (CornerCoords)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws)

/-- The action of the passages is additive. -/
theorem act_add' (U : List (Fin V.pieces)) (y y' : R.OMap [] (R.jflat V.base U)) :
    act laws V.pass U (y + y') = act laws V.pass U y + act laws V.pass U y' := by
  unfold RecordDatum.act
  rw [ocomp_add_right, otensor_add_left, ocast_add, ocomp_add_right, ocast_add]

/-- **The action of the states of a word on the physical word**, as a linear map. -/
def actLin (U : List (Fin V.pieces)) :
    R.OMap (R.jflat V.base []) (R.jflat V.base U) →ₗ[L.K] R.OMap (U.map V.base) (U.map V.base) where
  toFun := act laws V.pass U
  map_add' y y' := V.act_add' U y y'
  map_smul' c y := act_smul V U c y

end VerificationData

variable {V : VerificationData R laws} {P : PhaseRecipe R laws} (Rz : PhaseRealization V P)

/-- **The corner states** of a word for a corner projection `D`: realized states fixed by the cut by `D`
on both sides. -/
def PhaseRealization.CornerState (U : List (Fin V.pieces)) (D : V.NMor [] U)
    (f : R.OMap (R.jflat V.base []) (R.jflat V.base U)) : Prop :=
  f ∈ Rz.dom [] U ∧ ∃ g : V.NMor [] U, g.1 = f ∧ V.cornerCut D g = g

variable (V) in
/-- **The cut members of the canonical family** (Section 15), in the order of `familyIndex`: the
canonical placement cut by `D` on both sides, zero where the class counts do not fit. -/
def cutMembers {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool)) (U : List (Fin V.pieces))
    (cls : Fin U.length → C) (D : V.NMor [] U) : List (R.OMap (R.jflat V.base []) (R.jflat V.base U)) :=
  (familyIndex gens.length U.length bs).map fun nb =>
    ((V.canonicalPlacement U cls gens nb).map fun m => (V.cornerCut D m).1).getD 0

/-- **The compressed corner tables at a word of pieces** (Section 15): a physical
chart `Φ` of the operators of the word with values in vectors of length `E` over `L′`, read back on the
corner by an `L′`-linear `Ψ` (`Ψ (Φ (act f)) = ω′ f` for every corner state `f`), and the table of the
chart rows of the cut members, of the block components `Ms` and of the actions of the two cut densities
`Pst`, `Qst`. -/
def CornerTablesAt {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool)) (U : List (Fin V.pieces))
    (cls : Fin U.length → C) (D : V.NMor [] U) (Pst Qst : R.OMap (R.jflat V.base []) (R.jflat V.base U))
    {a' : ℕ} (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (tab : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)) : Prop :=
  ∃ (E : ℕ) (Φ : R.OMap (U.map V.base) (U.map V.base) →ₛₗ[P.ι] (Fin E → P.L'.K))
    (Ψ : (Fin E → P.L'.K) →ₗ[P.L'.K] SiteMatrix P.L'.K (pieceSites V.spin V.parity) [] U),
    (∀ f, Rz.CornerState U D f → Ψ (Φ (act laws V.pass U f)) = Rz.omega' [] U f) ∧
    tab = ((List.ofFn fun e : Fin E => List.ofFn fun j : Fin (cutMembers V gens bs U cls D).length =>
          Φ (act laws V.pass U (cutMembers V gens bs U cls D)[j]) e,
        List.ofFn fun e : Fin E => List.ofFn fun α => Φ (Ms α) e),
      (List.ofFn (Φ (act laws V.pass U Pst)), List.ofFn (Φ (act laws V.pass U Qst))))

end SymPlGH.Evaluation.Odd.Record
