module

public import SymPlGH.Evaluation.Odd.Record.JoinTop
public import SymPlGH.Evaluation.Odd.Record.PhaseActionLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The compressed corner tables at a member of the phase calculation

Lemma 15.24.

At a member `C` of the phase calculation over an abstract action: the compressed densities of a state and a costate
(`PhaseComp.stateDensity`, `PhaseComp.costateDensity`), the action matrices of the states (`PhaseComp.stateMat`), the
family of a list of labels (`PhaseComp.labelFamily`), the vectors of the tree state and of the cap system
(`PhaseComp.stateVecs`, `PhaseComp.costateVecs`), the cut by a corner state (`PhaseComp.cornerCut`), the block
components (`PhaseComp.cornerBlockComponent`), the data of the realization condition
(`PhaseComp.Realizes`, with its tree and cup states),
the compressed corner tables in a chart over the record field (`PhaseComp.CornerTablesAtL`) and the four table
statements of Steps 1–3 (`PhaseComp.JoinTreePrinter`, `PhaseComp.CutMemberTables`, `PhaseComp.CapSystemTables`,
`PhaseComp.CornerTablesFromTuples`), for a given list of cut members of the canonical family at every word, class map
and corner projection.

`PhaseComp.cornerTablesFromTuples_of_printer`: the compression from the printer of the labels and of the
vector tables of the tree state, the tables of the cut members and the vector tables of the cap system, given the class
averages at the member (`hfacts`), the squares of the vector tables at the keys of the root (`hsq`),
the block components
in the corner (`hpair`) and the corner tables in the pairing chart of a corner family in columns (`hcols`), all as in
Lemma 15.24.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix RawProductPair rawProductPairBits)
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)

/-! ## Densities, action matrices and the vectors of the trees -/

/-- The compressed density `P_U (e t t^*) P_U` of a state at the member. -/
def stateDensity (U : List (Fin V.pieces)) (t : R.OMap [] (U.map V.base)) : R.OMap (U.map V.base) (U.map V.base) :=
  ocomp laws (pieceProj laws V.reader C.comp U)
    (ocomp laws (ocut R C.comp (ocomp laws t (oadj laws t))) (pieceProj laws V.reader C.comp U))

/-- The compressed density `P_U (e c^* c) P_U` of a costate at the member. -/
def costateDensity (U : List (Fin V.pieces)) (c : R.OMap (U.map V.base) []) :
    R.OMap (U.map V.base) (U.map V.base) :=
  ocomp laws (pieceProj laws V.reader C.comp U)
    (ocomp laws (ocut R C.comp (ocomp laws (oadj laws c) c)) (pieceProj laws V.reader C.comp U))

variable {C}

/-- The matrix at the unit of the action of a state. -/
abbrev stateMat (U : List (Fin V.pieces)) (y : C.NMor [] U) :
    Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K :=
  atUnit (R.regAlgebra laws) (A.act U y.1)

/-- **The family of a list of labels**: the ambient vectors of the labels cut by the action of a state. -/
def labelFamily (U : List (Fin V.pieces)) (D : C.NMor [] U) (labs : List (List (ℕ × ℕ))) :
    Fin labs.length → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
  fun j => stateMat U D * ambVec laws (U.map V.base) (labs.get j)

variable (C)

/-- **The vectors of the tree state**: `Π u`, then `z_α u` for the block idempotents. -/
def stateVecs (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :=
  (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * VerShared.stateVec (V := V) x U hU) ::
    List.ofFn fun α => PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) (blockIdem α) *
      VerShared.stateVec (V := V) x U hU

/-- **The vector of the cap system**: `Π c^*`, the cap system read on the selected pieces. -/
def costateVecs (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :=
  [atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * VerShared.costateVec (V := V) x U hU]

/-- The block component `1_α M_0` with `M_0 = (D u)(D Π v)^*` on the physical word of a word of pieces over the word of
a shaped input, the action of the corner projection `D` on both sides, cut by the central element `z`. -/
def cornerBlockComponent (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word)
    (D : C.NMor [] U) (z : R.Reg → L.K) : R.OMap (U.map V.base) (U.map V.base) :=
  ocut R z (ocomp laws (A.act U D.1)
    (ocomp laws (ocomp laws (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels))
      (ocomp laws (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels))
        (pieceProj laws V.reader C.comp U))) (A.act U D.1)))

/-! ## The data of the realization condition at the member -/

/-- **The realization condition for the product pairs of the phase data at the member** (Lemmas 15.18 and 15.24 and
Theorem 15.20): the realization at the member; a table of the pieces selected on the letters at their reader slots,
the piece at a slot of a letter of a piece sitting at that slot; the word of pieces of every shaped input of the
domain of the phase data, selected on its word through the table by the transported reader slots of its tree state;
the sites read as the pieces, with the same spin dimensions on the read pieces and the spin dimension zero on the
others, the same parities and letters; a set `inputs` of shaped inputs of the domain; for
each of them the compressed densities of its tree state and of its cap system at the member are the actions of states
of the realized subcategory whose readings are multiples of the graded densities of the two block products of its pair,
the multiple vanishing only with the density; and a program printing the product pair of a shaped input of the domain
passing the gate. -/
structure Realizes (P : PhaseRecipe R laws) (E : TreeEncoding P) where
  realization : C.Realization P
  pieceWord : ShapedInput R → List (Fin V.pieces)
  pieceWord_base : ∀ x, P.dom x → (pieceWord x).map V.base = x.word
  selAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces
  selAt_slot : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (selAt a (some i)) : ℕ) = i.val
  pieceWord_sel : ∀ x, P.dom x → pieceWord x = treeSel R.slotAct (R.pieceOfTable selAt) x.tree x.treeLabels
  siteOf : Fin V.pieces → Fin P.sites.types
  spin_eq : ∀ a, C.Live a → P.sites.spin (siteOf a) = V.spin a
  spin_dead : ∀ a, ¬ C.Live a → P.sites.spin (siteOf a) = 0
  parity_eq : ∀ a k, P.sites.parity (siteOf a) k = V.parity a k
  pair_word : ∀ x, P.dom x → (P.overlapInput x).1 = (pieceWord x).map siteOf
  base_eq : ∀ a, E.base (siteOf a) = E.letterOf (V.base a)
  site_letter : ∀ a, P.siteLetter (siteOf a) = V.base a
  inputs : ShapedInput R → Prop
  inputs_dom : ∀ x, inputs x → P.dom x
  tree_spans : ∀ (x : ShapedInput R) (hx : inputs x),
    ∃ y ∈ realization.dom [] (pieceWord x),
      A.act (pieceWord x) y = C.stateDensity (pieceWord x)
        (ocast R rfl (pieceWord_base x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) ∧
      ∃ c : P.L'.K, (c = 0 → C.stateDensity (pieceWord x)
          (ocast R rfl (pieceWord_base x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) = 0) ∧
        realization.omega' [] (pieceWord x) y =
          c • gradedDensity P.conj' (pieceWord x) fun s =>
            listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 (wordIdxNats s)
  cap_spans : ∀ (x : ShapedInput R) (hx : inputs x),
    ∃ y ∈ realization.dom [] (pieceWord x),
      A.act (pieceWord x) y = C.costateDensity (pieceWord x)
        (ocast R (pieceWord_base x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) ∧
      ∃ c : P.L'.K, (c = 0 → C.costateDensity (pieceWord x)
          (ocast R (pieceWord_base x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) = 0) ∧
        realization.omega' [] (pieceWord x) y =
          c • gradedDensity P.conj' (pieceWord x) fun s =>
            listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 (wordIdxNats s)
  overlapProgram : ∀ {d : ℕ} (_code : R.Perms ↪ Fin d),
    Program (List ExprToken × List (Fin d)) (RawProductPair P.sites P.spinors.size)
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (rawProductPairBits P.sites P.spinors.size)
  overlapProgram_run : ∀ {d : ℕ} (code : R.Perms ↪ Fin d), (∀ a, R.readerCount a ≤ d) →
    ∀ x : ShapedInput R, P.dom x → x.gate →
    ∀ z : Fin (Expr.arity x.expr) → Fin d,
      Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
        (overlapProgram code).run (x.expr.tokens, List.ofFn z) = P.overlapInput x

namespace Realizes

variable {C} {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : C.Realizes P E)

/-- **The word of pieces of an input of the realization lies over its word.** -/
theorem input_base {x : ShapedInput R} (hin : Rl.inputs x) : (Rl.pieceWord x).map V.base = x.word :=
  Rl.pieceWord_base x (Rl.inputs_dom x hin)

open Classical in
/-- **The tree state of the realization condition**: at an input of the realization, the state
chosen by `tree_spans`; zero at every other
input. -/
def treeState (x : ShapedInput R) : C.NMor [] (Rl.pieceWord x) :=
  if h : Rl.inputs x then
    ⟨Classical.choose (Rl.tree_spans x h), Rl.realization.dom_le _ _ (Classical.choose_spec (Rl.tree_spans x h)).1⟩
  else ⟨0, Submodule.zero_mem _⟩

open Classical in
/-- **The cup state of the realization condition**: at an input of the realization, the state chosen
by `cap_spans`; zero at every other
input. -/
def capState (x : ShapedInput R) : C.NMor [] (Rl.pieceWord x) :=
  if h : Rl.inputs x then
    ⟨Classical.choose (Rl.cap_spans x h), Rl.realization.dom_le _ _ (Classical.choose_spec (Rl.cap_spans x h)).1⟩
  else ⟨0, Submodule.zero_mem _⟩

end Realizes

/-! ## The compressed corner tables -/

variable {C}

/-- **The corner states** of a word for a corner projection `D`: realized states fixed by the cut by `D` on both
sides. -/
def CornerState {P : PhaseRecipe R laws} (Rz : C.Realization P) (U : List (Fin V.pieces)) (D : C.NMor [] U)
    (f : R.OMap (A.nw []) (A.nw U)) : Prop :=
  f ∈ Rz.dom [] U ∧ ∃ g : C.NMor [] U, g.1 = f ∧ cornerCut D g = g

/-- **The compressed corner tables in a chart over the record field** (Section 15), for the list
`ms` of the cut members: an `L`-linear chart `φ` of the operators of the physical word with values in vectors of length
`E` over the record field, injective on the span of the actions of the cut members and of the block components, read
back on the corner by an `L′`-linear `Ψ` after `ι`, and the table of the chart rows read through `ι`. -/
def CornerTablesAtL {P : PhaseRecipe R laws} (Rz : C.Realization P) (U : List (Fin V.pieces)) (D : C.NMor [] U)
    (ms : List (R.OMap (A.nw []) (A.nw U))) (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    (tab : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)) : Prop :=
  ∃ (n : ℕ) (φ : R.OMap (U.map V.base) (U.map V.base) →ₗ[L.K] (Fin n → L.K))
    (Ψ : (Fin n → P.L'.K) →ₗ[P.L'.K] SiteMatrix P.L'.K (pieceSites V.spin V.parity) [] U),
    (∀ f, CornerState Rz U D f → Ψ (ιVec P n (φ (A.act U f))) = Rz.omega' [] U f) ∧
    (∀ X ∈ Submodule.span L.K (Set.range (fun j : Fin ms.length => A.act U ms[j]) ∪ Set.range Ms),
      φ X = 0 → X = 0) ∧
    tab = ((List.ofFn fun e : Fin n => List.ofFn fun j : Fin ms.length => P.ι (φ (A.act U ms[j]) e),
        List.ofFn fun e : Fin n => List.ofFn fun α => P.ι (φ (Ms α) e)),
      (List.ofFn fun e => P.ι (φ (A.act U Pst) e), List.ofFn fun e => P.ι (φ (A.act U Qst) e)))

/-- The corner table condition is preserved by replacing the table with an equal one. -/
theorem cornerTablesAtL_congr {P : PhaseRecipe R laws} (Rz : C.Realization P) (U : List (Fin V.pieces))
    (D : C.NMor [] U) (ms : List (R.OMap (A.nw []) (A.nw U))) (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ}
    (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base))
    {tab tab' : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)} (h : tab = tab')
    (ht : CornerTablesAtL Rz U D ms Pst Qst Ms tab') : CornerTablesAtL Rz U D ms Pst Qst Ms tab :=
  h ▸ ht

variable (C)

/-- **The keys of the root**: the two cut densities, the block components, the cut members. -/
def rootOps (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) (D : C.NMor [] U)
    (ms : List (R.OMap (A.nw []) (A.nw U))) (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K) :=
  [atUnit (R.regAlgebra laws) (A.act U Pst), atUnit (R.regAlgebra laws) (A.act U Qst)] ++
    List.ofFn (fun α => atUnit (R.regAlgebra laws) (C.cornerBlockComponent x U hU D (blockIdem α))) ++
    ms.map fun m => atUnit (R.regAlgebra laws) (A.act U m)

/-! ## The table statements of Steps 1–3 -/

variable {C} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The cut members of the canonical family** at every word of pieces, class map and corner projection. -/
abbrev CutMembersFn (C : PhaseComp A) :=
  ∀ U : List (Fin V.pieces), (Fin U.length → V.Colour) → C.NMor [] U → List (R.OMap (A.nw []) (A.nw U))

/-- **The printer of the tree of intervals of the tree state** (Section 15) at the member: one
program from the tree input of a gated read shaped input, whose tree and cup tree are both actual, and two basis tuples
of its word of pieces to a list of labels, the vector tables of their family at the vectors of the tree state, the word
of pieces and the colour codes; for every corner projection `D` of the colour class map the family of the labels is a
corner family of `D` in columns. -/
def JoinTreePrinter (Rl : C.Realizes P E) {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) : Prop :=
  ∃ pr : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ))
      ((List (List (ℕ × ℕ)) × VTab L.K) × (List ℕ × List ℕ))
      (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
      (prodBitEncoding (prodBitEncoding labelsBits (vtabBits L)) (prodBitEncoding NL NL)),
    ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ hdx : P.dom x,
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∀ D : C.NMor [] (Rl.pieceWord x), D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
      ∃ labs : List (List (ℕ × ℕ)),
        pr.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
          ((labs, vTab R (labelFamily (Rl.pieceWord x) D labs)
              (C.stateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x hdx) blockIdem)),
            ((Rl.pieceWord x).map Fin.val,
              List.ofFn fun i => V.colourCode (V.colourOf (Rl.pieceWord x) sx sy i))) ∧
        IsCornerCols laws (stateMat _ D) (labelFamily (Rl.pieceWord x) D labs)

/-- **The tables of the cut members in the family of a list of labels** (Section 15) at the member. -/
def CutMemberTables (Rl : C.Realizes P E) (ms : CutMembersFn C) : Prop :=
  ∃ prog : Program ((PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ)) × List (List (ℕ × ℕ)))
      (Tab L.K)
      (prodBitEncoding (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
        labelsBits) (tabBitsL L),
    ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ _ : P.dom x,
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∀ D : C.NMor [] (Rl.pieceWord x), D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
      ∀ labs : List (List (ℕ × ℕ)),
        prog.run ((E.raw x, (wordIdxNats sx, wordIdxNats sy)), labs) =
          semTab R (labelFamily (Rl.pieceWord x) D labs)
            ((ms (Rl.pieceWord x) (V.colourOf _ sx sy) D).map fun m => atUnit (R.regAlgebra laws) (A.act _ m))

/-- **The vector table of the cap system in the family of a list of labels** (Section 15) at the
member. -/
def CapSystemTables (Rl : C.Realizes P E) : Prop :=
  ∃ prog : Program ((PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ)) × List (List (ℕ × ℕ)))
      (VTab L.K)
      (prodBitEncoding (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
        labelsBits) (vtabBits L),
    ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ hdx : P.dom x,
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∀ D : C.NMor [] (Rl.pieceWord x), D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) →
      ∀ labs : List (List (ℕ × ℕ)),
        prog.run ((E.raw x, (wordIdxNats sx, wordIdxNats sy)), labs) =
          vTab R (labelFamily (Rl.pieceWord x) D labs) (C.costateVecs x (Rl.pieceWord x) (Rl.pieceWord_base x hdx))

/-- **The compression of Lemma 15.24 given the checking tuples** at the member: one program from the tree input of
a gated shaped input of the realization read at every position, whose word of pieces is read at the member with its
readers not cut to zero there and whose tree and cup tree are both actual, and two basis tuples of its word of pieces
to the compressed corner tables in a chart over the record field, the word of pieces and the codes of the colour class
map, for a corner projection of the colour class map. -/
def CornerTablesFromTuples (Rl : C.Realizes P E) (ms : CutMembersFn C) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) : Prop :=
  ∃ program : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size × (List ℕ × List ℕ))
      (((List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)) × (List ℕ × List ℕ))
      (prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL))
      (prodBitEncoding (tabBits P) (prodBitEncoding NL NL)),
    ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ hin : Rl.inputs x, C.LiveWord (Rl.pieceWord x) →
      ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) ≠ 0 →
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∀ sx sy : WordIdx V.spin (Rl.pieceWord x),
      ∃ D : C.NMor [] (Rl.pieceWord x),
        (program.run (E.raw x, (wordIdxNats sx, wordIdxNats sy))).2 = ((Rl.pieceWord x).map Fin.val,
          List.ofFn fun i => V.colourCode (V.colourOf (Rl.pieceWord x) sx sy i)) ∧
        D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) ∧
        CornerTablesAtL Rl.realization (Rl.pieceWord x) D (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D)
          (cornerCut D (Rl.treeState x)).1 (cornerCut D (Rl.capState x)).1
          (fun α => C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) D (blockIdem α))
          (program.run (E.raw x, (wordIdxNats sx, wordIdxNats sy))).1

/-! ## The compression from the three tables -/

/-- **The compression given the checking tuples from the tree state, the cut members and the cap system**
(Section 15) at the member: the printer of the labels and of the vector tables of the tree
state, the tables of the cut members and the vector tables of the cap system in the family of the labels give the
compression, from four facts at the member (all as in Lemma 15.24): the class averages of the colour class maps of the
words of read pieces (`hfacts`); the squares of the vector tables of the tree state and of the cap system, followed by
the tables of the cut members, are the tables at the keys of the root on a family fixed by the corner (`hsq`); the
block components are left-linear and fixed by the corner projection on a live word (`hpair`); and the corner tables
are the tables in the pairing chart of a corner family in columns, on a live word whose readers the member does not
cut to zero (`hcols`). -/
theorem cornerTablesFromTuples_of_printer (Rl : C.Realizes P E) (ms : CutMembersFn C) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) (hcent : ∀ α, R.IsCentral (blockIdem α))
    (hfacts : ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
      (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U →
        ∃ D : C.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls))
    (hsq : ∀ (x : ShapedInput R) (hin : Rl.inputs x) (cls : Fin (Rl.pieceWord x).length → V.Colour),
      (∀ i j, cls i = cls j → (Rl.pieceWord x).get i = (Rl.pieceWord x).get j) →
      ∀ (D : C.NMor [] (Rl.pieceWord x)), D.ω = V.opCoords (Rl.pieceWord x) (V.classAverageOp (Rl.pieceWord x) cls) →
      ∀ {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) (R.Reg × Unit) L.K),
      (∀ j, R.RightLinVec laws (f j) ∧ stateMat (Rl.pieceWord x) D * f j = f j) →
        (sqVecProgram (recPres L) R.conj).run
            ((vTab R f (C.stateVecs x (Rl.pieceWord x) (Rl.input_base hin) blockIdem))[0]?.getD [],
              (vTab R f (C.stateVecs x (Rl.pieceWord x) (Rl.input_base hin) blockIdem))[0]?.getD []) ::
          (sqVecProgram (recPres L) R.conj).run
              ((vTab R f (C.costateVecs x (Rl.pieceWord x) (Rl.input_base hin)))[0]?.getD [],
                (vTab R f (C.costateVecs x (Rl.pieceWord x) (Rl.input_base hin)))[0]?.getD []) ::
            (((vTab R f (C.stateVecs x (Rl.pieceWord x) (Rl.input_base hin) blockIdem)).drop 1).map
                (fun B => (sqVecProgram (recPres L) R.conj).run
                  (B, (vTab R f (C.costateVecs x (Rl.pieceWord x) (Rl.input_base hin)))[0]?.getD [])) ++
              semTab R f ((ms (Rl.pieceWord x) cls D).map
                fun m => atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) m))) =
          semTab R f (C.rootOps x (Rl.pieceWord x) (Rl.input_base hin) D (ms (Rl.pieceWord x) cls D)
            (cornerCut D (Rl.treeState x)).1 (cornerCut D (Rl.capState x)).1 blockIdem))
    (hpair : ∀ (x : ShapedInput R) (hin : Rl.inputs x) (cls : Fin (Rl.pieceWord x).length → V.Colour),
      (∀ i j, cls i = cls j → (Rl.pieceWord x).get i = (Rl.pieceWord x).get j) → C.LiveWord (Rl.pieceWord x) →
      ∀ (D : C.NMor [] (Rl.pieceWord x)), D.ω = V.opCoords (Rl.pieceWord x) (V.classAverageOp (Rl.pieceWord x) cls) →
      ∀ {z : R.Reg → L.K}, R.IsCentral z →
        R.LeftLinear (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) D z) ∧
          atUnitLin laws _ (A.act (Rl.pieceWord x) D.1) *
              atUnitLin laws _ (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) D z) *
            atUnitLin laws _ (A.act (Rl.pieceWord x) D.1) =
          atUnitLin laws _ (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) D z))
    (hcols : ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → V.Colour),
      (∀ i j, cls i = cls j → U.get i = U.get j) → C.LiveWord U → ocut R C.comp (readerWord laws V.reader U) ≠ 0 →
      ∀ (D : C.NMor [] U), D.ω = V.opCoords U (V.classAverageOp U cls) →
      ∀ (Pst Qst : R.OMap (A.nw []) (A.nw U)) {a' : ℕ} (Ms : Fin (a' + 1) → R.OMap (U.map V.base) (U.map V.base)),
      (∀ α, R.LeftLinear (Ms α) ∧
        atUnitLin laws _ (A.act U D.1) * atUnitLin laws _ (Ms α) * atUnitLin laws _ (A.act U D.1) =
          atUnitLin laws _ (Ms α)) →
      ∀ {n : ℕ} (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K),
      (∀ y, (fun v => stateMat U D v y) ∈ Submodule.span L.K (Set.range (famCols f))) →
        CornerTablesAtL Rl.realization U D (ms U cls D) Pst Qst Ms
          (let φ := (Phase.pairingChart (famRows f) (famCols f)).comp (atUnitLin laws (U.map V.base))
          ((List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) =>
              List.ofFn fun j : Fin (ms U cls D).length => P.ι (φ (A.act U (ms U cls D)[j]) e),
            List.ofFn fun e : Fin (n * Fintype.card R.Reg * (n * Fintype.card R.Reg)) =>
              List.ofFn fun α => P.ι (φ (Ms α) e)),
          (List.ofFn fun e => P.ι (φ (A.act U Pst) e), List.ofFn fun e => P.ι (φ (A.act U Qst) e)))))
    (hp : JoinTreePrinter Rl blockIdem) (hm : CutMemberTables Rl ms) (hc : CapSystemTables Rl) :
    CornerTablesFromTuples Rl ms blockIdem := by
  obtain ⟨pr, hpr⟩ := hp
  obtain ⟨memP, hmem⟩ := hm
  obtain ⟨capP, hcap⟩ := hc
  let Kp := recPres L
  let K3 := listBitEncoding (listBitEncoding (listBitEncoding Kp.bitEncoding))
  let K4 := listBitEncoding K3
  let IB := prodBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL)
  let outP : Program _ (List (List (ℕ × ℕ)) × VTab L.K) IB (prodBitEncoding labelsBits (vtabBits L)) :=
    (projectFirst _ (prodBitEncoding NL NL)).comp pr
  let labsP : Program _ (List (List (ℕ × ℕ))) IB labelsBits := (projectFirst labelsBits (vtabBits L)).comp outP
  let FP : Program _ (VTab L.K) IB K4 := (projectSecond labelsBits (vtabBits L)).comp outP
  let inL : Program _ _ IB (prodBitEncoding IB labelsBits) := (Program.identity IB).fanout labsP
  let GP : Program _ (VTab L.K) IB K4 := capP.comp inL
  let MP : Program _ (Tab L.K) IB (listBitEncoding K4) := memP.comp inL
  let sq := sqVecProgram Kp R.conj
  let F0 : Program _ _ IB K3 := (getAt K3 []).comp ((constant IB natBitEncoding 0).fanout FP)
  let G0 : Program _ _ IB K3 := (getAt K3 []).comp ((constant IB natBitEncoding 0).fanout GP)
  let Fz : Program _ (List (List (List (List L.K)))) IB K4 := (dropPrefixFramedList K3 1).comp FP
  let Bt : Program _ (Tab L.K) IB (listBitEncoding K4) :=
    (mapFramedList sq).comp ((attachRetainedToFramedList K3 K3).comp (Fz.fanout G0))
  let Tall : Program _ (Tab L.K) IB (listBitEncoding K4) :=
    (consFramedList K4).comp ((sq.comp (F0.fanout F0)).fanout ((consFramedList K4).comp
      ((sq.comp (G0.fanout G0)).fanout ((appendFramedList K4).comp (Bt.fanout MP)))))
  let JP : Program _ ℕ IB natBitEncoding := (lengthFramedList K4).comp MP
  let ιl : Kp.K →ₗ[ℚ] P.L'.toValueCodecPresentation.K := P.ι.toRatAlgHom.toLinearMap
  let tabsProgram := (assembleProgram Kp P.L'.toValueCodecPresentation ιl (a' + 1)).comp (Tall.fanout JP)
  let codesP : Program _ (List ℕ × List ℕ) IB (prodBitEncoding NL NL) :=
    (projectSecond _ (prodBitEncoding NL NL)).comp pr
  refine ⟨tabsProgram.fanout codesP, fun x hx hr hxin hl hΘ hact sx sy => ?_⟩
  have hcls : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
      (Rl.pieceWord x).get i = (Rl.pieceWord x).get j := fun i j h => by
    have := congrArg V.colourLetter h
    simpa only [VerShared.colourLetter_colourOf] using this
  obtain ⟨D, hD⟩ := hfacts (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) hcls hl
  obtain ⟨labs, hrun, hfam⟩ := hpr x hx hr (Rl.inputs_dom x hxin) hact sx sy D hD
  have hmemr := hmem x hx hr (Rl.inputs_dom x hxin) hact sx sy D hD labs
  have hcapr := hcap x hx hr (Rl.inputs_dom x hxin) hact sx sy D hD labs
  refine ⟨D, ?_, hD, ?_⟩
  · simp [codesP, hrun]
  · have hin : inL.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        ((E.raw x, (wordIdxNats sx, wordIdxNats sy)), labs) := by
      simp only [inL, labsP, outP, Program.fanout_run, Program.comp_run, Program.identity_run, projectFirst_run, hrun]
      rfl
    have hFv : FP.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        vTab R (labelFamily (Rl.pieceWord x) D labs)
          (C.stateVecs x (Rl.pieceWord x) (Rl.input_base hxin) blockIdem) := by
      simp [FP, outP, hrun]
    have hG : GP.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        vTab R (labelFamily (Rl.pieceWord x) D labs) (C.costateVecs x (Rl.pieceWord x) (Rl.input_base hxin)) := by
      simp only [GP, Program.comp_run]
      rw [hin]
      exact hcapr
    have hMr : MP.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        semTab R (labelFamily (Rl.pieceWord x) D labs)
          ((ms (Rl.pieceWord x) (V.colourOf _ sx sy) D).map
            fun m => atUnit (R.regAlgebra laws) (A.act _ m)) := by
      simp only [MP, Program.comp_run]
      rw [hin]
      exact hmemr
    have hall : Tall.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        semTab R (labelFamily (Rl.pieceWord x) D labs) (C.rootOps x (Rl.pieceWord x) (Rl.input_base hxin) D
          (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D) (cornerCut D (Rl.treeState x)).1
          (cornerCut D (Rl.capState x)).1 blockIdem) := by
      rw [← hsq x hxin _ hcls D hD _ hfam.1]
      simp only [Tall, Bt, Fz, F0, G0, Program.comp_run, Program.fanout_run, consFramedList_run,
        appendFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, dropPrefixFramedList_run,
        selectFramedListGetD_run, constant_run, hFv, hG, hMr, List.map_map, Function.comp_def]
      rfl
    have hJ : JP.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) =
        (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D).length := by
      simp only [JP, Program.comp_run, lengthFramedList_run, hMr, semTab, List.length_map]
    have hrun' : ((tabsProgram.fanout codesP).run (E.raw x, (wordIdxNats sx, wordIdxNats sy))).1 =
        (assembleProgram Kp P.L'.toValueCodecPresentation ιl (a' + 1)).run
          (semTab R (labelFamily (Rl.pieceWord x) D labs) (C.rootOps x (Rl.pieceWord x) (Rl.input_base hxin) D
            (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D) (cornerCut D (Rl.treeState x)).1
            (cornerCut D (Rl.capState x)).1 blockIdem),
            (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D).length) := by
      simp only [Program.fanout_run, tabsProgram, Program.comp_run, hall, hJ]
    rw [hrun', assembleProgram_run]
    have hMs : ∀ α, R.LeftLinear (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hxin) D (blockIdem α)) ∧
        atUnitLin laws _ (A.act (Rl.pieceWord x) D.1) *
            atUnitLin laws _ (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hxin) D (blockIdem α)) *
          atUnitLin laws _ (A.act (Rl.pieceWord x) D.1) =
        atUnitLin laws _ (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hxin) D (blockIdem α)) :=
      fun α => hpair x hxin (V.colourOf (Rl.pieceWord x) sx sy) hcls hl D hD (hcent α)
    have hct := hcols (Rl.pieceWord x) (V.colourOf (Rl.pieceWord x) sx sy) hcls hl hΘ D hD
      (cornerCut D (Rl.treeState x)).1
      (cornerCut D (Rl.capState x)).1
      (fun α => C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hxin) D (blockIdem α)) hMs
      (labelFamily (Rl.pieceWord x) D labs) hfam.2
    refine cornerTablesAtL_congr _ _ D _ _ _ _ ?_ hct
    have hvecs : ∀ ops' : List (Matrix (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base))
        (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) L.K),
        (semTab R (labelFamily (Rl.pieceWord x) D labs) ops').map chartVec = ops'.map fun X => List.ofFn fun e =>
          Phase.pairingChart (famRows (labelFamily (Rl.pieceWord x) D labs))
            (famCols (labelFamily (Rl.pieceWord x) D labs)) X e := by
      intro ops'
      simp only [semTab, List.map_map]
      exact List.map_congr_left fun X _ => chartVec_blocksOf (labelFamily (Rl.pieceWord x) D labs) X
    dsimp only
    rw [hvecs]
    simp only [rootOps, List.map_append, List.map_cons, List.map_ofFn, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.length_ofFn,
      List.drop_succ_cons, List.drop_zero]
    rw [List.drop_left', List.take_left', List.take_of_length_le (by simp)]
    · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · refine (rowsTranspose_map₂ _ _ (fun X (e : Fin (labs.length * Fintype.card R.Reg *
            (labs.length * Fintype.card R.Reg))) =>
          Phase.pairingChart (famRows (labelFamily (Rl.pieceWord x) D labs))
            (famCols (labelFamily (Rl.pieceWord x) D labs)) X e) _).trans ?_
        rfl
      · refine (rowsTranspose_ofFn (fun (α : Fin (a' + 1)) (e : Fin (labs.length * Fintype.card R.Reg *
            (labs.length * Fintype.card R.Reg))) =>
          Phase.pairingChart (famRows (labelFamily (Rl.pieceWord x) D labs))
            (famCols (labelFamily (Rl.pieceWord x) D labs))
            (atUnit (R.regAlgebra laws) (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hxin) D
              (blockIdem α))) e) _).trans ?_
        rfl
      · rfl
      · rfl
    all_goals simp

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
