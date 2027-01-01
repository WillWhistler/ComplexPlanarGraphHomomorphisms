module

public import SymPlGH.Evaluation.Odd.Record.PhaseInterface
public import SymPlGH.Evaluation.Odd.Phase.PhysicalTrees
public import SymPlGH.Evaluation.Odd.Record.BendingDensity
public import SymPlGH.Evaluation.Odd.Record.Tokens
public import SymPlGH.Evaluation.Odd.Record.Flatten

/-!
# The phase program of a record: the statement

Lemma 15.24 (the representative columns and the procedures are chosen in one realization; with `u` the tree
state inside the perimeter and `v` the full noncrossing cup state at the same selected word, the caps give
`F(z) = ζ_α(v^* u)`).

At a shaped input passing the gate the entry of the record is the coefficient `ζ_α(v^* u)` of the
two physical trees `u = U_0` and `v^* = C_0` (`recordOf_shaped`). This file fixes the format in
which these trees and the product pair are handed to the program of Lemma 15.24, and the
hypotheses under which that program is asked.

* `TreeEncoding P`: the physical alphabet with the line of `R` over the field `L′` of the phase
  data `P` (the letters of the datum and the line of `R`), the letter under each site, a tree alphabet, the tree input of every shaped input
  (its product pair being the one of `P`), and the reading `ζ_α`.
* `TreeEncoding.Admissible`: the tree inputs of shaped inputs passing the gate.
* `TreeEncoding.Correct`: at a shaped input passing the gate the coefficient of its two trees is
  the entry of the record, read in `L′`.
* `gradedDensity`: the graded density `ψ ψ^*` of a spinor with coordinates in a field with a
  conjugation, as a vector of the word of sites.
* `PhaseRealization V P`: the algebraic realization of Lemma 15.24: a fibre functor `ω′` over
  `L′` on a subcategory of the actual neutral maps closed under the operations, with the laws of
  a faithful symmetric `*`-functor and the letter algebras read as `End(S_a)`.
* `PhaseRecipe.Realizes V P E`: the realization condition for the product pair of `P` in that realization: the word of
  pieces of each shaped input (the pieces selected by its transported reader slots), the sites of
  `P` read as the pieces over their letters, at the shaped inputs of a set `inputs` the compressed
  densities `P_U (e u u^*) P_U` of the tree state and `P_U (e v^* v) P_U` of the cap system
  (`VerificationData.stateDensity`, `VerificationData.costateDensity`) as actions of states of the
  realized subcategory whose images are scalar multiples of the graded densities of the two block
  products, the scalar vanishing only with the density, and a program printing the product pair
  from the token word and the labels.
* `PhysPhaseTarget`: the program of Lemma 15.24 at the record, from `Realizes` at every shaped input and `Correct`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList RawProductPair rawProductPairBits Block SiteMatrix
  siteKron siteAdj siteSwap siteMul siteUnit parityOp sgn signOf positions)
open SymPlGH.Evaluation.Odd.Phase (PhaseFrame TreeAlphabet PhysTreeInput physTreeCoefficient
  PhysPhaseProgram)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The tree format -/

/-- **The tree format of the phase data** (Lemma 15.24): over the field `L′` of
`P`, the physical letters with their dimensions and the line of `R`, the letter under each site
of `P`, a tree alphabet, the two trees and the product pair of every shaped input, and the
reading `ζ_α` of `R`. -/
structure TreeEncoding (P : PhaseRecipe R laws) where
  phys : SiteAlphabet
  rootLine : Fin phys.types
  rootLine_dim : phys.spin rootLine = Fintype.card R.Reg
  letterOf : Fin R.letters → Fin phys.types
  letterOf_dim : ∀ b, phys.spin (letterOf b) = R.letterDim b
  base : Fin P.sites.types → Fin phys.types
  T : TreeAlphabet P.L' phys
  raw : ShapedInput R → PhysTreeInput (F := ⟨phys, rootLine, P.sites, base⟩) T P.spinors.size
  raw_pair : ∀ x, (raw x).2.2 = P.overlapInput x
  reading : ℕ → ℕ → P.L'.K

namespace TreeEncoding

variable {P : PhaseRecipe R laws} (E : TreeEncoding P)

/-- The frame of the encoding. -/
def frame : PhaseFrame := ⟨E.phys, E.rootLine, P.sites, E.base⟩

/-- **The inputs of the program**: the tree inputs of shaped inputs passing the gate. -/
def Admissible (raw : PhysTreeInput (F := E.frame) E.T P.spinors.size) : Prop :=
  ∃ x : ShapedInput R, x.gate ∧ E.raw x = raw

/-- **The coefficient of the two trees is the entry** (Lemma 15.24, `recordOf_shaped`): at a
shaped input passing the gate, `ζ_α(v^* u)` computed from the tree input is the entry of the
record, read in `L′`. -/
def Correct : Prop :=
  ∀ x : ShapedInput R, x.gate →
    physTreeCoefficient (F := E.frame) E.T P.conj' E.reading (E.raw x) =
      P.ι (R.recordOf laws x.expr x.labels)

end TreeEncoding

/-! ## Graded densities over a field -/

/-- **The graded density** `ψ ψ^*` of a spinor with coordinates in a field `𝕜` with a
conjugation, as a vector of the word of sites: the coordinate at `(E_{s_1 s'_1}, …)` is
`(-1)^{τ(s, s')} ψ(s) conj ψ(s')` (the sign of `spinorDensity`). -/
def gradedDensity {𝕜 : Type} [Field 𝕜] (conj : 𝕜 →+* 𝕜) {p : ℕ} {spin : Fin p → ℕ}
    {parity : Fin p → ℕ → ZMod 2} :
    ∀ (U : List (Fin p)), (WordIdx spin U → 𝕜) → SiteMatrix 𝕜 (pieceSites spin parity) [] U
  | [], ψ => Matrix.of fun _ _ => ψ () * conj (ψ ())
  | _ :: _, ψ => Matrix.of fun y _ =>
      sgn 𝕜 (spinorDensity.signExp y) *
        (ψ (y.1.1, spinorDensity.rowOf y.2) * conj (ψ (y.1.2, spinorDensity.colOf y.2)))

/-- **The coordinate of a product state at a list of basis indices**: the product of the spinor
coordinates of the blocks, with the Koszul sign of carrying the concatenated blocks to the order
of the word (`Overlap.productValue` read at the indices `idx` of the positions). -/
def listProductValue {L' : ExactFieldPresentation} {S : SiteAlphabet} (spinors : SpinorList L' S)
    (word : List (Fin S.types)) (blocks : List (Block spinors.size)) (idx : List ℕ) : L'.K :=
  let par : ℕ → ZMod 2 := fun q =>
    if h : q < word.length then S.parity word[q] (idx.getD q 0) else 0
  let order := positions blocks
  signOf L' (∑ a : Fin order.length, ∑ b : Fin order.length,
      if a < b ∧ order[b] < order[a] then par order[a] * par order[b] else 0) *
    (blocks.map fun block => spinors.coeff block.1 (block.2.map fun q => idx.getD q 0)).prod

/-! ## The algebraic realization -/

/-- **The algebraic realization of Lemma 15.24** (Theorem 15.20): a subcategory `dom` of the actual
neutral maps, closed under composition, tensor product and adjoint and containing the structure
maps, and a fibre functor `ω′` on it with values over `L′`, semilinear over `ι`, with the laws of a
faithful symmetric `*`-functor for the conjugation of `L′` and the letter algebras read as the
matrix superalgebras `End(S_a)`. The values at the identities and at the letter structure maps are
stated on live pieces, those not killed by the cut of the component. -/
structure PhaseRealization (V : VerificationData R laws) (P : PhaseRecipe R laws) where
  dom : ∀ U W : List (Fin V.pieces), Submodule L.K (R.OMap (R.jflat V.base U) (R.jflat V.base W))
  dom_le : ∀ U W, dom U W ≤ V.actual U W
  omega' : ∀ U W : List (Fin V.pieces), R.OMap (R.jflat V.base U) (R.jflat V.base W) →ₛₗ[P.ι]
    SiteMatrix P.L'.K (pieceSites V.spin V.parity) U W
  id_mem : ∀ U, ocut R V.comp (projWord laws V.proj U) ∈ dom U U
  mul_mem : ∀ a, ocut R V.comp (compress laws V.proj (letterMul laws a)) ∈ dom [a, a] [a]
  unit_mem : ∀ a, ocut R V.comp (compress laws V.proj (letterUnit laws a)) ∈ dom [] [a]
  symm_mem : ∀ a c, ocut R V.comp (compress laws V.proj (symm laws V.pass a c)) ∈ dom [a, c] [c, a]
  comp_mem : ∀ {U W X} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (g : R.OMap (R.jflat V.base W) (R.jflat V.base X)),
    f ∈ dom U W → g ∈ dom W X → ocomp laws g f ∈ dom U X
  tensor_mem : ∀ {U W U' W'} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (g : R.OMap (R.jflat V.base U') (R.jflat V.base W')),
    f ∈ dom U W → g ∈ dom U' W' →
      ocast R (jflat_append V.base U U').symm (jflat_append V.base W W').symm (otensor laws f g) ∈
        dom (U ++ U') (W ++ W')
  adj_mem : ∀ {U W} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)),
    f ∈ dom U W → oadj laws f ∈ dom W U
  omega'_comp : ∀ {U W X} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (g : R.OMap (R.jflat V.base W) (R.jflat V.base X)),
    f ∈ dom U W → g ∈ dom W X → omega' U X (ocomp laws g f) = omega' W X g * omega' U W f
  omega'_id : ∀ U, V.LiveWord U → omega' U U (ocut R V.comp (projWord laws V.proj U)) = 1
  omega'_tensor : ∀ {U W U' W'} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (g : R.OMap (R.jflat V.base U') (R.jflat V.base W')),
    f ∈ dom U W → g ∈ dom U' W' →
      omega' (U ++ U') (W ++ W')
          (ocast R (jflat_append V.base U U').symm (jflat_append V.base W W').symm
            (otensor laws f g)) =
        siteKron (omega' U W f) (omega' U' W' g)
  omega'_adj : ∀ {U W} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)),
    f ∈ dom U W → omega' W U (oadj laws f) = siteAdj P.conj' (omega' U W f)
  omega'_faithful : ∀ {U W} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)),
    f ∈ dom U W → omega' U W f = 0 → f = 0
  omega'_even : ∀ {U W} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)),
    f ∈ dom U W → omega' U W f * parityOp (S := pieceSites V.spin V.parity) U =
      parityOp (S := pieceSites V.spin V.parity) W * omega' U W f
  omega'_mul : ∀ a, V.Live a →
    omega' [a, a] [a] (ocut R V.comp (compress laws V.proj (letterMul laws a))) =
      siteMul (S := pieceSites V.spin V.parity) a
  omega'_unit : ∀ a, V.Live a →
    omega' [] [a] (ocut R V.comp (compress laws V.proj (letterUnit laws a))) =
      siteUnit (S := pieceSites V.spin V.parity) a
  omega'_symm : ∀ a c, V.Live a → V.Live c →
    omega' [a, c] [c, a] (ocut R V.comp (compress laws V.proj (symm laws V.pass a c))) =
      siteSwap (S := pieceSites V.spin V.parity) a c

/-! ## the realization condition for the phase data -/

/-- **The realization condition for the product pairs of the phase data** (Theorem 15.20 and Lemma 15.24): an
algebraic realization; the word of pieces of every shaped input, the pieces
selected on its word by the transported reader slots of its tree state; the sites of `P` read as the
pieces, with the same spin dimensions on the live pieces, the spin dimension zero on the dead pieces,
and the same parities and letters, the word of the product pair being the word of pieces; a set
`inputs` of shaped inputs (at the member of the slot orbit reached by a top label, the
inputs of that label); for every shaped input of the set the compressed
densities `P_U (e u u^*) P_U` of its tree state and `P_U (e v^* v) P_U` of its cap system, `U` its
word of pieces, are the actions of states of the realized subcategory whose images under `ω′` are
multiples of the graded densities of the first and the second block product of its pair, the
multiple vanishing only with the density; and a program printing the product pair of a shaped input
passing the gate from its token word and its labels (the pair is computed from the record). -/
structure PhaseRecipe.Realizes (V : VerificationData R laws) (P : PhaseRecipe R laws)
    (E : TreeEncoding P) where
  realization : PhaseRealization V P
  pieceWord : ShapedInput R → List (Fin V.pieces)
  pieceWord_base : ∀ x, (pieceWord x).map V.base = x.word
  pieceWord_sel : ∀ x, pieceWord x = treeSel R.slotAct V.pieceOf x.tree x.treeLabels
  siteOf : Fin V.pieces → Fin P.sites.types
  spin_eq : ∀ a, V.Live a → P.sites.spin (siteOf a) = V.spin a
  spin_dead : ∀ a, ¬ V.Live a → P.sites.spin (siteOf a) = 0
  parity_eq : ∀ a k, P.sites.parity (siteOf a) k = V.parity a k
  pair_word : ∀ x, (P.overlapInput x).1 = (pieceWord x).map siteOf
  base_eq : ∀ a, E.base (siteOf a) = E.letterOf (V.base a)
  site_letter : ∀ a, P.siteLetter (siteOf a) = V.base a
  inputs : ShapedInput R → Prop
  tree_spans : ∀ x : ShapedInput R, inputs x →
    ∃ y ∈ realization.dom [] (pieceWord x),
      act laws V.pass (pieceWord x) y =
        V.stateDensity (pieceWord x) (ocast R rfl (pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)) ∧
      ∃ c : P.L'.K, (c = 0 → V.stateDensity (pieceWord x)
          (ocast R rfl (pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)) = 0) ∧
        realization.omega' [] (pieceWord x) y =
          c • gradedDensity P.conj' (pieceWord x) fun s =>
            listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 (wordIdxNats s)
  cap_spans : ∀ x : ShapedInput R, inputs x →
    ∃ y ∈ realization.dom [] (pieceWord x),
      act laws V.pass (pieceWord x) y =
        V.costateDensity (pieceWord x) (ocast R (pieceWord_base x).symm rfl (termOf R laws x.caps x.capLabels)) ∧
      ∃ c : P.L'.K, (c = 0 → V.costateDensity (pieceWord x)
          (ocast R (pieceWord_base x).symm rfl (termOf R laws x.caps x.capLabels)) = 0) ∧
        realization.omega' [] (pieceWord x) y =
          c • gradedDensity P.conj' (pieceWord x) fun s =>
            listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 (wordIdxNats s)
  overlapProgram : ∀ {d : ℕ} (_code : R.Perms ↪ Fin d),
    Program (List ExprToken × List (Fin d)) (RawProductPair P.sites P.spinors.size)
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (rawProductPairBits P.sites P.spinors.size)
  overlapProgram_run : ∀ {d : ℕ} (code : R.Perms ↪ Fin d), (∀ a, R.readerCount a ≤ d) →
    ∀ x : ShapedInput R, x.gate →
    ∀ z : Fin (Expr.arity x.expr) → Fin d,
      Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
        (overlapProgram code).run (x.expr.tokens, List.ofFn z) = P.overlapInput x

/-! ## The target -/

end SymPlGH.Evaluation.Odd.Record
