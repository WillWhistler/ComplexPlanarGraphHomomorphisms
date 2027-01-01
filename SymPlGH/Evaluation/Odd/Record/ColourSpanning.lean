module

public import SymPlGH.Evaluation.Odd.Record.PhaseFacts
public import SymPlGH.Evaluation.Odd.Record.PhaseProgramStatement

/-!
# The spanning family at the colour alphabet of the checking indices

The proof of Lemma 15.24 (the occurrences are partitioned into classes by the triple (letter
type, `x_j`, `y_j`), `x` and `y` the indices read letter by letter, with boundedly many
classes, and in omega `D := D_[1,N]` fixes the basis vectors `e_x` and `e_y`; over `e`, each
class gets its own copy of its letter algebra `H` as a vector object; each possible triple (letter, row
index, column index) gets its own colour, and this alphabet, of size `b`, is fixed even when some counts
vanish).

* `VerShared.Colour`: the colours `(a, r, c)` of a piece `a` with two spin indices `r, c`, over the
  piece `a` (`colourLetter`).
* `VerificationData.SpanningFor gens`: the conclusion of `SpanningFacts` for one fixed list of
  class-labelled generators: for every word, every class map over its letters and every corner
  projection of that class map, the corner states are spanned over the record field by the cuts of the
  canonical placements with exponents at most the length.
* `VerificationData.ColourSpanningFacts`: such a list exists over the colour alphabet; it gives the
  spanning family at every class map `i ↦ (U_i, x_i, y_i)` refining the letters and two checking tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The colour alphabet of Lemma 15.24**: a piece with a row and a column spin index. -/
abbrev Colour : Type := Σ a : Fin V.pieces, Fin (V.spin a) × Fin (V.spin a)

/-- The piece under a colour. -/
def colourLetter : V.Colour → Fin V.pieces := Sigma.fst

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The class map of a word with two basis tuples: the piece and the two indices at each position. -/
def colourOf (U : List (Fin V.pieces)) (sx sy : WordIdx V.spin U) (i : Fin U.length) : V.Colour :=
  ⟨U.get i, (V.wordFun U sx i, V.wordFun U sy i)⟩

/-- The letter of the colour at position `i` of `U` is the `i`-th piece of `U`. -/
theorem colourLetter_colourOf (U : List (Fin V.pieces)) (sx sy : WordIdx V.spin U) (i : Fin U.length) :
    V.colourLetter (V.colourOf U sx sy i) = U.get i := rfl

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The spanning property inside a family of states** (Lemma 15.24 and Theorem 15.20: the spanning list is
chosen from the diagrams of the realization): the generator states lie in the family `S`, and every corner
state of the family at a class map over the letters is spanned by the cuts of the canonical placements. -/
def SpanningForIn {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin V.pieces}
    (S : ∀ U : List (Fin V.pieces), Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))
    (gens : List (V.ColouredGen C letterOf)) : Prop :=
  (∀ g ∈ gens, g.state.1 ∈ S g.word) ∧
  ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → C), (∀ i, letterOf (cls i) = U.get i) →
    ∀ D f : V.NMor [] U, D.ω = V.opCoords U (V.classAverageOp U cls) → V.cornerCut D f = f → f.1 ∈ S U →
      f.1 ∈ Submodule.span L.K
        ((fun m : V.NMor [] U => (V.cornerCut D m).1) ''
          {m | ∃ n b, (∀ j, n j ≤ U.length) ∧ V.canonicalPlacement U cls gens (n, b) = some m})

/-- **The spanning family at the colour alphabet inside a realized domain** (Section 15): for the
domain of an algebraic realization, a fixed list of coloured generators with states
in the domain spanning the corner states of the domain. -/
def ColourSpanningIn {P : PhaseRecipe R laws} (Rz : PhaseRealization V P) : Prop :=
  ∃ gens : List (V.ColouredGen V.Colour V.colourLetter),
    V.SpanningForIn (fun U => (Rz.dom [] U : Set (R.OMap (R.jflat V.base []) (R.jflat V.base U)))) gens

end VerificationData

end SymPlGH.Evaluation.Odd.Record
