module

public import SymPlGH.Paper.Section15CentreSummandStates
public import SymPlGH.Paper.Section15CentreRefinedCut

/-!
# The cut refined by the numbered centre (Lemma 15.17(b), step 15.p.4)

At the centre wire of a component of the fine opening, with the relations of the numbered centre and of the corner
(`CentreWireRelations`, `CentreCornerRelations`):

* `FineCut.centreCorner`: the corner `V'` of the numbered centre-refined reference given by `exists_corner`, under the
  image of the corner of the fine cut and the numbering projection, minimal among the projections passing the two
  numbered strand letters;
* `FineCut.centreRefinement`: the refinement of the fine cut at that corner, for a realization of the words of the
  fine strands in the words of the opened strand letters under which the structure maps of the fine cut are
  realizable;
* `FineCut.centreRefinedCut`: **the cut at the reference refined by the numbered centre**, with the summand states
  as the copies of the centre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **A corner of the numbered centre-refined reference** of positive dimension, passing the two numbered strand
letters and minimal among the projections passing them. -/
structure FineCut.CentreCorner where
  r' : ℕ
  V' : Matrix (Fin (FineCut.centreWire c).refDim) (Fin r') ℂ
  hV : CornerData (regularAlg (FineCut.centreWire c).refMul (FineCut.centreWire c).centreChain.laws) V'
  hp : V' * V'ᴴ ∈ regularAlg (FineCut.centreWire c).refMul (FineCut.centreWire c).centreChain.laws
  hk : 0 < (cornerRefFrobenius hV).k
  passing : PassingProj (FineCut.centreWire c).refMul (FineCut.centreWire c).refUnit
    (FineCut.centreWire c).centreChain.laws
    (fun p : Bool => numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).centreRef.c (some p)))
    (V' * V'ᴴ)
  hmin : ∀ z, PassingProj (FineCut.centreWire c).refMul (FineCut.centreWire c).refUnit
    (FineCut.centreWire c).centreChain.laws
    (fun p : Bool => numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).centreRef.c (some p))) z →
    z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0
  under : V' * V'ᴴ * ((FineCut.centreWire c).refNumberingᴴ * chainCorner (FineCut.centreWire c) *
    (FineCut.centreWire c).refNumbering) = V' * V'ᴴ
  numbered : V' * V'ᴴ * ((FineCut.centreWire c).refNumberingᴴ * (FineCut.centreWire c).numbering *
    (FineCut.centreWire c).refNumbering) = V' * V'ᴴ

variable {c}

/-- **The corner of the numbered centre-refined reference** from the relations of the centre and of the corner. -/
def FineCut.centreCorner [Nonempty (FineCut.centreWire c).host.Y] [Nonempty (FineCut.centreWire c).centreRef.X]
    (Rl : CentreWireRelations (FineCut.centreWire c)) (Kr : CentreCornerRelations (FineCut.centreWire c)) :
    FineCut.CentreCorner c :=
  have h := CentreCornerRelations.exists_corner Rl Kr
  { r' := h.choose
    V' := h.choose_spec.choose
    hV := h.choose_spec.choose_spec.choose
    hp := h.choose_spec.choose_spec.choose_spec.choose
    hk := h.choose_spec.choose_spec.choose_spec.choose_spec.1
    passing := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    hmin := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
    under := h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    numbered := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 }

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

/-- The opened strand letters at the corner. -/
abbrev letters : Bool → OpenedLetterData (FineCut.centreWire c).centreChain.laws
    (FineCut.centreWire c).centreChain.std K.hV K.hp :=
  (FineCut.centreWire c).centreLetters K.hV K.hp K.passing.pass

/-- **The refinement of the fine cut at the corner** for a realization of the words of the fine strands in the
words of the opened strand letters, under which the structure maps of the fine cut are realizable. -/
def refinement {B : c.Bridge K.letters K.hk} (hB : c.Realizable B) : Refinement c where
  k' := (FineCut.centreWire c).refDim
  m' := (FineCut.centreWire c).refMul
  η' := (FineCut.centreWire c).refUnit
  chain := (FineCut.centreWire c).centreChain
  r' := K.r'
  V' := K.V'
  hV := K.hV
  hp := K.hp
  hk := K.hk
  Dl := K.letters
  B := B
  hB := hB
  hmin := K.hmin
  hstd := FineCut.carriedStrands_flatStandard hB
    ((FineCut.centreWire c).centreLetters_Y K.hV K.hp K.passing.pass)

/-- **The cut at the reference refined by the numbered centre** (Lemma 15.17(b), step 15.p.4): the carried fine cut
at the corner, with the summand states as the copies of the centre. -/
def centreRefinedCut {B : c.Bridge K.letters K.hk} (hB : c.Realizable B) (hbal : FineCut.SummandBalanced c) :
    CentreRefinedCut c.R :=
  (K.refinement hB).cut (FineCut.centreWire c).z
    (fun i => FineCut.summandState K.hV K.hp K.passing.pass hbal i)

theorem centreRefinedCut_copy {B : c.Bridge K.letters K.hk} (hB : c.Realizable B)
    (hbal : FineCut.SummandBalanced c) (i : Fin (FineCut.centreWire c).z) :
    (K.centreRefinedCut hB hbal).copy i = FineCut.summandState K.hV K.hp K.passing.pass hbal i := rfl

end FineCut.CentreCorner

end SymPlGH.Paper.Section15
