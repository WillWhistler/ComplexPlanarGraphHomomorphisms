module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCollection
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeAlgebraicReading
public import SymPlGH.Evaluation.Odd.Record.PhaseCollection

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading at the transferred values is a reading of the diagrams

Lemma 15.24 (the realization over the field `L′` at the algebraic point),
Lemma 15.16 and Theorem 15.22.

The reading of the diagrams at the values of the generators over `L′` (`Diag.omegaK`) reads the structure maps, the
operations and the adjoint as a reading of the diagrams does, by its definition; it is even when the complex images of
the values are, since the complex image of the reading of a diagram is the complex reading at the images
(`Diag.map_omegaK`), even by `Diag.siteEven_omegaK`, and the complex embedding is injective
(`WholeLifts.diagReading_omegaK`). So the actual collection and the evenness of Lemma 15.24 hold at the transferred
values (`WholeLifts.even_omegaK_of_genSpan`).

The block spinors over `L′` form a spinor list of Theorem 15.22 (`WholeLifts.spinorListOf`) whose
density vectors are the
graded densities of the spinors (`WholeLifts.densityVector_spinorListOf`, the two signs agreeing by
`densityExponent_eq_signExp`). When the reading of the state diagram of each block is a nonzero multiple of the graded
density of its spinor (the rank-one transfer `omegaK_rankOne_of`), the block spinors are actual in the collection of
the readings (`WholeLifts.spinorsActual_diagCollection`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix parityOp)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {G : W.Gens}
  {L' : ExactFieldPresentation} {conj' : L'.K →+* L'.K}

/-! ## The block spinors over `L′` -/

section Spinors

open SymPlGH.Evaluation.Odd.Overlap (SpinorList densityVector sgn signOf ActualCollection)

/-- The graded density at a coordinate: the Koszul sign times the coordinate of the row tuple and the conjugate of the
coordinate of the column tuple. -/
theorem gradedDensity_apply (U : List (Fin G.pieces)) (ψ : WordIdx G.spin U → L'.K)
    (y : Overlap.WordSiteIdx (pieceSites G.spin G.parity) U) (x : Overlap.WordSiteIdx (pieceSites G.spin G.parity) []) :
    gradedDensity conj' U ψ y x = sgn L'.K (spinorDensity.signExp (spin := G.spin) (parity := G.parity) y) *
      (ψ (spinorDensity.rowOf (parity := G.parity) y) * conj' (ψ (spinorDensity.colOf (parity := G.parity) y))) := by
  cases U with
  | nil => simp [gradedDensity, spinorDensity.signExp, sgn, spinorDensity.rowOf, spinorDensity.colOf]
  | cons a U => rfl

variable (L') in
open Classical in
/-- **The spinor list of the blocks over `L′`** (Section 15): block `b` on the word of pieces `sites b`,
its coordinates `ψ b` read at the index lists of the basis tuples. -/
noncomputable abbrev spinorListOf {n : ℕ} (sites : Fin n → List (Fin G.pieces))
    (ψ : ∀ b, WordIdx G.spin (sites b) → L'.K) : SpinorList L' (pieceSites G.spin G.parity) where
  size := n
  sites := sites
  coeff b l := if h : ∃ s : WordIdx G.spin (sites b), wordIdxNats s = l then ψ b h.choose else 0

/-- The coordinates of a block of the spinor list are those of its spinor. -/
theorem spinorListOf_coeff {n : ℕ} (sites : Fin n → List (Fin G.pieces)) (ψ : ∀ b, WordIdx G.spin (sites b) → L'.K)
    (b : Fin n) (s : WordIdx G.spin (sites b)) : (spinorListOf L' sites ψ).coeff b (wordIdxNats s) = ψ b s := by
  classical
  have h : ∃ s' : WordIdx G.spin (sites b), wordIdxNats s' = wordIdxNats s := ⟨s, rfl⟩
  show (if h : ∃ s' : WordIdx G.spin (sites b), wordIdxNats s' = wordIdxNats s then ψ b h.choose else 0) = ψ b s
  split_ifs
  exact congrArg (ψ b) (wordIdxNats_injective h.choose_spec)

/-- **The density vector of a block is the graded density of its spinor** (Theorem 15.22): the two carry the same sign
(`densityExponent_eq_signExp`). -/
theorem densityVector_spinorListOf {n : ℕ} (sites : Fin n → List (Fin G.pieces))
    (ψ : ∀ b, WordIdx G.spin (sites b) → L'.K) (b : Fin n) :
    densityVector (spinorListOf L' sites ψ) conj' b = gradedDensity conj' (sites b) (ψ b) := by
  ext y x
  rw [gradedDensity_apply]
  show (spinorListOf L' sites ψ).coeff b (densityVector.left y) *
      conj' ((spinorListOf L' sites ψ).coeff b (densityVector.right y)) *
        signOf L' (Overlap.densityExponent (Overlap.letterParities (pieceSites G.spin G.parity) (sites b)
          (densityVector.left y)) (Overlap.letterParities (pieceSites G.spin G.parity) (sites b)
            (densityVector.right y))) = _
  rw [densityExponent_eq_signExp, densityVector_left_eq, densityVector_right_eq, spinorListOf_coeff,
    spinorListOf_coeff]
  show _ * _ * (if _ = (0 : ZMod 2) then (1 : L'.K) else -1) = (if _ = (0 : ZMod 2) then (1 : L'.K) else -1) * _
  ring

/-- **The block spinors are actual** (Section 15): when the reading of the state diagram of
each block is a nonzero multiple of the graded density of its spinor, the density vectors of the spinor list lie in the
actual collection of the readings up to that multiple. -/
theorem spinorsActual_diagCollection {rd : ∀ {U V : List (Fin G.pieces)}, Diag G U V →
      SiteMatrix L'.K (pieceSites G.spin G.parity) U V} (hrd : DiagReading conj' rd)
    (hconj : ∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c))
    (hfin : ∀ U V : List (Fin G.pieces), (SymPlGH.projectiveRay L'.K '' Set.range (rd (U := U) (V := V))).Finite)
    {n : ℕ} (sites : Fin n → List (Fin G.pieces)) (ψ : ∀ b, WordIdx G.spin (sites b) → L'.K)
    (dg : ∀ b, Diag G [] (sites b)) (μ : Fin n → L'.K) (hμ : ∀ b, μ b ≠ 0)
    (hdg : ∀ b, rd (dg b) = μ b • gradedDensity conj' (sites b) (ψ b)) :
    (diagCollection hrd hconj hfin).SpinorsActual (spinorListOf L' sites ψ) := fun b =>
  ⟨μ b, hμ b, 1, one_ne_zero, dg b, by
    show μ b • densityVector (spinorListOf L' sites ψ) conj' b = 1 • rd (dg b)
    rw [densityVector_spinorListOf, hdg, one_smul]⟩

end Spinors

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
