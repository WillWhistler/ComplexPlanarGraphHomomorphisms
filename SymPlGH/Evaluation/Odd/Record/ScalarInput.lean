module

public import SymPlGH.Evaluation.Odd.Record.ParityKeyedInput
public import SymPlGH.Evaluation.Odd.Record.SameTransportSlot
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyComponents
public import SymPlGH.Evaluation.Odd.Record.RootPasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scalars of the tree states and cap systems of a verification input

Theorem 15.20 (for `u ≠ 0` the density, normalised to a projection, is a pure neutral state
of `H_T` that factors as a product of pure densities over the groups of external positions of the single
vertices; the homogeneous representative of every nonzero pure ray is chosen afterwards, with free length and
phase), Lemma 15.24.

The fibre reading of a tree state or a cap system at a support is a scalar times the density of the product of its
block spinors (`VerificationInput.wvalAt`). The block spinors are fixed by the tables, so the scalar is the remaining
normalization. `I.withScalars σT σC` replaces the scalars of an input and keeps everything else, in particular its
shared data and its generators (`withScalars_shared`, `withScalars_gens`).

The normalization at a support `z` (`normTree`, `normCap`): if the fibre reads the state as `λ ψψ^*`, pairing the
state with the unit of the letter algebras of its word gives a closed diagram, the scalar `c` of its cut by `z`
(`closedScalar`) is read as `λ ‖ψ‖²` (the Koszul sign vanishes on the diagonal of the density), so
`λ = c / ‖ψ‖²`. `I.normalized` is the input with these scalars at every support.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The scalars of the tree states of an input, at every available support. -/
abbrev TreeScalars (I : VerificationInput R laws) : Type :=
  I.avail → ∀ (U : List (Fin I.pieces)) (t : Expr R.signature [] (U.map I.base)),
    Expr.Labels R.Perms R.readerCount t → ℂ

/-- The scalars of the cap systems of an input, at every available support. -/
abbrev CapScalars (I : VerificationInput R laws) : Type :=
  I.avail → ∀ (U : List (Fin I.pieces)) (c : Expr R.signature (U.map I.base) []),
    Expr.Labels R.Perms R.readerCount c → ℂ

/-- **The input with the scalars of its tree states and cap systems replaced**; everything else is that of `I`. -/
def withScalars (I : VerificationInput R laws) (σT : I.TreeScalars) (σC : I.CapScalars) :
    VerificationInput R laws :=
  { I with treeScalar := σT, capScalar := σC }

section WithScalars

variable (I : VerificationInput R laws) (σT : I.TreeScalars) (σC : I.CapScalars)

end WithScalars

/-! ## The scalar of a closed map at a support -/

section Closed

variable (laws) in
open Classical in
/-- **The scalar of a closed map at a support**: the `c` of the field with `z f = c z`, zero when there is none
(Lemma 15.17: the closed diagrams act at a component by scalars). -/
def closedScalar (z : R.Reg → L.K) (f : R.OMap [] []) : L.K :=
  if h : ∃ c : L.K, ocut R z f = c • ocut R z (oid laws []) then h.choose else 0

variable (laws) in
/-- **The cut of the identity of the empty word by a nonzero element is nonzero**: read at the unit it is the left
multiplication. -/
theorem ocut_oid_nil_ne_zero {z : R.Reg → L.K} (hz : z ≠ 0) : ocut R z (oid laws []) ≠ 0 := by
  intro h0
  apply hz
  have h := toReg_atUnit_ocut_oid_nil laws z
  rw [h0] at h
  have h1 : toReg (atUnit (R.regAlgebra laws) (0 : R.OMap [] [])) = R.leftMul 0 := by
    rw [leftMul_zero]
    ext i j
    simp [toReg, atUnit]
  exact leftMul_injective laws (h.symm.trans h1)

end Closed

/-! ## The squared norm of a spinor -/

/-- **The squared norm of a spinor**. -/
def spinorNormSq {p : ℕ} {spin : Fin p → ℕ} {U : List (Fin p)} (ψ : Spinor spin U) : ℝ :=
  ∑ s, Complex.normSq (ψ s)

/-! ## The normalization of the tree states and cap systems -/

/-- **The normalization of a tree state at a support** (Section 15): the scalar of the pairing of
its uncut state with the unit of the letter algebras of its word, cut by the support, divided by the squared norm of
the product of its block spinors. -/
def normTree (I : VerificationInput R laws) : I.TreeScalars := fun z U t ℓ =>
  L.complexEmbedding (closedScalar laws z.1 (ocomp laws (oadj laws (unitState laws I.proj U)) (I.treeVal U t ℓ))) /
    (spinorNormSq (I.treeSpinorAt z U t ℓ) : ℂ)

/-- **The normalization of a cap system at a support** (Theorem 15.20 and Lemma 15.24). -/
def normCap (I : VerificationInput R laws) : I.CapScalars := fun z U c ℓ =>
  L.complexEmbedding (closedScalar laws z.1 (ocomp laws (oadj laws (unitState laws I.proj U)) (I.capVal U c ℓ))) /
    (spinorNormSq (I.capSpinorAt z U c ℓ) : ℂ)

/-- **The input normalized at every support**: the scalars of its tree states and cap systems are the
normalizations of Theorem 15.20. -/
def normalized (I : VerificationInput R laws) : VerificationInput R laws :=
  I.withScalars I.normTree I.normCap

section Normalized

variable (I : VerificationInput R laws)

end Normalized

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
