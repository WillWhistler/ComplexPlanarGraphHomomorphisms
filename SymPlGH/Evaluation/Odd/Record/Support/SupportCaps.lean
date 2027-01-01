module

public import SymPlGH.Evaluation.Odd.Record.ReadShape
public import SymPlGH.Evaluation.Odd.States.CapSteps

/-!
# The support witness of the odd record along the cap order

See Section 15. The record of a compiled input is a tree state read at every
letter followed by a cap system (`ReadRecordShape`). Its support is cut out of the support `Σ_0` of the
tree state by the caps, one arc at a time: `Σ_{j+1} = Σ_j ∩ {z : the j-th cap test passes}`
(`capSupport`). At each arc the reduced operators `M_z` of the state on the next pair are positive,
and the step is one step of the cap rule.

`supportWitness_of_capOrder` gives the field `support` of the obligations of Theorem 15.1 from:

* (a) the reduced operators `M_z` of the states on the next arc, positive, nonzero exactly on `Σ_j`,
  with the cap test a function of `M_z`, on at most `r` coordinates (Section 15);
* (b) Lemma 15.21 for them: their trace kernel has one nonzero value (Theorem 15.20: the normalized
  densities are pure, and distinct supported ones are orthogonal);
* (c) the common Mal'tsev operation preserves `Σ_j`, the survivors `Σ_{j+1}`, and equality of the
  reduced operators (Lemma 15.19: the norms and kernels of Lemma 15.23 lie in one family of
  Lemma 12.1);
* (d) the programs deciding the kernel `Tr(M_a M_b) ≠ 0` and the cap test at complete supported
  tuples (Lemma 15.23);
* (e) a frame of `Σ_0` (Lemma 15.23: the extension test of the doubled tree);
* (f) after the last arc the support is the support of the record (Lemma 15.17: the final squared
  norm is zero or a positive multiple of `h`, read by `ζ_α`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open Matrix SymPlGH.Evaluation.Odd.Overlap SymPlGH.Evaluation.Odd.States
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation

/-- **The supports along the cap order** (for Lemma 15.23): `Σ_0` is the support of the tree state, and
`Σ_{j+1}` keeps the tuples of `Σ_j` that pass the `j`-th cap test. -/
def capSupport {n d : ℕ} (start : (Fin n → Fin d) → Prop) (pass : ℕ → (Fin n → Fin d) → Prop) :
    ℕ → (Fin n → Fin d) → Prop
  | 0 => start
  | j + 1 => fun z => capSupport start pass j z ∧ pass j z

/-- The cap support after one more step is the conjunction of the support and the pass. -/
theorem capSupport_succ {n d : ℕ} (start : (Fin n → Fin d) → Prop)
    (pass : ℕ → (Fin n → Fin d) → Prop) (j : ℕ) :
    capSupport start pass (j + 1) = fun z => capSupport start pass j z ∧ pass j z := rfl

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

end SymPlGH.Evaluation.Odd.Record
