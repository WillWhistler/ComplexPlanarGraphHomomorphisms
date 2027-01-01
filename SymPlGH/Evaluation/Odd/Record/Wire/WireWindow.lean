module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireOps
public import SymPlGH.Evaluation.Odd.Record.CycleWindow
public import SymPlGH.Evaluation.Odd.Record.BendTrace

/-!
# The window of a cut through moving wires

Lemma 15.24 (a cut over the fixed algebra `R` adds only a bounded number of matrix indices; at a join the two
child matrices are tensored and their common indices contracted, keeping at every interval cut its two end indices and
those of the at most two other moving inputs).

An operator of `u₁ u₂` of the form `(1_{u₁} ⊗ g)(f ⊗ 1_{u₂})`, with `f : u₁ → u₁ x` and `g : x u₂ → u₂` arbitrary
opened maps joined by the wires `x`, acts on chain composites through a window indexed by `R × R × idx(x)`: the
two `R` indices of the `R` line crossing the cut and the coordinates of the wires (`atUnit_wire_chainComp`). No
linearity of `f`, `g` or of the chain factors is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The coordinates of `u₁ (x u₂)` at `(a, (w, b))`, read in `(u₁ x) u₂`, are `((a, w), b)`. -/
theorem appendEquiv_cast_assoc_split {n : ℕ} (dim : Fin n → ℕ) (u₁ x u₂ : List (Fin n)) (a : WordIdx dim u₁)
    (w : WordIdx dim x) (b : WordIdx dim u₂) :
    appendEquiv dim (u₁ ++ x) u₂ (cast (congrArg (WordIdx dim) (List.append_assoc u₁ x u₂).symm)
        ((appendEquiv dim u₁ (x ++ u₂)).symm (a, (appendEquiv dim x u₂).symm (w, b)))) =
      ((appendEquiv dim u₁ x).symm (a, w), b) := by
  set j' := cast (congrArg (WordIdx dim) (List.append_assoc u₁ x u₂).symm)
    ((appendEquiv dim u₁ (x ++ u₂)).symm (a, (appendEquiv dim x u₂).symm (w, b))) with hj'
  have hc : assocIdx dim u₁ x u₂ j' = (appendEquiv dim u₁ (x ++ u₂)).symm (a, (appendEquiv dim x u₂).symm (w, b)) := by
    rw [← cast_assoc_eq dim u₁ x u₂ (List.append_assoc u₁ x u₂) j', hj', cast_cast, cast_eq]
  have h2 := appendEquiv_assocIdx dim u₁ x u₂ j'
  rw [hc, Equiv.apply_symm_apply] at h2
  have hb := congrArg (fun z => (appendEquiv dim x u₂ z)) (congrArg Prod.snd h2)
  simp only [Equiv.apply_symm_apply] at hb
  have ha := congrArg Prod.fst h2
  simp only at ha
  refine Prod.ext ?_ (congrArg Prod.snd hb).symm
  apply (appendEquiv dim u₁ x).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext ha.symm (congrArg Prod.fst hb).symm

variable (laws) in
/-- **The left window operator**: at `m = (s₂, s, w)`, the slice `w` of the wire coordinates, the `R` line carried
past `u₁` by the passage and cut at `(s₂, s)`: `c⁻¹ (1 ⊗ E_{s₂ s}) c` after the slice. -/
def wireLeftOp (u₁ x : List (Fin R.letters)) (m : R.Reg × R.Reg × WordIdx R.letterDim x) :
    Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim (u₁ ++ x)) L.K :=
  Matrix.of fun p k => ∑ y₁, (wordPassage (R.refPassage laws) u₁).cinv p (y₁, m.1) *
    (wordPassage (R.refPassage laws) u₁).c (y₁, m.2.1) (k.1, (appendEquiv R.letterDim u₁ x k.2).1) *
      if (appendEquiv R.letterDim u₁ x k.2).2 = m.2.2 then 1 else 0

/-- The unit reading of a target-transported map is the reindexed unit reading. -/
theorem atUnit_ocast_right {u v v' : List (Fin R.letters)} (h : v = v') (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (ocast R rfl h f) =
      (atUnit (R.regAlgebra laws) f).submatrix (fun (k : R.Reg × WordIdx R.letterDim v') => (k.1, cast (congrArg (WordIdx R.letterDim) h.symm) k.2))
        id := by
  subst h
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
