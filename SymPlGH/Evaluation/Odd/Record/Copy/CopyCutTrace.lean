module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTrace
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bend trace of a copy cut from the trace law of the host (Section 15)

Lemma 15.17 (with
standard bends the contractions are ordinary positive traces), Lemma 15.17 (the counit of a vacuum is its standard
trace: the squared norm of its unit is its dimension).

A product `mul` and a unit `unit` on a word `w` satisfy the **trace law** (`HostTraceLaw`) when the partial trace over
the second input of the product, at the unit, is the adjoint of the unit:
`Σ_y mul(r y; r'' (x, y)) = conj unit(r'' x; r)`.
This is the statement that the counit is the relative standard trace of the left multiplications. Then:

* `bendTrace_copyCutO_of_traceLaw`: the bend trace of the copy cut `mul (c ⊗ 1)` of a bimodule state `c` is
  `unit^* c`;
* `trD_of_traceLaw`: with `unit^* c = b s` (`CopyCutData.c_norm`) the bend trace of the copy cut is `b s`
  (`CopyCutData.trD`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The trace law of a product and a unit on a word**: the partial trace over the second input of the product,
read at the unit, is the adjoint of the unit read at the unit. -/
def HostTraceLaw {w : List (Fin R.letters)} (mul : R.OMap (w ++ w) w) (unit : R.OMap [] w) : Prop :=
  ∀ (r r'' : R.Reg) (x : WordIdx R.letterDim w),
    ∑ y, atUnit (R.regAlgebra laws) mul (r, y) (r'', (appendEquiv R.letterDim w w).symm (x, y)) =
      R.conj (atUnit (R.regAlgebra laws) unit (r'', x) (r, ()))

variable {laws}

/-- **The copy cut at the unit**: `mul (c ⊗ 1)` has the entries `Σ_{r'', x} mul(p; r'' (x, y)) c(r'' x; r')`. -/
theorem atUnit_copyCutO_apply {w : List (Fin R.letters)} (mul : R.OMap (w ++ w) w) (c : R.OMap [] w)
    (p : R.Reg × WordIdx R.letterDim w) (r' : R.Reg) (y : WordIdx R.letterDim w) :
    atUnit (R.regAlgebra laws) (copyCutO laws mul c) p (r', y) =
      ∑ r'', ∑ x, atUnit (R.regAlgebra laws) mul p (r'', (appendEquiv R.letterDim w w).symm (x, y)) *
        atUnit (R.regAlgebra laws) c (r'', x) (r', ()) := by
  have h := atUnit_otensor_oid laws c w
  unfold copyCutO
  rw [atUnit_ocomp, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r'' _ => ?_
  rw [← (appendEquiv R.letterDim w w).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [h]
    simp only [Equiv.apply_symm_apply, show (appendEquiv R.letterDim [] w y).2 = y from rfl, ite_true, mul_one]
  · intro y' _ hy'
    rw [h]
    simp only [Equiv.apply_symm_apply]
    have : ¬ (y' = y) := hy'
    simp only [show (appendEquiv R.letterDim [] w y).2 = y from rfl, this, ite_false, mul_zero]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- **The bend trace of a copy cut is the counit of its state** (standard bends), given the trace law of the host. -/
theorem bendTrace_copyCutO_of_traceLaw (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w} {c : R.OMap [] w} (hm : R.OBimod laws mul)
    (hu : R.OBimod laws unit) (hc : R.OBimod laws c) (hT : HostTraceLaw laws mul unit) :
    bendTrace laws w (copyCutO laws mul c) = ocomp laws (oadj laws unit) c := by
  have hQ := obimod_copyCutO hm hc
  have h1 : R.OBimod laws (bendTrace laws w (copyCutO laws mul c)) := by
    unfold bendTrace
    exact obimod_ocomp (obimod_oadj laws (obimod_cupWord laws w))
      (obimod_ocomp (obimod_otensor hQ (obimod_oid laws _)) (obimod_cupWord laws w))
  have h2 : R.OBimod laws (ocomp laws (oadj laws unit) c) := obimod_ocomp (obimod_oadj laws hu) hc
  rw [R.eq_leftExtend_atUnit laws h1.1, R.eq_leftExtend_atUnit laws h2.1]
  congr 1
  ext ⟨r, ⟨⟩⟩ ⟨r', ⟨⟩⟩
  rw [atUnit_bendTrace_apply laws hs hb, atUnit_ocomp, atUnit_oadj, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [atUnit_copyCutO_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r'' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, hT r r'' x]
  rfl

/-- **The bend trace of a copy cut is the block dimension times the support** (`CopyCutData.trD`, Lemma 15.17), from
the trace law of the host and the squared norm of the unit against the copy (`CopyCutData.c_norm`). -/
theorem trD_of_traceLaw (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w} {c : R.OMap [] w} {b : ℕ} {s : R.Reg → L.K}
    (hm : R.OBimod laws mul) (hu : R.OBimod laws unit) (hc : R.OBimod laws c) (hT : HostTraceLaw laws mul unit)
    (hn : ocomp laws (oadj laws unit) c = (b : L.K) • ocut R s (oid laws [])) :
    bendTrace laws w (copyCutO laws mul c) = (b : L.K) • ocut R s (oid laws []) :=
  (bendTrace_copyCutO_of_traceLaw hs hb hm hu hc hT).trans hn

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
