module

public import SymPlGH.Evaluation.Odd.Record.CarriedIndependent

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right counit traces of the carried fibres from a spanning family (Lemma 15.17)

Lemma 15.17 (the copy units and grade vectors span the opened `J`), Lemma 15.17 (the right
trace is the counit times the normalization).

The trace `x ↦ tr Σ_h x_h G_h` of a family reading its index on the support is linear. So if it equals `d ε` on a family
spanning the range of the code (the copy units and the grade vectors of every component), then `tr G_h = d conj η_h`
(`trace_eq_counit_of_span`). For the adjoint carried fibres this is the counit trace `tr F_h = d η_h` of the carried
fibres (`trace_carriedFibre_of_span`), the condition `hF` of the right traces of the readers.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (carriedFibre)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The counit traces from a spanning family**: for a family reading its index on the support, if every vector on
the code is a combination of columns `t i` on which `tr Σ_h (t i)_h G_h = d ε(t i)`, then `tr G_h = d conj η_h`. -/
theorem trace_eq_counit_of_span (K : FrobCode) {G : K.H → Matrix Y Y ℂ} (hGP : ∀ h, ∑ g, K.P g h • G g = G h)
    {ι : Type} [Fintype ι] (t : ι → Matrix K.H Unit ℂ)
    (hspan : ∀ x : Matrix K.H Unit ℂ, K.P * x = x → ∃ a : ι → ℂ, x = ∑ i, a i • t i) (d : ℂ)
    (hval : ∀ i, (∑ h, t i h () • G h).trace = d * (K.ηᴴ * t i) () ()) (h : K.H) :
    (G h).trace = d * star (K.η h ()) := by
  have hx : K.P * (Matrix.of fun g (_ : Unit) => K.P g h) = Matrix.of fun g (_ : Unit) => K.P g h := by
    ext g u
    have e := congrFun (congrFun K.idem g) h
    rw [Matrix.mul_apply] at e
    rw [Matrix.mul_apply, Matrix.of_apply]
    exact e
  obtain ⟨a, ha⟩ := hspan _ hx
  have hcol : ∀ g, K.P g h = ∑ i, a i * t i g () := by
    intro g
    have e := congrFun (congrFun ha g) ()
    simpa [Matrix.sum_apply, Matrix.smul_apply] using e
  have hεcol : ∑ g, star (K.η g ()) * K.P g h = star (K.η h ()) := by
    have e := congrFun (congrFun K.supp.unitSupport h) ()
    rw [Matrix.mul_apply] at e
    rw [← e, star_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hP := congrFun (congrFun K.adj g) h
    rw [Matrix.conjTranspose_apply] at hP
    rw [star_mul', ← hP, mul_comm]
  calc (G h).trace = (∑ g, K.P g h • G g).trace := by rw [hGP h]
    _ = ∑ i, a i * (∑ g, t i g () • G g).trace := by
        simp only [hcol, Finset.sum_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
    _ = d * ∑ g, star (K.η g ()) * K.P g h := by
        simp only [hval, hcol, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring
    _ = d * star (K.η h ()) := by rw [hεcol]

end SymPlGH.Evaluation.Odd.Record
