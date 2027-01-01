module

public import SymPlGH.Evaluation.Odd.Record.CarriedSpanTraces

/-!
# The right counit traces from a spanning family of the opened code (Lemma 15.17)

Lemma 15.17 (in the opening by the regular algebra `R` the copy units `1_(ij)` and the grade
vectors `t_g` of the opened `J` span it, `tr T_g = 0` for `g ≠ 0`), Lemma 15.17 (the right trace at the surviving index
is the counit times the normalization), Lemma 13.19 (opened points).

The copy units and grade vectors of `J` live on the code opened by the regular frame, not on the columns of the code.
An opening of a code `K` for a family `G` (`OpenedCounitSpan`) is a space `V` with a map `Ω` of the range of `K` into
it and two linear forms, an opened trace `trO` and an opened counit `εO`, which read the trace `x ↦ tr Σ_h x_h G_h` and
the counit `ε` through `Ω` up to one nonzero scale `κ`. If `trO = d εO` on a family spanning the image of `Ω`, then
`tr G_h = d conj η_h` (`OpenedCounitSpan.trace_eq`): the faithful opening transfers the counit trace back to the
code. For the adjoint carried fibres this is the counit trace `tr F_h = d η_h` (`trace_carriedFibre_of_openedSpan`).

The opening by the coordinates `Fin k` of a frame resolution, `Ω x = (h ↦ x_h w₀)` with `tr w₀ ≠ 0`, the opened trace
`tr Σ_h A_h ⊗ G_h` and the opened counit `Σ_h conj(η_h) tr A_h`, is an instance (`OpenedCounitSpan.of_kron`); so is the
code itself (`OpenedCounitSpan.of_span`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (carriedFibre)
open scoped Kronecker

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The counit traces from the values on the range of the code**: for a family reading its index on the support, if
`tr Σ_h x_h G_h = d ε(x)` for every vector `x` on the code, then `tr G_h = d conj η_h`. -/
theorem trace_eq_counit_of_range (K : FrobCode) {G : K.H → Matrix Y Y ℂ} (hGP : ∀ h, ∑ g, K.P g h • G g = G h)
    (d : ℂ) (hx : ∀ x : Matrix K.H Unit ℂ, K.P * x = x → (∑ h, x h () • G h).trace = d * (K.ηᴴ * x) () ())
    (h : K.H) : (G h).trace = d * star (K.η h ()) := by
  refine trace_eq_counit_of_span K hGP (fun g => Matrix.of fun g' (_ : Unit) => K.P g' g) ?_ d ?_ h
  · intro x hxP
    refine ⟨fun g => x g (), ?_⟩
    ext g' u
    cases u
    have e := congrFun (congrFun hxP g') ()
    rw [Matrix.mul_apply] at e
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← e]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  · intro g
    apply hx
    ext g' u
    have e := congrFun (congrFun K.idem g') g
    rw [Matrix.mul_apply] at e
    rw [Matrix.mul_apply, Matrix.of_apply]
    simpa only [Matrix.of_apply] using e

/-- **An opening of a code with an opened spanning family of counit traces** (Lemma 15.17): a space `V`, a
map `Ω` of the range of `K` into `V`, an opened trace `trO` and an opened counit `εO` reading the trace of the family
`G` and the counit of `K` through `Ω` up to a nonzero scale `κ`, and a family `A` spanning the image of `Ω` on which
`trO = d εO`. -/
def OpenedCounitSpan (K : FrobCode) (G : K.H → Matrix Y Y ℂ) (d : ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (Ω : Matrix K.H Unit ℂ → V) (trO εO : V →ₗ[ℂ] ℂ) (κ : ℂ)
    (n : ℕ) (A : Fin n → V), κ ≠ 0 ∧
    (∀ x : Matrix K.H Unit ℂ, K.P * x = x → trO (Ω x) = κ * (∑ h, x h () • G h).trace) ∧
    (∀ x : Matrix K.H Unit ℂ, K.P * x = x → εO (Ω x) = κ * (K.ηᴴ * x) () ()) ∧
    (∀ x : Matrix K.H Unit ℂ, K.P * x = x → ∃ a : Fin n → ℂ, Ω x = ∑ i, a i • A i) ∧
    ∀ i, trO (A i) = d * εO (A i)

/-- **The counit traces from an opened spanning family** (Lemma 15.17): through a faithful opening, the
opened trace being `d` times the opened counit on a spanning family gives `tr G_h = d conj η_h`. -/
theorem OpenedCounitSpan.trace_eq {K : FrobCode} {G : K.H → Matrix Y Y ℂ} {d : ℂ} (hO : OpenedCounitSpan K G d)
    (hGP : ∀ h, ∑ g, K.P g h • G g = G h) (h : K.H) : (G h).trace = d * star (K.η h ()) := by
  obtain ⟨V, _, _, Ω, trO, εO, κ, n, A, hκ, htrΩ, hεΩ, hspan, hval⟩ := hO
  refine trace_eq_counit_of_range K hGP d (fun x hx => ?_) h
  obtain ⟨a, ha⟩ := hspan x hx
  have e1 : trO (Ω x) = d * εO (Ω x) := by
    rw [ha, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hval i, smul_eq_mul, smul_eq_mul]
    ring
  rw [htrΩ x hx, hεΩ x hx] at e1
  apply mul_left_cancel₀ hκ
  rw [e1]
  ring

/-- The opened trace on the coordinates `Fin k` of a frame: `A ↦ tr Σ_h A_h ⊗ G_h`. -/
def kronTraceForm (K : FrobCode) (G : K.H → Matrix Y Y ℂ) (k : ℕ) :
    (K.H → Matrix (Fin k) (Fin k) ℂ) →ₗ[ℂ] ℂ where
  toFun A := (∑ h, A h ⊗ₖ G h).trace
  map_add' A A' := by
    simp only [Pi.add_apply, Matrix.add_kronecker, Finset.sum_add_distrib, Matrix.trace_add]
  map_smul' a A := by
    simp only [Pi.smul_apply, Matrix.smul_kronecker, ← Finset.smul_sum, Matrix.trace_smul, RingHom.id_apply]

/-- The opened counit on the coordinates `Fin k` of a frame: `A ↦ Σ_h conj(η_h) tr A_h`. -/
def kronCounitForm (K : FrobCode) (k : ℕ) : (K.H → Matrix (Fin k) (Fin k) ℂ) →ₗ[ℂ] ℂ where
  toFun A := ∑ h, star (K.η h ()) * (A h).trace
  map_add' A A' := by
    simp only [Pi.add_apply, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  map_smul' a A := by
    simp only [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

/-- **The opening by the coordinates of a frame** (Lemma 13.19): for a frame matrix `w₀` of nonzero trace, a family of
`M_k`-valued columns spanning the opened columns `h ↦ x_h w₀` of the range of `K`, with opened trace
`tr Σ_h A_h ⊗ G_h = d Σ_h conj(η_h) tr A_h`, is an opened spanning family. -/
theorem OpenedCounitSpan.of_kron (K : FrobCode) (G : K.H → Matrix Y Y ℂ) {k : ℕ} (w₀ : Matrix (Fin k) (Fin k) ℂ)
    (hw₀ : w₀.trace ≠ 0) {n : ℕ} (A : Fin n → K.H → Matrix (Fin k) (Fin k) ℂ)
    (hspan : ∀ x : Matrix K.H Unit ℂ, K.P * x = x → ∃ a : Fin n → ℂ, (fun h => x h () • w₀) = ∑ i, a i • A i)
    (d : ℂ) (hval : ∀ i, (∑ h, A i h ⊗ₖ G h).trace = d * ∑ h, star (K.η h ()) * (A i h).trace) :
    OpenedCounitSpan K G d := by
  refine ⟨K.H → Matrix (Fin k) (Fin k) ℂ, inferInstance, inferInstance, fun x h => x h () • w₀,
    kronTraceForm K G k, kronCounitForm K k, w₀.trace, n, A, hw₀, ?_, ?_, hspan, hval⟩
  · intro x _
    show (∑ h, (x h () • w₀) ⊗ₖ G h).trace = _
    simp only [Matrix.trace_sum, Matrix.smul_kronecker, Matrix.trace_smul, Matrix.trace_kronecker, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  · intro x _
    show ∑ h, star (K.η h ()) * (x h () • w₀).trace = _
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

end SymPlGH.Evaluation.Odd.Record
