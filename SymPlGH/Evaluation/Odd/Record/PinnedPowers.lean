module

public import SymPlGH.Evaluation.Odd.Record.PinnedRays
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants

/-!
# Two proportional powers of a physical opened map

Lemma 15.17 (positive traces of actual projections are one scalar: the powers rule),
Lemma 13.28 (finitely many rays at a fixed boundary).

The powers of a physical opened endomorphism are physical, so they lie on finitely many rays at the fixed boundary
(`rays_finite_opinHolds`); two of them are proportional, with a nonzero factor of the field
(`exists_pow_eq_smul_of_opinHolds`). Read at the unit, the powers of the opened map are the powers of its matrix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}

/-- **The powers of an opened endomorphism**: `G^0 = 1`, `G^(k+1) = G G^k`. -/
def opow (laws : R.Laws) {w : List (Fin R.letters)} (G : R.OMap w w) : ℕ → R.OMap w w
  | 0 => oid laws w
  | k + 1 => ocomp laws G (opow laws G k)

/-- **The powers of an opened endomorphism read at the unit are the powers of its matrix.** -/
theorem atUnit_opow {w : List (Fin R.letters)} (G : R.OMap w w) :
    ∀ k, atUnit (R.regAlgebra laws) (opow laws G k) = atUnit (R.regAlgebra laws) G ^ k
  | 0 => by rw [pow_zero]; exact atUnit_oid (laws := laws) w
  | k + 1 => by
    rw [pow_succ', ← atUnit_opow G k]
    exact atUnit_compNode _ G (opow laws G k)

variable {CL : RecordCodeLegs R laws q} {X : LegGens R q}

/-- **The powers of a physical opened endomorphism are physical.** -/
theorem opinHolds_opow {w : List (Fin R.letters)} {G : R.OMap w w} (hG : OPinHolds CL X G) :
    ∀ k, OPinHolds CL X (opow laws G k)
  | 0 => opinHolds_oid w
  | k + 1 => opinHolds_ocomp hG (opinHolds_opow hG k)

/-- **Two proportional opened maps on one ray are proportional over the field**: if the complex readings span the
same complex line, a nonzero field element carries one to the other, or both vanish. -/
theorem exists_eq_smul_of_projectiveRay {u v : List (Fin R.letters)} {f g : R.OMap u v}
    (h : projectiveRay ℂ (cplx f) = projectiveRay ℂ (cplx g)) : ∃ c : L.K, c ≠ 0 ∧ g = c • f := by
  classical
  by_cases hf : f = 0
  · have hcf : cplx f = 0 := by rw [hf]; exact Matrix.map_zero _ (map_zero _)
    rw [hcf, projectiveRay_zero] at h
    have hg : cplx g = 0 := (Submodule.span_singleton_eq_bot.mp h.symm)
    have hg' : g = 0 := by
      ext p r
      have := congrFun (congrFun hg p) r
      simpa using this
    exact ⟨1, one_ne_zero, by rw [hg', hf, smul_zero]⟩
  · obtain ⟨p₀, r₀, hpr⟩ : ∃ p r, f p r ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hf (Matrix.ext hne)
    have hgmem : cplx g ∈ projectiveRay ℂ (cplx f) := by
      rw [h]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp hgmem
    have hentry : ∀ p r, L.complexEmbedding (g p r) = c' * L.complexEmbedding (f p r) := fun p r => by
      have := congrFun (congrFun hc' p) r
      simpa [cplx] using this.symm
    set c : L.K := g p₀ r₀ / f p₀ r₀ with hc
    have hfe : L.complexEmbedding (f p₀ r₀) ≠ 0 := by
      rw [map_ne_zero]
      exact hpr
    have hcc : L.complexEmbedding c = c' := by
      rw [hc, map_div₀, hentry p₀ r₀, mul_div_assoc, div_self hfe, mul_one]
    have hgc : g = c • f := by
      ext p r
      apply L.complexEmbedding.injective
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, hcc, hentry p r]
    refine ⟨c, fun hc0 => ?_, hgc⟩
    have hg0 : g = 0 := by rw [hgc, hc0, zero_smul]
    have hr : projectiveRay ℂ (cplx g) = ⊥ := by
      rw [hg0]
      have : cplx (0 : R.OMap u v) = 0 := Matrix.map_zero _ (map_zero _)
      rw [this, projectiveRay_zero]
    rw [← h] at hr
    apply hf
    ext p r
    have h0 : cplx f = 0 := Submodule.span_singleton_eq_bot.mp hr
    have := congrFun (congrFun h0 p) r
    simpa using this

/-- **Two powers of a physical opened endomorphism are proportional** (Lemmas 15.17 and 17.24): the powers are physical
and lie on finitely many rays at the fixed boundary, so two of them lie on one ray; read at the unit they are powers
of the matrix of the map. -/
theorem exists_pow_eq_smul_of_opinHolds {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL)
    (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) {w : List (Fin R.letters)} {G : R.OMap w w} (hG : OPinHolds CL X G) :
    ∃ n m, n < m ∧ ∃ c : L.K, c ≠ 0 ∧
      atUnit (R.regAlgebra laws) G ^ m = c • atUnit (R.regAlgebra laws) G ^ n := by
  have hfin := rays_finite_opinHolds C top finite hX w w
  have hmaps : ∀ k, projectiveRay ℂ (cplx (opow laws G k)) ∈
      projectiveRay ℂ '' (cplx '' {f : R.OMap w w | OPinHolds CL X f}) :=
    fun k => ⟨cplx (opow laws G k), ⟨opow laws G k, opinHolds_opow hG k, rfl⟩, rfl⟩
  obtain ⟨n, m, hnm, hray⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmaps hfin
  obtain ⟨c, hc, hcm⟩ := exists_eq_smul_of_projectiveRay hray
  refine ⟨n, m, hnm, c, hc, ?_⟩
  rw [← atUnit_opow G m, ← atUnit_opow G n, hcm, atUnit_smul]

end SymPlGH.Evaluation.Odd.Record
