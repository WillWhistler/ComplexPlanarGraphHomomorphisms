module

public import SymPlGH.Evaluation.Odd.Record.PinnedPowers
public import SymPlGH.Evaluation.Odd.Record.PinnedAdjoint
public import SymPlGH.Evaluation.Odd.Record.AvailableRoot
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePasses
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful

@[expose] public section

attribute [local simp] Function.swap

/-!
# The density of a physical state passes by the powers rule and the projection rule

Lemma 15.17 (the powers rule: the nonzero eigenvalues are one number), Theorem 15.20 (`P := u u^*` is an actual
even projection), Lemma 15.16 (the projection rule).

For a state `v` physical with its adjoint, the density `G = v v^*` is physical, so two of its powers are proportional
(`exists_pow_eq_smul_of_opinHolds`); its complex reading is positive semidefinite, so `G G = μ G` with `μ` in the
field, and `G = 0` when `μ = 0` (`exists_density_sq_eq_smul`). When `μ ≠ 0` the projection rule for the densities
`G` of the physical states of a given kind with `G G = μ G` makes every whole type pass the density of such a state
(`WholeLifts.passes_density_of_projRule`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q}

/-- **A matrix of the field with positive semidefinite complex reading and two proportional powers** is a multiple of
an idempotent: `A A = μ A` for some `μ` of the field, and `A = 0` when `μ = 0`. -/
theorem exists_mul_self_eq_smul_of_psd_pow {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι L.K}
    (hpsd : (A.map L.complexEmbedding).PosSemidef) {n m : ℕ} (hnm : n < m) {c : L.K} (hpow : A ^ m = c • A ^ n) :
    ∃ μ : L.K, A * A = μ • A ∧ (μ = 0 → A = 0) := by
  by_cases hA0 : A = 0
  · exact ⟨0, by rw [hA0, Matrix.zero_mul, smul_zero], fun _ => hA0⟩
  set H := A.map L.complexEmbedding with hHdef
  have hmap_pow : ∀ k : ℕ, (A ^ k).map L.complexEmbedding = H ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact Matrix.map_one _ (map_zero _) (map_one _)
    | succ k ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih]
  have hHpow : H ^ (n + (m - n)) = L.complexEmbedding c • H ^ n := by
    rw [show n + (m - n) = m by omega, ← hmap_pow m, ← hmap_pow n, hpow]
    ext i j
    simp
  obtain ⟨μc, hμc⟩ := ComplexRecordData.exists_mul_self_eq_smul_of_pow_eq hpsd (by omega : 0 < m - n) hHpow
  have hH0 : H ≠ 0 := fun h => hA0 (Matrix.map_injective L.complexEmbedding.injective (by
    beta_reduce
    rw [← hHdef, h]
    simp))
  -- the scalar lies in the field: it is the ratio of the traces of `A A` and `A`
  have htr : Matrix.trace H ≠ 0 := fun h0 => hH0 (hpsd.trace_eq_zero_iff.mp h0)
  have hAtr : Matrix.trace A ≠ 0 := fun h => htr (by rw [hHdef, ← AddMonoidHom.map_trace, h, map_zero])
  set μ : L.K := Matrix.trace (A * A) / Matrix.trace A with hμdef
  have hμμ : L.complexEmbedding μ = μc := by
    have h1 := congrArg Matrix.trace hμc
    rw [Matrix.trace_smul, smul_eq_mul] at h1
    rw [hμdef, map_div₀, AddMonoidHom.map_trace, AddMonoidHom.map_trace, Matrix.map_mul, ← hHdef, h1,
      mul_div_assoc, div_self htr, mul_one]
  have hAA : A * A = μ • A := by
    apply Matrix.map_injective L.complexEmbedding.injective
    beta_reduce
    rw [Matrix.map_mul, ← hHdef, hμc, ← hμμ]
    ext i j
    simp [hHdef]
  refine ⟨μ, hAA, fun h0 => absurd ?_ hH0⟩
  refine ComplexRecordData.eq_zero_of_mul_self_eq_zero hpsd.1 ?_
  rw [hμc, ← hμμ, h0, map_zero, zero_smul]

/-- The complex reading of the density of a state at the unit is positive semidefinite. -/
theorem posSemidef_map_atUnit_density {T : List (Fin R.letters)} (v : R.OMap [] T) :
    ((atUnit (R.regAlgebra laws) (ocomp laws v (oadj laws v))).map L.complexEmbedding).PosSemidef := by
  have e : (atUnit (R.regAlgebra laws) (ocomp laws v (oadj laws v))).map L.complexEmbedding =
      (atUnit (R.regAlgebra laws) v).map L.complexEmbedding *
        ((atUnit (R.regAlgebra laws) v).map L.complexEmbedding)ᴴ := by
    rw [atUnit_ocomp, atUnit_oadj, Matrix.map_mul]
    congr 1
    ext i j
    simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]
  rw [e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- **The powers rule for a physical density** (Section 15): for a state `v` physical with its adjoint, whose
density `G = v v^*` is a bimodule map, `G G = μ G` for some `μ` of the field, and `G = 0` when `μ = 0`. -/
theorem exists_density_sq_eq_smul {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) {T : List (Fin R.letters)} {v : R.OMap [] T} (hv : OPinAdj CL X v)
    (hvv : R.OBimod laws (ocomp laws v (oadj laws v))) :
    ∃ μ : L.K, ocomp laws (ocomp laws v (oadj laws v)) (ocomp laws v (oadj laws v)) =
        μ • ocomp laws v (oadj laws v) ∧ (μ = 0 → ocomp laws v (oadj laws v) = 0) := by
  obtain ⟨n, m, hnm, c, -, hpow⟩ := exists_pow_eq_smul_of_opinHolds C top finite hX (opinHolds_ocomp hv.1 hv.2)
  obtain ⟨μ, hμ, hμ0⟩ := exists_mul_self_eq_smul_of_psd_pow (posSemidef_map_atUnit_density v) hnm hpow
  -- a bimodule endomorphism is determined by its reading at the unit
  have hext : ∀ {F F' : R.OMap T T}, R.LeftLinear F → R.LeftLinear F' →
      atUnit (R.regAlgebra laws) F = atUnit (R.regAlgebra laws) F' → F = F' := by
    intro F F' hF hF' h
    rw [R.eq_leftExtend_atUnit laws hF, R.eq_leftExtend_atUnit laws hF', h]
  refine ⟨μ, hext (obimod_ocomp hvv hvv).1 (obimod_smul μ hvv).1 ?_, fun h0 => ?_⟩
  · rw [atUnit_ocomp, atUnit_smul, hμ]
  · rw [R.eq_leftExtend_atUnit laws hvv.1, hμ0 h0, leftExtend_zero laws]

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

/-- Every whole type passes the zero map. -/
theorem passes_zero (t : W.T) (w w' : List (Fin R.letters)) : W.PassesMap t (0 : R.OMap w w') := by
  unfold PassesMap
  rw [otensor_zero_right, ocomp_zero_right, otensor_zero_left, ocomp_zero_left]

/-- **The density of a physical state passes every whole type** (Section 15): by the powers rule the density
`G = v v^*` satisfies `G G = μ G`, and `G = 0` when `μ = 0`; the projection rule for the densities of the physical
states of the kind `Good` with `G G = μ G`, `μ ≠ 0`, then makes every whole type pass it. -/
theorem passes_density_of_projRule {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X)
    (Good : ∀ {T : List (Fin R.letters)}, R.OMap [] T → Prop)
    (hPR : ∀ {T : List (Fin R.letters)} (v : R.OMap [] T), OPinAdj CL X v → Good v →
      R.OBimod laws (ocomp laws v (oadj laws v)) → ∀ μ : L.K, μ ≠ 0 →
      ocomp laws (ocomp laws v (oadj laws v)) (ocomp laws v (oadj laws v)) = μ • ocomp laws v (oadj laws v) →
      ∀ t, W.PassesMap t (ocomp laws v (oadj laws v)))
    {T : List (Fin R.letters)} {v : R.OMap [] T} (hv : OPinAdj CL X v) (hG : Good v)
    (hvv : R.OBimod laws (ocomp laws v (oadj laws v))) :
    ∀ t, W.PassesMap t (ocomp laws v (oadj laws v)) := by
  obtain ⟨μ, hμ, hμ0⟩ := exists_density_sq_eq_smul C top finite hX hv hvv
  by_cases h0 : μ = 0
  · intro t
    rw [hμ0 h0]
    exact passes_zero t T T
  exact hPR v hv hG hvv μ h0 hμ

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
