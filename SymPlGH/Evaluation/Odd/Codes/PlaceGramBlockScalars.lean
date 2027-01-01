module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramPointsOrth
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCount
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCentreColumns

/-!
# The block premises of the count from the trace vector of the centre action (Lemma 15.17)

Lemma 15.17 (the counit is a trace; a special code
is a sum of matrix blocks), Lemma 15.17.

Let `σ` be a multiplicative action of a code `Z` (on its whole space, symmetric counit), `e` an idempotent and `w_x`
an orthonormal basis of the corner `e·Z` (`Σ_x w_x w_xᴴ = L(e)`), and `α_h = tr σ_h` the trace vector of the action,
with conjugate `ᾱ`. Then the synthesis of the head by the corner basis is the action of `e ᾱ`
(`corner_synthesis_eq`), and for central idempotents `p_a` under `e` with `p_a ᾱ = s_a p_a` (the trace vector acts on
each block by a scalar):

* `blockScalars_hblock`: `σ(p_a) (Σ_x tr(σ(w_x)ᴴ F) σ(w_x)) = s_a σ(p_a)`;
* `blockScalars_htrB`: `tr σ(p_a) = conj(s_a) ε(p_a)`, `ε(x) = Σ_g conj(η_g) x_g`;

the premises `hblock` and `htrB` of `gram_of_blockCount`. When `ᾱ` is central, it acts on each block point
`e z_a` by a scalar (`relPoints_traceVec_scalar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

variable {Y : Type} [Fintype Y] [DecidableEq Y] {Z : FrobCode} {σ : Matrix Y (Z.H × Y) ℂ}
  {X : Type} [Fintype X] [DecidableEq X]

/-- The centre action is homogeneous. -/
theorem centreAct_smul' (s : ℂ) (w : Z.H → ℂ) : centreAct σ (s • w) = s • centreAct σ w := by
  simp only [centreAct, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- The trace of the centre action of `w` is the `w`-weighted sum of the traces of the placed
    slices. -/
theorem trace_centreAct (w : Z.H → ℂ) : (centreAct σ w).trace = ∑ h, w h * (placeSlice σ h).trace := by
  simp only [centreAct, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- **The block premise `htrB`**: `tr σ(p) = conj(s) ε(p)` for a central idempotent `p` on which `ᾱ` acts by `s`. -/
theorem blockScalars_htrB (hP : Z.P = 1)
    (hsym : ∀ a b : Matrix Z.H Unit ℂ,
      (Z.ηᴴ * (Z.m * columnTensor a b)) () () = (Z.ηᴴ * (Z.m * columnTensor b a)) () ())
    (p : Z.H → ℂ) (hpp : Z.vmul p p = p) (hcen : ∀ w, Z.vmul p w = Z.vmul w p) {s : ℂ}
    (hs : Z.vmul p (fun h => star (placeSlice σ h).trace) = s • p) :
    (centreAct σ p).trace = star s * ∑ g, star (Z.η g ()) * p g := by
  have hL := FrobCode.conjTranspose_lmulV_of_central_idem hP hsym p hpp hcen
  have hpp' := FrobCode.inner_of_central_idem hP hsym p p hpp hcen
  rw [hpp] at hpp'
  rw [trace_centreAct]
  -- Σ_h p_h α_h = ⟨ᾱ, p⟩ = ⟨ᾱ, L(p) p⟩ = ⟨L(p) ᾱ, p⟩ = ⟨s p, p⟩
  have e1 : ∑ h, p h * (placeSlice σ h).trace =
      ∑ h, star (Z.vmul p (fun h => star (placeSlice σ h).trace) h) * p h := by
    conv_lhs => rw [← hpp]
    rw [← FrobCode.lmulV_mulVec_code, ← FrobCode.lmulV_mulVec_code]
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    have hh := congrFun (congrFun hL h) g
    rw [Matrix.conjTranspose_apply] at hh
    rw [← hh]; ring
  rw [e1, hs]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc]
  rw [← Finset.mul_sum, hpp']

/-- **The trace vector acts on each block point by a scalar** when it is central: `(e z_a) ᾱ = s_a (e z_a)`. -/
theorem relPoints_traceVec_scalar (MU : EmbeddedRegularMatrixUnits (algebraMap ℂ ℂ) Z.P Z.m Z.η) (hP : Z.P = 1)
    (hassoc : ∀ x y w : Z.H → ℂ, Z.vmul (Z.vmul x y) w = Z.vmul x (Z.vmul y w)) (e : Z.H → ℂ)
    (hαc : ∀ y, Z.vmul (fun h => star (placeSlice σ h).trace) y = Z.vmul y (fun h => star (placeSlice σ h).trace))
    (a : Fin MU.blocks) :
    ∃ s : ℂ, Z.vmul (FrobCode.relPoints MU e a) (fun h => star (placeSlice σ h).trace) =
      s • FrobCode.relPoints MU e a := by
  obtain ⟨c, hc⟩ := FrobCode.vmul_blockUnit_central MU a (w := fun h => star (placeSlice σ h).trace)
    (by rw [hP, Matrix.one_mulVec]) (fun y _ => hαc y)
  refine ⟨c, ?_⟩
  unfold FrobCode.relPoints
  rw [hassoc, hc, FrobCode.blockVmul_smul_right]

end SymPlGH.Evaluation.Odd.Codes
