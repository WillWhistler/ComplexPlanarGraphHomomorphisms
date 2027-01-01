module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPush
public import SymPlGH.Evaluation.Odd.Record.DensityTensor
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.OCutLeftLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The scalar of a twisted state

See Section 15.

For a right-linear state `v : [] → w` twisted by `α_g`, the closed density `v^* v` is a central element of `R`, and its
trace against a central cut `z` is the trace of the bend trace `cup^* (v v^* ⊗ 1) cup` against the translated cut
`α_g z` (`trace_ocut_bendTrace_twisted`). So when the bend trace of `v v^*` is a scalar `c` on a cut `α_g e₀`, the
density `v^* v` is the same scalar `c` on the input cut `e₀` (`ocut_oadj_ocomp_of_bendTrace`). The state cut on its
output, `u = α_g(e₀) v = v e₀` (`ocut_twisted`), then satisfies `u^* u = c e₀`, `(u u^*) u = c u` and
`(u u^*)^2 = c u u^*` (`oadj_ocomp_ocut_twisted`, `ocomp_density_ocut_twisted`, `density_sq_ocut_twisted`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **The slot permutations keep the trace of a left multiplication.** -/
theorem trace_leftMul_slotAction (g : R.Perms) (x : R.Reg → L.K) :
    Matrix.trace (R.leftMul (R.slotAction g *ᵥ x)) = Matrix.trace (R.leftMul x) := by
  have h := R.slotAction_leftMul laws g x
  rw [R.leftMulR_eq laws, R.leftMulR_eq laws] at h
  have e : R.leftMul (R.slotAction g *ᵥ x) = R.slotAction g * R.leftMul x * R.slotAction g⁻¹ := by
    rw [h, Matrix.mul_assoc, R.slotAction_mul_inv laws, Matrix.mul_one]
  rw [e, Matrix.trace_mul_cycle, R.slotAction_inv_mul laws, Matrix.one_mul]

/-- The trace of a cut of the identity of the empty word. -/
theorem trace_atUnit_ocut_oid (x : R.Reg → L.K) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocut R x (oid laws []))) = Matrix.trace (R.leftMul x) := by
  rw [atUnit_ocut, atUnit_oid laws, Matrix.mul_one, R.trace_kron_unit]

variable {laws}

/-- **The closed density of a twisted right-linear state is a bimodule map.** -/
theorem obimod_oadj_ocomp_twisted {w : List (Fin R.letters)} (v : R.OMap [] w) {g : R.Perms}
    (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v)) (hvl : R.OLin laws v) :
    R.OBimod laws (ocomp laws (oadj laws v) v) := by
  refine ⟨R.leftLinear_compNode laws (leftLinear_oadj laws v) v, fun x => ?_, olin_ocomp (olin_oadj hvl) hvl⟩
  have ht := (R.twisted_adj laws hv).mul hv
  rw [inv_mul_cancel] at ht
  have e := ht x
  rw [laws.slotAction_one, Matrix.one_mulVec] at e
  simp only [ocomp, atUnit_compNode]
  rw [atUnit_oadj]
  exact e.symm

/-- **Untwisting by the slot arrow** (Section 15): for `v` twisted by `α_g` and a central `z`, the trace of the bend
trace of `v v^*` against `α_g z` is the trace of `v^* v` against `z` (standard bends). -/
theorem trace_ocut_bendTrace_twisted (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    (v : R.OMap [] w) {g : R.Perms} (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v))
    {z : R.Reg → L.K} (hz : R.IsCentral z) :
    Matrix.trace (atUnit (R.regAlgebra laws)
        (ocut R (R.slotAction g *ᵥ z) (bendTrace laws w (ocomp laws v (oadj laws v))))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R z (ocomp laws (oadj laws v) v))) := by
  rw [← bendTrace_ocut laws (PhaseMember.isCentral_slotAction laws g hz), trace_bendTrace laws hs hb, atUnit_ocut,
    atUnit_ocut, atUnit_ocomp, atUnit_ocomp, atUnit_oadj]
  have e := hv z
  rw [R.leftMulR_eq laws, R.leftMulR_eq laws] at e
  rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- **The scalar of a twisted state on its input cut** (Section 15): if the bend trace of `v v^*` is the scalar `c`
on the cut `α_g e₀`, then `v^* v` is `c` on the cut `e₀`. -/
theorem ocut_oadj_ocomp_of_bendTrace (hs : R.Snake) (hb : R.StandardBends) {w : List (Fin R.letters)}
    (v : R.OMap [] w) {g : R.Perms} (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v)) (hvl : R.OLin laws v)
    {e₀ : R.Reg → L.K} (he₀ : R.IsCentral e₀) (c : L.K)
    (h : ocut R (R.slotAction g *ᵥ e₀) (bendTrace laws w (ocomp laws v (oadj laws v))) =
      c • ocut R (R.slotAction g *ᵥ e₀) (oid laws [])) :
    ocut R e₀ (ocomp laws (oadj laws v) v) = c • ocut R e₀ (oid laws []) := by
  have hvv := obimod_oadj_ocomp_twisted v hv hvl
  refine eq_of_trace_ocut laws (obimod_ocut he₀ hvv) (obimod_smul c (obimod_ocut he₀ (obimod_oid laws [])))
    fun z hz => ?_
  have hze : R.IsCentral (R.prod z e₀) := R.isCentral_prod laws hz he₀
  have key : ∀ x y : R.Reg → L.K, Matrix.trace (atUnit (R.regAlgebra laws) (ocut R x (c • ocut R y (oid laws [])))) =
      c * Matrix.trace (R.leftMul (R.prod x y)) := by
    intro x y
    rw [ocut_smul, atUnit_smul, Matrix.trace_smul, ocut_ocut laws, trace_atUnit_ocut_oid laws, smul_eq_mul]
  rw [ocut_ocut laws, ← trace_ocut_bendTrace_twisted hs hb v hv hze, R.slotAction_prod laws, ← ocut_ocut laws, h,
    key, key, ← R.slotAction_prod laws, trace_leftMul_slotAction laws]

/-- **The output cut of a twisted state is its composite with the input cut**: `α_g(e₀) v = v e₀`. -/
theorem ocut_twisted {w : List (Fin R.letters)} (v : R.OMap [] w) {g : R.Perms}
    (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v)) (hvL : R.LeftLinear v) {e₀ : R.Reg → L.K}
    (he₀ : R.IsCentral e₀) :
    ocut R (R.slotAction g *ᵥ e₀) v = ocomp laws v (ocut R e₀ (oid laws [])) := by
  have h1 : R.LeftLinear (ocut R (R.slotAction g *ᵥ e₀) v) := by
    rw [R.eq_leftExtend_atUnit laws hvL, ocut_leftExtend laws (PhaseMember.isCentral_slotAction laws g he₀)]
    exact R.leftLinear_leftExtend laws _
  have h2 : R.LeftLinear (ocomp laws v (ocut R e₀ (oid laws []))) := R.leftLinear_compNode laws hvL _
  rw [R.eq_leftExtend_atUnit laws h1, R.eq_leftExtend_atUnit laws h2]
  congr 1
  rw [atUnit_ocut, atUnit_ocomp, atUnit_ocut, atUnit_oid laws, Matrix.mul_one]
  have e := hv e₀
  rw [R.leftMulR_eq laws, R.leftMulR_eq laws] at e
  exact e.symm

section RankOne

variable {w : List (Fin R.letters)} (v : R.OMap [] w) {g : R.Perms}
  (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) v)) (hvl : R.OLin laws v) (hvL : R.LeftLinear v)
  {e₀ : R.Reg → L.K} (he₀ : R.IsCentral e₀) (hee : R.prod e₀ e₀ = e₀) (hes : R.star e₀ = e₀)

include he₀ hes in
/-- The cut of the identity of the empty word is self-adjoint. -/
theorem oadj_ocut_oid :
    oadj laws (ocut R e₀ (oid laws [])) = ocut R e₀ (oid laws []) := by
  rw [oadj_ocut laws he₀ _ (leftComm_oid laws []), hes, oadj_oid]

include hv hvL he₀ hee in
/-- The cut state is fixed by the input cut. -/
theorem ocomp_ocut_twisted_cut :
    ocomp laws (ocut R (R.slotAction g *ᵥ e₀) v) (ocut R e₀ (oid laws [])) = ocut R (R.slotAction g *ᵥ e₀) v := by
  rw [ocut_twisted v hv hvL he₀, ← ocomp_assoc, VerificationData.ocomp_ocut_oid_self he₀ hee]

include hv hvl hvL he₀ hee hes in
/-- **The closed density of the cut state** (Section 15): `u^* u = c e₀` for `u = α_g(e₀) v`, when `v^* v` is `c` on
the cut `e₀`. -/
theorem oadj_ocomp_ocut_twisted {c : L.K}
    (hc : ocut R e₀ (ocomp laws (oadj laws v) v) = c • ocut R e₀ (oid laws [])) :
    ocomp laws (oadj laws (ocut R (R.slotAction g *ᵥ e₀) v)) (ocut R (R.slotAction g *ᵥ e₀) v) =
      c • ocut R e₀ (oid laws []) := by
  have hvv := obimod_oadj_ocomp_twisted v hv hvl
  rw [ocut_twisted v hv hvL he₀, oadj_ocomp, oadj_ocut_oid he₀ hes, ocomp_assoc,
    ← ocomp_assoc laws _ (oadj laws v) v, ← ocomp_assoc, ocomp_ocut_right laws he₀ _ _ hvv.1 hvv.2.1,
    ocomp_oid_right, hc, ocomp_smul_right, VerificationData.ocomp_ocut_oid_self he₀ hee]

include hv hvl hvL he₀ hee hes in
/-- **The density of the cut state fixes it up to the scalar**: `(u u^*) u = c u`. -/
theorem ocomp_density_ocut_twisted {c : L.K}
    (hc : ocut R e₀ (ocomp laws (oadj laws v) v) = c • ocut R e₀ (oid laws [])) :
    ocomp laws (ocomp laws (ocut R (R.slotAction g *ᵥ e₀) v) (oadj laws (ocut R (R.slotAction g *ᵥ e₀) v)))
        (ocut R (R.slotAction g *ᵥ e₀) v) = c • ocut R (R.slotAction g *ᵥ e₀) v := by
  rw [← ocomp_assoc, oadj_ocomp_ocut_twisted v hv hvl hvL he₀ hee hes hc, ocomp_smul_right,
    ocomp_ocut_twisted_cut v hv hvL he₀ hee]

include hv hvl hvL he₀ hee hes in
/-- **The density of the cut state is a multiple of a projection** (Section 15): `(u u^*)^2 = c u u^*`. -/
theorem density_sq_ocut_twisted {c : L.K}
    (hc : ocut R e₀ (ocomp laws (oadj laws v) v) = c • ocut R e₀ (oid laws [])) :
    ocomp laws (ocomp laws (ocut R (R.slotAction g *ᵥ e₀) v) (oadj laws (ocut R (R.slotAction g *ᵥ e₀) v)))
        (ocomp laws (ocut R (R.slotAction g *ᵥ e₀) v) (oadj laws (ocut R (R.slotAction g *ᵥ e₀) v))) =
      c • ocomp laws (ocut R (R.slotAction g *ᵥ e₀) v) (oadj laws (ocut R (R.slotAction g *ᵥ e₀) v)) := by
  rw [ocomp_assoc, ocomp_density_ocut_twisted v hv hvl hvL he₀ hee hes hc, ocomp_smul_left]

end RankOne

/-! ## The density of an interval fixes the state -/

/-- A cut of a map commuting with the left multiplications commutes with them. -/
theorem leftComm_ocut {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z) {f : R.OMap u v}
    (hf : R.LeftComm laws f) : R.LeftComm laws (ocut R z f) := by
  intro x
  rw [atUnit_ocut, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, ← hf x,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
  congr 2
  change R.leftMul x * R.leftMul z = R.leftMul z * R.leftMul x
  rw [leftMul_mul_leftMul laws, leftMul_mul_leftMul laws, prod_comm_of_central hz]

/-- A cut of a left-linear map is left-linear. -/
alias leftLinear_ocut := SymPlGH.Evaluation.Odd.Record.leftLinear_ocut_central

/-- **The density of the cut interval state on the interval state**: `k (v_B v_B^*) v_B = c (k v_B)` for
`k = α_g(k₀)`, when `v_B^* v_B` is `c` on the cut `k₀`. -/
theorem ocomp_ocut_density_twisted {M : List (Fin R.letters)} (vB : R.OMap [] M) {g : R.Perms}
    (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) vB)) (hvl : R.OLin laws vB) (hvL : R.LeftLinear vB)
    {k₀ : R.Reg → L.K} (hk₀ : R.IsCentral k₀) {c : L.K}
    (hc : ocut R k₀ (ocomp laws (oadj laws vB) vB) = c • ocut R k₀ (oid laws [])) :
    ocomp laws (ocut R (R.slotAction g *ᵥ k₀) (ocomp laws vB (oadj laws vB))) vB =
      c • ocut R (R.slotAction g *ᵥ k₀) vB := by
  have hvv := obimod_oadj_ocomp_twisted vB hv hvl
  rw [ocut_ocomp, ← ocomp_assoc, ocut_twisted vB hv hvL hk₀, ← ocomp_assoc, ← ocut_ocomp,
    ocomp_oid_left laws _ hvv.1, hc, ocomp_smul_right, ← ocut_twisted vB hv hvL hk₀]

/-- **The density of an interval fixes the state up to its scalar** (Theorem 15.20; `u` lies
in the range of `1_(T_1) ⊗ J ⊗ 1_(T_2)` by the range identity `J f = f`): for the state `(P ⊗ v_B ⊗ Q) y` cut by `e`
on the left, where `e P = P k` for the cut `k = α_g(k₀)` at the interval (the endpoint of the outer word on the left)
and `v_B^* v_B` is `c` on `k₀`, inserting the cut density `k (v_B v_B^*)` in the interval multiplies
the state by `c`. -/
theorem ocut_sandwich_density {a₁ M a₂ : List (Fin R.letters)} (P : R.OMap a₁ a₁) (Q : R.OMap a₂ a₂)
    (vB : R.OMap [] M) {g : R.Perms} (hv : R.Twisted laws g (atUnit (R.regAlgebra laws) vB)) (hvl : R.OLin laws vB)
    (hvL : R.LeftLinear vB) {k₀ : R.Reg → L.K} (hk₀ : R.IsCentral k₀) (hkk : R.prod k₀ k₀ = k₀) {c : L.K}
    (hc : ocut R k₀ (ocomp laws (oadj laws vB) vB) = c • ocut R k₀ (oid laws [])) (hPl : R.OLin laws P)
    (hPP : ocomp laws P P = P) (hQ : R.LeftComm laws Q) (hQQ : ocomp laws Q Q = Q) {e : R.Reg → L.K}
    (he : R.IsCentral e) (hP : ocut R e P = rcut laws (R.slotAction g *ᵥ k₀) P) (y : R.OMap [] (a₁ ++ [] ++ a₂)) :
    ocut R e (ocomp laws
        (otensor laws (otensor laws P (ocut R (R.slotAction g *ᵥ k₀) (ocomp laws vB (oadj laws vB)))) Q)
        (ocomp laws (otensor laws (otensor laws P vB) Q) y)) =
      c • ocut R e (ocomp laws (otensor laws (otensor laws P vB) Q) y) := by
  set k := R.slotAction g *ᵥ k₀ with hkdef
  have hk : R.IsCentral k := PhaseMember.isCentral_slotAction laws g hk₀
  have hkk' : R.prod k k = k := by rw [hkdef, ← R.slotAction_prod laws, hkk]
  have hX : R.LeftComm laws (ocut R k (ocomp laws vB (oadj laws vB))) :=
    leftComm_ocut hk (leftComm_ocomp_oadj laws vB hv)
  have hkv : R.LeftLinear (ocut R k vB) := leftLinear_ocut laws hk hvL
  -- the interval part: `(P ⊗ k (v_B v_B^*) ⊗ Q)(P ⊗ v_B ⊗ Q) = c (P ⊗ k v_B ⊗ Q)`
  have h1 : ocomp laws (otensor laws (otensor laws P (ocut R k (ocomp laws vB (oadj laws vB)))) Q)
      (otensor laws (otensor laws P vB) Q) = c • otensor laws (otensor laws P (ocut R k vB)) Q := by
    rw [otensor_ocomp laws _ Q _ Q (olin_otensor hPl hvl) hQ, otensor_ocomp laws P _ P vB hPl hX, hPP, hQQ,
      ocomp_ocut_density_twisted vB hv hvl hvL hk₀ hc, otensor_smul_right, otensor_smul_left]
  -- moving the cut `k` through `P` and back
  have h2 : ocut R e (otensor laws (otensor laws P (ocut R k vB)) Q) =
      ocut R e (otensor laws (otensor laws P vB) Q) := by
    rw [← otensor_ocut_left laws he, ← otensor_ocut_left laws he, hP, otensor_rcut_left laws hk P _ hkv, ocut_ocut laws,
      hkk', ← otensor_rcut_left laws hk P _ hvL, ← hP, otensor_ocut_left laws he, otensor_ocut_left laws he]
  rw [ocomp_assoc, h1, ocomp_smul_left, ocut_smul, ocut_ocomp, h2, ← ocut_ocomp]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
