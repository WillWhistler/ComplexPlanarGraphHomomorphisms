module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreIdem
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of the centre of the cell at distinct slots are orthogonal, and they sum to the unit
(Lemmas 15.17 and 13.19)

Lemma 15.17 (`p_i p_j = [i = j] p_i` becomes the coordinate COPY of the vectors `p_i / d_B^(1/2)`,
with unit the sum of the `p_i / d_B^(1/2)`; the lifted block units `p̂_i = (γ_i ⊗ 1)(m^* η)`),
Lemma 13.19 (on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s` copies of
`K`), Section 13 (the distinct-slot relations).

* `Fine.sdf_coproduct_apply`, `Fine.sdf_coproductUnit_mul_apply`: for a special dagger Frobenius algebra
  `Σ_{h₂} m(k; h, h₂) (m^* η)(h₂, b) = conj m(h; k, b)` and the coefficient
  `Σ_{h',h₂'} v(h,h') v(h₂,h₂') m(c; h₂', h') = Σ_p w(p, c) conj m(p; h, h₂)` of a product of two coproducts of the
  unit `v = m^* η`;
* `Codes.FrobCodeFamily.Coords.FrameResolution.sum_star_m_z_mul_z`, `vecProd_copyImage_orth`: **the distinct-slot COPY
  law** `m_K (γ_x ⊗ γ_{x'}) m_s^* = 0` for `x ≠ x'`, read on the slot readers and on the images of the points;
* `RecordDatum.copySum_mul_copySum`, `RecordDatum.copySum_mul_eq_zero`: the product of two bimodule sums of states
  after right multiplications at two families of elements, and its vanishing when the elements cancel;
* `RNatCell.centreCopy_orth`: **the copies of the centre at distinct slots are orthogonal** for the product of the
  host, under the hypotheses of `centreCopy_idem`;
* `RNatCell.sum_centreCopy`: **the copies of the centre over the slots of its sort sum to** `root` times the realized
  bundle column of the unit of the code of the centre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition

section SepCoproduct

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws

/-- **The product against the coproduct of the unit is the adjoint product**:
`Σ_{h₂} m(k; h, h₂) (m^* η)(h₂, b) = conj m(h; k, b)`. -/
theorem sdf_coproduct_apply (k h b : X) :
    ∑ h₂, m k (h, h₂) * (mᴴ * η) (h₂, b) () = star (m h (k, b)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ q, ∑ h₂, m k (h, h₂) * (star (m q (h₂, b)) * η q ()) =
      (∑ r, star (m r (k, b)) * m r (h, q)) * η q () := by
    intro q
    rw [sdf_frob_apply laws, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e2 : ∀ r, ∑ q, star (m r (k, b)) * m r (h, q) * η q () = star (m r (k, b)) * if r = h then 1 else 0 := by
    intro r
    rw [← sdf_rightUnit_apply laws, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (Finset.sum_congr rfl fun r _ => e2 r).trans (by simp)

/-- **The coefficient of the product of two coproducts of the unit**:
`Σ_{h',h₂'} v(h,h') v(h₂,h₂') m(c; h₂', h') = Σ_p (Σ_q η_q conj m(q; p, c)) conj m(p; h, h₂)` for `v = m^* η`. -/
theorem sdf_coproductUnit_mul_apply (h h₂ c : X) :
    ∑ h', ∑ h₂', (mᴴ * η) (h, h') () * (mᴴ * η) (h₂, h₂') () * m c (h₂', h') =
      ∑ p, (∑ q, η q () * star (m q (p, c))) * star (m p (h, h₂)) := by
  have hR : ∀ h', ∑ h₂', (mᴴ * η) (h₂, h₂') () * m c (h₂', h') = star (m h' (h₂, c)) := by
    intro h'
    have e := sdf_casimir_apply laws h₂ h' c
    rw [← sdf_coproduct_apply laws h₂ h' c, e]
  have e1 : ∑ h', ∑ h₂', (mᴴ * η) (h, h') () * (mᴴ * η) (h₂, h₂') () * m c (h₂', h') =
      ∑ h', (mᴴ * η) (h, h') () * star (m h' (h₂, c)) := by
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [← hR h', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e2 : ∀ q, ∑ h', star (m q (h, h')) * η q () * star (m h' (h₂, c)) =
      η q () * star (∑ p, m q (p, c) * m p (h, h₂)) := by
    intro q
    rw [sdf_assoc_apply laws, star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [star_mul']; ring
  simp only [e2, star_sum, star_mul', Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end SepCoproduct

/-- Distributing a scaled sum over a factor: `(r Σ_p W_p M_p) Ψ = Σ_p r W_p (M_p Ψ)`. -/
theorem scaled_sum_mul {ι : Type} [Fintype ι] (r Ψ : ℂ) (W M : ι → ℂ) :
    (r * ∑ p, W p * M p) * Ψ = ∑ p, r * W p * (M p * Ψ) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The distinct-slot COPY law on the slot readers** (Lemma 13.19): for a code on its whole space and two
distinct places `x ≠ x'` of its sort, `Σ_{a,b} conj m(p; a, b) z(b, x') z(a, x) = 0`, the reading of
`m_K (γ_x ⊗ γ_{x'}) m_s^* = 0`. -/
theorem sum_star_m_z_mul_z {s : σ} (laws : SpecialDaggerFrobeniusMatrix (F.code s).m (F.code s).η 1)
    {x x' : C.X s} (hx : x ≠ x') (p : (F.code s).H) :
    ∑ a, ∑ b, star ((F.code s).m p (a, b)) • (R.z s b x' * R.z s a x) = 0 := by
  have hO := R.sum_z_mul_conjTranspose s x' x
  rw [ite_eq_right (Ne.symm hx)] at hO
  simp only [R.conjTranspose_z, Matrix.mul_sum, Matrix.mul_smul] at hO
  have h1 := congrArg (· * R.z s p x) hO
  simp only [Matrix.zero_mul, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc] at h1
  have hprod : ∀ h', R.z s h' x * R.z s p x = ∑ g, (F.code s).m g (p, h') • R.z s g x :=
    fun h' => (R.sum_mul_smul_z s p h' x).symm
  simp only [hprod, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul] at h1
  rw [← h1]
  have e : ∀ b, ∑ a, star ((F.code s).m p (a, b)) • (R.z s b x' * R.z s a x) =
      ∑ h', ∑ g, ((F.code s).cup h' b * (F.code s).m g (p, h')) • (R.z s b x' * R.z s g x) := by
    intro b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [← Fine.sdf_coproduct_apply laws g p b]
    exact Finset.sum_congr rfl fun _ _ => by rw [FrobCode.cup]; ring
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => e b

/-- **The product of two vectors through right multiplications** on the unit of the frame:
`a b = (R(b) R(a)) 1`. -/
theorem vecProd_eq_rightMulM_mul (a b : Fin k → ℂ) :
    vecProd R.toSlotFrame.mul a b =
      (rightMulM R.toSlotFrame.mul b * rightMulM R.toSlotFrame.mul a) *ᵥ R.toSlotFrame.unit := by
  have e : ∀ v : Fin k → ℂ, rightMulM R.toSlotFrame.mul v *ᵥ R.toSlotFrame.unit = v := by
    intro v
    conv_rhs => rw [← Record.frame_vecProd_unit_left R.toSlotFrame v]
    funext i
    simp only [rightMulM, vecProd, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [← Matrix.mulVec_mulVec, e a]
  funext i
  simp only [rightMulM, vecProd, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The distinct-slot COPY law on the images of the points** (Lemma 13.19): for a code on its whole space and
two distinct slots `i ≠ j` of its sort, `Σ_{a,b} conj m(p; a, b) γ_i(e_a) γ_j(e_b) = 0`. -/
theorem vecProd_copyImage_orth {s : σ} (laws : SpecialDaggerFrobeniusMatrix (F.code s).m (F.code s).η 1)
    {i j : Fin (Fintype.card (C.X s))} (hij : i ≠ j) (p : (F.code s).H) :
    ∑ a, ∑ b, star ((F.code s).m p (a, b)) • vecProd R.toSlotFrame.mul (R.copyImage s i a) (R.copyImage s j b) =
      0 := by
  simp only [vecProd_eq_rightMulM_mul, rightMulM_copyImage, ← Matrix.smul_mulVec, ← Matrix.sum_mulVec]
  rw [R.sum_star_m_z_mul_z laws ((Fintype.equivFin (C.X s)).symm.injective.ne hij), Matrix.zero_mulVec]

/-- The distinct-slot COPY law on the images of the points, for a code equal to the code of the sort. -/
theorem vecProd_copyImage_orth_cast {s : σ} {B : FrobCode} (e : F.code s = B)
    (laws : SpecialDaggerFrobeniusMatrix B.m B.η 1) {i j : Fin (Fintype.card (C.X s))} (hij : i ≠ j) (p : B.H) :
    ∑ a, ∑ b, star (B.m p (a, b)) • vecProd R.toSlotFrame.mul
      (R.copyImage s i (cast (congrArg (fun K' : FrobCode => K'.H) e).symm a))
      (R.copyImage s j (cast (congrArg (fun K' : FrobCode => K'.H) e).symm b)) = 0 := by
  subst e
  exact R.vecProd_copyImage_orth laws hij p

/-- **The counit law on the images of a point** (Lemma 13.19): over the slots of its sort, the right multiplications by
the images of a point sum to its conjugate counit, entrywise, for a code equal to the code of the sort. -/
theorem sum_mul_copyImage_cast {s : σ} {B : FrobCode} (e : F.code s = B) (h : B.H) (a b : Fin k) :
    ∑ y, R.toSlotFrame.mul a (b, y) * ∑ i, R.copyImage s i (cast (congrArg (fun K' : FrobCode => K'.H) e).symm h) y =
      star (B.η h ()) * (1 : Matrix (Fin k) (Fin k) ℂ) a b := by
  subst e
  have hz := congrFun (congrFun (R.sum_z s h) a) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hz
  rw [← hz, ← Equiv.sum_comp (Fintype.equivFin (C.X s)).symm]
  simp only [← rightMulM_copyImage, rightMulM, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section CopySumMul

variable {w : List (Fin R.letters)} {ι : Type} [Fintype ι] (F : ι → R.OMap [] w) (γ γ' : ι → R.Reg → L.K)
  (v : ι → ι → L.K) (root : L.K)

/-- **The tensor product of two bimodule sums of states after right multiplications** at two families of elements:
the sum over two pairs of indices of `(1 ⊗ F(h')) F(h₂')` after the right multiplication by `γ'(h) γ(h₂)`. -/
theorem otensor_copySum_copySum (hc : R.OBimod laws (copySum laws F γ v root)) (hF : ∀ x, R.LeftComm laws (F x)) :
    otensor laws (copySum laws F γ v root) (copySum laws F γ' v root) =
      (root * root) • ∑ h, ∑ h', ∑ h₂, ∑ h₂', (v h h' * v h₂ h₂') •
        ocomp laws (ocomp laws (otensor laws (oid laws w) (F h'))
            (ocast R (List.append_nil []).symm (List.append_nil w).symm (F h₂')))
          (rmulO laws (R.prod (γ' h) (γ h₂))) := by
  set c := copySum laws F γ v root with hcdef
  have e1 : otensor laws c (copySum laws F γ' v root) = root • ∑ h, ∑ h', v h h' •
      ocomp laws (otensor laws (oid laws w) (F h')) (ocomp laws (ocast R (List.append_nil []).symm
        (List.append_nil w).symm c) (rmulO laws (γ' h))) := by
    rw [copySum, otensor_smul_right, otensor_sum_right]
    refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
    rw [otensor_sum_right]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [otensor_smul_right, otensor_state_ocomp hc _ (hF h') _ (leftLinear_rmulO _)]
  have e2 : ∀ h h', ocomp laws (otensor laws (oid laws w) (F h')) (ocomp laws (ocast R (List.append_nil []).symm
      (List.append_nil w).symm c) (rmulO laws (γ' h))) = root • ∑ h₂, ∑ h₂', v h₂ h₂' •
        ocomp laws (ocomp laws (otensor laws (oid laws w) (F h'))
            (ocast R (List.append_nil []).symm (List.append_nil w).symm (F h₂')))
          (rmulO laws (R.prod (γ' h) (γ h₂))) := by
    intro h h'
    rw [hcdef, copySum, ocast_smul', ocast_sum', ocomp_smul_left, ocomp_sum_left, ocomp_smul_right, ocomp_sum_right]
    refine congrArg _ (Finset.sum_congr rfl fun h₂ _ => ?_)
    rw [ocast_sum', ocomp_sum_left, ocomp_sum_right]
    refine Finset.sum_congr rfl fun h₂' _ => ?_
    rw [ocast_smul', ocomp_smul_left, ocomp_smul_right, ocast_ocomp_left, ← ocomp_assoc, ocomp_rmulO, ocomp_assoc]
  rw [e1]
  simp only [e2, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by congr 1; ring

/-- **Two bimodule sums of states after right multiplications multiply to zero** when the products of the states
through a product are combinations of the states (`hbundle`) and, for every state, the combination of the products of
the elements with the resulting coefficients vanishes (`hzero`). -/
theorem copySum_mul_eq_zero (hc : R.OBimod laws (copySum laws F γ v root)) (hF : ∀ x, R.LeftComm laws (F x))
    (mul : R.OMap (w ++ w) w) (κ : ι → ι → ι → L.K)
    (hbundle : ∀ x y, ocomp laws mul (ocomp laws (otensor laws (oid laws w) (F x))
      (ocast R (List.append_nil []).symm (List.append_nil w).symm (F y))) = ∑ c, κ x y c • F c)
    (hzero : ∀ c, ∑ h, ∑ h', ∑ h₂, ∑ h₂', (root * root * ((v h h' * v h₂ h₂') * κ h' h₂' c)) •
      R.prod (γ' h) (γ h₂) = 0) :
    ocomp laws mul (otensor laws (copySum laws F γ v root) (copySum laws F γ' v root)) = 0 := by
  have hterm : ∀ h h' h₂ h₂', ocomp laws mul (ocomp laws (ocomp laws (otensor laws (oid laws w) (F h'))
      (ocast R (List.append_nil []).symm (List.append_nil w).symm (F h₂'))) (rmulO laws (R.prod (γ' h) (γ h₂)))) =
      ∑ c, κ h' h₂' c • ocomp laws (F c) (rmulO laws (R.prod (γ' h) (γ h₂))) := by
    intro h h' h₂ h₂'
    rw [ocomp_assoc, hbundle, ocomp_sum_left]
    exact Finset.sum_congr rfl fun c _ => by rw [ocomp_smul_left]
  have hL : ocomp laws mul (otensor laws (copySum laws F γ v root) (copySum laws F γ' v root)) =
      ∑ h, ∑ h', ∑ h₂, ∑ h₂', ∑ c, (root * root * ((v h h' * v h₂ h₂') * κ h' h₂' c)) •
        ocomp laws (F c) (rmulO laws (R.prod (γ' h) (γ h₂))) := by
    rw [otensor_copySum_copySum F γ γ' v root hc hF, ocomp_smul_right, ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h₂' _ => ?_
    rw [ocomp_smul_right, hterm]
    simp only [Finset.smul_sum, smul_smul]
  have hR : ∀ c, ocomp laws (F c) (rmulO laws (∑ h, ∑ h', ∑ h₂, ∑ h₂',
      (root * root * ((v h h' * v h₂ h₂') * κ h' h₂' c)) • R.prod (γ' h) (γ h₂))) =
      ∑ h, ∑ h', ∑ h₂, ∑ h₂', (root * root * ((v h h' * v h₂ h₂') * κ h' h₂' c)) •
        ocomp laws (F c) (rmulO laws (R.prod (γ' h) (γ h₂))) := by
    intro c
    rw [rmulO_sum, ocomp_sum_right]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [rmulO_sum, ocomp_sum_right]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [rmulO_sum, ocomp_sum_right]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [rmulO_sum, ocomp_sum_right]
    refine Finset.sum_congr rfl fun h₂' _ => ?_
    rw [rmulO_smul, ocomp_smul_right]
  have h0 : ∀ c, ocomp laws (F c) (rmulO laws (0 : R.Reg → L.K)) = 0 := by
    intro c
    have e := rmulO_smul (laws := laws) (0 : L.K) (0 : R.Reg → L.K)
    rw [zero_smul, zero_smul] at e
    rw [e, ocomp_zero_right]
  rw [hL, sum_comm_inner4]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← hR c, hzero c, h0 c]

/-- **A sum of bimodule sums of states after right multiplications over a family of elements** is the sum of states
after the right multiplications by the summed elements. -/
theorem sum_copySum {κ : Type} [Fintype κ] (γs : κ → ι → R.Reg → L.K) :
    ∑ i, copySum laws F (γs i) v root =
      root • ∑ h, ∑ h', v h h' • ocomp laws (F h') (rmulO laws (∑ i, γs i h)) := by
  simp only [copySum, ← Finset.smul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [rmulO_sum, ocomp_sum_right, Finset.smul_sum]

end CopySumMul

/-- Right multiplication by `k` is `c` times the identity of the empty word when its matrix is `c`. -/
theorem rmulO_eq_smul_oid {k : R.Reg → L.K} {c : L.K} (hk : R.rightMul k = c • 1) :
    rmulO laws k = c • oid laws [] := by
  rw [oid_eq_leftExtend]
  ext p q
  simp only [rmulO, leftExtend, Matrix.of_apply, Matrix.smul_apply, hk, Matrix.smul_kronecker, Matrix.one_kronecker_one,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}
  {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u}
  {zs : N.τ} {hZ : N.G.code zs = K.codeR}
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr)}
  {E : X.ExtendedReaders}
  {hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K} {hO : MatOverL X.L Y.O.res.ι}

open scoped Notation.Rn Notation.RLaws Notation.wU

variable (hF : CentreCopyField Y N R' K zs hZ X)

set_option hygiene false in
local notation "Fc " a:max =>
  realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a) (hF.col a)

open scoped Notation.vL

omit hF in
/-- **The distinct-slot COPY law on the images of the coordinates of the centre** (Lemma 13.19): for distinct slots
`i ≠ j`, `Σ_{h,h₂} conj m(p; h, h₂) γ_i(e_h) γ_j(e_{h₂}) = 0`, entrywise. -/
theorem centreImage_orth_apply {i j : Fin (Fintype.card (Cd.X (Sum.inr zs)))} (hij : i ≠ j) (p : K.codeR.H)
    (t : Fin k') :
    ∑ h, ∑ h₂, star (K.codeR.m p (h, h₂)) * ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) *
      centreImage Y N R' K zs hZ i h a * centreImage Y N R' K zs hZ j h₂ b = 0 := by
  have hP : K.codeR.P = 1 := FrobCode.compress_P K.code K.rangeIso K.rangeIso_iso K.rangeIso_range
  have hlaws : SymPlGH.CopyPartition.SpecialDaggerFrobeniusMatrix K.codeR.m K.codeR.η 1 := hP ▸ K.codeR.frob
  have hv := congrFun (R'.vecProd_copyImage_orth_cast (s := Sum.inr zs) (hZ : N.family.code (Sum.inr zs) = K.codeR)
    hlaws hij p) t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecProd, Pi.zero_apply, Finset.mul_sum,
    mul_assoc] at hv
  simp only [Finset.mul_sum, centreImage, mul_assoc]
  exact hv

variable (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))

set_option maxHeartbeats 260000 in
/-- **The copies of the centre at distinct slots are orthogonal** (Lemmas 15.17 and 13.19): for a bimodule copy
`c_i` and a product of the host carrying `(1 ⊗ F(col x)) F(col y)` to the realized bundle columns with the coefficients
of the product of the centre divided by `root` (`hbundle`, as in `centreCopy_idem`), `μ (c_i ⊗ c_j) = 0` for `i ≠ j`.
The coefficients reduce to the distinct-slot COPY law (`centreImage_orth_apply`). -/
theorem centreCopy_orth (root : X.L.K) (hroot : root ≠ 0)
    (hc : (Rn).OBimod (RLaws) (centreCopy E hK hO hF root i)) {j : Fin (Fintype.card (Cd.X (Sum.inr zs)))}
    (hij : i ≠ j) (mul : (Rn).OMap ((wU) ++ (wU)) (wU)) (mL : K.codeR.H → K.codeR.H → K.codeR.H → X.L.K)
    (hmL : ∀ j h h₂, X.L.complexEmbedding (mL j h h₂) = K.codeR.m j (h, h₂))
    (hbundle : ∀ x y, RecordDatum.ocomp (RLaws) mul
      (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (wU)) (Fc x))
        (RecordDatum.ocast (Rn) (List.append_nil []).symm (List.append_nil (wU)).symm (Fc y))) =
      ∑ c, (root⁻¹ * mL c y x) • (Fc c)) :
    RecordDatum.ocomp (RLaws) mul (RecordDatum.otensor (RLaws) (centreCopy E hK hO hF root i)
      (centreCopy E hK hO hF root j)) = 0 := by
  have hP : K.codeR.P = 1 := FrobCode.compress_P K.code K.rangeIso K.rangeIso_iso K.rangeIso_range
  have hlaws : SymPlGH.CopyPartition.SpecialDaggerFrobeniusMatrix K.codeR.m K.codeR.η 1 := hP ▸ K.codeR.frob
  refine RecordDatum.copySum_mul_eq_zero (fun a => Fc a) (centreImageL hF i) (centreImageL hF j)
    (fun h h' => vL h h') root hc (fun a => leftComm_realMat Y N R' X E hK hO (hF.col a)) mul
    (fun x y c => root⁻¹ * mL c y x) hbundle fun c => ?_
  funext t
  apply X.L.complexEmbedding.injective
  have hvc : ∀ a b, X.L.complexEmbedding (vL a b) = (K.codeR.mᴴ * K.codeR.η) (a, b) () :=
    fun a b => (hF.vec a b).choose_spec
  have hprod : ∀ h h₂, X.L.complexEmbedding ((Rn).prod (centreImageL hF j h) (centreImageL hF i h₂) t) =
      ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) * centreImage Y N R' K zs hZ j h a * centreImage Y N R' K zs hZ i h₂ b := by
    intro h h₂
    simp only [RecordDatum.prod, map_sum, map_mul, realize_hm N R' X E, centreImageL_spec]
    rfl
  have hr : X.L.complexEmbedding root ≠ 0 := (map_ne_zero _).mpr hroot
  set r := X.L.complexEmbedding root
  have hcoef : ∀ h h₂, ∑ h', ∑ h₂', r * r * ((X.L.complexEmbedding (vL h h') * X.L.complexEmbedding (vL h₂ h₂')) *
      (r⁻¹ * K.codeR.m c (h₂', h'))) =
      r * ∑ p, (∑ q, K.codeR.η q () * star (K.codeR.m q (p, c))) * star (K.codeR.m p (h, h₂)) := by
    intro h h₂
    rw [← Fine.sdf_coproductUnit_mul_apply hlaws h h₂ c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂' _ => ?_
    rw [hvc, hvc]
    field_simp
  have hL : X.L.complexEmbedding ((∑ h, ∑ h', ∑ h₂, ∑ h₂', (root * root * ((vL h h' * vL h₂ h₂') *
      (root⁻¹ * mL c h₂' h'))) • (Rn).prod (centreImageL hF j h) (centreImageL hF i h₂)) t) =
      ∑ h, ∑ h₂, (∑ h', ∑ h₂', r * r * ((X.L.complexEmbedding (vL h h') * X.L.complexEmbedding (vL h₂ h₂')) *
        (r⁻¹ * K.codeR.m c (h₂', h')))) *
        ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) * centreImage Y N R' K zs hZ j h a *
          centreImage Y N R' K zs hZ i h₂ b := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_inv₀, hmL]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₂' _ => ?_
    rw [hprod]
  rw [hL, Pi.zero_apply, map_zero]
  simp only [hcoef]
  have hz : ∀ p, ∑ h, ∑ h₂, star (K.codeR.m p (h, h₂)) * ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) *
      centreImage Y N R' K zs hZ j h a * centreImage Y N R' K zs hZ i h₂ b = 0 :=
    fun p => centreImage_orth_apply (Ne.symm hij) p t
  have e : ∀ h h₂, (r * ∑ p, (∑ q, K.codeR.η q () * star (K.codeR.m q (p, c))) * star (K.codeR.m p (h, h₂))) *
      ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) * centreImage Y N R' K zs hZ j h a * centreImage Y N R' K zs hZ i h₂ b =
      ∑ p, r * (∑ q, K.codeR.η q () * star (K.codeR.m q (p, c))) * (star (K.codeR.m p (h, h₂)) *
        ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) * centreImage Y N R' K zs hZ j h a *
          centreImage Y N R' K zs hZ i h₂ b) := by
    intro h h₂
    exact Fine.scaled_sum_mul _ _ _ _
  simp only [e]
  have e2 : ∀ h, ∑ h₂, ∑ p, r * (∑ q, K.codeR.η q () * star (K.codeR.m q (p, c))) *
      (star (K.codeR.m p (h, h₂)) * ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) * centreImage Y N R' K zs hZ j h a *
        centreImage Y N R' K zs hZ i h₂ b) =
      ∑ p, ∑ h₂, r * (∑ q, K.codeR.η q () * star (K.codeR.m q (p, c))) *
      (star (K.codeR.m p (h, h₂)) * ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) * centreImage Y N R' K zs hZ j h a *
        centreImage Y N R' K zs hZ i h₂ b) := fun h => Finset.sum_comm
  simp only [e2]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  have e3 := hz p
  simp only [← Finset.mul_sum]
  rw [e3, mul_zero]

/-- **The images of a coordinate of the centre over the slots of its sort sum to its conjugate counit times the unit**
(Lemma 13.19), as right multiplications of the record over the field. -/
theorem rightMul_sum_centreImageL (ηL : K.codeR.H → X.L.K)
    (hηL : ∀ h, X.L.complexEmbedding (ηL h) = star (K.codeR.η h ())) (h : K.codeR.H) :
    (Rn).rightMul (∑ i, centreImageL hF i h) = ηL h • (1 : Matrix (Rn).Reg (Rn).Reg X.L.K) := by
  have hz := R'.sum_mul_copyImage_cast (s := Sum.inr zs) hZ h
  ext a b
  apply X.L.complexEmbedding.injective
  simp only [RecordDatum.rightMul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hηL, Finset.sum_apply,
    map_sum, realize_hm N R' X E, centreImageL_spec, Matrix.one_apply, apply_ite X.L.complexEmbedding, map_one,
    map_zero]
  exact (hz a b).trans rfl

set_option hygiene false in
local notation "copyL " i:max => RecordDatum.copySum (RLaws) (fun a => Fc a) (centreImageL hF i) (fun h h' => vL h h')

set_option maxHeartbeats 520000 in
/-- **The copies of the centre over the slots of its sort sum to the realized unit column** (Lemma 15.17: the unit is
the sum of the `p_i / d_B^(1/2)`): `Σ_i c_i = root Σ_{h,h'} v(h,h') conj η(h) F(col h')`. -/
theorem sum_centreCopy (root : X.L.K) (ηL : K.codeR.H → X.L.K)
    (hηL : ∀ h, X.L.complexEmbedding (ηL h) = star (K.codeR.η h ())) :
    ∑ i, centreCopy E hK hO hF root i = root • ∑ h, ∑ h', (vL h h' * ηL h) • (Fc h') := by
  have e0 : ∑ i, centreCopy E hK hO hF root i = ∑ i, (copyL i) root :=
    Finset.sum_congr rfl fun i _ => by rw [RecordDatum.copySum]; rfl
  refine e0.trans ((RecordDatum.sum_copySum (fun a => Fc a) (fun h h' => vL h h') root
    (fun i => centreImageL hF i)).trans ?_)
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  rw [RecordDatum.rmulO_eq_smul_oid (rightMul_sum_centreImageL hF ηL hηL h), ocomp_smul_right,
    RecordDatum.ocomp_oid_right, smul_smul]

end SymPlGH.Evaluation.Odd.Record.RNatCell
