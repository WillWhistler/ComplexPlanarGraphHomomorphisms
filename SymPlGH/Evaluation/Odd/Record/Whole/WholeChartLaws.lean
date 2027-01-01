module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChart
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePasses
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportInverse
public import SymPlGH.Evaluation.Odd.Record.AvailableRoot

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the local charts from the actions of the whole letters

Lemma 15.17 (the actions of the vacuum blocks on the selected rows; the product chart),
Lemmas 15.16 and 15.17 (the projection rule for the readers; the chart of a piece as a target; the powers
rule).

Every whole type passes the action of the whole letter of a piece through its reader (`LocalActions.passes_act`: the
action square, with the crossing written as the passage of the type through the letter word), hence the chart
`P_a = (λ_a ⊗ 1)(1 ⊗ cup)` (`LocalActions.passes_chartAct`), and the chart passes every whole type as a target
(`LocalActions.chart_pass`).

The kernel argument. The kernel of a multiplicative map `P` out of a whole letter is a two-sided ideal; by the two
Frobenius laws the projection `E` onto it is a bimodule map for the product (`ocomp_mul_of_rightIdeal`,
`ocomp_mul_of_leftIdeal`). When two powers of the Gram `P^† P` are proportional, `(P^† P)^2 = μ P^† P` and `E` is the
range projection minus `μ^{-1} P^† P`; the self-crossing passes the Gram (`cross_gram`), so `E` commutes with the
separability map (`sepMor_ocomp_comm`) and is a cut of the range projection (`eq_ocut_proj_of_sepMor`), and so is the
Gram (`gram_eq_ocut`). Read through the unit, the cut is the left support of the reader, `P_a^† P_a = p_a`
(`LocalActions.chart_adj_chart`); with the dimension count of the corner, `P_a P_a^†` is the corner
(`LocalActions.chart_chart_adj`), and the charts satisfy the laws of the local charts (`LocalActions.charts_laws`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix
open scoped ComplexOrder

namespace RecordDatum

/-! ### The powers rule for a Gram -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The reading at the unit is additive. -/
theorem atUnit_sub' {u v : List (Fin R.letters)} (f g : R.OMap u v) :
    atUnit (R.regAlgebra laws) (f - g) = atUnit (R.regAlgebra laws) f - atUnit (R.regAlgebra laws) g := by
  ext p q
  simp [atUnit, mul_sub, Finset.sum_sub_distrib]

/-- A left-linear map is determined by its value at the unit. -/
theorem eq_of_atUnit_eq {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.LeftLinear f) (hg : R.LeftLinear g)
    (h : atUnit (R.regAlgebra laws) f = atUnit (R.regAlgebra laws) g) : f = g := by
  rw [R.eq_leftExtend_atUnit laws hf, R.eq_leftExtend_atUnit laws hg, h]

/-- **The powers rule for a Gram** (Section 15): if two powers of the Gram `P^† P` read at the unit are proportional,
then `(P^† P)^2 = μ P^† P` for a self-conjugate `μ`. -/
theorem exists_gram_mul_self {u v : List (Fin R.letters)} {P : R.OMap u v} (hP : R.OBimod laws P)
    (hpow : ∃ n m, n < m ∧ ∃ c : L.K, c ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) ^ m =
        c • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) ^ n) :
    ∃ μ : L.K, R.conj μ = μ ∧
      ocomp laws (ocomp laws (oadj laws P) P) (ocomp laws (oadj laws P) P) = μ • ocomp laws (oadj laws P) P := by
  classical
  have hG := obimod_ocomp (obimod_oadj laws hP) hP
  have hGG := obimod_ocomp hG hG
  have hmul : ∀ {a b c : List (Fin R.letters)} (g : R.OMap b c) (f : R.OMap a b),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  have hGa : oadj laws (ocomp laws (oadj laws P) P) = ocomp laws (oadj laws P) P := by
    rw [oadj_ocomp, oadj_oadj laws _ hP.1]
  obtain ⟨n, m, hnm, c, -, hpw⟩ := hpow
  have hHM : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) =
      R.adj (atUnit (R.regAlgebra laws) P) * atUnit (R.regAlgebra laws) P := by
    rw [hmul, atUnit_oadj]
  have hHc : (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)).map L.complexEmbedding =
      ((atUnit (R.regAlgebra laws) P).map L.complexEmbedding)ᴴ *
        (atUnit (R.regAlgebra laws) P).map L.complexEmbedding := by
    rw [hHM, Matrix.map_mul]
    congr 1
    ext i j
    simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]
  have hpsd : ((atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)).map L.complexEmbedding).PosSemidef := by
    rw [hHc]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hmap_pow : ∀ k : ℕ, ((atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)) ^ k).map L.complexEmbedding =
      ((atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)).map L.complexEmbedding) ^ k := fun k => by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
  have hpwc : ((atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)).map L.complexEmbedding) ^ (n + (m - n)) =
      L.complexEmbedding c • ((atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)).map L.complexEmbedding) ^ n
      := by
    rw [show n + (m - n) = m by omega, ← hmap_pow, ← hmap_pow, hpw]
    ext i j
    simp
  obtain ⟨μc, hμc⟩ := ComplexRecordData.exists_mul_self_eq_smul_of_pow_eq hpsd (by omega : 0 < m - n) hpwc
  by_cases hH0 : atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) = 0
  · have hG0 : ocomp laws (oadj laws P) P = 0 := by
      rw [R.eq_leftExtend_atUnit laws hG.1, hH0, leftExtend_zero laws]
    refine ⟨0, map_zero _, ?_⟩
    rw [hG0, zero_smul, ocomp_zero_right]
  · obtain ⟨i, j, hij⟩ : ∃ i j, atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) i j ≠ 0 := by
      by_contra hcon
      apply hH0
      ext a b
      by_contra hne
      exact hcon ⟨a, b, hne⟩
    have hemb : ∀ a b, ((atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) *
        atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P)).map L.complexEmbedding) a b =
        μc * L.complexEmbedding (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) a b) := by
      intro a b
      rw [Matrix.map_mul]
      have h1 := congrFun (congrFun hμc a) b
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h1
      exact h1
    set G := ocomp laws (oadj laws P) P with hGdef
    set μ := (atUnit (R.regAlgebra laws) G * atUnit (R.regAlgebra laws) G) i j / atUnit (R.regAlgebra laws) G i j
      with hμ
    have hembμ : L.complexEmbedding μ = μc := by
      have h1 := hemb i j
      rw [Matrix.map_apply] at h1
      have hne : L.complexEmbedding (atUnit (R.regAlgebra laws) G i j) ≠ 0 := (map_ne_zero _).mpr hij
      rw [hμ, map_div₀, h1, mul_div_assoc, div_self hne, mul_one]
    have hHH : atUnit (R.regAlgebra laws) G * atUnit (R.regAlgebra laws) G = μ • atUnit (R.regAlgebra laws) G := by
      ext a b
      apply L.complexEmbedding.injective
      have h1 := hemb a b
      rw [Matrix.map_apply] at h1
      rw [h1, Matrix.smul_apply, smul_eq_mul, map_mul, hembμ]
    have hGG' : ocomp laws G G = μ • G :=
      eq_of_atUnit_eq hGG.1 (obimod_smul _ hG).1 (by rw [hmul, hHH, atUnit_smul])
    refine ⟨μ, ?_, hGG'⟩
    have hadj := congrArg (oadj laws) hGG'
    rw [oadj_ocomp, hGa, oadj_smul, hGa, hGG'] at hadj
    by_contra hne
    apply hH0
    have h2 : (μ - R.conj μ) • G = 0 := by
      rw [sub_smul, hadj, sub_self]
    have h3 : G = 0 := by
      rcases smul_eq_zero.mp h2 with h4 | h4
      · exact absurd (sub_eq_zero.mp h4).symm hne
      · exact h4
    rw [h3]
    ext a b
    simp [atUnit]

end RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### Subtraction through the opened calculus -/

/-- Composition is additive under subtraction on the left. -/
theorem ocomp_sub_left' {u v w : List (Fin R.letters)} (g g' : R.OMap v w) (f : R.OMap u v) :
    ocomp laws (g - g') f = ocomp laws g f - ocomp laws g' f := by
  rw [eq_sub_iff_add_eq, ← ocomp_add_left, sub_add_cancel]

/-- Composition is additive under subtraction on the right. -/
theorem ocomp_sub_right' {u v w : List (Fin R.letters)} (g : R.OMap v w) (f f' : R.OMap u v) :
    ocomp laws g (f - f') = ocomp laws g f - ocomp laws g f' := by
  rw [eq_sub_iff_add_eq, ← ocomp_add_right, sub_add_cancel]

/-- The tensor product is additive under subtraction on the left. -/
theorem otensor_sub_left' {u v u' v' : List (Fin R.letters)} (f f' : R.OMap u v) (g : R.OMap u' v') :
    otensor laws (f - f') g = otensor laws f g - otensor laws f' g := by
  rw [eq_sub_iff_add_eq, ← otensor_add_left, sub_add_cancel]

/-- The tensor product is additive under subtraction on the right. -/
theorem otensor_sub_right' {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g g' : R.OMap u' v') :
    otensor laws f (g - g') = otensor laws f g - otensor laws f g' := by
  rw [eq_sub_iff_add_eq, ← otensor_add_right, sub_add_cancel]

/-- The adjoint is additive under subtraction. -/
theorem oadj_sub' {u v : List (Fin R.letters)} (f g : R.OMap u v) : oadj laws (f - g) = oadj laws f - oadj laws g := by
  rw [eq_sub_iff_add_eq, ← oadj_add, sub_add_cancel]

/-- Bimodule maps are closed under subtraction. -/
theorem obimod_sub' {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) : R.OBimod laws (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul L.K g]
  exact obimod_add hf (obimod_smul _ hg)

/-- The cut is additive under subtraction in the central element. -/
theorem ocut_sub_left' {u v : List (Fin R.letters)} (z z' : R.Reg → L.K) (f : R.OMap u v) :
    ocut R (z - z') f = ocut R z f - ocut R z' f := by
  ext p q
  simp only [ocut, leftMul, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    sub_mul]

namespace WholeLifts

variable {W : R.WholeLifts laws}

/-! ### A kernel ideal of a whole letter is reducing -/

section Kernel

variable (hW : W.Laws) (t : W.T)
include hW

/-- The cup on the right of a map is the cup on the right of the identity after the map. -/
theorem cupRight_eq_ocomp (g : R.OMap (W.word t) (W.word t)) :
    W.cupRight t g = ocomp laws (otensor laws (otensor laws g (oid laws (W.word t))) (oid laws (W.word t)))
      (W.cupRight t (oid laws (W.word t))) := by
  have hw : R.OBimod laws (W.cupW t) := obimod_ocomp (obimod_oadj laws (hW.obimod_mul t)) (hW.obimod_unit t)
  apply eq_of_heq
  unfold cupRight
  refine (heq_ocast _ _ _).trans ?_
  have g' : HEq (otensor laws (otensor laws g (oid laws (W.word t))) (oid laws (W.word t)))
      (otensor laws g (oid laws (W.word t ++ W.word t))) :=
    (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _).symm)
  refine HEq.trans ?_ (heq_ocomp (List.append_nil _) (List.append_assoc _ _ _).symm
    (List.append_assoc _ _ _).symm g'.symm (heq_ocast _ _ _).symm)
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws _ hw.1]

/-- **The adjoint product through the Frobenius law**: `m^† g = (m ⊗ P)(g ⊗ w)` for `g` in the range. -/
theorem oadj_mul_ocomp (g : R.OMap (W.word t) (W.word t)) (hg : R.OBimod laws g)
    (hgp : ocomp laws (W.proj t) g = g) :
    ocomp laws (oadj laws (W.mul t)) g = ocomp laws (otensor laws (W.mul t) (W.proj t)) (W.cupRight t g) := by
  have hP := hW.obimod_proj t
  have hu := hW.obimod_unit t
  have hm := hW.obimod_mul t
  have hw : R.OBimod laws (W.cupW t) := obimod_ocomp (obimod_oadj laws hm) hu
  -- `g = m (g ⊗ u)`
  have e1 : g = ocomp laws (W.mul t) (ocast R (List.append_nil _) rfl (otensor laws g (W.unit t))) := by
    have h0 : ocast R (List.append_nil (W.word t)) rfl (otensor laws g (W.unit t)) =
        ocomp laws (ocast R (List.append_nil _) rfl (otensor laws (W.proj t) (W.unit t))) g := by
      apply eq_of_heq
      refine (heq_ocast _ _ _).trans ?_
      have g1 : HEq g (otensor laws g (oid laws [])) := by
        rw [otensor_oid_nil laws g hg.1]
        exact (heq_ocast _ _ _).symm
      refine HEq.trans ?_ (heq_ocomp (List.append_nil _).symm (List.append_nil _).symm rfl (heq_ocast _ _ _) g1).symm
      rw [otensor_ocomp_obimod laws _ _ _ _ hg hu, hgp, ocomp_oid_right]
    rw [h0, ocomp_assoc, hW.mul_unit t, hgp]
  conv_lhs => rw [e1]
  rw [ocomp_assoc, ← hW.frobenius t, ← ocomp_assoc]
  refine congrArg (ocomp laws (otensor laws (W.mul t) (W.proj t))) ?_
  apply eq_of_heq
  unfold cupRight
  refine (heq_ocomp (List.append_nil _).symm rfl (List.append_assoc _ _ _) (heq_ocast _ _ _)
    (heq_ocast _ _ _)).trans ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  rw [otensor_ocomp_obimod laws _ _ _ _ hg (obimod_oadj laws hm), hgp]
  rfl

/-- The product absorbs the range projection on its left factor. -/
theorem mul_proj_oid :
    ocomp laws (W.mul t) (otensor laws (W.proj t) (oid laws (W.word t))) = W.mul t := by
  have hP := hW.obimod_proj t
  conv_lhs => rw [← hW.mul_proj t]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hP hP, hW.proj_idem, ocomp_oid_right,
    hW.mul_proj t]

/-- The product absorbs the range projection on its right factor. -/
theorem mul_oid_proj :
    ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) (W.proj t)) = W.mul t := by
  have hP := hW.obimod_proj t
  conv_lhs => rw [← hW.mul_proj t]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP, hW.proj_idem, ocomp_oid_right,
    hW.mul_proj t]

/-- **A right kernel ideal is reducing** (the Frobenius law): if the range of a self-adjoint `E` in the range of the
letter is a right ideal, then `E` commutes with the product on the right, `E m = m (E ⊗ 1)`. -/
theorem ocomp_mul_of_rightIdeal {E : R.OMap (W.word t) (W.word t)} (hE : R.OBimod laws E) (hEa : oadj laws E = E)
    (hPE : ocomp laws (W.proj t) E = E)
    (hid : ocomp laws E (ocomp laws (W.mul t) (otensor laws E (oid laws (W.word t)))) =
      ocomp laws (W.mul t) (otensor laws E (oid laws (W.word t)))) :
    ocomp laws E (W.mul t) = ocomp laws (W.mul t) (otensor laws E (oid laws (W.word t))) := by
  have hP := hW.obimod_proj t
  have hm := hW.obimod_mul t
  have hE' : R.OBimod laws (W.proj t - E) := by
    rw [sub_eq_add_neg, ← neg_one_smul L.K E]
    exact obimod_add hP (obimod_smul _ hE)
  -- the complement after the ideal vanishes
  have k1 : ocomp laws (W.proj t - E) (ocomp laws (W.mul t) (otensor laws E (oid laws (W.word t)))) = 0 := by
    rw [ocomp_sub_left', hid, ocomp_assoc, hW.proj_mul t, sub_self]
  have k2 : ocomp laws (otensor laws (W.proj t - E) (oid laws (W.word t)))
      (ocomp laws (oadj laws (W.mul t)) E) = 0 := by
    rw [oadj_mul_ocomp hW t E hE hPE, cupRight_eq_ocomp hW t E, ocomp_assoc, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ hm (obimod_oid laws _), ocomp_oid_left laws _ hP.1,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hE (obimod_oid laws _)) hP, ocomp_oid_right,
      ← ocomp_assoc, k1, otensor_zero_left, ocomp_zero_left]
  have k3 : ocomp laws E (ocomp laws (W.mul t) (otensor laws (W.proj t - E) (oid laws (W.word t)))) = 0 := by
    have h := congrArg (oadj laws) k2
    rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ hm.1, hEa, oadj_otensor laws _ _ hE'.2.2 (obimod_oid laws _).2.1,
      oadj_oid, oadj_sub', hW.proj_adj, hEa, oadj_zero, ← ocomp_assoc] at h
    exact h
  have hsplit : otensor laws (W.proj t) (oid laws (W.word t)) =
      otensor laws (W.proj t - E) (oid laws (W.word t)) + otensor laws E (oid laws (W.word t)) := by
    rw [← otensor_add_left, sub_add_cancel]
  conv_lhs => rw [← mul_proj_oid hW t, hsplit, ocomp_add_right, ocomp_add_right, k3, zero_add, hid]

/-- **The adjoint Frobenius law**: `(P ⊗ m)(m^† ⊗ P) = m^† m`. -/
theorem frobenius_left :
    ocomp laws (otensor laws (W.proj t) (W.mul t))
      (ocast R rfl (List.append_assoc _ _ _) (otensor laws (oadj laws (W.mul t)) (W.proj t))) =
    ocomp laws (oadj laws (W.mul t)) (W.mul t) := by
  have hP := hW.obimod_proj t
  have hm := hW.obimod_mul t
  have h := congrArg (oadj laws) (hW.frobenius t)
  rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ hm.1, oadj_otensor laws _ _ hm.2.2 hP.2.1, hW.proj_adj] at h
  rw [← h]
  have e : HEq (oadj laws (ocast R rfl (List.append_assoc _ _ _).symm
      (otensor laws (W.proj t) (oadj laws (W.mul t))))) (otensor laws (W.proj t) (W.mul t)) := by
    refine (heq_oadj rfl (List.append_assoc _ _ _) (heq_ocast _ _ _)).trans (heq_of_eq ?_)
    rw [oadj_otensor laws _ _ hP.2.2 (obimod_oadj laws hm).2.1, hW.proj_adj, oadj_oadj laws _ hm.1]
  apply eq_of_heq
  exact heq_ocomp rfl (List.append_assoc _ _ _).symm rfl e.symm (heq_ocast _ _ _)

omit hW in
/-- The cup on the left of a map is the cup on the left of the identity before the map. -/
theorem cupL_eq_ocomp_right (g : R.OMap (W.word t) (W.word t)) (hg : R.LeftLinear g) :
    ocast R (List.nil_append _) (List.append_assoc _ _ _)
      (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) g) =
    ocomp laws (ocast R (List.nil_append _) (List.append_assoc _ _ _)
      (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (oid laws (W.word t)))) g := by
  have e : otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) g =
      ocomp laws (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (oid laws (W.word t)))
        (otensor laws (oid laws []) g) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hg]
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ?_
  rw [e, oid_nil_otensor laws _ hg]
  exact heq_ocomp rfl rfl (List.append_assoc _ _ _) (heq_ocast _ _ _).symm HEq.rfl

/-- The cup on the left of a map is the cup on the left of the identity followed by the map on the last leg. -/
theorem cupL_eq_ocomp_left (g : R.OMap (W.word t) (W.word t)) (hg : R.OBimod laws g) :
    ocast R (List.nil_append _) (List.append_assoc _ _ _)
      (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) g) =
    ocomp laws (otensor laws (oid laws (W.word t)) (otensor laws (oid laws (W.word t)) g))
      (ocast R (List.nil_append _) (List.append_assoc _ _ _)
        (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (oid laws (W.word t)))) := by
  have hw : R.OBimod laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) :=
    obimod_ocomp (obimod_oadj laws (hW.obimod_mul t)) (hW.obimod_unit t)
  have e : otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) g =
      ocomp laws (otensor laws (oid laws (W.word t ++ W.word t)) g)
        (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (oid laws (W.word t))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hw hg, ocomp_oid_left laws _ hw.1, ocomp_oid_right]
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ?_
  rw [e]
  exact heq_ocomp rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _)
    ((heq_otensor rfl rfl rfl rfl (heq_oid_append _ _) HEq.rfl).trans (heq_otensor_assoc _ _ _))
    (heq_ocast _ _ _).symm

/-- The cup on the left of the identity passes a bimodule map to its last leg. -/
theorem cupL_ocomp (g : R.OMap (W.word t) (W.word t)) (hg : R.OBimod laws g) :
    ocomp laws (ocast R (List.nil_append _) (List.append_assoc _ _ _)
      (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (oid laws (W.word t)))) g =
    ocomp laws (otensor laws (oid laws (W.word t)) (otensor laws (oid laws (W.word t)) g))
      (ocast R (List.nil_append _) (List.append_assoc _ _ _)
        (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (oid laws (W.word t)))) := by
  rw [← cupL_eq_ocomp_right t g hg.1, cupL_eq_ocomp_left hW t g hg]

/-- **The adjoint product through the adjoint Frobenius law**: `m^† g = (P ⊗ m)(w ⊗ g)` for `g` in the range. -/
theorem oadj_mul_ocomp_left (g : R.OMap (W.word t) (W.word t)) (hg : R.OBimod laws g)
    (hgp : ocomp laws (W.proj t) g = g) :
    ocomp laws (oadj laws (W.mul t)) g = ocomp laws (otensor laws (W.proj t) (W.mul t))
      (ocast R (List.nil_append _) (List.append_assoc _ _ _)
        (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) g)) := by
  have hP := hW.obimod_proj t
  have hu := hW.obimod_unit t
  -- `g = m (u ⊗ g)`
  have e1 : g = ocomp laws (W.mul t) (otensor laws (W.unit t) g) := by
    have h0 : otensor laws (W.unit t) g = ocomp laws (otensor laws (W.unit t) (W.proj t)) g := by
      have h1 : otensor laws (W.unit t) g =
          ocomp laws (otensor laws (W.unit t) (W.proj t)) (otensor laws (oid laws []) g) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP, ocomp_oid_right, hgp]
      rw [h1, oid_nil_otensor laws _ hg.1]
    rw [h0, ocomp_assoc, hW.unit_mul t, hgp]
  conv_lhs => rw [e1]
  rw [ocomp_assoc, ← frobenius_left hW t, ← ocomp_assoc]
  refine congrArg (ocomp laws (otensor laws (W.proj t) (W.mul t))) ?_
  rw [ocomp_ocast_rfl_left, otensor_ocomp_obimod laws _ _ _ _ hu hP, hgp]

/-- **A left kernel ideal is reducing** (the adjoint Frobenius law): if the range of a self-adjoint `E` in the range
of the letter is a left ideal, then `E` commutes with the product on the left, `E m = m (1 ⊗ E)`. -/
theorem ocomp_mul_of_leftIdeal {E : R.OMap (W.word t) (W.word t)} (hE : R.OBimod laws E) (hEa : oadj laws E = E)
    (hPE : ocomp laws (W.proj t) E = E)
    (hid : ocomp laws E (ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) E)) =
      ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) E)) :
    ocomp laws E (W.mul t) = ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) E) := by
  have hP := hW.obimod_proj t
  have hm := hW.obimod_mul t
  have hE' : R.OBimod laws (W.proj t - E) := obimod_sub' hP hE
  -- the complement after the ideal vanishes
  have k1 : ocomp laws (W.proj t - E) (ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) E)) = 0 := by
    rw [ocomp_sub_left', hid, ocomp_assoc, hW.proj_mul t, sub_self]
  have k2 : ocomp laws (otensor laws (oid laws (W.word t)) (W.proj t - E))
      (ocomp laws (oadj laws (W.mul t)) E) = 0 := by
    rw [oadj_mul_ocomp_left hW t E hE hPE, cupL_eq_ocomp_left hW t E hE, ocomp_assoc, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ hP hE', ocomp_oid_left laws _ hP.1,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_ocomp hE' hm), ocomp_oid_right,
      ← ocomp_assoc laws (W.proj t - E), k1, otensor_zero_right, ocomp_zero_left]
  have k3 : ocomp laws E (ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) (W.proj t - E))) = 0 := by
    have h := congrArg (oadj laws) k2
    rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ hm.1, hEa, oadj_otensor laws _ _ (obimod_oid laws _).2.2 hE'.2.1,
      oadj_oid, oadj_sub', hW.proj_adj, hEa, oadj_zero, ← ocomp_assoc] at h
    exact h
  have hsplit : otensor laws (oid laws (W.word t)) (W.proj t) =
      otensor laws (oid laws (W.word t)) (W.proj t - E) + otensor laws (oid laws (W.word t)) E := by
    rw [← otensor_add_right, sub_add_cancel]
  conv_lhs => rw [← mul_oid_proj hW t, hsplit, ocomp_add_right, ocomp_add_right, k3, zero_add, hid]

/-- **A bimodule map of the letter commuting with its self-crossing commutes with the separability map.** -/
theorem sepMor_ocomp_comm {E : R.OMap (W.word t) (W.word t)} (hE : R.OBimod laws E)
    (hR : ocomp laws E (W.mul t) = ocomp laws (W.mul t) (otensor laws E (oid laws (W.word t))))
    (hL : ocomp laws E (W.mul t) = ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) E))
    (hs : ocomp laws (W.cross t t) (otensor laws (oid laws (W.word t)) E) =
      ocomp laws (otensor laws E (oid laws (W.word t))) (W.cross t t)) :
    ocomp laws (W.sepMor t) E = ocomp laws E (W.sepMor t) := by
  have hm := hW.obimod_mul t
  have hc := hW.obimod_cross t t
  have h1 : ocomp laws (otensor laws (oid laws (W.word t)) (W.cross t t))
      (otensor laws (oid laws (W.word t)) (otensor laws (oid laws (W.word t)) E)) =
      ocomp laws (otensor laws (oid laws (W.word t)) (otensor laws E (oid laws (W.word t))))
        (otensor laws (oid laws (W.word t)) (W.cross t t)) := by
    rw [← otensor_oid_ocomp _ _ _ hc, hs, otensor_oid_ocomp _ _ _ (obimod_otensor hE (obimod_oid laws _))]
  have h2 : ocomp laws (otensor laws (oid laws (W.word t)) (W.mul t))
      (otensor laws (oid laws (W.word t)) (otensor laws E (oid laws (W.word t)))) =
      ocomp laws (otensor laws (oid laws (W.word t)) E) (otensor laws (oid laws (W.word t)) (W.mul t)) := by
    rw [← otensor_oid_ocomp _ _ _ hm, ← hR, otensor_oid_ocomp _ _ _ hE]
  unfold sepMor
  rw [← ocomp_assoc, ← ocomp_assoc, ← ocomp_assoc, cupL_ocomp hW t E hE,
    ocomp_assoc laws (otensor laws (oid laws (W.word t)) (W.cross t t)), h1,
    ← ocomp_assoc laws (otensor laws (oid laws (W.word t)) (otensor laws E (oid laws (W.word t)))),
    ocomp_assoc laws (otensor laws (oid laws (W.word t)) (W.mul t)), h2,
    ← ocomp_assoc laws (otensor laws (oid laws (W.word t)) E), ocomp_assoc laws (W.mul t), ← hL,
    ← ocomp_assoc laws E]

/-- **A bimodule map of the letter commuting with the separability map is a cut of the range projection** (the
separability law): `E = z P` for a central `z`, when `E` is right linear for the product. -/
theorem eq_ocut_proj_of_sepMor {E : R.OMap (W.word t) (W.word t)} (hE : R.OBimod laws E)
    (hEP : ocomp laws E (W.proj t) = E)
    (hR : ocomp laws E (W.mul t) = ocomp laws (W.mul t) (otensor laws E (oid laws (W.word t))))
    (hsep : ocomp laws (W.sepMor t) E = ocomp laws E (W.sepMor t)) :
    ∃ z, R.IsCentral z ∧ E = ocut R z (W.proj t) := by
  have hP := hW.obimod_proj t
  have hu := hW.obimod_unit t
  have hm := hW.obimod_mul t
  have hinc := (hW.inc_central t).1
  have hb := LocalCharts.dim_ne_zero hW t
  -- the unit is cut by the incidence
  have hui : ocut R (W.inc t) (W.unit t) = W.unit t := by
    conv_rhs => rw [← hW.proj_unit t, hW.proj_inc t]
    rw [← ocut_ocomp, hW.proj_unit t]
  -- the separability law at the unit: `u (u^† E u) = b E u`
  have h1 : ocomp laws (W.unit t) (ocomp laws (oadj laws (W.unit t)) (ocomp laws E (W.unit t))) =
      (W.dim t : L.K) • ocomp laws E (W.unit t) := by
    have h : ocomp laws (ocomp laws (W.sepMor t) E) (W.unit t) =
        ocomp laws (ocomp laws E (W.sepMor t)) (W.unit t) := by rw [hsep]
    rw [hW.separable t, ← ocomp_assoc, ← ocomp_assoc, ← ocomp_assoc, ← ocomp_assoc, hW.loop_unit t,
      ocomp_smul_right, ocomp_smul_right, ocomp_ocut_right laws hinc _ _ hu.1 hu.2.1, ocomp_oid_right, hui] at h
    exact h
  have hc : R.OBimod laws (ocomp laws (oadj laws (W.unit t)) (ocomp laws E (W.unit t))) :=
    obimod_ocomp (obimod_oadj laws hu) (obimod_ocomp hE hu)
  obtain ⟨x, hxc, hx⟩ := toReg_mem_centralMul laws _ hc
  rw [closed_eq_ocut laws hc hxc hx, ocomp_ocut_right laws hxc _ _ hu.1 hu.2.1, ocomp_oid_right] at h1
  have hz : R.IsCentral (((W.dim t : L.K))⁻¹ • x) := R.isCentral_smul _ hxc
  have hEu : ocomp laws E (W.unit t) = ocut R (((W.dim t : L.K))⁻¹ • x) (W.unit t) := by
    rw [ocut_smul_left, h1, smul_smul, inv_mul_cancel₀ hb, one_smul]
  refine ⟨_, hz, ?_⟩
  calc E = ocomp laws E (W.proj t) := hEP.symm
    _ = ocomp laws E (ocomp laws (W.mul t) (otensor laws (W.unit t) (W.proj t))) := by rw [hW.unit_mul t]
    _ = ocomp laws (W.mul t) (otensor laws (ocomp laws E (W.unit t)) (W.proj t)) := by
        rw [ocomp_assoc, hR, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hu (obimod_oid laws _),
          ocomp_oid_left laws _ hP.1]
    _ = ocut R (((W.dim t : L.K))⁻¹ • x) (W.proj t) := by
        rw [hEu, otensor_ocut_left laws hz, ocomp_ocut_right laws hz _ _ hm.1 hm.2.1, hW.unit_mul t]

end Kernel

/-! ### The Gram of a multiplicative map passing the self-crossing -/

section Gram

variable (hW : W.Laws) {t : W.T} {v : List (Fin R.letters)} {P : R.OMap (W.word t) v}
include hW

omit hW in
/-- A map absorbing the projection on the right has Gram map absorbing it. -/
theorem gram_proj (hPπ : ocomp laws P (W.proj t) = P) :
    ocomp laws (ocomp laws (oadj laws P) P) (W.proj t) = ocomp laws (oadj laws P) P := by
  rw [← ocomp_assoc, hPπ]

/-- A map absorbing the projection on the right has Gram map absorbing it on the left. -/
theorem proj_gram (hPπ : ocomp laws P (W.proj t) = P) :
    ocomp laws (W.proj t) (ocomp laws (oadj laws P) P) = ocomp laws (oadj laws P) P := by
  rw [ocomp_assoc, ← hW.proj_adj t, ← oadj_ocomp, hPπ]

omit hW in
/-- **A map is multiplied by the factor of its Gram** (trace positivity): if `(P^† P)^2 = μ P^† P`, then
`P P^† P = μ P`. -/
theorem ocomp_gram_of_mul_self (hP : R.OBimod laws P) (hPπ : ocomp laws P (W.proj t) = P) {μ : L.K}
    (hGG : ocomp laws (ocomp laws (oadj laws P) P) (ocomp laws (oadj laws P) P) =
      μ • ocomp laws (oadj laws P) P) :
    ocomp laws P (ocomp laws (oadj laws P) P) = μ • P := by
  have hK : ocomp laws (ocomp laws (oadj laws P) P) (ocomp laws (oadj laws P) P - μ • W.proj t) = 0 := by
    rw [ocomp_sub_right', ocomp_smul_right, hGG, gram_proj hPπ, sub_self]
  have hD : ocomp laws (oadj laws (ocomp laws P (ocomp laws (oadj laws P) P - μ • W.proj t)))
      (ocomp laws P (ocomp laws (oadj laws P) P - μ • W.proj t)) = 0 := by
    rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (oadj laws P) P, hK, ocomp_zero_right]
  have h0 : ocomp laws P (ocomp laws (oadj laws P) P - μ • W.proj t) = 0 :=
    eq_zero_of_oadj_ocomp_eq_zero (R.leftLinear_compNode laws hP.1 _) hD
  rw [ocomp_sub_right', ocomp_smul_right, hPπ, sub_eq_zero] at h0
  exact h0

/-- **The Gram of a map carried through the self-crossing commutes with it**: `s (1 ⊗ P^† P) = (P^† P ⊗ 1) s` when
`r (1 ⊗ P) = (P ⊗ 1) s` for the unitary passage `r` of the type through the target. -/
theorem cross_gram (hP : R.OBimod laws P) (hPπ : ocomp laws P (W.proj t) = P)
    (hcp : ocomp laws (W.passPhys t v) (otensor laws (oid laws (W.word t)) P) =
      ocomp laws (otensor laws P (oid laws (W.word t))) (W.cross t t)) :
    ocomp laws (W.cross t t) (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) P)) =
      ocomp laws (otensor laws (ocomp laws (oadj laws P) P) (oid laws (W.word t))) (W.cross t t) := by
  have hπ := hW.obimod_proj t
  have hPa := obimod_oadj laws hP
  have hG := obimod_ocomp hPa hP
  have hGπ := gram_proj hPπ
  have hπG := proj_gram hW hPπ
  have hadj : ocomp laws (otensor laws (oid laws (W.word t)) (oadj laws P)) (oadj laws (W.passPhys t v)) =
      ocomp laws (oadj laws (W.cross t t)) (otensor laws (oadj laws P) (oid laws (W.word t))) := by
    have h := congrArg (oadj laws) hcp
    rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ (obimod_oid laws _).2.2 hP.2.1, oadj_oid,
      oadj_otensor laws _ _ hP.2.2 (obimod_oid laws _).2.1, oadj_oid] at h
    exact h
  have e1 : ocomp laws (oadj laws (W.cross t t)) (ocomp laws (otensor laws (ocomp laws (oadj laws P) P)
      (oid laws (W.word t))) (W.cross t t)) = otensor laws (W.proj t) (ocomp laws (oadj laws P) P) := by
    rw [otensor_ocomp_oid _ _ _ hP, ← ocomp_assoc laws (otensor laws (oadj laws P) (oid laws (W.word t))),
      ← hcp, ocomp_assoc, ← hadj, ← ocomp_assoc laws (otensor laws (oid laws (W.word t)) (oadj laws P)),
      ocomp_assoc laws (oadj laws (W.passPhys t v)), (passPhys_unitary hW t v).1,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hP.1, otensor_ocomp_obimod laws _ _ _ _ hπ hPa, ocomp_oid_left laws _ hπ.1]
  have eA : otensor laws (W.proj t) (ocomp laws (oadj laws P) P) = ocomp laws
      (otensor laws (W.proj t) (oid laws (W.word t)))
      (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) P)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hG.1]
  calc ocomp laws (W.cross t t) (otensor laws (oid laws (W.word t)) (ocomp laws (oadj laws P) P))
      = ocomp laws (W.cross t t) (otensor laws (W.proj t) (ocomp laws (oadj laws P) P)) := by
        rw [eA, ocomp_assoc, cross_proj_left hW t t]
    _ = ocomp laws (W.cross t t) (ocomp laws (oadj laws (W.cross t t))
          (ocomp laws (otensor laws (ocomp laws (oadj laws P) P) (oid laws (W.word t))) (W.cross t t))) := by
        rw [e1]
    _ = ocomp laws (ocomp laws (otensor laws (W.proj t) (W.proj t))
          (otensor laws (ocomp laws (oadj laws P) P) (oid laws (W.word t)))) (W.cross t t) := by
        rw [ocomp_assoc, (cross_unitary hW t t).2, ocomp_assoc]
    _ = ocomp laws (ocomp laws (otensor laws (ocomp laws (oadj laws P) P) (oid laws (W.word t)))
          (otensor laws (W.proj t) (W.proj t))) (W.cross t t) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hG hπ, otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_oid laws _), hπG,
          hGπ, ocomp_oid_right, ocomp_oid_left laws _ hπ.1]
    _ = ocomp laws (otensor laws (ocomp laws (oadj laws P) P) (oid laws (W.word t))) (W.cross t t) := by
        rw [← ocomp_assoc, proj_cross hW t t]

/-- **The Gram of a multiplicative map carried through the self-crossing is a cut of the range projection**
(Lemma 15.17, the powers rule and the kernel argument): if two powers of `P^† P` read at the unit are proportional,
then `P^† P = y P_A` for a central `y`. -/
theorem gram_eq_ocut (hP : R.OBimod laws P) (hPπ : ocomp laws P (W.proj t) = P) (M : R.OMap (v ++ v) v)
    (hPm : ocomp laws P (W.mul t) = ocomp laws M (otensor laws P P))
    (hcp : ocomp laws (W.passPhys t v) (otensor laws (oid laws (W.word t)) P) =
      ocomp laws (otensor laws P (oid laws (W.word t))) (W.cross t t))
    (hpow : ∃ n m, n < m ∧ ∃ c : L.K, c ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) ^ m =
        c • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws P) P) ^ n) :
    ∃ y, R.IsCentral y ∧ ocomp laws (oadj laws P) P = ocut R y (W.proj t) := by
  obtain ⟨μ, hμ, hGG⟩ := exists_gram_mul_self hP hpow
  have hπ := hW.obimod_proj t
  have hPa := obimod_oadj laws hP
  have hG := obimod_ocomp hPa hP
  have hGa : oadj laws (ocomp laws (oadj laws P) P) = ocomp laws (oadj laws P) P := by
    rw [oadj_ocomp, oadj_oadj laws _ hP.1]
  have hGπ := gram_proj hPπ
  have hπG := proj_gram hW hPπ
  have hPG := ocomp_gram_of_mul_self hP hPπ hGG
  by_cases hμ0 : μ = 0
  · refine ⟨(0 : L.K) • R.unit, R.isCentral_smul _ (R.isCentral_unit laws), ?_⟩
    rw [ocut_smul_left, zero_smul]
    apply eq_zero_of_oadj_ocomp_eq_zero hG.1
    rw [hGa, hGG, hμ0, zero_smul]
  obtain ⟨E, hEdef⟩ : ∃ E, E = W.proj t - μ⁻¹ • ocomp laws (oadj laws P) P := ⟨_, rfl⟩
  have hE : R.OBimod laws E := by
    rw [hEdef]
    exact obimod_sub' hπ (obimod_smul _ hG)
  have hEa : oadj laws E = E := by
    rw [hEdef, oadj_sub', oadj_smul, hW.proj_adj, hGa, map_inv₀, hμ]
  have hPE : ocomp laws (W.proj t) E = E := by
    rw [hEdef, ocomp_sub_right', ocomp_smul_right, hW.proj_idem, hπG]
  have hEP : ocomp laws E (W.proj t) = E := by
    rw [hEdef, ocomp_sub_left', ocomp_smul_left, hW.proj_idem, hGπ]
  have hPE0 : ocomp laws P E = 0 := by
    rw [hEdef, ocomp_sub_right', ocomp_smul_right, hPπ, hPG, smul_smul, inv_mul_cancel₀ hμ0, one_smul, sub_self]
  -- the kernel of the map in the range is fixed by `E`
  have hfix : ∀ y : R.OMap (W.word t ++ W.word t) (W.word t), ocomp laws P y = 0 → ocomp laws (W.proj t) y = y →
      ocomp laws E y = y := by
    intro y hy0 hyπ
    rw [hEdef, ocomp_sub_left', ocomp_smul_left, ← ocomp_assoc, hy0, ocomp_zero_right, smul_zero, sub_zero, hyπ]
  -- the kernel is a two-sided ideal
  have hidR : ocomp laws E (ocomp laws (W.mul t) (otensor laws E (oid laws (W.word t)))) =
      ocomp laws (W.mul t) (otensor laws E (oid laws (W.word t))) := by
    refine hfix _ ?_ (by rw [ocomp_assoc, hW.proj_mul t])
    rw [ocomp_assoc, hPm, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hE hP, hPE0, otensor_zero_left,
      ocomp_zero_right]
  have hidL : ocomp laws E (ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) E)) =
      ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) E) := by
    refine hfix _ ?_ (by rw [ocomp_assoc, hW.proj_mul t])
    rw [ocomp_assoc, hPm, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP, hPE0,
      otensor_zero_right, ocomp_zero_right]
  -- the kernel projection commutes with the self-crossing
  have hs : ocomp laws (W.cross t t) (otensor laws (oid laws (W.word t)) E) =
      ocomp laws (otensor laws E (oid laws (W.word t))) (W.cross t t) := by
    rw [hEdef, otensor_sub_right', otensor_sub_left', otensor_smul_right, otensor_smul_left, ocomp_sub_right',
      ocomp_sub_left', ocomp_smul_right, ocomp_smul_left, cross_proj_right hW t t, proj_left_cross hW t t,
      cross_gram hW hP hPπ hcp]
  have hR := ocomp_mul_of_rightIdeal hW t hE hEa hPE hidR
  have hL := ocomp_mul_of_leftIdeal hW t hE hEa hPE hidL
  obtain ⟨z, hz, hEz⟩ := eq_ocut_proj_of_sepMor hW t hE hEP hR (sepMor_ocomp_comm hW t hE hR hL hs)
  refine ⟨μ • (R.unit - z), R.isCentral_smul _ (R.isCentral_sub (R.isCentral_unit laws) hz), ?_⟩
  rw [ocut_smul_left, ocut_sub_left', ocut_unit laws, ← hEz, hEdef, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hμ0,
    one_smul]

end Gram

end WholeLifts

namespace WholeLifts

variable {W : R.WholeLifts laws}
variable {p : ℕ} {base : Fin p → Fin R.letters}

namespace LocalActions

variable {rd : R.PieceReaders base} {Λ : W.LocalActions rd}

/-- **Every whole type passes the action of the whole letter of a piece** (the action square, Lemma 15.16): the
crossing with the whole letter is the passage through its word followed by its range projection, which the action
absorbs. -/
theorem passes_act (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (hΛ : Λ.Laws) (t : W.T) (a : Fin p) :
    W.PassesMap t (Λ.act a) := by
  have hPA := hW.obimod_proj (Λ.ty a)
  have hpc := obimod_passPhys hW t [base a]
  -- the passage through the joined word, cabled
  have hQ : W.passPhys t (W.word (Λ.ty a) ++ [base a]) = ocast R rfl (List.append_assoc _ _ _).symm
      (ocomp laws (otensor laws (oid laws (W.word (Λ.ty a))) (W.passPhys t [base a]))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.passPhys t (W.word (Λ.ty a))) (oid laws [base a])))) := by
    apply eq_of_heq
    exact (heq_passPhys_append hW t _ _).trans (heq_ocast _ _ _).symm
  -- the crossing is the passage followed by the range projection of the letter
  have hC : ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (otensor laws (W.cross t (Λ.ty a)) (oid laws [base a])) =
      ocomp laws (otensor laws (W.proj (Λ.ty a)) (oid laws (W.word t ++ [base a])))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.passPhys t (W.word (Λ.ty a))) (oid laws [base a]))) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ?_
    rw [cross_eq_pass' hW, otensor_ocomp_oid _ _ _ (obimod_passPhys hW t _)]
    refine heq_ocomp (List.append_assoc _ _ _) (List.append_assoc _ _ _) (List.append_assoc _ _ _) ?_
      (heq_ocast _ _ _).symm
    refine (heq_otensor_assoc _ _ _).trans ?_
    rw [otensor_oid_oid]
  -- the passage of the type through the letter passes the range projection of the whole letter
  have hI : ocomp laws (otensor laws (oid laws (W.word (Λ.ty a))) (W.passPhys t [base a]))
      (otensor laws (W.proj (Λ.ty a)) (oid laws (W.word t ++ [base a]))) =
      ocomp laws (otensor laws (W.proj (Λ.ty a)) (oid laws ([base a] ++ W.word t)))
        (otensor laws (oid laws (W.word (Λ.ty a))) (W.passPhys t [base a])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hPA hpc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
      (obimod_oid laws _), ocomp_oid_left laws _ hPA.1, ocomp_oid_right, ocomp_oid_right,
      ocomp_oid_left laws _ hpc.1]
  -- the action absorbs the range projection of the whole letter
  have hX : ocast R (List.append_assoc (W.word (Λ.ty a)) [base a] (W.word t)).symm
      (List.append_assoc (W.word (Λ.ty a)) [base a] (W.word t)).symm
      (otensor laws (W.proj (Λ.ty a)) (oid laws ([base a] ++ W.word t))) =
      otensor laws (otensor laws (W.proj (Λ.ty a)) (oid laws [base a])) (oid laws (W.word t)) :=
    eq_of_heq ((heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _)).trans
      (heq_otensor_assoc _ _ _).symm))
  unfold PassesMap
  rw [hΛ.act_pass a t, hC, hQ, ocomp_assoc laws (otensor laws (oid laws (W.word (Λ.ty a))) (W.passPhys t [base a])),
    hI, ← ocomp_assoc laws (otensor laws (W.proj (Λ.ty a)) (oid laws ([base a] ++ W.word t))),
    ocast_ocomp laws rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm, ocomp_assoc, hX,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hPA (obimod_oid laws _)) (hW.obimod_proj t),
    act_proj hW hrd hΛ a, ocomp_oid_right]

/-- **Every whole type passes the chart of a piece.** -/
theorem passes_chartAct (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (hΛ : Λ.Laws) (t : W.T) (a : Fin p) :
    W.PassesMap t (Λ.chart a) := by
  have hact := hΛ.obimod_act a
  rw [chart_eq]
  exact passes_ocomp hW (obimod_otensor hact (obimod_oid laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocup laws _)))
    (passes_otensor hW hact (obimod_oid laws _) (passes_act hW hrd hΛ t a) (passes_oid hW t _))
    (passes_ocast _ _ (passes_otensor hW (obimod_oid laws _) (obimod_ocup laws _) (passes_oid hW t _)
      (passes_ocup hW t _)))

/-- **The chart passes every whole type as a target** (Section 15): `r_{t,F_a} (1 ⊗ P_a) = (P_a ⊗ 1) s_{t,A_a}`. -/
theorem chart_pass (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (hΛ : Λ.Laws) (a : Fin p) (t : W.T) :
    ocomp laws (W.passPhys t [base a, R.dual (base a)]) (otensor laws (oid laws (W.word t)) (Λ.chart a)) =
      ocomp laws (otensor laws (Λ.chart a) (oid laws (W.word t))) (W.cross t (Λ.ty a)) := by
  have hc := obimod_chart hΛ a
  have hP := hW.obimod_proj t
  have hPA := hW.obimod_proj (Λ.ty a)
  have hpass := passes_chartAct hW hrd hΛ t a
  unfold PassesMap at hpass
  have e1 : ocomp laws (W.passPhys t [base a, R.dual (base a)]) (otensor laws (oid laws (W.word t)) (Λ.chart a)) =
      ocomp laws (W.passPhys t [base a, R.dual (base a)]) (otensor laws (W.proj t) (Λ.chart a)) := by
    have e : otensor laws (W.proj t) (Λ.chart a) = ocomp laws
        (otensor laws (W.proj t) (oid laws [base a, R.dual (base a)])) (otensor laws (oid laws (W.word t)) (Λ.chart a))
        := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hc.1]
    rw [e, ocomp_assoc, passPhys_proj hW]
  have e2 : otensor laws (Λ.chart a) (W.proj t) = ocomp laws (otensor laws (Λ.chart a) (oid laws (W.word t)))
      (otensor laws (oid laws (W.word (Λ.ty a))) (W.proj t)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hP.1]
  rw [e1, hpass, cross_eq_pass' hW, ocomp_assoc, ← otensor_ocomp_oid _ _ _ hPA, chart_proj hW hrd hΛ a, e2,
    ← ocomp_assoc, passPhys_range hW]

/-- **The initial projection of the chart is the left support of the reader** (Lemma 15.17, the powers rule and the
kernel argument): `P_a^† P_a = p_a`, the Gram being a cut of the range projection read through the unit. -/
theorem chart_adj_chart (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (hΛ : Λ.Laws) (snake : R.Snake) (a : Fin p)
    (hpow : ∃ n m, n < m ∧ ∃ c : L.K, c ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a)) ^ m =
        c • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a)) ^ n) :
    ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a) = ocut R (Λ.charts.leftSupp a) (W.proj (Λ.ty a)) := by
  have hu := hW.obimod_unit (Λ.ty a)
  have hb := LocalCharts.dim_ne_zero hW (Λ.ty a)
  obtain ⟨y, hy, hG⟩ := gram_eq_ocut hW (obimod_chart hΛ a) (chart_proj hW hrd hΛ a) _
    (chart_mul hW hrd hΛ snake a) (chart_pass hW hrd hΛ a (Λ.ty a)) hpow
  obtain ⟨-, hbent⟩ := LocalCharts.bentGram_eq (Ch := Λ.charts) hW hrd a
  -- the Gram read through the unit is the bent Gram of the reader
  have e : ocomp laws (oadj laws (W.unit (Λ.ty a)))
      (ocomp laws (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a)) (W.unit (Λ.ty a))) =
      ocut R ((W.dim (Λ.ty a) : L.K) • Λ.charts.leftSupp a) (oid laws []) := by
    rw [← ocomp_assoc, ocomp_assoc, ← oadj_ocomp, chart_unit hW hrd hΛ a]
    exact hbent
  rw [hG, ← ocut_ocomp, hW.proj_unit, ocomp_ocut_right laws hy _ _ (obimod_oadj laws hu).1
    (obimod_oadj laws hu).2.1, hW.loop_unit, ocut_smul, ocut_ocut laws, ← ocut_smul_left] at e
  have hy' : R.prod y (W.inc (Λ.ty a)) = Λ.charts.leftSupp a :=
    smul_right_injective _ hb (ocut_oid_nil_injective e)
  rw [hG, ← hy', ← ocut_ocut laws, ← hW.proj_inc]

/-- **The final projection of the chart is the reader corner** (Lemma 15.17, the dimension count): `P_a P_a^†` is a
projection below the corner of `F_a` with the trace of the corner. -/
theorem chart_chart_adj (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (hΛ : Λ.Laws) (snake : R.Snake)
    (hb : R.StandardBends) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (a : Fin p)
    (hG : ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a) = ocut R (Λ.charts.leftSupp a) (W.proj (Λ.ty a)))
    (hls : R.prod (Λ.charts.leftSupp a) (Λ.charts.leftSupp a) = Λ.charts.leftSupp a)
    (hdim : Matrix.trace (atUnit (R.regAlgebra laws) (ocut R (Λ.charts.leftSupp a) (W.proj (Λ.ty a)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (pieceCorner laws rd a))) :
    ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)) = pieceCorner laws rd a := by
  have hc := obimod_chart hΛ a
  have hπ := hW.obimod_proj (Λ.ty a)
  have hca := obimod_oadj laws hc
  have hlsc := (LocalCharts.bentGram_eq (Ch := Λ.charts) hW hrd a).1
  have hK := pieceCorner_bimod hrd a
  have hKK := pieceCorner_idem snake hrd hri a
  have hKa := pieceCorner_adj snake hb hrd hra a
  have hKP := corner_chart hW hrd hΛ snake a
  have hmul : ∀ {u w x : List (Fin R.letters)} (g : R.OMap w x) (f : R.OMap u w),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  -- the Gram is idempotent, so the chart is a partial isometry
  have hGG : ocomp laws (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a))
      (ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a)) =
      (1 : L.K) • ocomp laws (oadj laws (Λ.chart a)) (Λ.chart a) := by
    rw [one_smul, hG, ← ocut_ocomp, ocomp_ocut_right laws hlsc _ _ hπ.1 hπ.2.1, hW.proj_idem, ocut_ocut laws, hls]
  have hPG := ocomp_gram_of_mul_self hc (chart_proj hW hrd hΛ a) hGG
  rw [one_smul] at hPG
  -- the final projection lies below the corner
  have hQQ : ocomp laws (ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)))
      (ocomp laws (Λ.chart a) (oadj laws (Λ.chart a))) = ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)) := by
    rw [← ocomp_assoc, ocomp_assoc laws (oadj laws (Λ.chart a)) (Λ.chart a), ocomp_assoc laws (Λ.chart a), hPG]
  have hQa : oadj laws (ocomp laws (Λ.chart a) (oadj laws (Λ.chart a))) =
      ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)) := by
    rw [oadj_ocomp, oadj_oadj laws _ hc.1]
  have hKQ : ocomp laws (pieceCorner laws rd a) (ocomp laws (Λ.chart a) (oadj laws (Λ.chart a))) =
      ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)) := by
    rw [ocomp_assoc, hKP]
  have hQK : ocomp laws (ocomp laws (Λ.chart a) (oadj laws (Λ.chart a))) (pieceCorner laws rd a) =
      ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)) := by
    have h := congrArg (oadj laws) hKQ
    rwa [oadj_ocomp, hQa, hKa] at h
  -- the difference with the corner is a projection of zero trace
  have hD : oadj laws (pieceCorner laws rd a - ocomp laws (Λ.chart a) (oadj laws (Λ.chart a))) =
      pieceCorner laws rd a - ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)) := by
    rw [oadj_sub', hKa, hQa]
  have hDD : ocomp laws (pieceCorner laws rd a - ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)))
      (pieceCorner laws rd a - ocomp laws (Λ.chart a) (oadj laws (Λ.chart a))) =
      pieceCorner laws rd a - ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)) := by
    rw [ocomp_sub_left', ocomp_sub_right', ocomp_sub_right', hKK, hKQ, hQK, hQQ, sub_self, sub_zero]
  have hT : Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (Λ.chart a) (oadj laws (Λ.chart a)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (pieceCorner laws rd a)) := by
    rw [hmul, atUnit_oadj, Matrix.trace_mul_comm, ← atUnit_oadj, ← hmul, hG, hdim]
  have h0 := eq_zero_of_trace_oadj_ocomp (laws := laws) (obimod_sub' hK (obimod_ocomp hc hca)).1
    (by rw [hD, hDD, atUnit_sub', Matrix.trace_sub, hT, sub_self])
  exact (sub_eq_zero.mp h0).symm

/-- **The laws of the local charts of the actions** (Section 15): from the action laws, the powers rule for
the Gram of each chart, the dimension count of each corner and the idempotence of the two supports of each reader. -/
theorem charts_laws (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (hΛ : Λ.Laws) (snake : R.Snake)
    (hb : R.StandardBends) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
    (hpow : ∀ a, ∃ n m, n < m ∧ ∃ c : L.K, c ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Λ.charts.chart a)) (Λ.charts.chart a)) ^ m =
        c • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (Λ.charts.chart a)) (Λ.charts.chart a)) ^ n)
    (hdim : ∀ a, Matrix.trace (atUnit (R.regAlgebra laws) (ocut R (Λ.charts.leftSupp a) (W.proj (Λ.charts.ty a)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (pieceCorner laws rd a)))
    (hls : ∀ a, R.prod (Λ.charts.leftSupp a) (Λ.charts.leftSupp a) = Λ.charts.leftSupp a)
    (hrs : ∀ a, R.prod (Λ.charts.rightSupp a) (Λ.charts.rightSupp a) = Λ.charts.rightSupp a) :
    Λ.charts.Laws where
  obimod_chart := obimod_chart hΛ
  chart_proj := chart_proj hW hrd hΛ
  corner_chart := corner_chart hW hrd hΛ snake
  chart_mul := chart_mul hW hrd hΛ snake
  chart_unit := chart_unit hW hrd hΛ
  chart_pass := chart_pass hW hrd hΛ
  chart_adj_chart a := chart_adj_chart hW hrd hΛ snake a (hpow a)
  chart_chart_adj a := chart_chart_adj hW hrd hΛ snake hb hri hra a (chart_adj_chart hW hrd hΛ snake a (hpow a))
    (hls a) (hdim a)
  leftSupp_idem := hls
  rightSupp_idem := hrs

end LocalActions

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
