module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowLeft
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent operator of a cap layer is the closure of the operator on the outer words

Lemma 15.23 (`M_z` is obtained by closing `T_1` and `T_2` of `t_j(z) t_j(z)^*` by the
positive partial trace).

The caps around a cap layer are the nested cap of `l` before `u₀` times the adjoint of the nested cup of `r`
(`capsAround_eq`), both opened maps placed between identities. So the bent operator
`Ccap · sandwich_{l^v r^v}(G) · Ccap^*` of an opened operator `G` on `l u₀ r` is, at the unit, the left closure over
`l` through the nested cap (`lTrC`) of the right closure over `r` (`rTrace`) of `G` (`capsAround_sandwich_atUnit`);
the nested cap closes the word letter by letter, the first letter innermost (`lTrC_eq_lTr`). Against an operator `X`
on the window the bent operator has the trace of `G` against `1_l ⊗ X ⊗ 1_r`, the reference of the identities passed
across `l` (`trace_mul_capsAround`, Lemma 15.23): the passage of the reference is unitary.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The left closure of a word through its nested cap**: `(cap_{T_A} ⊗ 1_T)(1_{T_A^v} ⊗ G)(cap_{T_A} ⊗ 1_T)^*`. -/
def lTrC (TA T : List (Fin R.letters)) (G : R.OMap (TA ++ T) (TA ++ T)) : R.OMap T T :=
  ocomp laws (ocast R (List.append_assoc (R.revDual TA) TA T) rfl (otensor laws (capWord laws TA) (oid laws T)) :
      R.OMap (R.revDual TA ++ (TA ++ T)) ([] ++ T))
    (ocomp laws (otensor laws (oid laws (R.revDual TA)) G :
        R.OMap (R.revDual TA ++ (TA ++ T)) (R.revDual TA ++ (TA ++ T)))
      (oadj laws (ocast R (List.append_assoc (R.revDual TA) TA T) rfl
        (otensor laws (capWord laws TA) (oid laws T)))))

/-- The value at the unit of a composite is the product of the values at the unit. -/
theorem atUnit_ocomp {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
  SymPlGH.Evaluation.Odd.Record.PhaseMember.atU_ocomp ..

/-- The left factor of the caps around a cap layer is the nested cap of `l` tensored with `1_{u₀}`, at the unit. -/
theorem capsLeft_eq_atUnit (l u : List (Fin R.letters)) :
    capsLeft laws l u = atUnit (R.regAlgebra laws) (ocast R (List.append_assoc (R.revDual l) l u) rfl
      (otensor laws (capWord laws l) (oid laws u))) := by
  have e : R.sandwich laws [] u (atUnit (R.regAlgebra laws) (capWord laws l)) =
      atUnit (R.regAlgebra laws) (otensor laws (capWord laws l) (oid laws u)) := by
    rw [← atUnit_otensor_oid_oid laws [] u (capWord laws l), oid_nil_otensor laws _ (leftLinear_otensor laws _ _)]
  rw [capsLeft, atUnit_ocast, e]
  rfl

/-- **The left factor of the caps closes the left word**: `capsLeft · (1_{l^v} ⊗ H) · capsLeft^* = lTrC l u₀ H`. -/
theorem capsLeft_conj (l u : List (Fin R.letters)) (H : R.OMap (l ++ u) (l ++ u)) :
    capsLeft laws l u * atUnit (R.regAlgebra laws) (otensor laws (oid laws (R.revDual l)) H) *
        R.adj (capsLeft laws l u) =
      atUnit (R.regAlgebra laws) (lTrC laws l u H) := by
  rw [capsLeft_eq_atUnit, ← atUnit_oadj, ← atUnit_ocomp, ← atUnit_ocomp, ← ocomp_assoc]
  rfl

/-- The right factor of the caps around a cap layer is `1_{l^v l u₀} ⊗ cup_r^*`, at the unit. -/
theorem capsRight_eq_atUnit (l u r : List (Fin R.letters)) :
    capsRight laws l u r = atUnit (R.regAlgebra laws) (ocast R (by simp) (List.append_nil _)
      (otensor laws (oid laws (R.revDual l ++ (l ++ u))) (otensor laws (oadj laws (cupWord laws r)) (oid laws []))) :
        R.OMap (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)) (R.revDual l ++ (l ++ u))) := by
  rw [capsRight, atUnit_ocast, ← atUnit_oadj, ← atUnit_otensor_oid_oid]
  rfl

/-- **The right factor of the caps closes the right word**: `capsRight · sandwich_{l^v r^v}(G) · capsRight^* =
1_{l^v} ⊗ tr_r G`. -/
theorem capsRight_conj (l u r : List (Fin R.letters)) (G : R.OMap ((l ++ u) ++ r) ((l ++ u) ++ r))
    (hG : R.OBimod laws G) :
    capsRight laws l u r * R.sandwich laws (R.revDual l) (R.revDual r) (atUnit (R.regAlgebra laws) G) *
        R.adj (capsRight laws l u r) =
      atUnit (R.regAlgebra laws) (otensor laws (oid laws (R.revDual l)) (rTrace laws (l ++ u) r G)) := by
  have hc := obimod_cupWord laws r
  have hca := obimod_oadj laws hc
  have hc0 : R.OBimod laws (otensor laws (oadj laws (cupWord laws r)) (oid laws [])) :=
    obimod_otensor hca (obimod_oid laws [])
  -- the cup of `r` tensored on the right of `1_{l^v l u₀}` is `1_{l^v} ⊗ (1_{l u₀} ⊗ cup_r^*)`
  have kR : HEq (otensor laws (oid laws (R.revDual l ++ (l ++ u)))
        (otensor laws (oadj laws (cupWord laws r)) (oid laws [])))
      (otensor laws (oid laws (R.revDual l)) (otensor laws (oid laws (l ++ u)) (oadj laws (cupWord laws r)))) := by
    refine (heq_otensor rfl rfl (List.append_nil _) (List.append_nil _) HEq.rfl
      ((heq_of_eq (otensor_oid_nil laws _ hca.1)).trans (heq_ocast _ _ _))).trans ?_
    rw [← otensor_oid_oid]
    exact heq_otensor_assoc _ _ _
  have kL : HEq (oadj laws (otensor laws (oid laws (R.revDual l ++ (l ++ u)))
        (otensor laws (oadj laws (cupWord laws r)) (oid laws []))))
      (otensor laws (oid laws (R.revDual l)) (otensor laws (oid laws (l ++ u)) (cupWord laws r))) := by
    rw [oadj_otensor laws _ _ (olin_oid _) hc0.2.1, oadj_oid, oadj_otensor laws _ _ hca.2.2 (leftComm_oid laws _),
      oadj_oadj laws _ hc.1, oadj_oid]
    refine (heq_otensor rfl rfl (List.append_nil _) (List.append_nil _) HEq.rfl
      ((heq_of_eq (otensor_oid_nil laws _ hc.1)).trans (heq_ocast _ _ _))).trans ?_
    rw [← otensor_oid_oid]
    exact heq_otensor_assoc _ _ _
  have hA1 : R.OBimod laws (otensor laws (oid laws (l ++ u)) (oadj laws (cupWord laws r))) :=
    obimod_otensor (obimod_oid laws _) hca
  have hG1 : R.OBimod laws (ocast R (List.append_assoc (l ++ u) r (R.revDual r))
      (List.append_assoc (l ++ u) r (R.revDual r)) (otensor laws G (oid laws (R.revDual r)))) :=
    obimod_ocast _ _ (obimod_otensor hG (obimod_oid laws _))
  rw [capsRight_eq_atUnit, ← atUnit_otensor_oid_oid, ← atUnit_oadj, ← atUnit_ocomp, ← atUnit_ocomp, ← ocomp_assoc]
  congr 1
  apply eq_of_heq
  unfold rTrace
  refine HEq.trans ?_ (heq_otensor rfl rfl rfl (List.append_nil _).symm HEq.rfl (heq_ocast _ _ _)).symm
  rw [oid_otensor_ocomp _ _ hA1, oid_otensor_ocomp _ _ hG1]
  refine heq_ocomp (by simp) (by simp) (by simp) ((heq_ocast _ _ _).trans kR) (heq_ocomp (by simp) (by simp) (by simp)
    (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _).symm) ?_)
  refine HEq.trans ?_ (heq_otensor rfl rfl (List.append_nil _).symm rfl HEq.rfl (heq_ocast _ _ _)).symm
  rw [← ocast_oadj]
  exact (heq_ocast _ _ _).trans kL

/-- **The identities around a map on the window, in the coordinates of the layer**: the entry of
`1_l ⊗ X ⊗ 1_r` (reassociated to `(l u₀) r`) is
`Σ_{a,t,t'} c_l^{-1}(s' x', a t) X(t y, t' y') [z' = z] c_l(a t', s x)`. -/
theorem castM_sandwich_apply (l u r : List (Fin R.letters))
    (X : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) (s s' : R.Reg)
    (x x' : WordIdx R.letterDim l) (y y' : WordIdx R.letterDim u) (z z' : WordIdx R.letterDim r) :
    castM (List.append_assoc l u r).symm (List.append_assoc l u r).symm (R.sandwich laws l r X)
        (s', (R.layerWordEquiv l u r).symm ((x', y), z')) (s, (R.layerWordEquiv l u r).symm ((x, y'), z)) =
      ∑ a, ∑ t, ∑ t', (wordPassage (R.refPassage laws) l).cinv (s', x') (a, t) * X (t, y) (t', y') *
        (if z' = z then 1 else 0) * (wordPassage (R.refPassage laws) l).c (a, t') (s, x) := by
  have hidx : ∀ (x₁ : WordIdx R.letterDim l) (y₁ : WordIdx R.letterDim u) (z₁ : WordIdx R.letterDim r),
      cast (congrArg (WordIdx R.letterDim) (List.append_assoc l u r).symm.symm)
          ((R.layerWordEquiv l u r).symm ((x₁, y₁), z₁)) =
        (appendEquiv R.letterDim l (u ++ r)).symm (x₁, (appendEquiv R.letterDim u r).symm (y₁, z₁)) := by
    intro x₁ y₁ z₁
    have h := appendEquiv_cast_assoc_split R.letterDim l u r x₁ y₁ z₁
    have h' : (R.layerWordEquiv l u r).symm ((x₁, y₁), z₁) =
        cast (congrArg (WordIdx R.letterDim) (List.append_assoc l u r).symm)
          ((appendEquiv R.letterDim l (u ++ r)).symm (x₁, (appendEquiv R.letterDim u r).symm (y₁, z₁))) := by
      apply (R.layerWordEquiv l u r).injective
      rw [Equiv.apply_symm_apply]
      show _ = Equiv.prodCongr (appendEquiv R.letterDim l u) (Equiv.refl _) (appendEquiv R.letterDim (l ++ u) r
        (cast (congrArg (WordIdx R.letterDim) (List.append_assoc l u r).symm)
          ((appendEquiv R.letterDim l (u ++ r)).symm (x₁, (appendEquiv R.letterDim u r).symm (y₁, z₁)))))
      rw [h]
      simp
    rw [h', cast_cast, cast_eq]
  rw [castM_apply, hidx, hidx]
  simp only [sandwich, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.apply_symm_apply, loopMap_apply, extendRight, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  ring

/-- **The trace of an operator on the window against the bent operator** (Lemma 15.23: `tr_Y(M_z X) =
tr(t^* (1 ⊗ X ⊗ 1) t)`): `tr(X · Ccap sandwich_{l^v r^v}(G) Ccap^*) = tr(G · (1_l ⊗ X ⊗ 1_r))`, the reference of
`1_l ⊗ X ⊗ 1_r` passed across `l`. -/
theorem trace_mul_capsAround (hs : R.Snake) (hb : R.StandardBends) (l u r : List (Fin R.letters))
    (G : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix.trace (X * (R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) G *
        R.adj (R.capsAround l u r))) =
      Matrix.trace (G * castM (List.append_assoc l u r).symm (List.append_assoc l u r).symm
        (R.sandwich laws l r X)) := by
  classical
  set c := (wordPassage (R.refPassage laws) l).c
  set E := R.layerWordEquiv l u r
  have hcinv : ∀ p q, (wordPassage (R.refPassage laws) l).cinv p q = R.conj (c q p) := by
    intro p q
    rw [R.wordPassage_cinv_eq_adj laws l]
    rfl
  -- the left side as a sum over the coordinates of the layer
  have eL : Matrix.trace (X * (R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) G *
        R.adj (R.capsAround l u r))) =
      ∑ t, ∑ y, ∑ t', ∑ y', ∑ x, ∑ x', ∑ z, ∑ s, ∑ s', ∑ a,
        X (t, y) (t', y') * (c (a, t') (s, x) * G (s, E.symm ((x, y'), z)) (s', E.symm ((x', y), z)) *
          R.conj (c (a, t) (s', x'))) := by
    have hW := capsAround_sandwich_apply laws hs hb l u r G
    set W := R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) G * R.adj (R.capsAround l u r)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t' _ =>
      Finset.sum_congr rfl fun y' _ => ?_
    rw [hW]
    simp only [Finset.mul_sum]
    rfl
  -- the right side as a sum over the coordinates of the layer
  have eR : Matrix.trace (G * castM (List.append_assoc l u r).symm (List.append_assoc l u r).symm
        (R.sandwich laws l r X)) =
      ∑ s, ∑ x, ∑ y', ∑ z, ∑ s', ∑ x', ∑ y, ∑ z',
        G (s, E.symm ((x, y'), z)) (s', E.symm ((x', y), z')) *
          ∑ a, ∑ t, ∑ t', (wordPassage (R.refPassage laws) l).cinv (s', x') (a, t) * X (t, y) (t', y') *
            (if z' = z then 1 else 0) * c (a, t') (s, x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine (Fintype.sum_equiv E.symm _ _ (fun w => rfl)).symm.trans ?_
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z _ => ?_
    refine Finset.sum_congr rfl fun s' _ => ?_
    refine (Fintype.sum_equiv E.symm _ _ (fun w => rfl)).symm.trans ?_
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [castM_sandwich_apply]
  -- the identity on `r` contracts its two coordinates
  have eR' : (∑ s, ∑ x, ∑ y', ∑ z, ∑ s', ∑ x', ∑ y, ∑ z',
        G (s, E.symm ((x, y'), z)) (s', E.symm ((x', y), z')) *
          ∑ a, ∑ t, ∑ t', (wordPassage (R.refPassage laws) l).cinv (s', x') (a, t) * X (t, y) (t', y') *
            (if z' = z then 1 else 0) * c (a, t') (s, x)) =
      ∑ s, ∑ x, ∑ y', ∑ z, ∑ s', ∑ x', ∑ y, ∑ a, ∑ t, ∑ t',
        G (s, E.symm ((x, y'), z)) (s', E.symm ((x', y), z)) *
          (R.conj (c (a, t) (s', x')) * X (t, y) (t', y') * c (a, t') (s, x)) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y' _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun x' _ =>
        Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single z (fun z' _ hz' => by simp [hz']) (by simp)]
    simp only [↓reduceIte, mul_one, hcinv, Finset.mul_sum]
  rw [eL, eR, eR']
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.2.2.2.2.1, p.2.2.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.1,
        p.2.1, p.2.2.2.2.2.2.2.2.2, p.1, p.2.2.1),
      fun q => (q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2, q.2.2.1, q.2.1, q.2.2.2.2.2.1,
        q.2.2.2.1, q.1, q.2.2.2.2.1, q.2.2.2.2.2.2.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk]
  ring

/-- **The bent operator of a cap layer is the left closure of the right closure** (Lemma 15.23):
`Ccap · sandwich_{l^v r^v}(G) · Ccap^* = lTrC_l (tr_r G)` at the unit. -/
theorem capsAround_sandwich_atUnit (l u r : List (Fin R.letters)) (G : R.OMap ((l ++ u) ++ r) ((l ++ u) ++ r))
    (hG : R.OBimod laws G) :
    R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (atUnit (R.regAlgebra laws) G) *
        R.adj (R.capsAround l u r) =
      atUnit (R.regAlgebra laws) (lTrC laws l u (rTrace laws (l ++ u) r G)) := by
  have h : capsLeft laws l u * capsRight laws l u r *
        R.sandwich laws (R.revDual l) (R.revDual r) (atUnit (R.regAlgebra laws) G) *
        (R.adj (capsRight laws l u r) * R.adj (capsLeft laws l u)) =
      capsLeft laws l u * (capsRight laws l u r *
        R.sandwich laws (R.revDual l) (R.revDual r) (atUnit (R.regAlgebra laws) G) * R.adj (capsRight laws l u r)) *
        R.adj (capsLeft laws l u) := by
    simp only [Matrix.mul_assoc]
  rw [capsAround_eq laws, R.adj_mul, h, capsRight_conj laws l u r G hG, capsLeft_conj]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
