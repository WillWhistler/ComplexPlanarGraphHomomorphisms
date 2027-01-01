module

public import SymPlGH.Evaluation.Odd.Record.NeutralPassAt

/-!
# The receiver and corner rules of the neutral passage coefficients at a member

Lemma 15.24 (receiving projections are right-linear, so they commute through the extraction, and the passage
keeps the receiving corner; the letter is passed across the children in sequence; the passage coefficients).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.moveBlock_append`: the symmetry carrying `W` past `U U'` is the symmetry past `U` followed by the symmetry
  past `U'`; `PhaseComp.moveBlock_natural`: the symmetry is natural for the actual maps of the receiving word;
* `PhaseComp.renew_rows_eq_of_expand`: the rows of a passage at an outgoing coordinate are determined by any expansion
  over the unit-coordinate columns;
* `PhaseComp.passRows_receiver`: **the receiver rule**: the passage coefficients across `P b` are the passage
  coefficients across `P` followed by those across `b`;
* `PhaseComp.passRows_corner`: **the corner rule**: the passage coefficients keep the vectors fixed by the corner
  projection of an actual state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx SiteIdx siteParity sgn)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The symmetry across a concatenation -/

/-- **The symmetry carrying `W` past `U U'`** is the symmetry past `U` followed by the symmetry past `U'`, by `ω` on
words of read pieces. -/
theorem moveBlock_append (W U U' : List (Fin V.pieces)) (hW : C.LiveWord W) (hU : C.LiveWord U)
    (hU' : C.LiveWord U') :
    NMor.moveBlock C W (U ++ U') = NMor.castTgt C (List.append_assoc U U' W).symm
      (((NMor.id C U).tensor (NMor.moveBlock C W U')).comp
        (NMor.castTgt C (List.append_assoc U W U') (NMor.castSrc C (List.append_assoc W U U').symm
          ((NMor.moveBlock C W U).tensor (NMor.id C U'))))) := by
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨w, q⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W (U ++ U')).symm.surjective x
  obtain ⟨⟨u, u'⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U').symm.surjective q
  obtain ⟨⟨p, w₁⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (U ++ U') W).symm.surjective y
  obtain ⟨⟨u₁, u₁'⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U').symm.surjective p
  have hG : ∀ (v₁ : WordSiteIdx (pieceSites V.spin V.parity) U)
      (m : WordSiteIdx (pieceSites V.spin V.parity) (W ++ U')),
      ((NMor.id C U).tensor (NMor.moveBlock C W U')).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U (U' ++ W)).symm
            (u₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U' W).symm (u₁', w₁)))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U (W ++ U')).symm (v₁, m)) =
        (if u₁ = v₁ then 1 else 0) *
          (NMor.moveBlock C W U').ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U' W).symm (u₁', w₁)) m := by
    intro v₁ m
    rw [NMor.ω_tensor, NMor.ω_id U hU]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      Matrix.one_apply]
  have hM : ∀ (w₂ : WordSiteIdx (pieceSites V.spin V.parity) W) (v' : WordSiteIdx (pieceSites V.spin V.parity) U'),
      (NMor.moveBlock C W U').ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U' W).symm (u₁', w₁))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U').symm (w₂, v')) =
        if u₁' = v' ∧ w₁ = w₂ then sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₂ *
          Overlap.wordParity (pieceSites V.spin V.parity) v') else 0 := by
    intro w₂ v'
    rw [NMor.ω_moveBlock W hW U' hU']
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have hH : ∀ (v₁ : WordSiteIdx (pieceSites V.spin V.parity) U) (w₂ : WordSiteIdx (pieceSites V.spin V.parity) W)
      (v' : WordSiteIdx (pieceSites V.spin V.parity) U'),
      (NMor.castTgt C (List.append_assoc U W U') (NMor.castSrc C (List.append_assoc W U U').symm
          ((NMor.moveBlock C W U).tensor (NMor.id C U')))).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U (W ++ U')).symm
            (v₁, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U').symm (w₂, v')))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W (U ++ U')).symm
            (w, (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U').symm (u, u'))) =
        (if v₁ = u ∧ w₂ = w then sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w *
          Overlap.wordParity (pieceSites V.spin V.parity) u) else 0) * (if v' = u' then 1 else 0) := by
    intro v₁ w₂ v'
    rw [NMor.ω_castTgt, Matrix.submatrix_apply, _root_.id, cast_site_assoc, NMor.ω_castSrc, Matrix.submatrix_apply,
      _root_.id, cast_site_assoc, NMor.ω_tensor, NMor.ω_id U' hU']
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      Matrix.one_apply]
    rw [NMor.ω_moveBlock W hW U hU]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [NMor.ω_moveBlock W hW (U ++ U') (LiveWord.append hU hU') w, NMor.ω_castTgt, Matrix.submatrix_apply,
    _root_.id, cast_site_assoc_symm, NMor.ω_comp, Matrix.mul_apply, sum_site_append]
  rw [Finset.sum_eq_single u₁ (fun v₁ _ hv => Finset.sum_eq_zero fun m _ => by
      rw [hG v₁ m, ite_eq_right (fun h => hv h.symm), zero_mul, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [sum_site_append, Finset.sum_eq_single w₁ (fun w₂ _ hw => Finset.sum_eq_zero fun v' _ => by
      rw [hG u₁ _, ite_eq_left rfl, one_mul, hM w₂ v', ite_eq_right (fun h => hw h.2.symm), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single u₁' (fun v' _ hv => by
      rw [hG u₁ _, ite_eq_left rfl, one_mul, hM w₁ v', ite_eq_right (fun h => hv h.1.symm), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [hG u₁ _, ite_eq_left rfl, one_mul, hM w₁ u₁', ite_eq_left (show u₁' = u₁' ∧ w₁ = w₁ from ⟨rfl, rfl⟩),
    hH u₁ w₁ u₁']
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [SymPlGH.Evaluation.Odd.Record.wordParity_append (S := pieceSites V.spin V.parity) U U',
    Equiv.apply_symm_apply]
  by_cases h : (u₁ = u ∧ u₁' = u') ∧ w₁ = w
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rw [ite_eq_left (show (u₁ = u₁ ∧ u₁' = u₁') ∧ w₁ = w₁ from ⟨⟨rfl, rfl⟩, rfl⟩),
      ite_eq_left (show u₁ = u₁ ∧ w₁ = w₁ from ⟨rfl, rfl⟩), ite_eq_left (show u₁' = u₁' from rfl), mul_one,
      mul_add, sgn_add]
    ring
  · rw [ite_eq_right h]
    by_cases h1 : u₁ = u ∧ w₁ = w
    · have h2 : ¬ u₁' = u' := fun h2 => h ⟨⟨h1.1, h2⟩, h1.2⟩
      rw [ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul, mul_zero]

/-! ## Uniqueness of the expansion over the unit-coordinate columns -/

/-- The value of a sum of chain composites with extended unit vectors, at the slice `t₀`, is the
value of the `t₀`-th term. -/
theorem slice_value_sum_chainComp_unitVec {w₁ w₂ : List (Fin R.letters)}
    (Y : WordIdx R.letterDim w₂ → Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (t₀ : WordIdx R.letterDim w₂) :
    RightLinVec.slice t₀ (RightLinVec.value (∑ t, R.chainComp (Y t)
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₂) (RightLinVec.unitVec t)))) =
      RightLinVec.value (Y t₀) := by
  funext p
  simp only [RightLinVec.slice, RightLinVec.value_sum, Finset.sum_apply, RightLinVec.value_chainComp_unitVec,
    Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single t₀ (fun t _ ht => by rw [ite_eq_right (fun h => ht h.symm), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]

/-- **The expansion over the unit-coordinate columns is unique** on right-linear coefficients. -/
theorem eq_of_expand_unitVec {w₁ w₂ : List (Fin R.letters)}
    (Y Y' : WordIdx R.letterDim w₂ → Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (hY : ∀ t, R.RightLinVec laws (Y t)) (hY' : ∀ t, R.RightLinVec laws (Y' t))
    (h : ∑ t, R.chainComp (Y t) (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₂)
        (RightLinVec.unitVec t)) =
      ∑ t, R.chainComp (Y' t) (RightLinVec.extend laws (wordPassage (R.refPassage laws) w₂)
        (RightLinVec.unitVec t)))
    (t₀ : WordIdx R.letterDim w₂) : Y t₀ = Y' t₀ := by
  rw [RightLinVec.rightLin_eq_extend laws _ (Y t₀) (hY t₀), RightLinVec.rightLin_eq_extend laws _ (Y' t₀) (hY' t₀),
    ← slice_value_sum_chainComp_unitVec (laws := laws) Y t₀, ← slice_value_sum_chainComp_unitVec (laws := laws) Y' t₀,
    h]

/-- **The rows of a passage at an outgoing coordinate are determined by any expansion** of the passage of a right-linear
column over the unit-coordinate columns with right-linear coefficients. -/
theorem renew_rows_eq_of_expand {T H : List (Fin R.letters)} {V : R.OMap T (T ++ H)} (hVl : R.LeftLinear V)
    (hV : R.OLin laws V) {X : Matrix (R.Reg × WordIdx R.letterDim T) (R.Reg × Unit) L.K}
    (hX : R.RightLinVec laws X) (F : WordIdx R.letterDim H → R.OMap [] T) (hFl : ∀ t, R.LeftLinear (F t))
    (hFr : ∀ t, R.OLin laws (F t))
    (h : ocomp laws V (leftExtend (R.regAlgebra laws) X : R.OMap [] T) =
      ∑ t, otensor laws (F t) (leftExtend (R.regAlgebra laws)
        (RightLinVec.extend laws (wordPassage (R.refPassage laws) H) (RightLinVec.unitVec t)) : R.OMap [] H))
    (t₀ : WordIdx R.letterDim H) :
    renew laws T ((atUnit (R.regAlgebra laws) V).submatrix
      (fun q => (q.1, (appendEquiv R.letterDim T H).symm (q.2, t₀))) id * X) = atUnit (R.regAlgebra laws) (F t₀) := by
  rw [ocomp_leftExtend_expand hVl hV hX] at h
  have h' := congrArg (atUnit (R.regAlgebra laws)) h
  rw [atUnit_sum, atUnit_sum] at h'
  simp only [atUnit_otensor_cols _ _ (R.leftLinear_leftExtend laws _) (R.leftLinear_leftExtend laws _),
    atUnit_otensor_cols _ _ (hFl _) (R.leftLinear_leftExtend laws _), atUnit_leftExtend] at h'
  exact eq_of_expand_unitVec _ _ (fun t => rightLinVec_renew laws _ _) (fun t => hFr t) h' t₀

/-- Left linear maps are closed under finite sums. -/
theorem leftLinear_finset_sum {u v : List (Fin R.letters)} {ι : Type} (s : Finset ι) (f : ι → R.OMap u v)
    (h : ∀ i, R.LeftLinear (f i)) : R.LeftLinear (∑ i ∈ s, f i) := by
  intro x
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i x

/-- Opened linear maps are closed under finite sums. -/
theorem olin_finset_sum {u v : List (Fin R.letters)} {ι : Type} (s : Finset ι) (f : ι → R.OMap u v)
    (h : ∀ i, R.OLin laws (f i)) : R.OLin laws (∑ i ∈ s, f i) := by
  unfold OLin
  rw [atUnit_sum]
  intro z
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i z

/-! ## The receiver rule -/

/-- Reassociation of the neutral words of `[a] ++ (P ++ [b])`. -/
theorem nw_rec_src (a : Fin V.pieces) (P : List (Fin V.pieces)) (b : Fin V.pieces) :
    A.nw [a] ++ A.nw (P ++ [b]) = (A.nw [a] ++ A.nw P) ++ A.nw [b] := by
  rw [A.nw_append, List.append_assoc]

/-- Reassociation of the neutral words of `(P ++ [b]) ++ [a]`. -/
theorem nw_rec_tgt (a : Fin V.pieces) (P : List (Fin V.pieces)) (b : Fin V.pieces) :
    A.nw (P ++ [b]) ++ A.nw [a] = A.nw P ++ (A.nw [b] ++ A.nw [a]) := by
  rw [A.nw_append, List.append_assoc]

/-- **The symmetry carrying a letter past `P b` on split words**: past `P`, then past `b`. -/
theorem splitSymm_append (a : Fin V.pieces) (P : List (Fin V.pieces)) (b : Fin V.pieces) (ha : C.LiveWord [a])
    (hP : C.LiveWord P) (hb : C.LiveWord [b]) :
    ocast R (nw_rec_src a P b) (nw_rec_tgt a P b) (splitSymm C [a] (P ++ [b])) =
      ocomp laws (otensor laws (NMor.id C P).1 (splitSymm C [a] [b]))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (splitSymm C [a] P) (NMor.id C [b]).1)) := by
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans ?_)
  rw [moveBlock_append [a] P [b] ha hP hb]
  refine (NMor.heq_castTgt _ _).trans ?_
  refine heq_ocomp (by simp only [A.nw_append, List.append_assoc]) (by simp only [A.nw_append])
    (by simp only [A.nw_append]) ?_ ?_
  · refine (heq_ocast _ _ _).trans ?_
    exact heq_otensor rfl rfl (A.nw_append [a] [b]) (A.nw_append [b] [a]) HEq.rfl (heq_ocast _ _ _).symm
  · refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine (NMor.heq_castTgt _ _).trans ((NMor.heq_castSrc _ _).trans ?_)
    refine (heq_ocast _ _ _).trans ?_
    exact heq_otensor (A.nw_append [a] P) (A.nw_append P [a]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- The tensor product of a letter element with a tensor of two columns, regrouped. -/
theorem ocast_otensor_regroup3 {a b c d : List (Fin R.letters)} (F₁ : R.OMap [] a) (F₂ : R.OMap [] b)
    (F₃ : R.OMap [] c) (hbc : b ++ c = d) (h : a ++ d = (a ++ b) ++ c) :
    ocast R rfl h (otensor laws F₁ (ocast R rfl hbc (otensor laws F₂ F₃))) =
      otensor laws (otensor laws F₁ F₂) F₃ := by
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_otensor_assoc F₁ F₂ F₃).symm)
  exact heq_otensor rfl rfl rfl hbc.symm HEq.rfl (heq_ocast _ _ _)

/-- **The passage across `P b` of a chain composite** (on split words): the passage across `P`, then the symmetry of
the letter past `b`. -/
theorem nPass_append_col (hA : A.Laws) {P : List (Fin V.pieces)} {a b : Fin V.pieces} (ha : C.LiveWord [a])
    (hPb : C.LiveWord (P ++ [b])) (x : A.St [a])
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K} (hX₁ : R.RightLinVec laws X₁)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K) (hx : A.IsOE [a] x) :
    ocomp laws (nPass C (P ++ [b]) a x) (ocast R rfl (A.nw_append P [b]).symm
        (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P))
          (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])))) =
      ocast R rfl (nw_rec_tgt a P b).symm (ocomp laws (otensor laws (NMor.id C P).1 (splitSymm C [a] [b]))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws
          (ocomp laws (nPass C P a x) (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P)))
          (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])))))) := by
  have hP : C.LiveWord P := LiveWord.left hPb
  have hb : C.LiveWord [b] := LiveWord.right hPb
  have hi := C.actual_bimodule _ (NMor.id C P).2
  have hib := C.actual_bimodule _ (NMor.id C [b]).2
  have hX₁' : R.OLin laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P)) := olin_leftExtend_state hX₁
  have hGl : R.LeftLinear (ocast R rfl (A.nw_append P [b]).symm
      (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P))
        (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])))) :=
    leftLinear_ocast _ _ (leftLinear_otensor laws _ _)
  have hσ : ∀ F : R.OMap [] (A.nw [a] ++ A.nw (P ++ [b])), ocomp laws (splitSymm C [a] (P ++ [b])) F =
      ocast R rfl (nw_rec_tgt a P b).symm (ocomp laws (ocast R (nw_rec_src a P b) (nw_rec_tgt a P b)
        (splitSymm C [a] (P ++ [b]))) (ocast R rfl (nw_rec_src a P b) F)) := by
    intro F
    rw [ocomp_ocast_src_tgt, ocast_ocast, ocast_self, ocast_ocast, ocast_self]
  have hU : ocomp laws (NMor.id C [b]).1 (ocomp laws (NMor.id C [b]).1
      (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b]))) =
      ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])) := by
    rw [ocomp_assoc, id_ocomp_actual hA (NMor.id C [b]).2]
  rw [nPass_eq, ← ocomp_assoc, ← otensor_ocomp_id_col (stCol x) _ hGl, id_append_ocomp_cols P [b] hPb _ _ hX₁', hσ,
    splitSymm_append a P b ha hP hb, ocast_otensor_regroup3 _ _ _ (A.nw_append P [b]).symm (nw_rec_src a P b),
    ← ocomp_assoc, ocomp_ocast_src_tgt, ocast_self, otensor_ocomp laws _ _ _ _
      (olin_otensor (olin_stCol hx) (olin_ocomp hi.2.2 hX₁')) hib.2.1, hU,
    otensor_ocomp_id_col (stCol x) _ (R.leftLinear_leftExtend laws X₁), ocomp_assoc, nPass_eq]

/-- **The passage output is fixed by the identity of the receiving word.** -/
theorem idP_ocomp_nPass (hA : A.Laws) (ν : List (Fin V.pieces)) (a : Fin V.pieces) (x : A.St [a]) :
    ocomp laws (otensor laws (NMor.id C ν).1 (oid laws (A.nw [a]))) (nPass C ν a x) = nPass C ν a x := by
  have e : ∀ {y : List (Fin R.letters)} (hs : A.nw ([a] ++ ν) = y),
      ocomp laws (otensor laws (NMor.id C ν).1 (oid laws (A.nw [a])))
        (ocast R hs (A.nw_append ν [a]) (NMor.moveBlock C [a] ν).1) =
      ocast R hs (A.nw_append ν [a]) (NMor.moveBlock C [a] ν).1 := by
    intro y hs
    subst hs
    exact id_otensor_oid_ocomp_actual hA (NMor.moveBlock C [a] ν).2
  rw [nPass_eq, ocomp_assoc]
  exact congrArg (fun F => ocomp laws F _) (e (A.nw_append [a] ν))

/-- The neutral passage of a state is left linear. -/
theorem leftLinear_nPass (ν : List (Fin V.pieces)) (a : Fin V.pieces) (x : A.St [a]) :
    R.LeftLinear (nPass C ν a x) :=
  R.leftLinear_compNode laws (obimod_splitSymm (C := C) [a] ν).1 _

/-- The neutral passage of an opened element is opened linear. -/
theorem olin_nPass (ν : List (Fin V.pieces)) (a : Fin V.pieces) {x : A.St [a]} (hx : A.IsOE [a] x) :
    R.OLin laws (nPass C ν a x) :=
  olin_ocomp (obimod_splitSymm (C := C) [a] ν).2.2
    (olin_otensor (olin_stCol hx) (C.actual_bimodule _ (NMor.id C ν).2).2.2)

/-- The expansion of a passage with the identity of the receiving word on its coefficients. -/
theorem nPass_expand_id (hA : A.Laws) (ν : List (Fin V.pieces)) (a : Fin V.pieces) {x : A.St [a]}
    (hx : A.IsOE [a] x) {X : Matrix (R.Reg × WordIdx R.letterDim (A.nw ν)) (R.Reg × Unit) L.K}
    (hX : R.RightLinVec laws X) :
    ocomp laws (nPass C ν a x) (leftExtend (R.regAlgebra laws) X : R.OMap [] (A.nw ν)) =
      ∑ t, otensor laws (ocomp laws (NMor.id C ν).1 (leftExtend (R.regAlgebra laws)
          (renew laws (A.nw ν) (passRows C ν a x t * X)) : R.OMap [] (A.nw ν)))
        (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a]))
          (RightLinVec.unitVec t)) : R.OMap [] (A.nw [a])) := by
  conv_lhs => rw [← idP_ocomp_nPass hA ν a x]
  rw [← ocomp_assoc, ocomp_leftExtend_expand (leftLinear_nPass ν a x) (olin_nPass ν a hx) hX, ocomp_sum_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [otensor_ocomp laws _ _ _ _ (olin_leftExtend_state (rightLinVec_renew laws _ _)) (obimod_oid laws _).2.1,
    ocomp_oid_left laws _ (R.leftLinear_leftExtend laws _)]
  rfl

/-- **The passage coefficients land in the range of the identity of the receiving word.** -/
theorem atUnit_id_passRows (hA : A.Laws) (ν : List (Fin V.pieces)) (a : Fin V.pieces) {x : A.St [a]}
    (hx : A.IsOE [a] x) {X : Matrix (R.Reg × WordIdx R.letterDim (A.nw ν)) (R.Reg × Unit) L.K}
    (hX : R.RightLinVec laws X) (t : WordIdx R.letterDim (A.nw [a])) :
    atUnit (R.regAlgebra laws) (ocomp laws (NMor.id C ν).1 (leftExtend (R.regAlgebra laws)
        (renew laws (A.nw ν) (passRows C ν a x t * X)) : R.OMap [] (A.nw ν))) =
      renew laws (A.nw ν) (passRows C ν a x t * X) := by
  have hi := C.actual_bimodule _ (NMor.id C ν).2
  exact (renew_rows_eq_of_expand (leftLinear_nPass ν a x) (olin_nPass ν a hx) hX _
    (fun _ => R.leftLinear_compNode laws hi.1 _)
    (fun _ => olin_ocomp hi.2.2 (olin_leftExtend_state (rightLinVec_renew laws _ _)))
    (nPass_expand_id hA ν a hx hX) t).symm

/-- **The passage of a frame across the letter on split words**: the symmetry past `b` after a unit-coordinate column
and an identity-fixed column is the passage of the frame. -/
theorem splitSymm_frame (hA : A.Laws) (a b : Fin V.pieces) (t : WordIdx R.letterDim (A.nw [a]))
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K) :
    ocomp laws (splitSymm C [a] [b]) (otensor laws (leftExtend (R.regAlgebra laws)
        (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a])) (RightLinVec.unitVec t)) :
          R.OMap [] (A.nw [a])) (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ :
            R.OMap [] (A.nw [b])))) =
      ocomp laws (nPass C [b] a (A.frameAt a t)) (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])) := by
  have hε : R.OLin laws (leftExtend (R.regAlgebra laws)
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a])) (RightLinVec.unitVec t)) :
        R.OMap [] (A.nw [a])) := olin_leftExtend_state (RightLinVec.rightLin_extend laws _ _)
  have hUl : R.LeftLinear (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b]))) :=
    R.leftLinear_compNode laws (C.actual_bimodule _ (NMor.id C [b]).2).1 _
  have e1 : otensor laws (ocomp laws (A.projWord [a]) (leftExtend (R.regAlgebra laws)
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a])) (RightLinVec.unitVec t)) :
        R.OMap [] (A.nw [a]))) (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ :
          R.OMap [] (A.nw [b]))) =
      ocomp laws (otensor laws (A.projWord [a]) (oid laws (A.nw [b]))) (otensor laws (leftExtend (R.regAlgebra laws)
        (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a])) (RightLinVec.unitVec t)) :
          R.OMap [] (A.nw [a])) (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ :
            R.OMap [] (A.nw [b])))) := by
    rw [otensor_ocomp laws _ _ _ _ hε (obimod_oid laws _).2.1, ocomp_oid_left laws _ hUl]
  have hab : ocomp laws (splitSymm C [a] [b]) (otensor laws (A.projWord [a]) (oid laws (A.nw [b]))) =
      splitSymm C [a] [b] :=
    actual_ocomp_projWord_otensor_oid hA (NMor.moveBlock C [a] [b]).2 (A.nw_append [b] [a])
  rw [← hab, ← ocomp_assoc, ← e1, ← stCol_frameAt, otensor_ocomp_id_col _ _ (R.leftLinear_leftExtend laws X₂),
    ocomp_assoc, nPass_eq]

/-- Transporting `(F₁ ⊗ F₂) ⊗ F₃` along associativity gives `F₁ ⊗ (F₂ ⊗ F₃)`. -/
theorem ocast_otensor_assoc_cols {a b c : List (Fin R.letters)} (F₁ : R.OMap [] a) (F₂ : R.OMap [] b)
    (F₃ : R.OMap [] c) (h : (a ++ b) ++ c = a ++ (b ++ c)) :
    ocast R rfl h (otensor laws (otensor laws F₁ F₂) F₃) = otensor laws F₁ (otensor laws F₂ F₃) := by
  apply eq_of_heq
  exact (heq_ocast _ _ _).trans (heq_otensor_assoc F₁ F₂ F₃)

/-- Transporting `F₁ ⊗ (F₂ ⊗ F₃)` along a regrouping gives the transported `F₁ ⊗ F₂` tensored with
`F₃`. -/
theorem ocast_otensor_regroup4 {a b c d : List (Fin R.letters)} (F₁ : R.OMap [] a) (F₂ : R.OMap [] b)
    (F₃ : R.OMap [] c) (h₁₂ : a ++ b = d) (h : a ++ (b ++ c) = d ++ c) :
    ocast R rfl h (otensor laws F₁ (otensor laws F₂ F₃)) = otensor laws (ocast R rfl h₁₂ (otensor laws F₁ F₂)) F₃ := by
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans (HEq.trans (heq_otensor_assoc F₁ F₂ F₃).symm ?_)
  exact heq_otensor rfl h₁₂ rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- The passage coefficients are fixed by the identity of the receiving word, on columns. -/
theorem id_ocomp_passRows_col (hA : A.Laws) (ν : List (Fin V.pieces)) (a : Fin V.pieces) {x : A.St [a]}
    (hx : A.IsOE [a] x) {X : Matrix (R.Reg × WordIdx R.letterDim (A.nw ν)) (R.Reg × Unit) L.K}
    (hX : R.RightLinVec laws X) (t : WordIdx R.letterDim (A.nw [a])) :
    ocomp laws (NMor.id C ν).1 (leftExtend (R.regAlgebra laws) (renew laws (A.nw ν) (passRows C ν a x t * X)) :
      R.OMap [] (A.nw ν)) =
      (leftExtend (R.regAlgebra laws) (renew laws (A.nw ν) (passRows C ν a x t * X)) : R.OMap [] (A.nw ν)) := by
  have hL : R.LeftLinear (ocomp laws (NMor.id C ν).1 (leftExtend (R.regAlgebra laws)
      (renew laws (A.nw ν) (passRows C ν a x t * X)) : R.OMap [] (A.nw ν))) :=
    R.leftLinear_compNode laws (C.actual_bimodule _ (NMor.id C ν).2).1 _
  rw [R.eq_leftExtend_atUnit laws hL, atUnit_id_passRows hA ν a hx hX t]

/-- **The receiver rule of the passage coefficients** (Lemma 15.24: the letter is passed across the children in
sequence): on a word `P b` of read pieces, the passage coefficients of an open-end element `x` of a read letter `a`
across `P b` at the outgoing coordinate `t₂` are, on a chain composite, the passage coefficients across `P` at `t₁`
followed by the passage coefficients of the frame `t₁` across `b` at `t₂`, summed over `t₁`. -/
theorem passRows_receiver (hA : A.Laws) {P : List (Fin V.pieces)} {a b : Fin V.pieces} (ha : C.LiveWord [a])
    (hPb : C.LiveWord (P ++ [b])) {x : A.St [a]} (hx : A.IsOE [a] x)
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K} (hX₁ : R.RightLinVec laws X₁)
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K} (hX₂ : R.RightLinVec laws X₂)
    (t₂ : WordIdx R.letterDim (A.nw [a])) :
    renew laws (A.nw (P ++ [b])) (passRows C (P ++ [b]) a x t₂ * nChain A P [b] X₁ X₂) =
      ∑ t₁, nChain A P [b] (renew laws (A.nw P) (passRows C P a x t₁ * X₁))
        (renew laws (A.nw [b]) (passRows C [b] a (A.frameAt a t₁) t₂ * X₂)) := by
  have hb : C.LiveWord [b] := LiveWord.right hPb
  have hσ := obimod_splitSymm (C := C) [a] [b]
  have hGl : R.LeftLinear (ocast R rfl (A.nw_append P [b]).symm
      (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P))
        (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])))) :=
    leftLinear_ocast _ _ (leftLinear_otensor laws _ _)
  have hXc : R.RightLinVec laws (nChain A P [b] X₁ X₂) := by
    rw [nChain_eq_atUnit]
    exact olin_ocast _ _ (olin_otensor (olin_leftExtend_state hX₁) (olin_leftExtend_state hX₂))
  have hG : (leftExtend (R.regAlgebra laws) (nChain A P [b] X₁ X₂) : R.OMap [] (A.nw (P ++ [b]))) =
      ocast R rfl (A.nw_append P [b]).symm (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw P))
        (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b]))) := by
    rw [nChain_eq_atUnit, ← R.eq_leftExtend_atUnit laws hGl]
  have hterm : ∀ t₁, ocast R rfl (nw_rec_tgt a P b).symm
      (ocomp laws (otensor laws (NMor.id C P).1 (splitSymm C [a] [b])) (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (otensor laws (leftExtend (R.regAlgebra laws)
            (renew laws (A.nw P) (passRows C P a x t₁ * X₁)) : R.OMap [] (A.nw P))
          (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a]))
            (RightLinVec.unitVec t₁)) : R.OMap [] (A.nw [a])))
          (ocomp laws (NMor.id C [b]).1 (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw [b])))))) =
      ∑ t₂, otensor laws (ocast R rfl (A.nw_append P [b]).symm (otensor laws
          (leftExtend (R.regAlgebra laws) (renew laws (A.nw P) (passRows C P a x t₁ * X₁)) : R.OMap [] (A.nw P))
          (leftExtend (R.regAlgebra laws) (renew laws (A.nw [b]) (passRows C [b] a (A.frameAt a t₁) t₂ * X₂)) :
            R.OMap [] (A.nw [b]))))
        (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a]))
          (RightLinVec.unitVec t₂)) : R.OMap [] (A.nw [a])) := by
    intro t₁
    rw [ocast_otensor_assoc_cols, otensor_ocomp laws _ _ _ _ (olin_leftExtend_state (rightLinVec_renew laws _ _))
      hσ.2.1, id_ocomp_passRows_col hA P a hx hX₁ t₁, splitSymm_frame hA a b t₁ X₂,
      ocomp_leftExtend_expand (leftLinear_nPass [b] a _) (olin_nPass [b] a (PhaseAction.isOE_frameAt hA a t₁)) hX₂,
      otensor_sum_right, ocast_sum]
    exact Finset.sum_congr rfl fun t₂ _ => ocast_otensor_regroup4 _ _ _ _ _
  have hexp : ocomp laws (nPass C (P ++ [b]) a x) (leftExtend (R.regAlgebra laws) (nChain A P [b] X₁ X₂) :
      R.OMap [] (A.nw (P ++ [b]))) =
      ∑ t₂, otensor laws (∑ t₁, ocast R rfl (A.nw_append P [b]).symm (otensor laws
          (leftExtend (R.regAlgebra laws) (renew laws (A.nw P) (passRows C P a x t₁ * X₁)) : R.OMap [] (A.nw P))
          (leftExtend (R.regAlgebra laws) (renew laws (A.nw [b]) (passRows C [b] a (A.frameAt a t₁) t₂ * X₂)) :
            R.OMap [] (A.nw [b]))))
        (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a]))
          (RightLinVec.unitVec t₂)) : R.OMap [] (A.nw [a])) := by
    rw [hG, nPass_append_col hA ha hPb x hX₁ X₂ hx, ocomp_leftExtend_expand (leftLinear_nPass P a x)
      (olin_nPass P a hx) hX₁, otensor_sum_left, ocast_sum, ocomp_sum_right, ocast_sum]
    refine (Finset.sum_congr rfl fun t₁ _ => hterm t₁).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t₂ _ => (otensor_sum_left _ _ _).symm
  have key := renew_rows_eq_of_expand (leftLinear_nPass (P ++ [b]) a x) (olin_nPass (P ++ [b]) a hx) hXc _
    (fun t₂ => leftLinear_finset_sum _ _ fun _ => leftLinear_ocast _ _ (leftLinear_otensor laws _ _))
    (fun t₂ => olin_finset_sum _ _ fun _ => olin_ocast _ _ (olin_otensor
      (olin_leftExtend_state (rightLinVec_renew laws _ _)) (olin_leftExtend_state (rightLinVec_renew laws _ _))))
    hexp t₂
  refine key.trans ?_
  rw [atUnit_sum]
  exact Finset.sum_congr rfl fun t₁ _ => (nChain_eq_atUnit _ _ _ _).symm

/-! ## Cuts, unread letters and the letter families -/

/-- The unit reading of the identity is the identity. -/
theorem atUnit_oid' (u : List (Fin R.letters)) : atUnit (R.regAlgebra laws) (oid laws u) = 1 :=
  SymPlGH.Evaluation.Odd.Record.RecordDatum.atUnit_oid_one ..

/-- **The passage absorbs the cut of its input by the member.** -/
theorem nPass_ocomp_cut (ν : List (Fin V.pieces)) (a : Fin V.pieces) (x : A.St [a]) :
    ocomp laws (nPass C ν a x) (ocut R C.comp (oid laws (A.nw ν))) = nPass C ν a x := by
  have hi := C.actual_bimodule _ (NMor.id C ν).2
  have hcut : ocomp laws (NMor.id C ν).1 (ocut R C.comp (oid laws (A.nw ν))) = (NMor.id C ν).1 := by
    rw [ocomp_ocut_right laws C.comp_central _ _ hi.1 hi.2.1, ocomp_oid_right]
    show ocut R C.comp (ocut R C.comp (A.projWord ν)) = ocut R C.comp (A.projWord ν)
    rw [ocut_ocut (laws := laws), C.comp_idem]
  have e := otensor_ocomp_id_col (C := C) (Q := [a]) (P := ν) (stCol x) (ocut R C.comp (oid laws (A.nw ν)))
    (leftLinear_ocut_central laws C.comp_central (leftLinear_oid laws _))
  rw [nPass_eq, ← ocomp_assoc, ← e, hcut]

/-- **The passage coefficients absorb the column cut by the member.** -/
theorem passRows_mul_colCut (ν : List (Fin V.pieces)) (a : Fin V.pieces) (x : A.St [a])
    (t : WordIdx R.letterDim (A.nw [a])) :
    passRows C ν a x t * PhaseWire.colCut R C.comp (A.nw ν) = passRows C ν a x t := by
  have h : atUnit (R.regAlgebra laws) (nPass C ν a x) * PhaseWire.colCut R C.comp (A.nw ν) =
      atUnit (R.regAlgebra laws) (nPass C ν a x) := by
    have e : PhaseWire.colCut R C.comp (A.nw ν) = atUnit (R.regAlgebra laws) (ocut R C.comp (oid laws (A.nw ν))) := by
      rw [atUnit_ocut, atUnit_oid', Matrix.mul_one]
    rw [e, ← atUnit_ocomp', nPass_ocomp_cut]
  unfold passRows
  rw [RightLinVec.submatrix_mul_row, h]

/-- The neutral passage coefficient absorbs the column cut of the composite on the right. -/
theorem nPi_mul_colCut {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (ν : List (Fin V.pieces)) (a : Fin V.pieces)
    (k g : Fin d) : nPi C xs ν a k g * PhaseWire.colCut R C.comp (A.nw ν) = nPi C xs ν a k g := by
  unfold nPi
  cases frameIdx A d a k with
  | none => exact Matrix.zero_mul _
  | some t => exact passRows_mul_colCut ν a (xs a g) t

/-- **An actual map from a word beginning with a piece not read at the member is zero.** -/
theorem actual_eq_zero_of_dead_src (hA : A.Laws) {W Y : List (Fin V.pieces)} {a : Fin V.pieces}
    (f : R.OMap (A.nw (a :: W)) (A.nw Y)) (hf : f ∈ C.actual (a :: W) Y) (ha : ¬ C.Live a) : f = 0 := by
  have h1 : ocut R C.comp (A.projWord (a :: W)) = 0 := by
    have e := hA.projWord_append [a] W
    rw [show A.projWord (a :: W) = A.projWord ([a] ++ W) from rfl, e, ocut_ocast,
      ← otensor_ocut_left laws C.comp_central, C.dead_zero a ha, otensor_zero_left, ocast_zero]
  calc f = ocomp laws f (NMor.id C (a :: W)).1 := (ocomp_id_of_actual hA hf).symm
    _ = 0 := by
      show ocomp laws f (ocut R C.comp (A.projWord (a :: W))) = 0
      rw [h1, ocomp_zero_right]

/-- **The passage coefficients of a letter not read at the member vanish.** -/
theorem passRows_dead (hA : A.Laws) (ν : List (Fin V.pieces)) {a : Fin V.pieces} (ha : ¬ C.Live a) (x : A.St [a])
    (t : WordIdx R.letterDim (A.nw [a])) : passRows C ν a x t = 0 := by
  have h0 : (NMor.moveBlock C [a] ν).1 = 0 := actual_eq_zero_of_dead_src hA _ (NMor.moveBlock C [a] ν).2 ha
  have hz : nPass C ν a x = 0 := by
    rw [nPass_eq, splitSymm, h0, ocast_zero, PhaseWire.ocomp_zero_left']
  unfold passRows
  rw [hz]
  ext p q
  simp [atUnit]

/-- The neutral chain with zero on the right is zero. -/
theorem nChain_zero_right (P Q : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K) :
    nChain A P Q X₁ (0 : Matrix (R.Reg × WordIdx R.letterDim (A.nw Q)) (R.Reg × Unit) L.K) = 0 := by
  show ((R.chainComp X₁ (0 : Matrix (R.Reg × WordIdx R.letterDim (A.nw Q)) (R.Reg × Unit) L.K)).submatrix _ id) = 0
  have h : R.chainComp X₁ (0 : Matrix (R.Reg × WordIdx R.letterDim (A.nw Q)) (R.Reg × Unit) L.K) = 0 := by
    ext p q
    simp [RecordDatum.chainComp]
  rw [h]
  rfl

/-- **The receiver rule over a letter family** (the field `receiver` of the element laws at the neutral
representation): on a word `P b` of read pieces, when the members of the family below the frame count are the frames
and the family is at least as large as the frame count of every letter, the passage coefficients across `P b` on a cut
chain composite split over the members of the family. -/
theorem nPi_receiver (hA : A.Laws) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → A.St [b])
    (hxs : ∀ b k t, frameIdx A d b k = some t → xs b k = A.frameAt b t) (hxs_oe : ∀ b g, A.IsOE [b] (xs b g))
    (hd : ∀ c, nwFrameCount A c ≤ d) {P : List (Fin V.pieces)} {b : Fin V.pieces} (hPb : C.LiveWord (P ++ [b]))
    (a' : Fin V.pieces) (k'' k₀ : Fin d)
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw P)) (R.Reg × Unit) L.K} (hX₁ : R.RightLinVec laws X₁)
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K} (hX₂ : R.RightLinVec laws X₂) :
    renew laws (A.nw (P ++ [b])) (nPi C xs (P ++ [b]) a' k'' k₀ *
        (PhaseWire.colCut R C.comp (A.nw (P ++ [b])) * nChain A P [b] X₁ X₂)) =
      ∑ k', nChain A P [b] (renew laws (A.nw P) (nPi C xs P a' k' k₀ * (PhaseWire.colCut R C.comp (A.nw P) * X₁)))
        (renew laws (A.nw [b]) (nPi C xs [b] a' k'' k' * (PhaseWire.colCut R C.comp (A.nw [b]) * X₂))) := by
  simp only [← Matrix.mul_assoc, nPi_mul_colCut]
  by_cases ha' : C.Live a'
  · have ha'w : C.LiveWord [a'] := fun p hp => by
      rw [List.mem_singleton] at hp
      exact hp ▸ ha'
    cases h'' : frameIdx A d a' k'' with
    | none =>
      have hl : nPi C xs (P ++ [b]) a' k'' k₀ = 0 := by simp only [nPi, h'']
      rw [hl, Matrix.zero_mul, renew_zero']
      refine (Finset.sum_eq_zero fun k' _ => ?_).symm
      have hr : nPi C xs [b] a' k'' k' = 0 := by simp only [nPi, h'']
      rw [hr, Matrix.zero_mul, renew_zero', nChain_zero_right]
    | some t₂ =>
      have hl : nPi C xs (P ++ [b]) a' k'' k₀ = passRows C (P ++ [b]) a' (xs a' k₀) t₂ := by simp only [nPi, h'']
      rw [hl, passRows_receiver hA ha'w hPb (hxs_oe a' k₀) hX₁ hX₂ t₂]
      symm
      refine sum_fin_eq_sum_frameIdx a' (hd a') _ _ (fun k' t₁ hk => ?_) (fun k' hk => ?_)
      · have h1 : nPi C xs P a' k' k₀ = passRows C P a' (xs a' k₀) t₁ := by simp only [nPi, hk]
        have h2 : nPi C xs [b] a' k'' k' = passRows C [b] a' (A.frameAt a' t₁) t₂ := by
          simp only [nPi, h'']
          rw [hxs a' k' t₁ hk]
        rw [h1, h2]
      · have h1 : nPi C xs P a' k' k₀ = 0 := by simp only [nPi, hk]
        rw [h1, Matrix.zero_mul, renew_zero', nChain_zero_left]
  · have hz : ∀ (ν : List (Fin V.pieces)) (k g : Fin d), nPi C xs ν a' k g = 0 := by
      intro ν k g
      unfold nPi
      cases frameIdx A d a' k with
      | none => rfl
      | some t => exact passRows_dead hA ν ha' _ t
    rw [hz, Matrix.zero_mul, renew_zero']
    refine (Finset.sum_eq_zero fun k' _ => ?_).symm
    rw [hz, Matrix.zero_mul, renew_zero', nChain_zero_left]

/-! ## The corner rule -/

/-- **The symmetry is natural for the actual maps of the receiving word**, by `ω` on words of read pieces (the actual
maps are even). -/
theorem moveBlock_natural (W U : List (Fin V.pieces)) (hW : C.LiveWord W) (hU : C.LiveWord U) (F : C.NMor U U) :
    (NMor.moveBlock C W U).comp ((NMor.id C W).tensor F) = (F.tensor (NMor.id C W)).comp (NMor.moveBlock C W U) := by
  refine NMor.ω_injective ?_
  ext y x
  obtain ⟨⟨w, u⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U).symm.surjective x
  obtain ⟨⟨u₁, w₁⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm.surjective y
  rw [NMor.ω_comp, NMor.ω_comp, Matrix.mul_apply, Matrix.mul_apply, sum_site_append, sum_site_append]
  have hL : ∀ (w₂ : WordSiteIdx (pieceSites V.spin V.parity) W) (u₂ : WordSiteIdx (pieceSites V.spin V.parity) U),
      (NMor.moveBlock C W U).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (u₁, w₁))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U).symm (w₂, u₂)) *
        ((NMor.id C W).tensor F).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U).symm (w₂, u₂))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U).symm (w, u)) =
        (if u₁ = u₂ ∧ w₁ = w₂ then sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₂ *
          Overlap.wordParity (pieceSites V.spin V.parity) u₂) else 0) * ((if w₂ = w then 1 else 0) * F.ω u₂ u) := by
    intro w₂ u₂
    rw [NMor.ω_moveBlock W hW U hU, NMor.ω_tensor, NMor.ω_id W hW]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have hR : ∀ (u₂ : WordSiteIdx (pieceSites V.spin V.parity) U) (w₂ : WordSiteIdx (pieceSites V.spin V.parity) W),
      (F.tensor (NMor.id C W)).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (u₁, w₁))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (u₂, w₂)) *
        (NMor.moveBlock C W U).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (u₂, w₂))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U).symm (w, u)) =
        (if u₂ = u ∧ w₂ = w then sgn ℂ
          (Overlap.wordParity (pieceSites V.spin V.parity) w * Overlap.wordParity (pieceSites V.spin V.parity) u)
          else 0) * (F.ω u₁ u₂ * (if w₁ = w₂ then 1 else 0)) := by
    intro u₂ w₂
    rw [NMor.ω_moveBlock W hW U hU, NMor.ω_tensor, NMor.ω_id W hW, mul_comm]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [Finset.sum_eq_single w₁ (fun w₂ _ hw => Finset.sum_eq_zero fun u₂ _ => by
      rw [hL w₂ u₂, ite_eq_right (fun h => hw h.2.symm), zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single u₁ (fun u₂ _ hu => by rw [hL w₁ u₂, ite_eq_right (fun h => hu h.1.symm), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single u (fun u₂ _ hu => Finset.sum_eq_zero fun w₂ _ => by
      rw [hR u₂ w₂, ite_eq_right (fun h => hu h.1), zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single w (fun w₂ _ hw => by rw [hR u w₂, ite_eq_right (fun h => hw h.2), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
    hL w₁ u₁, hR u w, ite_eq_left (show u₁ = u₁ ∧ w₁ = w₁ from ⟨rfl, rfl⟩),
    ite_eq_left (show u = u ∧ w = w from ⟨rfl, rfl⟩)]
  by_cases hw : w₁ = w
  · subst hw
    rw [ite_eq_left (show w₁ = w₁ from rfl), one_mul, mul_one]
    by_cases hF : F.ω u₁ u = 0
    · rw [hF, mul_zero, mul_zero]
    · rw [NMor.siteEven_ω F _ _ hF]
  · simp only [hw, ↓reduceIte, zero_mul, mul_zero]

/-- **An actual map absorbs the identity of the left factor of its source.** -/
theorem actual_ocomp_id_otensor_oid (hA : A.Laws) {M I Y : List (Fin V.pieces)}
    {f : R.OMap (A.nw (M ++ I)) (A.nw Y)} (hf : f ∈ C.actual (M ++ I) Y) {y : List (Fin R.letters)}
    (hy : A.nw Y = y) :
    ocomp laws (ocast R (A.nw_append M I) hy f) (otensor laws (NMor.id C M).1 (oid laws (A.nw I))) =
      ocast R (A.nw_append M I) hy f := by
  have hb := obimod_ocast (A.nw_append M I) hy (C.actual_bimodule _ hf)
  show ocomp laws (ocast R (A.nw_append M I) hy f) (otensor laws (ocut R C.comp (A.projWord M)) (oid laws (A.nw I))) = _
  rw [otensor_ocut_left laws C.comp_central, ocomp_ocut_right laws C.comp_central _ _ hb.1 hb.2.1,
    actual_ocomp_projWord_otensor_oid hA hf hy, ocut_ocast, C.actual_cut _ _ f hf]

/-- **An actual map lands in the range of the identity of the right factor of its target**, on words of read
pieces. -/
theorem oid_otensor_id_ocomp_actual (hA : A.Laws) {X I M : List (Fin V.pieces)} (hIM : C.LiveWord (I ++ M))
    {f : R.OMap (A.nw X) (A.nw (I ++ M))} (hf : f ∈ C.actual X (I ++ M)) {x : List (Fin R.letters)}
    (hx : A.nw X = x) :
    ocomp laws (otensor laws (oid laws (A.nw I)) (NMor.id C M).1) (ocast R hx (A.nw_append I M) f) =
      ocast R hx (A.nw_append I M) f := by
  have hi := C.actual_bimodule _ (NMor.id C I).2
  have hm := C.actual_bimodule _ (NMor.id C M).2
  have hidem : ocomp laws (NMor.id C M).1 (NMor.id C M).1 = (NMor.id C M).1 := id_ocomp_actual hA (NMor.id C M).2
  have e1 : ocast R hx (A.nw_append I M) f =
      ocomp laws (otensor laws (NMor.id C I).1 (NMor.id C M).1) (ocast R hx (A.nw_append I M) f) := by
    have h := id_ocomp_actual hA hf
    rw [← id_tensor_id_eq I M hIM] at h
    conv_lhs => rw [← h]
    show ocast R hx (A.nw_append I M) (ocomp laws (ocast R (A.nw_append I M).symm (A.nw_append I M).symm
      (otensor laws (NMor.id C I).1 (NMor.id C M).1)) f) = _
    subst hx
    rw [ocomp_ocast_src_tgt, ocast_ocast, ocast_self]
  rw [e1, ocomp_assoc, otensor_ocomp laws _ _ _ _ hi.2.2 hm.2.1, ocomp_oid_left laws _ hi.1, hidem]

/-- **The symmetry is natural for the actual maps of the receiving word**, on split words. -/
theorem splitSymm_natural (a : Fin V.pieces) (ν : List (Fin V.pieces)) (ha : C.LiveWord [a]) (hν : C.LiveWord ν)
    (F : C.NMor ν ν) :
    ocomp laws (splitSymm C [a] ν) (otensor laws (NMor.id C [a]).1 F.1) =
      ocomp laws (otensor laws F.1 (NMor.id C [a]).1) (splitSymm C [a] ν) := by
  have h := congrArg Subtype.val (moveBlock_natural (C := C) [a] ν ha hν F)
  apply eq_of_heq
  have hl : HEq (ocomp laws (splitSymm C [a] ν) (otensor laws (NMor.id C [a]).1 F.1))
      (ocomp laws (NMor.moveBlock C [a] ν).1 ((NMor.id C [a]).tensor F).1) :=
    heq_ocomp (A.nw_append [a] ν).symm (A.nw_append [a] ν).symm (A.nw_append ν [a]).symm (heq_ocast _ _ _)
      (heq_ocast _ _ _).symm
  have hr : HEq (ocomp laws (otensor laws F.1 (NMor.id C [a]).1) (splitSymm C [a] ν))
      (ocomp laws (F.tensor (NMor.id C [a])).1 (NMor.moveBlock C [a] ν).1) :=
    heq_ocomp (A.nw_append [a] ν).symm (A.nw_append ν [a]).symm (A.nw_append ν [a]).symm (heq_ocast _ _ _).symm
      (heq_ocast _ _ _)
  refine hl.trans (HEq.trans ?_ hr.symm)
  exact heq_of_eq h

/-- **The passage is natural for the actual maps of the receiving word**: `p ∘ F = (F ⊗ 1) ∘ p`, on words of read
pieces. -/
theorem nPass_ocomp_actual (hA : A.Laws) (ν : List (Fin V.pieces)) {a : Fin V.pieces} (ha : C.LiveWord [a])
    (hν : C.LiveWord ν) {x : A.St [a]} (hx : A.IsOE [a] x) (F : C.NMor ν ν) :
    ocomp laws (nPass C ν a x) F.1 = ocomp laws (otensor laws F.1 (oid laws (A.nw [a]))) (nPass C ν a x) := by
  have hF := C.actual_bimodule _ F.2
  have hia := C.actual_bimodule _ (NMor.id C [a]).2
  have e1 : ocomp laws (otensor laws (stCol x) (NMor.id C ν).1) F.1 =
      ocomp laws (otensor laws (oid laws (A.nw [a])) F.1) (otensor laws (stCol x) (NMor.id C ν).1) := by
    rw [← otensor_ocomp_id_col (stCol x) F.1 hF.1, id_ocomp_actual hA F.2,
      otensor_ocomp laws _ _ _ _ (olin_stCol hx) hF.2.1, ocomp_oid_left laws _ (leftLinear_stCol hx),
      ocomp_id_of_actual hA F.2]
  have e2 : ocomp laws (splitSymm C [a] ν) (otensor laws (oid laws (A.nw [a])) F.1) =
      ocomp laws (splitSymm C [a] ν) (otensor laws (NMor.id C [a]).1 F.1) := by
    have hab : ocomp laws (splitSymm C [a] ν) (otensor laws (NMor.id C [a]).1 (oid laws (A.nw ν))) =
        splitSymm C [a] ν :=
      actual_ocomp_id_otensor_oid hA (NMor.moveBlock C [a] ν).2 (A.nw_append ν [a])
    conv_lhs => rw [← hab]
    rw [← ocomp_assoc, otensor_ocomp laws _ _ _ _ (olin_oid _) (obimod_oid laws _).2.1, ocomp_oid_right,
      ocomp_oid_left laws _ hF.1]
  have e3 : ocomp laws (otensor laws F.1 (NMor.id C [a]).1) (splitSymm C [a] ν) =
      ocomp laws (otensor laws F.1 (oid laws (A.nw [a]))) (splitSymm C [a] ν) := by
    have hab : ocomp laws (otensor laws (oid laws (A.nw ν)) (NMor.id C [a]).1) (splitSymm C [a] ν) =
        splitSymm C [a] ν :=
      oid_otensor_id_ocomp_actual hA (LiveWord.append hν ha) (NMor.moveBlock C [a] ν).2 (A.nw_append [a] ν)
    have e : otensor laws F.1 (NMor.id C [a]).1 =
        ocomp laws (otensor laws F.1 (oid laws (A.nw [a]))) (otensor laws (oid laws (A.nw ν)) (NMor.id C [a]).1) := by
      rw [otensor_ocomp laws _ _ _ _ (olin_oid _) (obimod_oid laws _).2.1, ocomp_oid_right,
        ocomp_oid_left laws _ hia.1]
    rw [e, ← ocomp_assoc, hab]
  rw [nPass_eq, ← ocomp_assoc, e1, ocomp_assoc, e2, splitSymm_natural a ν ha hν F, e3, ← ocomp_assoc]

variable (C) in
/-- **The corner map of an actual state**: `y ↦ D y D`, the left multiplication by `D` after the right
multiplication by `D`, an actual map. -/
def corMor (U : List (Fin V.pieces)) (D : C.NMor [] U) : C.NMor U U :=
  (NMor.wordMul C U).comp (D.tensor (NMor.castSrc C (List.append_nil U).symm
    ((NMor.wordMul C U).comp ((NMor.id C U).tensor D))))

/-- **The corner projection by an actual state is the matrix of its corner map.** -/
theorem cor_eq_atUnit_corMor (hA : A.Laws) (U : List (Fin V.pieces)) (D : C.NMor [] U) :
    (neutralRep C).cor U D.1 = atUnit (R.regAlgebra laws) (corMor C U D).1 := by
  have h1 : (corMor C U D).1 = lmul C U D.1 (rmul C U D.1 (NMor.id C U).1) := by
    rw [rmul_id_eq_comp]
    rfl
  show nAct C U D.1 * nActR C U D.1 = _
  rw [h1, nAct_eq, nActR_eq, ← atUnit_ocomp', lmul_ocomp U D.1 _ _ (C.actual_bimodule _ (NMor.id C U).2).2.1
    (leftLinear_rmul U D.1 _), id_ocomp_rmul hA]

/-- **The corner rule of the passage coefficients**: on words of read pieces, the passage coefficients of an open-end
element keep the vectors fixed by the corner map of an actual state of the receiving word. -/
theorem passRows_corner (hA : A.Laws) (ν : List (Fin V.pieces)) {a : Fin V.pieces} (ha : C.LiveWord [a])
    (hν : C.LiveWord ν) {x : A.St [a]} (hx : A.IsOE [a] x) (F : C.NMor ν ν)
    {v : Matrix (R.Reg × WordIdx R.letterDim (A.nw ν)) (R.Reg × Unit) L.K} (hv : R.RightLinVec laws v)
    (hfix : atUnit (R.regAlgebra laws) F.1 * v = v) (t : WordIdx R.letterDim (A.nw [a])) :
    atUnit (R.regAlgebra laws) F.1 * renew laws (A.nw ν) (passRows C ν a x t * v) =
      renew laws (A.nw ν) (passRows C ν a x t * v) := by
  have hF := C.actual_bimodule _ F.2
  have hFv : ocomp laws F.1 (leftExtend (R.regAlgebra laws) v : R.OMap [] (A.nw ν)) =
      (leftExtend (R.regAlgebra laws) v : R.OMap [] (A.nw ν)) := by
    rw [ocomp_leftExtend_state F.1 hF.1 v, hfix]
  have hexp : ocomp laws (nPass C ν a x) (leftExtend (R.regAlgebra laws) v : R.OMap [] (A.nw ν)) =
      ∑ t, otensor laws (ocomp laws F.1 (leftExtend (R.regAlgebra laws)
          (renew laws (A.nw ν) (passRows C ν a x t * v)) : R.OMap [] (A.nw ν)))
        (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [a]))
          (RightLinVec.unitVec t)) : R.OMap [] (A.nw [a])) := by
    conv_lhs => rw [← hFv]
    rw [ocomp_assoc, nPass_ocomp_actual hA ν ha hν hx F, ← ocomp_assoc,
      ocomp_leftExtend_expand (leftLinear_nPass ν a x) (olin_nPass ν a hx) hv, ocomp_sum_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [otensor_ocomp laws _ _ _ _ (olin_leftExtend_state (rightLinVec_renew laws _ _)) (obimod_oid laws _).2.1,
      ocomp_oid_left laws _ (R.leftLinear_leftExtend laws _)]
    rfl
  have key := renew_rows_eq_of_expand (leftLinear_nPass ν a x) (olin_nPass ν a hx) hv _
    (fun _ => R.leftLinear_compNode laws hF.1 _)
    (fun _ => olin_ocomp hF.2.2 (olin_leftExtend_state (rightLinVec_renew laws _ _))) hexp t
  refine Eq.trans ?_ key.symm
  rw [atUnit_compNode, atUnit_leftExtend]

/-- **The corner rule over a letter family** (the field `corner` of the element laws at the neutral representation),
on a word of read pieces. -/
theorem nPi_corner (hA : A.Laws) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → A.St [b])
    (hxs_oe : ∀ b g, A.IsOE [b] (xs b g)) {ν : List (Fin V.pieces)} (hν : C.LiveWord ν) (D : C.NMor [] ν)
    (a' : Fin V.pieces) (k' k'' : Fin d) {v : Matrix (R.Reg × WordIdx R.letterDim (A.nw ν)) (R.Reg × Unit) L.K}
    (hv : R.RightLinVec laws v) (hfix : nAct C ν D.1 * nActR C ν D.1 * v = v) :
    nAct C ν D.1 * nActR C ν D.1 * renew laws (A.nw ν) (nPi C xs ν a' k' k'' * v) =
      renew laws (A.nw ν) (nPi C xs ν a' k' k'' * v) := by
  have hc : nAct C ν D.1 * nActR C ν D.1 = atUnit (R.regAlgebra laws) (corMor C ν D).1 :=
    cor_eq_atUnit_corMor hA ν D
  rw [hc] at hfix ⊢
  unfold nPi
  cases frameIdx A d a' k' with
  | none => rw [Matrix.zero_mul, renew_zero', Matrix.mul_zero]
  | some t =>
    by_cases ha' : C.Live a'
    · have ha'w : C.LiveWord [a'] := fun p hp => by
        rw [List.mem_singleton] at hp
        exact hp ▸ ha'
      exact passRows_corner hA ν ha'w hν (hxs_oe a' k'') (corMor C ν D) hv hfix t
    · dsimp only
      rw [passRows_dead hA ν ha' _ t, Matrix.zero_mul, renew_zero', Matrix.mul_zero]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
