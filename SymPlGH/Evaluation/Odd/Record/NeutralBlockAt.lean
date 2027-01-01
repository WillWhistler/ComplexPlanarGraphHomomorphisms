module

public import SymPlGH.Evaluation.Odd.Record.NeutralWordAt

/-!
# The unit passage and the product of a concatenation at a member

Lemma 15.24 (the product of neutral algebras by their supplied crossings in a fixed order convention; for
neutral left multiplication by a tensor, the tensor product algebra moves its unconsumed factors past the intervening
letters by the symmetry and multiplies at the designated positions; the unit passage of the moving input; the unit
used in the recursion).

At a member `C` of the phase calculation over an abstract action, by `ω` on words of read pieces:

* `PhaseComp.NMor.moveBlock_unit`: **the unit of a letter crosses a word**, `σ_{b,U} (u_b ⊗ 1_U) = 1_U ⊗ u_b`;
* `PhaseComp.NMor.wordMul_append`: **the product of the neutral algebra of a concatenation** is the product of the two
  neutral algebras after carrying the second copy of `U` left past the first copy of `W`:
  `m_{U W} = (m_U ⊗ m_W) ∘ (1_U ⊗ σ_{W,U} ⊗ 1_W)`.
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

/-- A map whose source word is rewritten has the value zero when the map has. -/
theorem NMor.castSrc_val_eq_zero {W W' X : List (Fin V.pieces)} (h : W = W') (f : C.NMor W' X) (hf : f.1 = 0) :
    (NMor.castSrc C h f).1 = 0 := by
  subst h
  exact hf

/-- **The unit of a letter crosses a word** (Lemma 15.24, the unit passage): `σ_{b,U} (u_b ⊗ 1_U) = 1_U ⊗ u_b`, on a
word of read pieces. -/
theorem NMor.moveBlock_unit (hA : A.Laws) (b : Fin V.pieces) (U : List (Fin V.pieces)) (hU : C.LiveWord U) :
    (NMor.moveBlock C [b] U).comp ((NMor.unit C b).tensor (NMor.id C U)) =
      NMor.castSrc C (List.append_nil U).symm ((NMor.id C U).tensor (NMor.unit C b)) := by
  by_cases hb : C.Live b
  · refine NMor.ω_injective ?_
    ext y x
    revert x
    intro (x : WordSiteIdx (pieceSites V.spin V.parity) U)
    obtain ⟨⟨y₁, ⟨y₂, ⟨⟩⟩⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U [b]).symm.surjective y
    have eL : ((NMor.moveBlock C [b] U).comp ((NMor.unit C b).tensor (NMor.id C U))).ω
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U [b]).symm (y₁, (y₂, ()))) x =
        ∑ m₁ : SiteIdx (pieceSites V.spin V.parity) b, ∑ m' : WordSiteIdx (pieceSites V.spin V.parity) U,
          (NMor.moveBlock C [b] U).ω ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U [b]).symm
              (y₁, (y₂, ())))
            ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) [b] U).symm ((m₁, ()), m')) *
          ((NMor.unit C b).tensor (NMor.id C U)).ω
            ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) [b] U).symm ((m₁, ()), m')) x := by
      rw [NMor.ω_comp, Matrix.mul_apply]
      exact Fintype.sum_prod_type _
    have eR : (NMor.castSrc C (List.append_nil U).symm ((NMor.id C U).tensor (NMor.unit C b))).ω
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U [b]).symm (y₁, (y₂, ()))) x =
        ((NMor.id C U).tensor (NMor.unit C b)).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U [b]).symm (y₁, (y₂, ())))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U []).symm (x, ())) := by
      rw [NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_site_append_nil_symm]
    have hx : ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) [] U) x).2 = x := rfl
    rw [eL, eR]
    simp only [NMor.ω_moveBlock [b] (liveWord_single hb) U hU, NMor.ω_tensor, NMor.ω_unit b hb, NMor.ω_id U hU]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
      Overlap.siteUnit, Matrix.of_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, hx]
    rw [Finset.sum_eq_single y₂]
    · rw [Finset.sum_eq_single x]
      · by_cases h₁ : y₁ = x
        · by_cases h₂ : y₂.1 = y₂.2
          · have e : siteParity (pieceSites V.spin V.parity) y₂ = 0 := by
              simp only [siteParity, h₂]
              exact (by decide : ∀ q : ZMod 2, q + q = 0) _
            simp [h₁, h₂, Overlap.wordParity, e, sgn]
          · simp [h₂]
        · simp [h₁]
      · intro m' _ hm
        simp [hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m₁ _ hm
      refine Finset.sum_eq_zero fun m' _ => ?_
      have : ¬ (y₁ = m' ∧ y₂ = m₁ ∧ True) := fun h => hm h.2.1.symm
      simp only [this, ite_false, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply Subtype.ext
    have hu : (NMor.unit C b).1 = 0 := actual_eq_zero_of_dead_head hA _ (NMor.unit C b).2 hb
    have e1 : ((NMor.moveBlock C [b] U).comp ((NMor.unit C b).tensor (NMor.id C U))).1 = 0 := by
      show ocomp laws (NMor.moveBlock C [b] U).1 (ocast R _ _ (otensor laws (NMor.unit C b).1 (NMor.id C U).1)) = 0
      rw [hu, otensor_zero_left, ocast_zero, ocomp_zero_right]
    have e2 : ((NMor.id C U).tensor (NMor.unit C b)).1 = 0 := by
      show ocast R _ _ (otensor laws (NMor.id C U).1 (NMor.unit C b).1) = 0
      rw [hu]
      have := otensor_smul_right (laws := laws) (0 : L.K) (NMor.id C U).1 (0 : R.OMap (A.nw []) (A.nw [b]))
      rw [zero_smul, zero_smul] at this
      rw [this, ocast_zero]
    rw [e1, NMor.castSrc_val_eq_zero _ _ e2]

/-! ## The product of the neutral algebra of a concatenation -/

/-- The source word of the product of a concatenation, regrouped around the crossing. -/
theorem concat_src_eq (U W : List (Fin V.pieces)) : (U ++ W) ++ (U ++ W) = U ++ ((W ++ U) ++ W) := by
  simp only [List.append_assoc]

/-- The middle word of the product of a concatenation, regrouped for the two products. -/
theorem concat_mid_eq (U W : List (Fin V.pieces)) : U ++ ((U ++ W) ++ W) = (U ++ U) ++ (W ++ W) := by
  simp only [List.append_assoc]

/-- A sum over the site indices of a concatenation `X ++ Y` splits into a double sum over the site
indices of `X` and of `Y`. -/
theorem sum_site_append (X Y : List (Fin V.pieces))
    (f : WordSiteIdx (pieceSites V.spin V.parity) (X ++ Y) → ℂ) :
    ∑ v, f v = ∑ x, ∑ y, f ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) X Y).symm (x, y)) := by
  rw [← (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) X Y).symm.sum_comp]
  exact Fintype.sum_prod_type _

/-- The regrouping of the source coordinates of the product of a concatenation. -/
theorem cast_concat_src (U W : List (Fin V.pieces))
    (h : WordSiteIdx (pieceSites V.spin V.parity) ((U ++ W) ++ (U ++ W)) =
      WordSiteIdx (pieceSites V.spin V.parity) (U ++ ((W ++ U) ++ W)))
    (w₁ w₃ : WordSiteIdx (pieceSites V.spin V.parity) U) (w₂ w₄ : WordSiteIdx (pieceSites V.spin V.parity) W) :
    cast h ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (U ++ W) (U ++ W)).symm
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (w₁, w₂),
          (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (w₃, w₄))) =
      (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U ((W ++ U) ++ W)).symm (w₁,
        (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (W ++ U) W).symm
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U).symm (w₂, w₃), w₄)) := by
  have ha : WordSiteIdx (pieceSites V.spin V.parity) ((U ++ W) ++ (U ++ W)) =
      WordSiteIdx (pieceSites V.spin V.parity) (U ++ (W ++ (U ++ W))) :=
    congrArg _ (List.append_assoc U W (U ++ W))
  have hb : WordSiteIdx (pieceSites V.spin V.parity) (U ++ (W ++ (U ++ W))) =
      WordSiteIdx (pieceSites V.spin V.parity) (U ++ ((W ++ U) ++ W)) :=
    congrArg _ (congrArg (U ++ ·) (List.append_assoc W U W).symm)
  rw [show cast h = cast hb ∘ cast ha from funext fun t => (cast_cast ha hb t).symm, Function.comp_apply,
    cast_site_assoc_symm (S := pieceSites V.spin V.parity) U W (U ++ W) ha,
    cast_site_append_right (S := pieceSites V.spin V.parity) (List.append_assoc W U W).symm hb,
    cast_site_assoc (S := pieceSites V.spin V.parity) W U W]

/-- The regrouping of the middle coordinates of the product of a concatenation. -/
theorem cast_concat_mid (U W : List (Fin V.pieces))
    (h : WordSiteIdx (pieceSites V.spin V.parity) (U ++ ((U ++ W) ++ W)) =
      WordSiteIdx (pieceSites V.spin V.parity) ((U ++ U) ++ (W ++ W)))
    (v₁ v₂ : WordSiteIdx (pieceSites V.spin V.parity) U) (v₃ v₄ : WordSiteIdx (pieceSites V.spin V.parity) W) :
    cast h ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U ((U ++ W) ++ W)).symm (v₁,
        (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (U ++ W) W).symm
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (v₂, v₃), v₄))) =
      (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (U ++ U) (W ++ W)).symm
        ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U U).symm (v₁, v₂),
          (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W W).symm (v₃, v₄)) := by
  have ha : WordSiteIdx (pieceSites V.spin V.parity) (U ++ ((U ++ W) ++ W)) =
      WordSiteIdx (pieceSites V.spin V.parity) (U ++ (U ++ (W ++ W))) :=
    congrArg _ (congrArg (U ++ ·) (List.append_assoc U W W))
  have hb : WordSiteIdx (pieceSites V.spin V.parity) (U ++ (U ++ (W ++ W))) =
      WordSiteIdx (pieceSites V.spin V.parity) ((U ++ U) ++ (W ++ W)) :=
    congrArg _ (List.append_assoc U U (W ++ W)).symm
  rw [show cast h = cast hb ∘ cast ha from funext fun t => (cast_cast ha hb t).symm, Function.comp_apply,
    cast_site_append_right (S := pieceSites V.spin V.parity) (List.append_assoc U W W) ha,
    cast_site_assoc_symm (S := pieceSites V.spin V.parity) U W W,
    cast_site_assoc (S := pieceSites V.spin V.parity) U U (W ++ W)]

/-- **The product of the neutral algebra of a concatenation** (Lemma 15.24): `m_{U W}` is the product of
the two neutral algebras after carrying the second copy of `U` left past the first copy of `W`,
`m_{U W} = (m_U ⊗ m_W) ∘ (1_U ⊗ σ_{W,U} ⊗ 1_W)`, by `ω` on a word of read pieces; on a word with a piece not read at
the member both sides vanish. -/
theorem NMor.wordMul_append (hA : A.Laws) (U W : List (Fin V.pieces)) :
    NMor.wordMul C (U ++ W) =
      NMor.castSrc C (concat_src_eq U W)
        ((NMor.castSrc C (concat_mid_eq U W) ((NMor.wordMul C U).tensor (NMor.wordMul C W))).comp
          ((NMor.id C U).tensor ((NMor.moveBlock C W U).tensor (NMor.id C W)))) := by
  by_cases hUW : C.LiveWord (U ++ W)
  · have hU : C.LiveWord U := LiveWord.left hUW
    have hW : C.LiveWord W := LiveWord.right hUW
    refine NMor.ω_injective ?_
    ext z w
    obtain ⟨⟨p, q⟩, rfl⟩ :=
      (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (U ++ W) (U ++ W)).symm.surjective w
    obtain ⟨⟨w₁, w₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm.surjective p
    obtain ⟨⟨w₃, w₄⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm.surjective q
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm.surjective z
    have hM : ∀ (v₁ v₂ : WordSiteIdx (pieceSites V.spin V.parity) U)
        (v₃ v₄ : WordSiteIdx (pieceSites V.spin V.parity) W),
        (NMor.castSrc C (concat_mid_eq U W) ((NMor.wordMul C U).tensor (NMor.wordMul C W))).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (z₁, z₂))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U ((U ++ W) ++ W)).symm (v₁,
            (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (U ++ W) W).symm
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (v₂, v₃), v₄))) =
          VerificationData.mulVal U z₁ v₁ v₂ * VerificationData.mulVal W z₂ v₃ v₄ := by
      intro v₁ v₂ v₃ v₄
      rw [NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_concat_mid, NMor.ω_tensor,
        NMor.ω_wordMul_eq U hU, NMor.ω_wordMul_eq W hW]
      simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
        VerificationData.wordMulMat, Matrix.of_apply]
    have hN : ∀ (v₁ v₂ : WordSiteIdx (pieceSites V.spin V.parity) U)
        (v₃ v₄ : WordSiteIdx (pieceSites V.spin V.parity) W),
        ((NMor.id C U).tensor ((NMor.moveBlock C W U).tensor (NMor.id C W))).ω
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U ((U ++ W) ++ W)).symm (v₁,
            (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (U ++ W) W).symm
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U W).symm (v₂, v₃), v₄)))
          ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) U ((W ++ U) ++ W)).symm (w₁,
            (Overlap.siteAppendEquiv (pieceSites V.spin V.parity) (W ++ U) W).symm
              ((Overlap.siteAppendEquiv (pieceSites V.spin V.parity) W U).symm (w₂, w₃), w₄))) =
          (if v₁ = w₁ then 1 else 0) * ((if v₂ = w₃ ∧ v₃ = w₂ then
            sgn ℂ (Overlap.wordParity (pieceSites V.spin V.parity) w₂ *
              Overlap.wordParity (pieceSites V.spin V.parity) w₃) else 0) * (if v₄ = w₄ then 1 else 0)) := by
      intro v₁ v₂ v₃ v₄
      rw [NMor.ω_tensor, NMor.ω_tensor, NMor.ω_id U hU, NMor.ω_id W hW]
      simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
        Matrix.one_apply]
      rw [NMor.ω_moveBlock W hW U hU]
      simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    rw [NMor.ω_wordMul_eq (U ++ W) hUW, NMor.ω_castSrc, Matrix.submatrix_apply, _root_.id, cast_concat_src,
      NMor.ω_comp, Matrix.mul_apply]
    simp only [sum_site_append, hM, hN]
    simp only [VerificationData.wordMulMat, Matrix.of_apply, Equiv.apply_symm_apply, VerificationData.mulVal_append]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, ite_and]
    rw [Finset.sum_eq_single w₁ (fun t _ ht => by simp [ht]) (by simp),
      Finset.sum_eq_single w₃ (fun t _ ht => by simp [ht]) (by simp),
      Finset.sum_eq_single w₂ (fun t _ ht => by simp [ht]) (by simp)]
    simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
  · have hdead : (NMor.wordMul C U).1 = 0 ∨ (NMor.wordMul C W).1 = 0 := by
      by_cases hU : C.LiveWord U
      · exact Or.inr (wordMul_eq_zero_of_not_live hA W fun hW => hUW (LiveWord.append hU hW))
      · exact Or.inl (wordMul_eq_zero_of_not_live hA U hU)
    apply Subtype.ext
    rw [wordMul_eq_zero_of_not_live hA (U ++ W) hUW]
    refine (NMor.castSrc_val_eq_zero _ _ ?_).symm
    have e : (NMor.castSrc C (concat_mid_eq U W) ((NMor.wordMul C U).tensor (NMor.wordMul C W))).1 = 0 := by
      refine NMor.castSrc_val_eq_zero _ _ ?_
      show ocast R _ _ (otensor laws (NMor.wordMul C U).1 (NMor.wordMul C W).1) = 0
      rcases hdead with h | h
      · rw [h, otensor_zero_left, ocast_zero]
      · rw [h]
        have := otensor_smul_right (laws := laws) (0 : L.K) (NMor.wordMul C U).1
          (0 : R.OMap (A.nw (W ++ W)) (A.nw W))
        rw [zero_smul, zero_smul] at this
        rw [this, ocast_zero]
    show ocomp laws _ _ = 0
    rw [e, PhaseWire.ocomp_zero_left']

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
