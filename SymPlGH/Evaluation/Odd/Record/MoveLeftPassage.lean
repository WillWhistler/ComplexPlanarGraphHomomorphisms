module

public import SymPlGH.Evaluation.Odd.Record.PassageTwo
public import SymPlGH.Evaluation.Odd.Record.PassageRange
public import SymPlGH.Evaluation.Odd.Record.Placement
public import SymPlGH.Evaluation.Odd.Overlap.SignSquare

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cabled symmetry is the passage of a word past a letter algebra

Lemma 15.17 (the symmetry by cabling, the projection rule), Lemmas 15.16 and 15.24 (the faithful `*`-functor `ω`).

* `RecordDatum.eq_of_oadj_ocomp`: positivity, `X = Z` when `X^* X = Z^* Z = X^* Z`.
* `VerificationData.passTwo_isom`: the passage of `U` past `Y Y^v` is an isometry on the neutral range (from
  the uncut form `passTwo_isom_uncut`, the cut by `e` standing at the left end).
* `VerificationData.symm_val`: the cabled symmetry `e P (symm) P` of two letter algebras is `symm ∘ P`: the
  passage maps the neutral range into the neutral range (positivity: both are isometries on the range and the
  compressed one is the projection of the other).
* `VerificationData.moveLeft_val`: `moveLeft_a = (passTwo_U ⊗ 1_W) ∘ P`, the letter algebra `H_a` carried left
  past `U` is the physical passage of `U` past `Y_a Y_a^v`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx WordSiteIdx SiteMatrix siteKron siteAdj siteSwap siteParity sgn)
open scoped Kronecker BigOperators

section Sites

variable {S : Overlap.SiteAlphabet}

/-- The square of a sign is one. -/
theorem sgn_sq_eq_one (e : ZMod 2) : sgn ℂ e * sgn ℂ e = 1 :=
  SymPlGH.Evaluation.Odd.Overlap.sgn_mul_self_eq_one e

end Sites

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

omit laws in
/-- The record adjoint is additive under subtraction. -/
theorem adj_sub {m n : Type} (M N : Matrix m n L.K) : R.adj (M - N) = R.adj M - R.adj N := by
  ext i j
  simp [adj]

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The identity neutral map composed with itself is the identity. -/
theorem NMor.id_comp_id (U : List (Fin V.pieces)) : (NMor.id V U).comp (NMor.id V U) = NMor.id V U := by
  by_cases hU : V.LiveWord U
  · exact NMor.ω_injective (by rw [NMor.ω_comp, NMor.ω_id U hU, one_mul])
  · exact NMor.eq_of_not_liveWord_tgt _ _ hU

/-- The identity cut is idempotent. -/
theorem idCut_idem (U : List (Fin V.pieces)) : ocomp laws (V.idCut U) (V.idCut U) = V.idCut U :=
  congrArg Subtype.val (NMor.id_comp_id V U)

/-- The cabled symmetry is the passage of a letter algebra past a letter and its dual. -/
theorem symm_heq (c a : Fin V.pieces) :
    HEq (RecordDatum.symm laws V.pass c a) (passTwo laws V.pass (V.base a) [c]) := by
  refine (heq_ocast _ _ _).trans ?_
  unfold passTwo
  refine heq_ocomp (by simp [jflat]) rfl rfl
    (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
      (heq_passWord_single V.pass V.obimod_pass _ c).symm) ?_
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  exact heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl
    (heq_passWord_single V.pass V.obimod_pass _ c).symm HEq.rfl

/-- The tensor product of two identity neutral maps is the identity on the concatenated word. -/
theorem NMor.id_tensor_id (U W : List (Fin V.pieces)) :
    (NMor.id V U).tensor (NMor.id V W) = NMor.id V (U ++ W) := by
  by_cases h : V.LiveWord (U ++ W)
  · exact NMor.ω_injective (by
      rw [NMor.ω_tensor, NMor.ω_id U (VerComp.LiveWord.left h), NMor.ω_id W (VerComp.LiveWord.right h),
        NMor.ω_id (U ++ W) h]
      unfold siteKron
      rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv])
  · exact NMor.eq_of_not_liveWord_tgt _ _ h

/-- The identity cut of a concatenation is the tensor product of the identity cuts. -/
theorem heq_idCut_append (U W : List (Fin V.pieces)) :
    HEq (V.idCut (U ++ W)) (otensor laws (V.idCut U) (V.idCut W)) := by
  have h := congrArg Subtype.val (NMor.id_tensor_id V U W)
  exact (heq_of_eq h.symm).trans (heq_ocast _ _ _)

/-- Composing with the identity neutral map on the left leaves a neutral map unchanged. -/
theorem NMor.id_comp (U W : List (Fin V.pieces)) (f : V.NMor U W) : (NMor.id V W).comp f = f := by
  by_cases hW : V.LiveWord W
  · exact NMor.ω_injective (by rw [NMor.ω_comp, NMor.ω_id W hW, Matrix.one_mul])
  · exact NMor.eq_of_not_liveWord_tgt _ _ hW

/-- Composing with the identity neutral map on the right leaves a neutral map unchanged. -/
theorem NMor.comp_id (U W : List (Fin V.pieces)) (f : V.NMor U W) : f.comp (NMor.id V U) = f := by
  by_cases hU : V.LiveWord U
  · exact NMor.ω_injective (by rw [NMor.ω_comp, NMor.ω_id U hU, Matrix.mul_one])
  · exact NMor.eq_of_not_liveWord_src _ _ hU

/-- An actual map absorbs the neutral identity of its target. -/
theorem idCut_ocomp {U W : List (Fin V.pieces)} (f : R.OMap (R.jflat V.base U) (R.jflat V.base W))
    (hf : f ∈ V.actual U W) : ocomp laws (V.idCut W) f = f :=
  congrArg Subtype.val (NMor.id_comp V U W ⟨f, hf⟩)

/-- The passage of the empty word is the identity. -/
theorem passTwo_nil (Y : Fin R.letters) :
    HEq (passTwo laws V.pass Y ([] : List (Fin V.pieces))) (oid laws [Y, R.dual Y]) := by
  unfold passTwo
  have h1 : otensor laws (oid laws [Y]) (passWord laws V.pass (R.dual Y) ([] : List (Fin V.pieces))) =
      oid laws ([Y] ++ [R.dual Y]) := otensor_oid_oid laws _ _
  have h2 : otensor laws (passWord laws V.pass Y ([] : List (Fin V.pieces))) (oid laws [R.dual Y]) =
      oid laws ([Y] ++ [R.dual Y]) := otensor_oid_oid laws _ _
  rw [h1]
  refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_of_eq h2))).trans ?_
  exact heq_of_eq (ocomp_oid_left laws _ (leftLinear_oid laws _))

/-- `(g ∘ f) ⊗ h = (g ⊗ 1) ∘ (f ⊗ h)`. -/
theorem otensor_ocomp_split {u v w u' v' : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v)
    (h : R.OMap u' v') (hf : R.OBimod laws f) (hh : R.LeftLinear h) :
    otensor laws (ocomp laws g f) h = ocomp laws (otensor laws g (oid laws v')) (otensor laws f h) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hf (obimod_oid laws _), ocomp_oid_left laws _ hh]

/-- `f ⊗ (g ∘ h) = (1 ⊗ g) ∘ (f ⊗ h)`. -/
theorem otensor_ocomp_split' {u v u' v' w' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap v' w')
    (h : R.OMap u' v') (hf : R.OBimod laws f) (hg : R.OBimod laws g) :
    otensor laws f (ocomp laws g h) = ocomp laws (otensor laws (oid laws v) g) (otensor laws f h) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hf hg, ocomp_oid_left laws _ hf.1]

/-- The step of `moveLeft_val`: the cabling of the passages, tensored with the rest of the word. -/
theorem passTwo_cons_oid (Y : Fin R.letters) (b : Fin V.pieces) (U W : List (Fin V.pieces)) :
    HEq (ocomp laws (otensor laws (passTwo laws V.pass Y [b]) (oid laws (R.jflat V.base U ++ R.jflat V.base W)))
        (ocast R rfl (by simp) (otensor laws (oid laws (R.jflat V.base [b]))
          (otensor laws (passTwo laws V.pass Y U) (oid laws (R.jflat V.base W))))))
      (otensor laws (passTwo laws V.pass Y (b :: U)) (oid laws (R.jflat V.base W))) := by
  have hP := obimod_passTwo V.pass V.obimod_pass Y U
  refine HEq.symm ((heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl
    (passTwo_cons V.pass V.obimod_pass Y b U) HEq.rfl).trans ?_)
  rw [otensor_ocomp_oid _ _ (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hP))]
  refine heq_ocomp (by simp) (by simp) rfl ?_ ?_
  · exact (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl
      (heq_of_eq (otensor_oid_oid laws _ _)))
  · refine (heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    exact (heq_otensor_assoc _ _ _).trans (heq_ocast _ _ _).symm

end VerificationData

end SymPlGH.Evaluation.Odd.Record
