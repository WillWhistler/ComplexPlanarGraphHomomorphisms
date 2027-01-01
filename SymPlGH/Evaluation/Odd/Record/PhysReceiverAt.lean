module

public import SymPlGH.Evaluation.Odd.Record.PhysElemLawsCombAt
public import SymPlGH.Evaluation.Odd.Record.PassCabling

/-!
# The receiver rule of the passage coefficients at the whole lifts

Lemma 15.24 and its proof (for the passage coefficients over two receivers one first reconstructs
at their intervening cut, passes each `g'_l` across the second receiver, and extracts the final row; cabling
gives `Π^{12}_{hk}(v₁ ⊗_R v₂) = ∑_l Π^1_{lk}(v₁) ⊗_R Π^2_{hl}(v₂)`).

* `VerShared.CabledPassage`: a passage of a moving word across the physical words of the pieces, cabled along
  concatenations of the receiving word and natural for an idempotent projection of the moving word, with coefficients
  read from the passage of the movers fixed by the projection; `CabledPassage.coeff_append` is the hatted receiver rule
  for it (reconstruct at the intervening cut, pass each frame across the second receiver, extract the final row).
* `WholeLifts.heq_rpassWord_append`: at the whole lifts the passage through the readers of a joined receiving word is
  the cable of the passages through the parts; `WholeLifts.cabledPassage_rpassWord`: the passage through the readers
  is a cabled passage with the passage coefficients of the restricted passage and the outgoing frames.
* `WholeLifts.phaseWire_passCoeff_append` (B4 at the whole lifts) and `WholeLifts.phaseWire_sPi_receiver`: the receiver
  rule for the passage coefficients of a letter family whose members below the frame count are the frames.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerShared

variable (V : VerShared R laws)

/-- **A cabled passage of a moving word** `w` across the physical words of the pieces (Lemma 15.24, the passage
coefficients), with coefficients `c` and frames `fr`: bimodule maps `N_ν : w T_ν → T_ν w` cabled along a concatenation
of the receiving word and commuting with an idempotent bimodule projection `π` of `w`; for a mover `g` fixed by `π` the
coefficients `c_ν(g)_t` are the slices at `e_t` of the passage of `g ⋆ ·`, and the frames are `g'_t = π (1 ⊗ e_t)`. -/
structure CabledPassage {w : List (Fin R.letters)}
    (N : ∀ ν : List (Fin V.pieces), R.OMap (w ++ ν.map V.base) (ν.map V.base ++ w)) (π : R.OMap w w)
    (c : ∀ ν : List (Fin V.pieces), R.OMap [] w → WordIdx R.letterDim w →
      Matrix (R.Reg × WordIdx R.letterDim (ν.map V.base)) (R.Reg × WordIdx R.letterDim (ν.map V.base)) L.K)
    (fr : WordIdx R.letterDim w → R.OMap [] w) : Prop where
  obimod : ∀ ν, R.OBimod laws (N ν)
  obimod_proj : R.OBimod laws π
  proj_idem : ocomp laws π π = π
  proj_natural : ∀ ν, ocomp laws (otensor laws (oid laws (ν.map V.base)) π) (N ν) =
    ocomp laws (N ν) (otensor laws π (oid laws (ν.map V.base)))
  cable : ∀ ν₁ ν₂, HEq (N (ν₁ ++ ν₂))
    (ocomp laws (ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) w).symm
        (otensor laws (oid laws (ν₁.map V.base)) (N ν₂)))
      (ocast R rfl (List.append_assoc (ν₁.map V.base) w (ν₂.map V.base))
        (otensor laws (N ν₁) (oid laws (ν₂.map V.base)))))
  value_coeff : ∀ ν (g : R.OMap [] w), R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws π g = g →
    ∀ (t : WordIdx R.letterDim w) (X : Matrix (R.Reg × WordIdx R.letterDim (ν.map V.base)) (R.Reg × Unit) L.K),
      RightLinVec.value (c ν g t * X) = RightLinVec.slice t (RightLinVec.value (atUnit (R.regAlgebra laws)
        (ocomp laws (N ν) (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (ν.map V.base))))) * X))
  frame : ∀ t, fr t = ocomp laws π (leftExtend (R.regAlgebra laws)
    (RightLinVec.extend laws (wordPassage (R.refPassage laws) w) (RightLinVec.unitVec t)) : R.OMap [] w)

namespace CabledPassage

variable {V} {w : List (Fin R.letters)}
  {N : ∀ ν : List (Fin V.pieces), R.OMap (w ++ ν.map V.base) (ν.map V.base ++ w)} {π : R.OMap w w}
  {c : ∀ ν : List (Fin V.pieces), R.OMap [] w → WordIdx R.letterDim w →
    Matrix (R.Reg × WordIdx R.letterDim (ν.map V.base)) (R.Reg × WordIdx R.letterDim (ν.map V.base)) L.K}
  {fr : WordIdx R.letterDim w → R.OMap [] w} (H : V.CabledPassage N π c fr)
include H

/-- **The frames are fixed by the projection**, left-linear and right-linear. -/
theorem isOE_frame (t : WordIdx R.letterDim w) :
    R.LeftLinear (fr t) ∧ R.OLin laws (fr t) ∧ ocomp laws π (fr t) = fr t := by
  rw [H.frame t]
  refine ⟨R.leftLinear_compNode laws H.obimod_proj.1 _,
    olin_ocomp H.obimod_proj.2.2 (olin_leftExtend_state (RightLinVec.rightLin_extend laws _ _)), ?_⟩
  rw [ocomp_assoc, H.proj_idem]

/-- **The extraction of the final row** on columns: `N (g ⋆ X) = ∑_t N(Π_t X) ⋆ (1 ⊗ e_t)` for a mover `g` fixed by the
projection and a right-linear column `X`. -/
theorem stIn_unitVec (U : List (Fin V.pieces)) {g : R.OMap [] w}
    (hg : R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws π g = g)
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (hX : R.RightLinVec laws X) :
    atUnit (R.regAlgebra laws) (N U) * R.chainComp (atUnit (R.regAlgebra laws) g) X =
      ∑ t, R.chainComp (renew laws (U.map V.base) (c U g t * X))
        (RightLinVec.extend laws (wordPassage (R.refPassage laws) w) (RightLinVec.unitVec t)) := by
  have hcomp : ∀ {u v x : List (Fin R.letters)} (g : R.OMap v x) (f : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  have hF : R.OLin laws (ocomp laws (N U)
      (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) :=
    olin_ocomp (H.obimod U).2.2 (olin_ocast _ _ (olin_otensor hg.2.1 (olin_oid _)))
  have hs : atUnit (R.regAlgebra laws) (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base)))) *
      X = R.chainComp (atUnit (R.regAlgebra laws) g) X := atUnit_otensor_oid_mul g hg.1 X
  have hZ : atUnit (R.regAlgebra laws) (N U) * R.chainComp (atUnit (R.regAlgebra laws) g) X =
      atUnit (R.regAlgebra laws) (ocomp laws (N U)
        (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) * X := by
    rw [← hs, ← Matrix.mul_assoc, ← hcomp]
  rw [hZ, RightLinVec.eq_sum_chainComp_unitVec laws _ (RightLin.mul hF hX)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← H.value_coeff U g hg t X]
  rfl

/-- **The passage of a mover expands in the frames** (Lemma 15.24, the passage coefficients): `N (g ⋆ X) =
∑_t N(Π_t X) ⋆ g'_t` for a mover `g` fixed by the projection and a right-linear column `X`. -/
theorem stIn_frame (U : List (Fin V.pieces)) {g : R.OMap [] w}
    (hg : R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws π g = g)
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (hX : R.RightLinVec laws X) :
    atUnit (R.regAlgebra laws) (N U) * R.chainComp (atUnit (R.regAlgebra laws) g) X =
      ∑ t, R.chainComp (renew laws (U.map V.base) (c U g t * X)) (atUnit (R.regAlgebra laws) (fr t)) := by
  have hcomp : ∀ {u v x : List (Fin R.letters)} (g : R.OMap v x) (f : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  have hF : R.OLin laws (ocomp laws (N U)
      (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) :=
    olin_ocomp (H.obimod U).2.2 (olin_ocast _ _ (olin_otensor hg.2.1 (olin_oid _)))
  have hs : atUnit (R.regAlgebra laws) (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base)))) *
      X = R.chainComp (atUnit (R.regAlgebra laws) g) X := atUnit_otensor_oid_mul g hg.1 X
  have hZ : atUnit (R.regAlgebra laws) (N U) * R.chainComp (atUnit (R.regAlgebra laws) g) X =
      atUnit (R.regAlgebra laws) (ocomp laws (N U)
        (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) * X := by
    rw [← hs, ← Matrix.mul_assoc, ← hcomp]
  have hZr : R.RightLinVec laws (atUnit (R.regAlgebra laws) (ocomp laws (N U)
      (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) * X) := RightLin.mul hF hX
  -- the mover is fixed by the projection, so the output lies in the range of `1 ⊗ π`
  have hπg : ocomp laws (otensor laws π (oid laws (U.map V.base)))
      (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base)))) =
      ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))) := by
    have e : ocomp laws (otensor laws π (oid laws (U.map V.base))) (otensor laws g (oid laws (U.map V.base))) =
        otensor laws g (oid laws (U.map V.base)) := by
      rw [← tensor_post _ _ hg.2.1, hg.2.2]
    exact e
  have hPo : atUnit (R.regAlgebra laws) (otensor laws (oid laws (U.map V.base)) π) *
        atUnit (R.regAlgebra laws) (ocomp laws (N U)
          (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) =
      atUnit (R.regAlgebra laws) (ocomp laws (N U)
        (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) := by
    rw [← hcomp, ocomp_assoc, H.proj_natural U, ← ocomp_assoc, hπg]
  have hE : ∀ t, R.RightLinVec laws (RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
      (RightLinVec.slice t (RightLinVec.value (atUnit (R.regAlgebra laws) (ocomp laws (N U)
        (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) * X)))) :=
    fun t => RightLinVec.rightLin_extend laws _ _
  calc atUnit (R.regAlgebra laws) (N U) * R.chainComp (atUnit (R.regAlgebra laws) g) X
      = atUnit (R.regAlgebra laws) (otensor laws (oid laws (U.map V.base)) π) *
          (atUnit (R.regAlgebra laws) (ocomp laws (N U)
            (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) * X) := by
        rw [hZ, ← Matrix.mul_assoc, hPo]
    _ = atUnit (R.regAlgebra laws) (otensor laws (oid laws (U.map V.base)) π) *
          ∑ t, R.chainComp (RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map V.base))
            (RightLinVec.slice t (RightLinVec.value (atUnit (R.regAlgebra laws) (ocomp laws (N U)
              (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) * X))))
            (RightLinVec.extend laws (wordPassage (R.refPassage laws) w) (RightLinVec.unitVec t)) :=
        congrArg (atUnit (R.regAlgebra laws) (otensor laws (oid laws (U.map V.base)) π) * ·)
          (RightLinVec.eq_sum_chainComp_unitVec laws _ hZr)
    _ = _ := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [atUnit_otensor_chainComp _ _ (obimod_oid laws _) H.obimod_proj _ _ (hE t), atUnit_oid_one,
          Matrix.one_mul, H.frame t, ocomp_leftExtend_state _ H.obimod_proj.1, atUnit_leftExtend,
          ← H.value_coeff U g hg t X]
        rfl

/-- **The reconstruction at a cut, on states** (Section 15): `N ∘ (g ⊗ x) = ∑_t y_t ⊗ g'_t`. -/
theorem state_frame (U : List (Fin V.pieces)) {g : R.OMap [] w}
    (hg : R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws π g = g)
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (hX : R.RightLinVec laws X) :
    ocomp laws (N U) (otensor laws g (leftExtend (R.regAlgebra laws) X : R.OMap [] (U.map V.base))) =
      ∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (U.map V.base) (c U g t * X)) :
        R.OMap [] (U.map V.base)) (fr t) :=
  ocomp_otensor_of_chain laws (N U) (H.obimod U).1 g hg.1 X _ _ (fun t => (H.isOE_frame t).1)
    (H.stIn_frame U hg X hX)

/-- **The extraction of the final row, on states**: `N ∘ (g ⊗ x) = ∑_t y_t ⊗ (1 ⊗ e_t)`. -/
theorem state_unitVec (U : List (Fin V.pieces)) {g : R.OMap [] w}
    (hg : R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws π g = g)
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) (hX : R.RightLinVec laws X) :
    ocomp laws (N U) (otensor laws g (leftExtend (R.regAlgebra laws) X : R.OMap [] (U.map V.base))) =
      ∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (U.map V.base) (c U g t * X)) :
        R.OMap [] (U.map V.base)) (leftExtend (R.regAlgebra laws)
          (RightLinVec.extend laws (wordPassage (R.refPassage laws) w) (RightLinVec.unitVec t)) : R.OMap [] w) := by
  refine ocomp_otensor_of_chain laws (N U) (H.obimod U).1 g hg.1 X _ _ (fun t => R.leftLinear_leftExtend laws _) ?_
  simp only [atUnit_leftExtend]
  exact H.stIn_unitVec U hg X hX

/-- **The passage over a concatenated receiver, on a tensor of two states** (Lemma 15.24, the cabling): reconstruct at
the intervening cut (`state_frame`), pass each frame across the second receiver and extract the final row
(`state_unitVec`). -/
theorem append_state (ν₁ ν₂ : List (Fin V.pieces)) {g : R.OMap [] w}
    (hg : R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws π g = g)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (ν₁.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (ν₂.map V.base)) (R.Reg × Unit) L.K)
    (h₁ : R.RightLinVec laws X₁) (h₂ : R.RightLinVec laws X₂) :
    ocomp laws (ocomp laws (N (ν₁ ++ ν₂))
        (ocast R (List.nil_append _) rfl (otensor laws g (oid laws ((ν₁ ++ ν₂).map V.base)))))
        (ocast R rfl (V.mapAppend ν₁ ν₂).symm (otensor laws (leftExtend (R.regAlgebra laws) X₁ :
          R.OMap [] (ν₁.map V.base)) (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base)))) =
      ∑ s, otensor laws (leftExtend (R.regAlgebra laws) (∑ t', V.chainOn ν₁ ν₂
          (renew laws (ν₁.map V.base) (c ν₁ g t' * X₁))
          (renew laws (ν₂.map V.base) (c ν₂ (fr t') s * X₂))) : R.OMap [] ((ν₁ ++ ν₂).map V.base))
        (leftExtend (R.regAlgebra laws)
          (RightLinVec.extend laws (wordPassage (R.refPassage laws) w) (RightLinVec.unitVec s)) : R.OMap [] w) := by
  have hx₁l := R.leftLinear_leftExtend laws X₁
  have hx₂l := R.leftLinear_leftExtend laws X₂
  have hx₁o : R.OLin laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base)) := olin_leftExtend_state h₁
  have hgx₁ : R.OLin laws (otensor laws g (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base))) :=
    olin_otensor hg.2.1 hx₁o
  have hy₁ : ∀ t', R.LeftLinear (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
      (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base)) ∧
      R.OLin laws (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
        (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base)) :=
    fun t' => ⟨R.leftLinear_leftExtend laws _, olin_leftExtend_state (rightLinVec_renew laws _ _)⟩
  have hX₁₂ : R.LeftLinear (ocast R rfl (V.mapAppend ν₁ ν₂).symm (otensor laws (leftExtend (R.regAlgebra laws) X₁ :
      R.OMap [] (ν₁.map V.base)) (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base)))) :=
    leftLinear_ocast _ _ (leftLinear_otensor laws _ _)
  -- the input: the mover on the tensor of the two states
  have hA : HEq (ocomp laws (ocast R (List.nil_append _) rfl (otensor laws g (oid laws ((ν₁ ++ ν₂).map V.base))))
      (ocast R rfl (V.mapAppend ν₁ ν₂).symm
        (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base))
          (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base)))))
      (otensor laws (otensor laws g (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base)))
        (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base))) := by
    have e1 : ocomp laws (otensor laws g (oid laws ((ν₁ ++ ν₂).map V.base)))
        (otensor laws (oid laws []) (ocast R rfl (V.mapAppend ν₁ ν₂).symm
          (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base))
            (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base))))) =
        otensor laws g (ocast R rfl (V.mapAppend ν₁ ν₂).symm
          (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base))
            (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base)))) := by
      rw [otensor_ocomp laws _ _ _ _ (olin_oid _) (leftComm_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hX₁₂]
    refine (heq_ocomp (by simp) (List.nil_append _).symm rfl (heq_ocast _ _ _)
      (heq_of_eq (oid_nil_otensor laws _ hX₁₂).symm)).trans ?_
    rw [e1]
    refine (heq_otensor rfl rfl rfl (V.mapAppend ν₁ ν₂) HEq.rfl (heq_ocast _ _ _)).trans ?_
    exact (heq_otensor_assoc _ _ _).symm
  -- the first passage
  have s1 : ocomp laws (ocast R rfl (List.append_assoc (ν₁.map V.base) w (ν₂.map V.base))
        (otensor laws (N ν₁) (oid laws (ν₂.map V.base))))
        (otensor laws (otensor laws g (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base)))
          (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base))) =
      ∑ t', ocast R rfl (List.append_assoc (ν₁.map V.base) w (ν₂.map V.base))
        (otensor laws (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
          (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base)) (fr t'))
          (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base))) := by
    rw [VerificationData.ocomp_ocast_left', otensor_ocomp laws _ _ _ _ hgx₁ (leftComm_oid laws _),
      ocomp_oid_left laws _ hx₂l,
      H.state_frame ν₁ hg X₁ h₁, otensor_sum_left, ocast_sum]
  -- the second passage, after one term of the first
  have s2 : ∀ t', ocomp laws (ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) w).symm
        (otensor laws (oid laws (ν₁.map V.base)) (N ν₂)))
        (ocast R rfl (List.append_assoc (ν₁.map V.base) w (ν₂.map V.base))
          (otensor laws (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
            (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base)) (fr t'))
            (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base)))) =
      ∑ s, ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) w).symm
        (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
          (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base))
          (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₂.map V.base)
            (c ν₂ (fr t') s * X₂)) : R.OMap [] (ν₂.map V.base))
            (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) w)
              (RightLinVec.unitVec s)) : R.OMap [] w))) := by
    intro t'
    have t1 : ocast R rfl (List.append_assoc (ν₁.map V.base) w (ν₂.map V.base))
        (otensor laws (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
          (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base)) (fr t'))
          (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base))) =
        otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
          (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base))
          (otensor laws (fr t') (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base))) :=
      eq_of_heq ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _))
    rw [t1, VerificationData.ocomp_ocast_left', otensor_ocomp laws _ _ _ _ (hy₁ t').2 (H.obimod ν₂).2.1,
      ocomp_oid_left laws _ (hy₁ t').1, H.state_unitVec ν₂ (H.isOE_frame t') X₂ h₂, otensor_sum_right, ocast_sum]
  -- the split identity
  have key : ocomp laws (ocomp laws (ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) w).symm
        (otensor laws (oid laws (ν₁.map V.base)) (N ν₂)))
        (ocast R rfl (List.append_assoc (ν₁.map V.base) w (ν₂.map V.base))
          (otensor laws (N ν₁) (oid laws (ν₂.map V.base)))))
        (otensor laws (otensor laws g (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base)))
          (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base))) =
      ∑ t', ∑ s, ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) w).symm
        (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
          (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base))
          (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₂.map V.base)
            (c ν₂ (fr t') s * X₂)) : R.OMap [] (ν₂.map V.base))
            (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) w)
              (RightLinVec.unitVec s)) : R.OMap [] w))) := by
    rw [← ocomp_assoc, s1, ocomp_sum_right]
    exact Finset.sum_congr rfl fun t' _ => s2 t'
  -- the result in the form of the right side
  have hD : HEq (∑ t', ∑ s, ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) w).symm
        (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₁.map V.base)
          (c ν₁ g t' * X₁)) : R.OMap [] (ν₁.map V.base))
          (otensor laws (leftExtend (R.regAlgebra laws) (renew laws (ν₂.map V.base)
            (c ν₂ (fr t') s * X₂)) : R.OMap [] (ν₂.map V.base))
            (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) w)
              (RightLinVec.unitVec s)) : R.OMap [] w))))
      (∑ s, otensor laws (leftExtend (R.regAlgebra laws) (∑ t', V.chainOn ν₁ ν₂
          (renew laws (ν₁.map V.base) (c ν₁ g t' * X₁))
          (renew laws (ν₂.map V.base) (c ν₂ (fr t') s * X₂))) : R.OMap [] ((ν₁ ++ ν₂).map V.base))
        (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) w)
          (RightLinVec.unitVec s)) : R.OMap [] w)) := by
    rw [Finset.sum_comm]
    refine heq_sum (by simp) (by rw [V.mapAppend ν₁ ν₂]) _ fun s => ?_
    rw [Expr.leftExtend_sum, otensor_sum_left]
    refine heq_sum (by simp) (by rw [V.mapAppend ν₁ ν₂]) _ fun t' => ?_
    refine (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).symm.trans ?_)
    refine heq_otensor rfl (V.mapAppend ν₁ ν₂).symm rfl rfl ?_ HEq.rfl
    rw [leftExtend_submatrix_cast laws (V.mapAppend ν₁ ν₂), ← otensor_leftExtend_leftExtend laws]
    exact (heq_ocast _ _ _).symm
  apply eq_of_heq
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_ocomp (by simp) (by simp [V.mapAppend ν₁ ν₂]) (by simp [V.mapAppend ν₁ ν₂])
    (H.cable ν₁ ν₂) hA).trans ((heq_of_eq key).trans hD)

/-- **(B4) The hatted receiver rule for a cabled passage** (Lemma 15.24, the cabling of the passage coefficients): for
right-linear columns `X₁` of `ν₁` and `X₂` of `ν₂` and a mover `g` fixed by the projection,
`N(Π^{ν₁ν₂}_t (X₁ ⋆ X₂)) = ∑_{t'} N(Π^{ν₁}_{t'} X₁) ⋆ N(Π^{ν₂}(g'_{t'})_t X₂)`, the second passage carrying the frame
`g'_{t'}`; only the whole sum is the coefficient of `X₁ ⋆ X₂`. -/
theorem coeff_append (ν₁ ν₂ : List (Fin V.pieces)) {g : R.OMap [] w}
    (hg : R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws π g = g) (t : WordIdx R.letterDim w)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (ν₁.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (ν₂.map V.base)) (R.Reg × Unit) L.K)
    (h₁ : R.RightLinVec laws X₁) (h₂ : R.RightLinVec laws X₂) :
    renew laws ((ν₁ ++ ν₂).map V.base) (c (ν₁ ++ ν₂) g t * V.chainOn ν₁ ν₂ X₁ X₂) =
      ∑ t', V.chainOn ν₁ ν₂ (renew laws (ν₁.map V.base) (c ν₁ g t' * X₁))
        (renew laws (ν₂.map V.base) (c ν₂ (fr t') t * X₂)) := by
  have hcomp : ∀ {u v x : List (Fin R.letters)} (g : R.OMap v x) (f : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws g f) = atUnit (R.regAlgebra laws) g * atUnit (R.regAlgebra laws) f :=
    fun g f => atUnit_compNode _ g f
  -- the chain composite is the value at the unit of the cast tensor product of the two states
  have hX : atUnit (R.regAlgebra laws) (ocast R rfl (V.mapAppend ν₁ ν₂).symm
      (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (ν₁.map V.base))
        (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (ν₂.map V.base)))) = V.chainOn ν₁ ν₂ X₁ X₂ := by
    rw [atUnit_ocast_right, ← chainComp_eq_atUnit]
    rfl
  -- the passage of the chain composite in the coordinate values of the moving word
  have hZ : atUnit (R.regAlgebra laws) (ocomp laws (N (ν₁ ++ ν₂))
        (ocast R (List.nil_append _) rfl (otensor laws g (oid laws ((ν₁ ++ ν₂).map V.base))))) *
        V.chainOn ν₁ ν₂ X₁ X₂ =
      ∑ s, R.chainComp (∑ t', V.chainOn ν₁ ν₂ (renew laws (ν₁.map V.base) (c ν₁ g t' * X₁))
          (renew laws (ν₂.map V.base) (c ν₂ (fr t') s * X₂)))
        (RightLinVec.extend laws (wordPassage (R.refPassage laws) w) (RightLinVec.unitVec s)) := by
    rw [← hX, ← hcomp, H.append_state ν₁ ν₂ hg X₁ X₂ h₁ h₂, atUnit_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (chainComp_eq_atUnit _ _).symm
  have hS : ∀ s, R.RightLinVec laws (∑ t', V.chainOn ν₁ ν₂ (renew laws (ν₁.map V.base) (c ν₁ g t' * X₁))
      (renew laws (ν₂.map V.base) (c ν₂ (fr t') s * X₂))) :=
    fun s => RightLinVec.rightLinVec_sum laws _ _ fun t' _ =>
      V.rightLinVec_chainOn ν₁ ν₂ (rightLinVec_renew laws _ _) (rightLinVec_renew laws _ _)
  -- the value of the coefficient is the value of the `t`-th summand
  have hv : RightLinVec.value (c (ν₁ ++ ν₂) g t * V.chainOn ν₁ ν₂ X₁ X₂) =
      RightLinVec.value (∑ t', V.chainOn ν₁ ν₂ (renew laws (ν₁.map V.base) (c ν₁ g t' * X₁))
        (renew laws (ν₂.map V.base) (c ν₂ (fr t') t * X₂))) := by
    rw [H.value_coeff (ν₁ ++ ν₂) g hg t, hZ, RightLinVec.value_sum]
    funext p
    simp only [RightLinVec.slice, Finset.sum_apply, RightLinVec.value_chainComp_unitVec laws,
      Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold renew
  rw [hv]
  exact (RightLinVec.rightLin_eq_extend laws _ _ (hS t)).symm

end CabledPassage

end VerShared

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {V : VerShared R laws} {rd₀ : R.PieceReaders V.base}
  {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K}

section Laws

variable (hW : W.Laws) (hC : Ch.Laws)
include hW

omit hW in
/-- The readers of a word commute with a map of the rest. -/
theorem otensor_readerWord_comm {w u v : List (Fin R.letters)} (Θ : R.OMap w w) (f : R.OMap u v)
    (hΘ : R.OBimod laws Θ) (hf : R.OBimod laws f) :
    ocomp laws (otensor laws (oid laws w) f) (otensor laws Θ (oid laws u)) =
      ocomp laws (otensor laws Θ (oid laws v)) (otensor laws (oid laws w) f) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hf,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_left laws _ hΘ.1,
    ocomp_oid_right, ocomp_oid_right, ocomp_oid_left laws _ hf.1]

/-- **The passage through the readers of a joined path is the cable of the passages through the parts.** -/
theorem heq_rpassWord_append (hrb : ∀ a, R.OBimod laws (rd₀ a)) (ν₁ ν₂ : List (Fin V.pieces))
    (B : List W.T) :
    HEq (W.rpassWord rd₀ (ν₁ ++ ν₂) B)
      (ocomp laws (ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) (W.wword B)).symm
          (otensor laws (oid laws (ν₁.map V.base)) (W.rpassWord rd₀ ν₂ B)))
        (ocast R rfl (List.append_assoc (ν₁.map V.base) (W.wword B) (ν₂.map V.base))
          (otensor laws (W.rpassWord rd₀ ν₁ B) (oid laws (ν₂.map V.base))))) := by
  have hΘ₁ := obimod_readerWord_of laws hrb ν₁
  have hΘ₂ := obimod_readerWord_of laws hrb ν₂
  have hP₁ := obimod_passPhysWord hW B (ν₁.map V.base)
  have hP₂ := obimod_passPhysWord hW B (ν₂.map V.base)
  -- the left side, cabled
  have hL : HEq (W.rpassWord rd₀ (ν₁ ++ ν₂) B)
      (ocomp laws (otensor laws (otensor laws (readerWord laws rd₀ ν₁) (readerWord laws rd₀ ν₂))
          (oid laws (W.wword B)))
        (ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) (W.wword B)).symm
          (ocomp laws (otensor laws (oid laws (ν₁.map V.base)) (W.passPhysWord B (ν₂.map V.base)))
            (ocast R rfl (List.append_assoc (ν₁.map V.base) (W.wword B) (ν₂.map V.base))
              (otensor laws (W.passPhysWord B (ν₁.map V.base)) (oid laws (ν₂.map V.base))))))) := by
    rw [rpassWord_eq hW hrb]
    have hPP : HEq (W.passPhysWord B ((ν₁ ++ ν₂).map V.base))
        (W.passPhysWord B (ν₁.map V.base ++ ν₂.map V.base)) := by
      rw [List.map_append]
    refine heq_ocomp (by simp) (by simp) (by simp) ?_
      (hPP.trans ((heq_passPhysWord_append hW B _ _).trans (heq_ocast _ _ _).symm))
    exact heq_otensor (by simp) (by simp) rfl rfl (readerWord_append (laws := laws) rd₀ ν₁ ν₂) HEq.rfl
  refine hL.trans ?_
  -- the readers of the first part pass the cable of the second part
  have hK : ocast R rfl (List.append_assoc (ν₁.map V.base) (W.wword B) (ν₂.map V.base))
      (ocomp laws (otensor laws (otensor laws (readerWord laws rd₀ ν₁) (oid laws (W.wword B)))
          (oid laws (ν₂.map V.base)))
        (otensor laws (W.passPhysWord B (ν₁.map V.base)) (oid laws (ν₂.map V.base)))) =
      ocomp laws (otensor laws (readerWord laws rd₀ ν₁) (oid laws (W.wword B ++ ν₂.map V.base)))
        (ocast R rfl (List.append_assoc (ν₁.map V.base) (W.wword B) (ν₂.map V.base))
          (otensor laws (W.passPhysWord B (ν₁.map V.base)) (oid laws (ν₂.map V.base)))) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _) ?_ (heq_ocast _ _ _).symm
    refine (heq_otensor_assoc _ _ _).trans ?_
    rw [otensor_oid_oid]
  have hR : ocomp laws (ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) (W.wword B)).symm
        (otensor laws (oid laws (ν₁.map V.base)) (W.rpassWord rd₀ ν₂ B)))
        (ocast R rfl (List.append_assoc (ν₁.map V.base) (W.wword B) (ν₂.map V.base))
          (otensor laws (W.rpassWord rd₀ ν₁ B) (oid laws (ν₂.map V.base)))) =
      ocast R rfl (List.append_assoc (ν₁.map V.base) (ν₂.map V.base) (W.wword B)).symm
        (ocomp laws (otensor laws (readerWord laws rd₀ ν₁)
            (otensor laws (readerWord laws rd₀ ν₂) (oid laws (W.wword B))))
          (ocomp laws (otensor laws (oid laws (ν₁.map V.base)) (W.passPhysWord B (ν₂.map V.base)))
            (ocast R rfl (List.append_assoc (ν₁.map V.base) (W.wword B) (ν₂.map V.base))
              (otensor laws (W.passPhysWord B (ν₁.map V.base)) (oid laws (ν₂.map V.base)))))) := by
    rw [rpassWord_eq hW hrb ν₂ B, rpassWord_eq hW hrb ν₁ B,
      otensor_oid_ocomp (ν₁.map V.base) _ _ (obimod_otensor hΘ₂ (obimod_oid laws _)),
      otensor_ocomp_oid (ν₂.map V.base) _ _ hP₁, hK, ocomp_ocast_rfl_left,
      ← ocomp_assoc laws (otensor laws (oid laws (ν₁.map V.base))
        (otensor laws (readerWord laws rd₀ ν₂) (oid laws (W.wword B)))),
      ocomp_assoc laws (otensor laws (oid laws (ν₁.map V.base)) (W.passPhysWord B (ν₂.map V.base))),
      otensor_readerWord_comm _ _ hΘ₁ hP₂,
      ← ocomp_assoc laws (otensor laws (readerWord laws rd₀ ν₁) (oid laws (ν₂.map V.base ++ W.wword B))),
      ocomp_assoc laws (otensor laws (oid laws (ν₁.map V.base))
        (otensor laws (readerWord laws rd₀ ν₂) (oid laws (W.wword B)))),
      otensor_ocomp_obimod laws _ _ _ _ hΘ₁ (obimod_otensor hΘ₂ (obimod_oid laws _)), ocomp_oid_left laws _ hΘ₁.1,
      ocomp_oid_right]
  rw [hR]
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  exact heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc _ _ _) (heq_ocast _ _ _)

include hC

/-- **The passage coefficients of the restricted passage at the whole lifts are read from the passage through the
readers**: for a mover `g` fixed by the projection of the moving word, the projection in the restricted passage is
absorbed by the mover, and the coefficient on a column is the slice of the passage through the readers. -/
theorem value_phaseWire_passCoeff_mul (hrb : ∀ a, R.OBimod laws (rd₀ a)) (snake : R.Snake)
    (U : List (Fin V.pieces)) (a : Fin V.pieces) {g : R.OMap [] (W.wword ([a].map Ch.ty))}
    (hg : R.LeftLinear g ∧ R.OLin laws g ∧ ocomp laws (W.projWord ([a].map Ch.ty)) g = g)
    (t : WordIdx R.letterDim (W.wword ([a].map Ch.ty)))
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :
    RightLinVec.value ((phaseWire V Ch c₀).passCoeff U a g t * X) =
      RightLinVec.slice t (RightLinVec.value (atUnit (R.regAlgebra laws)
        (ocomp laws (W.rpassWord rd₀ U ([a].map Ch.ty))
          (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base))))) * X)) := by
  have e : ocomp laws (otensor laws (W.projWord ([a].map Ch.ty)) (oid laws (U.map V.base)))
      (otensor laws g (oid laws (U.map V.base))) = otensor laws g (oid laws (U.map V.base)) := by
    rw [← tensor_post _ _ hg.2.1, hg.2.2]
  have e' : ocomp laws ((phaseWire V Ch c₀).rpass U [a]) ((phaseAction V Ch c₀).stIn (μ := [a]) U g) =
      ocomp laws (W.rpassWord rd₀ U ([a].map Ch.ty))
        (ocast R (List.nil_append _) rfl (otensor laws g (oid laws (U.map V.base)))) := by
    rw [phaseWire_rpass hW hC hrb snake]
    exact (ocomp_assoc laws _ _ _).symm.trans (congrArg (ocomp laws (W.rpassWord rd₀ U ([a].map Ch.ty))) e)
  unfold PhaseWire.passCoeff
  rw [e']
  rfl

/-- **The passage through the readers is a cabled passage of the moving letter** (Lemma 15.24, the passage
coefficients): cabled along the receiving word, natural for the projection of the moving word, with the passage
coefficients of the restricted passage and the outgoing frames. -/
theorem cabledPassage_rpassWord (hrb : ∀ a, R.OBimod laws (rd₀ a)) (snake : R.Snake) (a : Fin V.pieces) :
    V.CabledPassage (fun ν => W.rpassWord rd₀ ν ([a].map Ch.ty)) (W.projWord ([a].map Ch.ty))
      (fun ν g t => (phaseWire V Ch c₀).passCoeff ν a g t) ((phaseAction V Ch c₀).frameAt a) where
  obimod ν := LocalCharts.obimod_rpassWord hW hrb ν _
  obimod_proj := obimod_projWord hW _
  proj_idem := projWord_idem hW _
  proj_natural ν := (rpassWord_proj_natural hW hrb ν _).symm
  cable ν₁ ν₂ := heq_rpassWord_append hW hrb ν₁ ν₂ _
  value_coeff ν _ hg t X := value_phaseWire_passCoeff_mul hW hC hrb snake ν a hg t X
  frame _ := rfl

/-- **(B4) The hatted receiver rule at the whole lifts** (Lemma 15.24, the cabling of the passage coefficients): for
right-linear columns `X₁` of `ν₁` and `X₂` of `ν₂` and an open-end mover `g`,
`N(Π^{ν₁ν₂}_t (X₁ ⋆ X₂)) = ∑_{t'} N(Π^{ν₁}_{t'} X₁) ⋆ N(Π^{ν₂}(g'_{t'})_t X₂)`, uncut. -/
theorem phaseWire_passCoeff_append (hrb : ∀ a, R.OBimod laws (rd₀ a)) (snake : R.Snake)
    (ν₁ ν₂ : List (Fin V.pieces)) (a : Fin V.pieces) {g : (phaseAction V Ch c₀).St [a]}
    (hg : (phaseAction V Ch c₀).IsOE [a] g) (t : WordIdx R.letterDim ((phaseAction V Ch c₀).nw [a]))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (ν₁.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (ν₂.map V.base)) (R.Reg × Unit) L.K)
    (h₁ : R.RightLinVec laws X₁) (h₂ : R.RightLinVec laws X₂) :
    renew laws ((ν₁ ++ ν₂).map V.base)
        ((phaseWire V Ch c₀).passCoeff (ν₁ ++ ν₂) a g t * V.chainOn ν₁ ν₂ X₁ X₂) =
      ∑ t', V.chainOn ν₁ ν₂ (renew laws (ν₁.map V.base) ((phaseWire V Ch c₀).passCoeff ν₁ a g t' * X₁))
        (renew laws (ν₂.map V.base)
          ((phaseWire V Ch c₀).passCoeff ν₂ a ((phaseAction V Ch c₀).frameAt a t') t * X₂)) :=
  (cabledPassage_rpassWord hW hC hrb snake a).coeff_append ν₁ ν₂ (g := g) hg t X₁ X₂ h₁ h₂

/-- **The receiver rule for the passage coefficients of a letter family at the whole lifts** (Lemma 15.24, the cabling
read in the family): when the members of the family below the frame count are the frames and the family is at least as
large as the frame count of every letter, the passage coefficients across `P b` on a chain composite split over the
members of the family, uncut. -/
theorem phaseWire_sPi_receiver (hrb : ∀ a, R.OBimod laws (rd₀ a)) (snake : R.Snake) {d : ℕ}
    (xs : (b : Fin V.pieces) → ℕ → (phaseAction V Ch c₀).St [b])
    (hxs : ∀ b g, (phaseAction V Ch c₀).IsOE [b] (xs b g))
    (hframe : ∀ b (k : Fin d) t, PhaseComp.frameIdx (phaseAction V Ch c₀) d b k = some t →
      xs b k = (phaseAction V Ch c₀).frameAt b t)
    (hdF : ∀ b, PhaseComp.nwFrameCount (phaseAction V Ch c₀) b ≤ d) (P : List (Fin V.pieces))
    (b a' : Fin V.pieces)
    (k'' k₀ : Fin d) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (P.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K)
    (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) :
    renew laws ((P ++ [b]).map V.base)
        ((phaseWire V Ch c₀).sPi xs (P ++ [b]) a' k'' k₀ * V.chainOn P [b] X₁ X₂) =
      ∑ k', V.chainOn P [b] (renew laws (P.map V.base) ((phaseWire V Ch c₀).sPi xs P a' k' k₀ * X₁))
        (renew laws ([b].map V.base) ((phaseWire V Ch c₀).sPi xs [b] a' k'' k' * X₂)) := by
  cases h'' : PhaseComp.frameIdx (phaseAction V Ch c₀) d a' k'' with
  | none =>
    have hl : (phaseWire V Ch c₀).sPi xs (P ++ [b]) a' k'' k₀ = 0 := by simp only [PhaseWire.sPi, h'']
    rw [hl, Matrix.zero_mul, VerificationData.renew_zero]
    refine (Finset.sum_eq_zero fun k' _ => ?_).symm
    have hr : (phaseWire V Ch c₀).sPi xs [b] a' k'' k' = 0 := by simp only [PhaseWire.sPi, h'']
    rw [hr, Matrix.zero_mul, VerificationData.renew_zero, VerShared.chainOn_zero_right]
  | some t₂ =>
    have hl : (phaseWire V Ch c₀).sPi xs (P ++ [b]) a' k'' k₀ =
        (phaseWire V Ch c₀).passCoeff (P ++ [b]) a' (xs a' k₀) t₂ := by simp only [PhaseWire.sPi, h'']
    rw [hl, phaseWire_passCoeff_append hW hC hrb snake P [b] a' (hxs a' k₀) t₂ X₁ X₂ hX₁ hX₂]
    symm
    refine PhaseComp.sum_fin_eq_sum_frameIdx a' (hdF a') _ _ (fun k' t₁ hk => ?_) (fun k' hk => ?_)
    · have h1 : (phaseWire V Ch c₀).sPi xs P a' k' k₀ =
          (phaseWire V Ch c₀).passCoeff P a' (xs a' k₀) t₁ := by
        simp only [PhaseWire.sPi, hk]
      have h2 : (phaseWire V Ch c₀).sPi xs [b] a' k'' k' =
          (phaseWire V Ch c₀).passCoeff [b] a' ((phaseAction V Ch c₀).frameAt a' t₁) t₂ := by
        simp only [PhaseWire.sPi, h'']
        rw [hframe a' k' t₁ hk]
      rw [h1, h2]
    · have h1 : (phaseWire V Ch c₀).sPi xs P a' k' k₀ = 0 := by simp only [PhaseWire.sPi, hk]
      rw [h1, Matrix.zero_mul, VerificationData.renew_zero, VerShared.chainOn_zero_left]

end Laws

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
