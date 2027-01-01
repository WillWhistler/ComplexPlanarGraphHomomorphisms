module

public import SymPlGH.Paper.Section15LoopFrameOperator
public import SymPlGH.Paper.Section15LoopFrames
public import SymPlGH.Evaluation.Odd.Fine.CentreRefinedCut
public import SymPlGH.Evaluation.Odd.Fine.HostLoopReading
public import SymPlGH.Evaluation.Odd.Fine.CopyCableUnit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramSplit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCross

/-!
# The frame law of the loops at the centre-refined cut (Lemma 15.17(b))

At a cut of the balanced word category with its vacuum `W`, the support of the loops of grade `g` is the state
`s_g = m (Λ_{-g} ⊗ Λ_g) m^* η` (`CutVacuumCentre.support`), and `(d_B k²) s_g` is an idempotent for the host product
(`CutVacuumCentre.support_mul_self`). Read flat:

* `hostStateVec_rmul`: the value of `x` followed by the right multiplication by `t` is `L(x̂) t̂`, through the left
  unitor on the image `1_K` of the unit of the reference (`leftUnitor_inv_refOne`);
* `hostStateVec_cup`: the value of `m (f ⊗ g) m^* η` is `M (F ⊗ G) Mᴴ u` for the flat product `M` and unit `u`;
* `gradedCup_grade`: the flat cup of a graded algebra carries the grade `-g` on its first leg to the grade
  `g` on its second; with the symmetry of the cup for the loop projection this gives
  `M (Λ_{-g} ⊗ Λ_g) Mᴴ u = M (1 ⊗ Λ_g) Mᴴ u` (`flatSupport_eq`);
* `frameOp_loopFrame`: **the frame operator of the columns of the flat loop projection of grade `g`
  is the left multiplication by the flat support**, the columns being a Parseval family of the loops of grade `g`
  (`isParseval_loopFrame`);
* `frameOp_loopFrame_idem`: **after scaling by `d_B k²` that frame operator is an idempotent**;
* `support_natural`: the support is natural for both strands, and it is a loop of grade zero.

At a centre-refined cut (`CentreRefinedCut`), with block units of its cut algebra lying in its loop algebra:

* `refined_frameLoops`: **over any orthonormal basis `u` of a nonzero `L_{ag}`,
  `Σ_k u_k u_kᴴ = Σ_k u_kᴴ u_k = (d_B k²)⁻¹ p_a`**, provided the block units split the natural idempotent loops of
  grade zero: every state of the host natural for both strands, fixed by the loop projection of grade zero and
  idempotent for the host product, is `0` or `p_a` when cut by a block unit `p_a` (`BlocksSplitNatural`).
  The constant `d_B k²` does not depend on the summand or the grade.

Paper: Lemma 15.17(b), Section 15.12, Step 4 (the sum of `x† x` over an orthonormal basis of the loops of a grade at a
summand is the value at `p_i` of `m (Λ ⊗ Λ) m^*`, one positive number times `p_i`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open scoped Kronecker

/-! ### States of a host, read flat -/

section States

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger Aw) Γ)

/-- **The value of a state of the host**: its matrix applied to the image `1_K` of the unit of the reference. -/
def hostStateVec (s : 𝟙_ (BalObj Aw) ⟶ Hs.H) : Matrix Hs.H.bo.bim.ι Unit ℂ := mat (BalObj.hom s) * refOne F

omit [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] in
/-- The inverse left unitor of the unit object on the image of `1_K`: `(1_K ⊗ 1_K)` in the balanced coordinates. -/
theorem leftUnitor_inv_refOne :
    mat (BalObj.hom (λ_ (𝟙_ (BalObj Aw))).inv) * Matrix.of (fun i (_ : Unit × Unit) => refOne F i ()) =
      (Eb (unitObj F) (unitObj F))ᴴ * (refOne F ⊗ₖ refOne F) := by
  rw [show mat (BalObj.hom (λ_ (𝟙_ (BalObj Aw))).inv) = (actL (unitObj F) * Eb (unitObj F) (unitObj F))ᴴ from rfl,
    ← actL_refOne_kron (unitObj F) (refOne F), conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (actL (unitObj F))ᴴ, actL_adj_mul, ← Matrix.mul_assoc, Eb_adj_bal]

/-- **A right multiplication by a state, read flat**: the value of `x ≫ R_t` is `L(x̂) t̂`. -/
theorem hostStateVec_rmul (x t : 𝟙_ (BalObj Aw) ⟶ Hs.H) :
    hostStateVec Hs (x ≫ stateRMul Hs.mul t) =
      frobeniusLeftAction (hostFlatMul Hs) (hostStateVec Hs x) * hostStateVec Hs t := by
  have ekr : mat (BalObj.hom (x ⊗ₘ t)) = mat (BalObj.hom x ⊗ₘ BalObj.hom t) := rfl
  have key : mat (BalObj.hom ((λ_ (𝟙_ (BalObj Aw))).inv ≫ (x ⊗ₘ t) ≫ Hs.mul)) *
      Matrix.of (fun i (_ : Unit × Unit) => refOne F i ()) =
      hostFlatMul Hs * (hostStateVec Hs x ⊗ₖ hostStateVec Hs t) := by
    rw [bal_mat_comp, bal_mat_comp, Matrix.mul_assoc, Matrix.mul_assoc, leftUnitor_inv_refOne, ekr,
      ← Matrix.mul_assoc (mat (BalObj.hom x ⊗ₘ BalObj.hom t)),
      show Eb (unitObj F) (unitObj F) = Eb (𝟙_ (BalObj Aw)).bo (𝟙_ (BalObj Aw)).bo from rfl,
      ← Eb_adj_kron (BalObj.hom x) (BalObj.hom t)]
    unfold hostFlatMul hostStateVec
    rw [mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  rw [state_rmul_eq]
  ext i u
  rw [leftAction_mul_eq_kron, ← key]
  simp only [hostStateVec, Matrix.mul_apply, Matrix.of_apply]

/-- **A cup multiplied after two endomorphisms, read flat**: the value of `m (f ⊗ g) m^* η` is `M (F ⊗ G) Mᴴ u`. -/
theorem hostStateVec_cup (f g : Hs.H ⟶ Hs.H) :
    hostStateVec Hs ((Hs.unit ≫ (BalObj.monoidalDagger Aw).adjoint Hs.mul) ≫ (f ⊗ₘ g) ≫ Hs.mul) =
      hostFlatMul Hs * (mat (BalObj.hom f) ⊗ₖ mat (BalObj.hom g)) * (hostFlatMul Hs)ᴴ * hostFlatUnit Hs := by
  have ekr : mat (BalObj.hom (f ⊗ₘ g)) =
      (Eb Hs.H.bo Hs.H.bo)ᴴ * (mat (BalObj.hom f) ⊗ₖ mat (BalObj.hom g)) * Eb Hs.H.bo Hs.H.bo := rfl
  unfold hostStateVec hostFlatMul hostFlatUnit
  rw [bal_mat_comp, bal_mat_comp, bal_mat_comp, bal_mat_adjoint, ekr, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem hostStateVec_smul (c : ℂ) (s : 𝟙_ (BalObj Aw) ⟶ Hs.H) :
    hostStateVec Hs (c • s) = c • hostStateVec Hs s := by
  unfold hostStateVec
  rw [show mat (BalObj.hom (c • s)) = c • mat (BalObj.hom s) from rfl, Matrix.smul_mul]

end States

/-! ### The flat cup of a graded algebra -/

section GradedCup

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  (F : GradedFrobenius X G)

theorem gradedKron_sum_right (P : Matrix X X ℂ) :
    P ⊗ₖ (1 : Matrix X X ℂ) = ∑ h, P ⊗ₖ F.P h := by
  rw [← F.P_sum]
  ext p q
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem gradedKron_sum_left (P : Matrix X X ℂ) :
    (1 : Matrix X X ℂ) ⊗ₖ P = ∑ h, F.P h ⊗ₖ P := by
  rw [← F.P_sum]
  ext p q
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The cup of the graded algebra has no part outside the grades adding to zero. -/
theorem gradedCup_grade_zero {g h : G} (hgh : g + h ≠ 0) : (F.P g ⊗ₖ F.P h) * F.mᴴ * F.η = 0 := by
  have hf := congrArg conjTranspose (F.fusion g h)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, F.P_herm, F.P_herm,
    F.P_herm] at hf
  have hη : F.P (g + h) * F.η = 0 := by
    rw [← F.unit_zero, ← Matrix.mul_assoc, F.P_orth hgh, Matrix.zero_mul]
  rw [← hf]
  simp only [Matrix.mul_assoc]
  rw [hη, Matrix.mul_zero, Matrix.mul_zero]

/-- **The flat cup carries the grade `-g` on its first leg to the grade `g` on its second.** -/
theorem gradedCup_grade (g : G) :
    (F.P (-g) ⊗ₖ (1 : Matrix X X ℂ)) * F.mᴴ * F.η = ((1 : Matrix X X ℂ) ⊗ₖ F.P g) * F.mᴴ * F.η := by
  rw [gradedKron_sum_right F, gradedKron_sum_left F, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul,
    Finset.sum_eq_single g, Finset.sum_eq_single (-g)]
  · intro h _ hh
    exact gradedCup_grade_zero F fun e => hh (eq_neg_of_add_eq_zero_left e)
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h _ hh
    exact gradedCup_grade_zero F fun e => hh (neg_add_eq_zero.mp e).symm
  · intro h; exact absurd (Finset.mem_univ _) h

end GradedCup

/-- **The cup cut by a loop projection on both legs**: for a cup `c` with `(P' ⊗ 1) c = (1 ⊗ P) c` and
`(Λ ⊗ 1) c = (1 ⊗ Λ) c`, an idempotent `Λ` commuting with `P`, `(Λ P' ⊗ Λ P) c = (1 ⊗ P Λ) c`. -/
theorem cup_loop_grade {X : Type} [Fintype X] [DecidableEq X] (c : Matrix (X × X) Unit ℂ) (Λ P P' : Matrix X X ℂ)
    (hP : (P' ⊗ₖ (1 : Matrix X X ℂ)) * c = ((1 : Matrix X X ℂ) ⊗ₖ P) * c)
    (hΛ : (Λ ⊗ₖ (1 : Matrix X X ℂ)) * c = ((1 : Matrix X X ℂ) ⊗ₖ Λ) * c)
    (hidem : Λ * Λ = Λ) (hcomm : Λ * P = P * Λ) (hPidem : P * P = P) :
    ((Λ * P') ⊗ₖ (Λ * P)) * c = ((1 : Matrix X X ℂ) ⊗ₖ (P * Λ)) * c := by
  set I : Matrix X X ℂ := 1
  have e1 : (Λ * P') ⊗ₖ (Λ * P) = (I ⊗ₖ (Λ * P)) * (Λ ⊗ₖ I) * (P' ⊗ₖ I) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  have e2 : (Λ ⊗ₖ I) * (I ⊗ₖ P) = (I ⊗ₖ P) * (Λ ⊗ₖ I) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hY : Λ * P * P * Λ = P * Λ := by
    rw [Matrix.mul_assoc Λ P P, hPidem, hcomm, Matrix.mul_assoc, hidem]
  have e3 : (I ⊗ₖ (Λ * P)) * (I ⊗ₖ P) * (I ⊗ₖ Λ) = I ⊗ₖ (P * Λ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hY]
  calc ((Λ * P') ⊗ₖ (Λ * P)) * c = (I ⊗ₖ (Λ * P)) * (Λ ⊗ₖ I) * ((P' ⊗ₖ I) * c) := by
        rw [e1]; simp only [Matrix.mul_assoc]
    _ = (I ⊗ₖ (Λ * P)) * ((Λ ⊗ₖ I) * (I ⊗ₖ P)) * c := by
        rw [hP]; simp only [Matrix.mul_assoc]
    _ = (I ⊗ₖ (Λ * P)) * (I ⊗ₖ P) * ((Λ ⊗ₖ I) * c) := by
        rw [e2]; simp only [Matrix.mul_assoc]
    _ = (I ⊗ₖ (Λ * P)) * (I ⊗ₖ P) * (I ⊗ₖ Λ) * c := by
        rw [hΛ]; simp only [Matrix.mul_assoc]
    _ = (I ⊗ₖ (P * Λ)) * c := by rw [e3]

/-! ### The loops of a grade at a cut, read flat -/

section Cut

open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_tensorHom natural_adjoint natural_smul)

attribute [local instance] StrandComponent.positionGroup

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat F} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)


/-- **The flat loop projection of grade `g`**: `Λ_g`, the loop projection of the grade `g` read flat. -/
def loopFlatGrade (g : Ks.KR.ι × Ks.KL.ι) : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ :=
  mat (BalObj.hom (W.piece g).loopProjH)

theorem loopFlatGrade_eq (g : Ks.KR.ι × Ks.KL.ι) :
    (loopFlatGrade W) g = hostFlatProj Ks.host g * W.hostLoopProj.flat := by
  unfold loopFlatGrade GradedHost.LoopProj.flat hostFlatProj
  rw [W.piece_loopProjH_eq', bal_mat_comp]
  rfl

theorem loopFlatGrade_eq' (g : Ks.KR.ι × Ks.KL.ι) :
    (loopFlatGrade W) g = W.hostLoopProj.flat * hostFlatProj Ks.host g := by
  unfold loopFlatGrade GradedHost.LoopProj.flat hostFlatProj
  rw [W.piece_loopProjH_eq, bal_mat_comp]
  rfl

theorem loopFlat_comm (g : Ks.KR.ι × Ks.KL.ι) :
    W.hostLoopProj.flat * hostFlatProj Ks.host g = hostFlatProj Ks.host g * W.hostLoopProj.flat := by
  rw [← (loopFlatGrade_eq W), ← (loopFlatGrade_eq' W)]

theorem loopFlat_idem : W.hostLoopProj.flat * W.hostLoopProj.flat = W.hostLoopProj.flat := by
  have e := congrArg (fun f => mat (BalObj.hom f)) W.whole.loopProjH_idem
  simp only [bal_mat_comp] at e
  exact e

theorem loopFlatGrade_herm (g : Ks.KR.ι × Ks.KL.ι) : ((loopFlatGrade W) g)ᴴ = (loopFlatGrade W) g := by
  exact (bal_mat_adjoint _).symm.trans (congrArg (fun f => mat (BalObj.hom f)) (W.piece g).adjoint_loopProjH)

theorem loopFlatGrade_idem (g : Ks.KR.ι × Ks.KL.ι) :
    (loopFlatGrade W) g * (loopFlatGrade W) g = (loopFlatGrade W) g := by
  have e := congrArg (fun f => mat (BalObj.hom f)) (W.piece g).loopProjH_idem
  simp only [bal_mat_comp] at e
  exact e

include laws hstd in
/-- **The support of the loops of grade `g`, read flat**: `M (1 ⊗ Λ_g) Mᴴ u`, through the symmetry of the cup for the
loop projection and the grades. -/
theorem flatSupport_eq (g : Ks.KR.ι × Ks.KL.ι) :
    hostStateVec Ks.host (W.support g) = hostFlatMul Ks.host *
      ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ (loopFlatGrade W) g) * (hostFlatMul Ks.host)ᴴ *
        hostFlatUnit Ks.host := by
  have h := hostStateVec_cup Ks.host ((W.piece (-g)).loopProjH) ((W.piece g).loopProjH)
  have hs : W.support g = (Ks.host.unit ≫ (BalObj.monoidalDagger Aw).adjoint Ks.host.mul) ≫
      ((W.piece (-g)).loopProjH ⊗ₘ (W.piece g).loopProjH) ≫ Ks.host.mul := rfl
  rw [hs]
  refine h.trans ?_
  have hP : (hostFlatProj Ks.host (-g) ⊗ₖ (1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ)) *
      ((hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host) =
      ((1 : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ) ⊗ₖ hostFlatProj Ks.host g) *
      ((hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host) := by
    have h0 := gradedCup_grade (hostFlatGraded Ks.host laws hstd) g
    rw [Matrix.mul_assoc, Matrix.mul_assoc] at h0
    exact h0
  have hΛ := hostFlat_loop_cup W.hostLoopProj
  have key := cup_loop_grade ((hostFlatMul Ks.host)ᴴ * hostFlatUnit Ks.host) W.hostLoopProj.flat
    (hostFlatProj Ks.host g) (hostFlatProj Ks.host (-g)) hP
    (by simpa only [Matrix.mul_assoc] using hΛ) (loopFlat_idem W) ((loopFlat_comm W) g)
    ((hostFlatGraded Ks.host laws hstd).P_idem g)
  rw [← (loopFlatGrade_eq' W), ← (loopFlatGrade_eq' W), ← (loopFlatGrade_eq W)] at key
  change hostFlatMul Ks.host * ((loopFlatGrade W) (-g) ⊗ₖ (loopFlatGrade W) g) * (hostFlatMul Ks.host)ᴴ *
    hostFlatUnit Ks.host = _
  simp only [Matrix.mul_assoc] at key ⊢
  rw [key]

/-- The columns of the flat loop projection of grade `g`. -/
def loopColumn (g : Ks.KR.ι × Ks.KL.ι) (j : Ks.host.H.bo.bim.ι) : Matrix Ks.host.H.bo.bim.ι Unit ℂ :=
  (loopFlatGrade W) g * Matrix.of fun i (_ : Unit) => if i = j then (1 : ℂ) else 0

theorem loopColumn_apply (g : Ks.KR.ι × Ks.KL.ι) (j i : Ks.host.H.bo.bim.ι) :
    (loopColumn W) g j i () = (loopFlatGrade W) g i j := by
  simp [loopColumn, Matrix.mul_apply]

theorem sum_loopColumn (g : Ks.KR.ι × Ks.KL.ι) :
    ∑ j, (loopColumn W) g j * ((loopColumn W) g j)ᴴ = (loopFlatGrade W) g := by
  conv_rhs => rw [← (loopFlatGrade_idem W) g]
  conv_rhs => rw [← congrArg ((loopFlatGrade W) g * ·) ((loopFlatGrade_herm W) g)]
  ext i i'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, (loopColumn_apply W), Fintype.sum_unique]

theorem loopFlatGrade_loopColumn (g : Ks.KR.ι × Ks.KL.ι) (j : Ks.host.H.bo.bim.ι) :
    (loopFlatGrade W) g * (loopColumn W) g j = (loopColumn W) g j := by
  unfold loopColumn
  rw [← Matrix.mul_assoc, (loopFlatGrade_idem W)]

/-- **The left multiplications by the columns of the flat loop projection of grade `g`.** -/
def loopFrame (g : Ks.KR.ι × Ks.KL.ι) (j : Ks.host.H.bo.bim.ι) : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ :=
  frobeniusLeftAction (hostFlatMul Ks.host) ((loopColumn W) g j)

/-- **The columns of the flat loop projection of grade `g` give a Parseval family of the loops of grade `g`.** -/
theorem isParseval_loopFrame (g : Ks.KR.ι × Ks.KL.ι) :
    IsParseval (loopGrade (A := hostMatchingCut Ks.host laws hstd) (hostLoopAlgebra W.hostLoopProj laws hstd) g)
      (loopFrame W g) := by
  set Fg := hostFlatGraded Ks.host laws hstd
  have hlaws := hostFlat_laws Ks.host laws
  have hPi : hostFlatProj Ks.host g * hostFlatProj Ks.host g = hostFlatProj Ks.host g := by
    rw [hostFlatProj_mul, ite_eq_left rfl]
  have hΛP : ∀ j, W.hostLoopProj.flat * loopColumn W g j = loopColumn W g j ∧
      hostFlatProj Ks.host g * loopColumn W g j = loopColumn W g j := by
    intro j
    have hc := loopFlatGrade_loopColumn W g j
    constructor
    · calc W.hostLoopProj.flat * loopColumn W g j
          = W.hostLoopProj.flat * (loopFlatGrade W g * loopColumn W g j) := by rw [hc]
        _ = (W.hostLoopProj.flat * W.hostLoopProj.flat) * hostFlatProj Ks.host g * loopColumn W g j := by
          rw [loopFlatGrade_eq' W g]; simp only [Matrix.mul_assoc]
        _ = loopFlatGrade W g * loopColumn W g j := by
          rw [loopFlat_idem W, loopFlatGrade_eq' W g]
        _ = loopColumn W g j := hc
    · calc hostFlatProj Ks.host g * loopColumn W g j
          = hostFlatProj Ks.host g * (loopFlatGrade W g * loopColumn W g j) := by rw [hc]
        _ = (hostFlatProj Ks.host g * hostFlatProj Ks.host g) * W.hostLoopProj.flat * loopColumn W g j := by
          rw [loopFlatGrade_eq W g]; simp only [Matrix.mul_assoc]
        _ = loopFlatGrade W g * loopColumn W g j := by
          rw [hPi, loopFlatGrade_eq W g]
        _ = loopColumn W g j := hc
  refine ⟨fun j => ⟨⟨_, (hΛP j).1, rfl⟩, Fg.leftAction_mem_part (hΛP j).2⟩, ?_⟩
  rintro x ⟨hxL, hxg⟩
  obtain ⟨v, hv, rfl⟩ := (mem_hostLoopAlgebra W.hostLoopProj laws hstd x).mp hxL
  obtain ⟨v', hv', hvv'⟩ := Fg.mem_part.mp hxg
  have hinj : v' = v := by
    have e : frobeniusLeftAction (hostFlatMul Ks.host) v' * hostFlatUnit Ks.host =
        frobeniusLeftAction (hostFlatMul Ks.host) v * hostFlatUnit Ks.host := congrArg (· * hostFlatUnit Ks.host) hvv'
    rwa [leftAction_unit hlaws, leftAction_unit hlaws] at e
  subst hinj
  have hP' : hostFlatProj Ks.host g * v' = v' := hv'
  have hgv : loopFlatGrade W g * v' = v' := by
    rw [loopFlatGrade_eq W g, Matrix.mul_assoc, hv, hP']
  show ∑ j, ((loopFrame W g j)ᴴ * frobeniusLeftAction (hostFlatMul Ks.host) v').trace • loopFrame W g j =
    frobeniusLeftAction (hostFlatMul Ks.host) v'
  have htr : ∀ j, ((loopFrame W g j)ᴴ * frobeniusLeftAction (hostFlatMul Ks.host) v').trace =
      ((loopColumn W g j)ᴴ * v') () () := fun j => trace_leftAction_inner hlaws Fg.std _ _
  have hsum : ∑ j, ((loopColumn W g j)ᴴ * v') () () • loopColumn W g j = v' := by
    calc ∑ j, ((loopColumn W g j)ᴴ * v') () () • loopColumn W g j
        = ∑ j, loopColumn W g j * ((loopColumn W g j)ᴴ * v') :=
          Finset.sum_congr rfl fun j _ => (GradedFrobenius.col_mul_scalar _ _).symm
      _ = (∑ j, loopColumn W g j * (loopColumn W g j)ᴴ) * v' := by
          rw [Matrix.sum_mul]; simp only [Matrix.mul_assoc]
      _ = v' := by rw [sum_loopColumn W g, hgv]
  calc ∑ j, ((loopFrame W g j)ᴴ * frobeniusLeftAction (hostFlatMul Ks.host) v').trace • loopFrame W g j
      = ∑ j, frobeniusLeftAction (hostFlatMul Ks.host) (((loopColumn W g j)ᴴ * v') () () • loopColumn W g j) :=
        Finset.sum_congr rfl fun j _ => by rw [htr j, leftAction_smul]; rfl
    _ = frobeniusLeftAction (hostFlatMul Ks.host) v' := by rw [← leftAction_sum, hsum]

include laws hstd in
/-- **The frame operator of the loops of grade `g` is the left multiplication by the flat support of grade `g`.** -/
theorem frameOp_loopFrame (g : Ks.KR.ι × Ks.KL.ι) :
    frameOp ((loopFrame W) g) =
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (W.support g)) := by
  set Fg := hostFlatGraded Ks.host laws hstd
  have e : ∀ j, (frobeniusLeftAction (hostFlatMul Ks.host) (loopColumn W g j))ᴴ *
      frobeniusLeftAction (hostFlatMul Ks.host) (loopColumn W g j) =
      frobeniusLeftAction (hostFlatMul Ks.host)
        ((frobeniusLeftAction (hostFlatMul Ks.host) (loopColumn W g j))ᴴ * loopColumn W g j) :=
    fun j => Fg.leftAction_conjTranspose_mul _ _
  have hcol := column_unit Fg.laws Fg.std (loopFlatGrade W g) (loopColumn W g) (sum_loopColumn W g)
  have hs := flatSupport_eq W laws hstd g
  unfold frameOp loopFrame
  rw [Finset.sum_congr rfl fun j _ => e j, ← leftAction_sum]
  congr 1
  exact (hs.trans hcol).symm

/-- The scale `d_B k²` of the supports. -/
def supportScale : ℝ := W.V.dB * W.k ^ 2

theorem supportScale_pos : 0 < (supportScale W) := by
  have hk : W.k ≠ 0 := by
    intro h
    have e := W.k_mul
    rw [h, Complex.ofReal_zero, zero_mul] at e
    exact zero_ne_one e
  exact mul_pos W.V.dB_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk)))

theorem supportScale_coe : (((supportScale W) : ℝ) : ℂ) = (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 := by
  unfold supportScale
  push_cast
  ring

/-- **The scaled support is an idempotent for the host product**: `(d_B k² s_g)(d_B k² s_g) = d_B k² s_g`. -/
theorem support_scaled_idem (g : Ks.KR.ι × Ks.KL.ι) :
    (((supportScale W) : ℂ) • W.support g) ≫ stateRMul Ks.hostMul (((supportScale W) : ℂ) • W.support g) =
      ((supportScale W) : ℂ) • W.support g := by
  have h := W.support_mul_self W.centre_facts g
  have hc : ((supportScale W) : ℂ) ≠ 0 := by exact_mod_cast (supportScale_pos W).ne'
  have hR : stateRMul Ks.hostMul (((supportScale W) : ℂ) • W.support g) =
      ((supportScale W) : ℂ) • stateRMul Ks.hostMul (W.support g) := by
    unfold stateRMul
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  rw [hR, Linear.smul_comp, Linear.comp_smul, h, smul_smul, smul_smul, ← (supportScale_coe W), mul_assoc,
    mul_inv_cancel₀ hc, mul_one]

include laws hstd in
/-- The scaled frame operator of the loops of grade `g` is the left multiplication by the scaled support. -/
theorem smul_frameOp_loopFrame (g : Ks.KR.ι × Ks.KL.ι) :
    ((supportScale W : ℂ)) • frameOp (loopFrame W g) =
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host ((supportScale W : ℂ) • W.support g)) :=
  ((congrArg (_ • ·) (frameOp_loopFrame W laws hstd g)).trans (leftAction_smul _ _).symm).trans
    (congrArg (frobeniusLeftAction (hostFlatMul Ks.host)) (hostStateVec_smul _ _ _).symm)

include laws hstd in
/-- **After scaling by `d_B k²`, the frame operator of the loops of grade `g` is an idempotent.** -/
theorem frameOp_loopFrame_idem (g : Ks.KR.ι × Ks.KL.ι) :
    (((supportScale W) : ℂ) • frameOp ((loopFrame W) g)) * (((supportScale W) : ℂ) • frameOp ((loopFrame W) g)) =
      ((supportScale W) : ℂ) • frameOp ((loopFrame W) g) := by
  have h := congrArg (hostStateVec Ks.host) ((support_scaled_idem W) g)
  have h2 := (hostStateVec_rmul Ks.host _ _).symm.trans h
  rw [smul_frameOp_loopFrame W laws hstd g, ← leftAction_leftAction (hostFlat_laws Ks.host laws)]
  exact congrArg (frobeniusLeftAction (hostFlatMul Ks.host)) h2

/-- **The support of the loops of grade `g` is natural for both strands.** -/
theorem support_natural (g : Ks.KR.ι × Ks.KL.ι) (p : Bool) : (Cr.Xs p).Natural (W.support g) := by
  have hpiece : ∀ h, (Cr.Xs p).Natural (W.piece h).loopProjH := fun h => by
    rw [W.piece_loopProjH_eq]
    exact natural_comp (Cr.strand_natural_hostProj p h) (W.loopProjH_natural p)
  exact natural_comp (natural_comp (Cr.strand_natural_hostUnit p) (natural_adjoint (Cr.strand_natural_hostMul p)))
    (natural_comp (natural_tensorHom (hpiece (-g)) (hpiece g)) (Cr.strand_natural_hostMul p))


end Cut


/-! ### The frame law at a centre-refined cut -/

section Refined

open SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_smul)

attribute [local instance] StrandComponent.positionGroup

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Fc : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {Rr : Fc.SlotResolution sort k} (A : CentreRefinedCut Rr)

/-- **The block units split the natural idempotent loops of grade zero** at a centre-refined cut: every state of the
host natural for both strands, fixed by the loop projection of grade zero and idempotent for the host product, has a
value whose left multiplication, cut by a block unit `p_a` on both sides, is `0` or `p_a`. -/
def BlocksSplitNatural (Z : CentralBlocks (hostMatchingCut A.Ks.host A.hostLaws A.hostStd)) : Prop :=
  ∀ (a : Fin Z.r) (s : 𝟙_ (BalObj (openedLetters A.Dl)) ⟶ A.Ks.hostObj), (∀ p, (A.Cr.Xs p).Natural s) →
    s ≫ (A.W.piece 0).loopProjH = s → s ≫ stateRMul A.Ks.hostMul s = s →
    let e : Matrix (hostMatchingCut A.Ks.host A.hostLaws A.hostStd).ι
        (hostMatchingCut A.Ks.host A.hostLaws A.hostStd).ι ℂ :=
      frobeniusLeftAction (hostFlatMul A.Ks.host) (hostStateVec A.Ks.host s)
    Z.p a * e * Z.p a = 0 ∨ Z.p a * e * Z.p a = Z.p a

/-- **The frame law of the loops at a centre-refined cut** (Lemma 15.17(b), Step 4): for block units `p_a` of the cut
algebra lying in the loop algebra and splitting the natural idempotent loops of grade zero, over every orthonormal basis
`u` of a nonzero `L_{ag}`, `Σ_k u_k u_kᴴ = Σ_k u_kᴴ u_k = (d_B k²)⁻¹ p_a`: the frame law with the one constant
`d_B k²` of the vacuum, for all summands and grades. -/
theorem refined_frameLoops (Z : CentralBlocks (hostMatchingCut A.Ks.host A.hostLaws A.hostStd))
    (hblock : ∀ a, Z.p a ∈ hostLoopAlgebra A.W.hostLoopProj A.hostLaws A.hostStd)
    (hsplit : BlocksSplitNatural A Z) :
    FrameLoops Z (hostLoopAlgebra A.W.hostLoopProj A.hostLaws A.hostStd) (A.W.V.dB * A.W.k ^ 2) := by
  have hw : A.W.V.dB * A.W.k ^ 2 = supportScale A.W := rfl
  rw [hw]
  have hsp : ∀ a g, LoopSystem.loopSpace Z (hostLoopAlgebra A.W.hostLoopProj A.hostLaws A.hostStd) a g ≠ ⊥ →
      Z.p a * ((supportScale A.W : ℂ) • frameOp (ι := (hostMatchingCut A.Ks.host A.hostLaws A.hostStd).ι)
        (loopFrame A.W g)) * Z.p a = 0 ∨
        Z.p a * ((supportScale A.W : ℂ) • frameOp (ι := (hostMatchingCut A.Ks.host A.hostLaws A.hostStd).ι)
          (loopFrame A.W g)) * Z.p a = Z.p a := by
    intro a g _
    have hfix : ((supportScale A.W : ℂ) • A.W.support g) ≫ (A.W.piece 0).loopProjH =
        (supportScale A.W : ℂ) • A.W.support g := by
      rw [Linear.smul_comp, A.W.support_loop g]
    have h := hsplit a ((supportScale A.W : ℂ) • A.W.support g) (fun p => natural_smul _ (support_natural A.W g p))
      hfix (support_scaled_idem A.W g)
    have e : (supportScale A.W : ℂ) • frameOp (ι := (hostMatchingCut A.Ks.host A.hostLaws A.hostStd).ι)
        (loopFrame A.W g) = (frobeniusLeftAction (hostFlatMul A.Ks.host)
          (hostStateVec A.Ks.host ((supportScale A.W : ℂ) • A.W.support g)) :
            Matrix (hostMatchingCut A.Ks.host A.hostLaws A.hostStd).ι
              (hostMatchingCut A.Ks.host A.hostLaws A.hostStd).ι ℂ) :=
      smul_frameOp_loopFrame A.W A.hostLaws A.hostStd g
    have key := congrArg (fun M => Z.p a * M * Z.p a) e
    rcases h with h | h
    · exact Or.inl (key.trans h)
    · exact Or.inr (key.trans h)
  intro a g hlive n u hmem hu hspan
  exact loopFrameLaw_of_frameOps hblock (supportScale_pos A.W) (fun g => loopFrame A.W g)
    (fun g => isParseval_loopFrame A.W A.hostLaws A.hostStd g) hsp a g hlive n u hmem hu hspan

end Refined

end SymPlGH.Paper.Section15
