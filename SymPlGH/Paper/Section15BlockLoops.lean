module

public import SymPlGH.Paper.Section15RefinedBlocks
public import SymPlGH.Paper.Section15PairGramState
public import SymPlGH.Evaluation.Odd.Fine.BalancedStates

/-!
# The loops at a summand and the count of the comparison code

Let the block units `p_a` of a matching-cut algebra be given, and let the loops be a star subalgebra `L`.

* `mul_block_mem_loopSpace_of_comm`: if `p_a` is a loop that commutes with every loop, then for a loop `x` of grade
  `g`, `x p_a` is a loop of grade `g` at the summand `a`; so the frame operator of a Parseval family of the loops of
  grade `g`, cut by `p_a`, is `0` when there is no loop of grade `g` at `a` (`blockCut_frameOp_eq_zero`).

At a cut with crossings and a vacuum `W`, for a state `c` of the host:

* `loop_lmul_eq_rmul`: **a state of the vacuum that the host passes literally in the passing slot commutes with the
  loops**: `Λ L_c = Λ R_c`, from the crossed centrality of the loops (`whole_crossed`). This is the step "a loop commutes
  with every `p_i`" of the paper, from the passage of the summands (15.summandpass for `X = C`);
* `leftAction_comm_loop`: read flat, the left multiplication by the value of `c` commutes with the loop algebra;
* `hostStateVec_injective`: a state of the host is determined by its value;
* `support_frame_state`: **the frame law at a summand in the form of states**: with `L(ĉ) = p_a`, `c s_g = ζ c` with
  `ζ = (d_B k²)⁻¹` when there is a loop of grade `g` at `a` and `ζ = 0` otherwise;
* `jCutLawInputs_n_eq_card`: **the number of the comparison code is the number of grades with a loop at a summand**:
  `n = |Γ_a|` for every summand `a`, from the Gram `ν ν^* = n J′` of the product of the pairs
  (`jMul_gram_eq_sum_sq`), the constant of the frame law being the scale `d_B k²` of the product.

Paper: Lemma 15.17(b), Section 15.12, Step 4 (a loop commutes with every `p_i`; the frame law) and step (5a) (the Gram
of the product of the pairs counts the grades with a loop).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.CopyPartition SymPlGH.Evaluation.Symmetric SymPlGH SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

/-! ### Loops at a summand that commutes with the loops -/

section Abstract

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}

/-- **A loop cut by a block unit commuting with the loops is a loop at the summand.** -/
theorem mul_block_mem_loopSpace_of_comm {a : Fin Z.r} (hblock : Z.p a ∈ L)
    (hcomm : ∀ x ∈ L, Z.p a * x = x * Z.p a) {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ loopGrade L g) :
    x * Z.p a ∈ LoopSystem.loopSpace Z L a g := by
  have e := hcomm x hx.1
  refine ⟨?_, MulMemClass.mul_mem hx.1 hblock, ?_, ?_⟩
  · have h := A.mul_mem hx.2 (Z.central a).1
    rwa [add_zero] at h
  · rw [← e, ← Matrix.mul_assoc, Z.idem]
  · rw [Matrix.mul_assoc, Z.idem]

/-- **Without a loop of grade `g` at the summand `a`, the frame operator of the loops of grade `g` cut by `p_a` is
zero.** -/
theorem blockCut_frameOp_eq_zero {a : Fin Z.r} (hblock : Z.p a ∈ L) (hcomm : ∀ x ∈ L, Z.p a * x = x * Z.p a)
    {g : A.G} {κ : Type} [Fintype κ] {w : κ → Matrix A.ι A.ι ℂ} (hw : IsParseval (loopGrade L g) w)
    (hbot : LoopSystem.loopSpace Z L a g = ⊥) :
    Z.p a * frameOp w * Z.p a = 0 := by
  have hj : ∀ j, w j * Z.p a = 0 := fun j => by
    have h := mul_block_mem_loopSpace_of_comm hblock hcomm (hw.1 j)
    rw [hbot] at h
    exact (Submodule.mem_bot ℂ).mp h
  unfold frameOp
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : Z.p a * ((w j)ᴴ * w j) * Z.p a = (w j * Z.p a)ᴴ * (w j * Z.p a) := by
    rw [conjTranspose_mul, Z.herm]
    simp only [Matrix.mul_assoc]
  rw [e, hj, Matrix.mul_zero]

end Abstract

/-! ### At a cut -/

section Cut

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **A state of the vacuum passed literally by the host commutes with the loops** (Lemma 15.17(b), Step 4): if
`c e = c` and the host cable passes `c` literally in the passing slot, then `Λ L_c = Λ R_c`. -/
theorem loop_lmul_eq_rmul {c : 𝟙_ C ⟶ K.hostObj} (hcv : c ≫ W.V.e = c)
    (hpass : (λ_ K.hostObj).inv ≫ (c ▷ K.hostObj) ≫ Cr.hostCable = (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ c)) :
    W.whole.loopProjH ≫ stateLMul K.hostMul c = W.whole.loopProjH ≫ stateRMul K.hostMul c := by
  have key : (c ⊗ₘ W.whole.loopProjH) ≫ K.hostMul = (c ⊗ₘ W.whole.loopProjH) ≫ Cr.hostCable ≫ K.hostMul := by
    have e : c ⊗ₘ W.whole.loopProjH = (c ⊗ₘ 𝟙 K.hostObj) ≫ (W.V.e ⊗ₘ W.whole.loopProjH) := by
      rw [tensorHom_comp_tensorHom, hcv, Category.id_comp]
    rw [e]
    simp only [Category.assoc]
    rw [W.whole_crossed]
  unfold stateLMul stateRMul
  calc W.whole.loopProjH ≫ (λ_ K.hostObj).inv ≫ (c ▷ K.hostObj) ≫ K.hostMul
      = (λ_ K.hostObj).inv ≫ (c ⊗ₘ W.whole.loopProjH) ≫ K.hostMul := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def'_assoc]
    _ = (λ_ K.hostObj).inv ≫ (c ⊗ₘ W.whole.loopProjH) ≫ Cr.hostCable ≫ K.hostMul := by rw [key]
    _ = W.whole.loopProjH ≫ ((λ_ K.hostObj).inv ≫ (c ▷ K.hostObj) ≫ Cr.hostCable) ≫ K.hostMul := by
        rw [MonoidalCategory.tensorHom_def']
        simp only [Category.assoc]
        rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    _ = W.whole.loopProjH ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ c) ≫ K.hostMul := by
        rw [hpass, Category.assoc]

end Cut

/-! ### Read flat -/

section Flat

variable {Kk : Type} [Ring Kk] [Algebra ℂ Kk] [StarRing Kk] {Fr : RefFrobenius Kk} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- **A state of a host is determined by its value.** -/
theorem hostStateVec_injective (Hs : GradedHost (BalObj.monoidalDagger Aw) Γ) {s t : 𝟙_ (BalObj Aw) ⟶ Hs.H}
    (h : hostStateVec Hs s = hostStateVec Hs t) : s = t := by
  apply state_ext_unitVec
  funext i
  have e := congrFun (congrFun h i) ()
  simp only [hostStateVec, Matrix.mul_apply, refOne, Matrix.of_apply] at e
  simp only [Matrix.mulVec, dotProduct, unitVec]
  exact e

end Flat

section CutFlat

attribute [local instance] StrandComponent.positionGroup

variable {Kk : Type} [Ring Kk] [Algebra ℂ Kk] [StarRing Kk] {Fr : RefFrobenius Kk} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)

theorem frobRight_smul' {X : Type} [Fintype X] (m : Matrix X (X × X) ℂ) (a : ℂ) (b : Matrix X Unit ℂ) :
    frobRight m (a • b) = a • frobRight m b := by
  ext i j
  simp only [frobRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

include W in
/-- The right multiplication by a state, read flat, is the right multiplication by its value. -/
theorem mat_stateRMul_eq (s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj) :
    mat (BalObj.hom (stateRMul Ks.hostMul s)) = frobRight (hostFlatMul Ks.host) (hostStateVec Ks.host s) := by
  have h := mat_stateRMul W s
  have hk : (W.k : ℂ) ≠ 0 := by
    intro h0
    have := W.k_mul
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hcol : vecCol (scaledStateVec W s) = (W.k : ℂ) • hostStateVec Ks.host s := by
    ext i u
    simp only [vecCol, scaledStateVec, Matrix.of_apply, Pi.smul_apply, hostStateVec,
      Matrix.mulVec, dotProduct, unitVec, smul_eq_mul]
    show _ = (W.k : ℂ) * (mat (BalObj.hom s) * refOne Fr) i u
    simp only [Matrix.mul_apply, refOne, Matrix.of_apply]
  have h2 : (W.k : ℂ) • mat (BalObj.hom (stateRMul Ks.hostMul s)) =
      (W.k : ℂ) • frobRight (hostFlatMul Ks.host) (hostStateVec Ks.host s) :=
    h.trans ((congrArg (frobRight (hostFlatMul Ks.host)) hcol).trans (frobRight_smul' _ _ _))
  exact smul_right_injective _ hk h2

include laws in
/-- **Read flat, a state of the vacuum passed literally by the host commutes with the loop algebra.** -/
theorem leftAction_comm_loop {c : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj} (hcv : c ≫ W.V.e = c)
    (hpass : (λ_ Ks.hostObj).inv ≫ (c ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c))
    {x : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ} (hx : x ∈ hostLoopAlgebra W.hostLoopProj laws hstd) :
    frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * x =
      x * frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) := by
  obtain ⟨v, hv, rfl⟩ := (mem_hostLoopAlgebra W.hostLoopProj laws hstd x).mp hx
  have hlaws := hostFlat_laws Ks.host laws
  obtain ⟨Ml, hMl⟩ : ∃ M : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ,
      M = frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) := ⟨_, rfl⟩
  have hL : Ml = mat (BalObj.hom (stateLMul Ks.hostMul c)) := hMl.trans (mat_stateLMul_eq W c).symm
  obtain ⟨Mr, hMr⟩ : ∃ M : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ,
      M = frobRight (hostFlatMul Ks.host) (hostStateVec Ks.host c) := ⟨_, rfl⟩
  have hR : Mr = mat (BalObj.hom (stateRMul Ks.hostMul c)) := hMr.trans (mat_stateRMul_eq W c).symm
  have e : Ml * W.hostLoopProj.flat = Mr * W.hostLoopProj.flat := by
    have h := congrArg (fun f => mat (BalObj.hom f)) (loop_lmul_eq_rmul W hcv hpass)
    simp only [bal_mat_comp] at h
    rw [hL, hR]
    exact h
  have ev : Ml * v = frobeniusLeftAction (hostFlatMul Ks.host) v * hostStateVec Ks.host c := by
    calc Ml * v = Ml * (W.hostLoopProj.flat * v) := by rw [hv]
      _ = Mr * (W.hostLoopProj.flat * v) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e]
      _ = Mr * v := by rw [hv]
      _ = _ := by rw [hMr]; exact (leftAction_mul_eq_frobRight_mul _ _).symm
  rw [← leftAction_leftAction hlaws, ← hMl, ev, leftAction_leftAction hlaws, hMl]


include laws in
/-- An idempotent state reads as an idempotent: `c ≫ R_c = c` when `L(ĉ)` is idempotent. -/
theorem state_idem_of_leftAction {c : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (h : frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) *
        frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) =
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c)) :
    c ≫ stateRMul Ks.hostMul c = c := by
  apply hostStateVec_injective Ks.host
  refine (hostStateVec_rmul Ks.host c c).trans ?_
  calc frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * hostStateVec Ks.host c
      = frobeniusLeftAction (hostFlatMul Ks.host)
          (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * hostStateVec Ks.host c) *
          hostFlatUnit Ks.host := (leftAction_unit_eq Ks.host laws _).symm
    _ = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) *
          frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c)) * hostFlatUnit Ks.host := by
        rw [leftAction_leftAction (hostFlat_laws Ks.host laws)]
    _ = hostStateVec Ks.host c := by rw [h, leftAction_unit_eq Ks.host laws]

include laws in
/-- **The value of a right multiplication of a state is a multiple of the state** when the left multiplications
are: if `L(ĉ) L(t̂) = ζ L(ĉ)`, then `c ≫ R_t = ζ c`. -/
theorem state_rmul_eq_smul {c t : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj} {ζ : ℂ}
    (h : frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) *
        frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host t) =
      ζ • frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c)) :
    c ≫ stateRMul Ks.hostMul t = ζ • c := by
  apply hostStateVec_injective Ks.host
  refine (hostStateVec_rmul Ks.host c t).trans ?_
  refine Eq.trans ?_ (hostStateVec_smul Ks.host ζ c).symm
  calc frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * hostStateVec Ks.host t
      = frobeniusLeftAction (hostFlatMul Ks.host)
          (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * hostStateVec Ks.host t) *
          hostFlatUnit Ks.host := (leftAction_unit_eq Ks.host laws _).symm
    _ = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) *
          frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host t)) * hostFlatUnit Ks.host := by
        rw [leftAction_leftAction (hostFlat_laws Ks.host laws)]
    _ = frobeniusLeftAction (hostFlatMul Ks.host) (ζ • hostStateVec Ks.host c) * hostFlatUnit Ks.host := by
        rw [h, leftAction_smul]
    _ = ζ • hostStateVec Ks.host c := leftAction_unit_eq Ks.host laws _

variable (Z : CentralBlocks (hostMatchingCut Ks.host laws hstd))

/-- The hypothesis that the block unit `p_a` splits the natural idempotent loops of grade zero: every state of the
host natural for both strands, fixed by the loop projection of grade zero and idempotent, has a value whose left
multiplication, cut by `p_a`, is `0` or `p_a`. -/
def BlockSplitsNatural (a : Fin Z.r) : Prop :=
  ∀ s : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj, (∀ p, (Cr.Xs p).Natural s) → s ≫ (W.piece 0).loopProjH = s →
    s ≫ stateRMul Ks.hostMul s = s →
    let e : Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ :=
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host s)
    Z.p a * e * Z.p a = 0 ∨ Z.p a * e * Z.p a = Z.p a

/-- The frame number of the summand `a` at the grade `g`: `(d_B k²)⁻¹` when there is a loop of grade `g` at `a`,
and `0` otherwise. -/
def frameNumber (a : Fin Z.r) (g : Ks.KR.ι × Ks.KL.ι) : ℂ :=
  if LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g = ⊥ then 0 else ((supportScale W : ℂ))⁻¹

theorem frameNumber_of_bot {a : Fin Z.r} {g : Ks.KR.ι × Ks.KL.ι}
    (h : LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g = ⊥) :
    frameNumber W laws hstd Z a g = 0 := by
  simp [frameNumber, h]

theorem frameNumber_of_ne_bot {a : Fin Z.r} {g : Ks.KR.ι × Ks.KL.ι}
    (h : LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥) :
    frameNumber W laws hstd Z a g = ((supportScale W : ℂ))⁻¹ := by
  simp [frameNumber, h]

/-- **The frame law at a summand** (Lemma 15.17(b), Step 4), on matrices: for a block unit commuting with the loops,
`p_a L(ŝ_g) = ζ p_a` with the frame number `ζ`. -/
theorem block_mul_support (hblock : ∀ b, Z.p b ∈ hostLoopAlgebra W.hostLoopProj laws hstd) {a : Fin Z.r}
    (hsplit : BlockSplitsNatural W laws hstd Z a)
    (hcomm : ∀ x : Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ,
      x ∈ hostLoopAlgebra W.hostLoopProj laws hstd → Z.p a * x = x * Z.p a) (g : Ks.KR.ι × Ks.KL.ι) :
    Z.p a * (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (W.support g)) :
        Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) =
      frameNumber W laws hstd Z a g • Z.p a := by
  have hw0 : ((supportScale W : ℂ)) ≠ 0 := by exact_mod_cast (supportScale_pos W).ne'
  have hT : Z.p a * frameOp (ι := (hostMatchingCut Ks.host laws hstd).ι) (loopFrame W g) * Z.p a = frameNumber W laws hstd Z a g • Z.p a := by
    by_cases hbot : LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g = ⊥
    · rw [frameNumber_of_bot W laws hstd Z hbot, zero_smul]
      exact blockCut_frameOp_eq_zero (hblock a) hcomm (isParseval_loopFrame W laws hstd g) hbot
    · rw [frameNumber_of_ne_bot W laws hstd Z hbot]
      have hfix : ((supportScale W : ℂ) • W.support g) ≫ (W.piece 0).loopProjH =
          (supportScale W : ℂ) • W.support g := by
        rw [Linear.smul_comp, W.support_loop g]
      have h := hsplit ((supportScale W : ℂ) • W.support g)
        (fun p => DetectorPassage.natural_smul _ (support_natural W g p)) hfix (support_scaled_idem W g)
      have e : (supportScale W : ℂ) • frameOp (ι := (hostMatchingCut Ks.host laws hstd).ι) (loopFrame W g) =
          (frobeniusLeftAction (hostFlatMul Ks.host)
            (hostStateVec Ks.host ((supportScale W : ℂ) • W.support g)) :
              Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) :=
        smul_frameOp_loopFrame W laws hstd g
      have key := congrArg (fun M => Z.p a * M * Z.p a) e
      have hsp : Z.p a * ((supportScale W : ℂ) • frameOp (ι := (hostMatchingCut Ks.host laws hstd).ι)
            (loopFrame W g)) * Z.p a = 0 ∨
          Z.p a * ((supportScale W : ℂ) • frameOp (ι := (hostMatchingCut Ks.host laws hstd).ι)
            (loopFrame W g)) * Z.p a = Z.p a := by
        rcases h with h | h
        · exact Or.inl (key.trans h)
        · exact Or.inr (key.trans h)
      exact blockCut_frameOp_eq hw0 (isParseval_loopFrame W laws hstd g) hsp hbot
  have hmem : (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (W.support g)) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) ∈
      hostLoopAlgebra W.hostLoopProj laws hstd :=
    (mem_hostLoopAlgebra W.hostLoopProj laws hstd _).mpr ⟨_, (stateVec_fixed W (W.support_loop g)).2, rfl⟩
  have hLs : (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host (W.support g)) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) =
      frameOp (ι := (hostMatchingCut Ks.host laws hstd).ι) (loopFrame W g) := (frameOp_loopFrame W laws hstd g).symm
  rw [← Z.idem a, Matrix.mul_assoc, hcomm _ hmem, ← Matrix.mul_assoc, hLs, hT, Z.idem a]

/-- **The frame law at a summand in the form of states** (Lemma 15.17(b), Step 4): for a state `c` of the vacuum
passed literally by the host with `L(ĉ) = p_a`, `c s_g = ζ c` with the frame number `ζ`. -/
theorem support_frame_state (hblock : ∀ b, Z.p b ∈ hostLoopAlgebra W.hostLoopProj laws hstd) {a : Fin Z.r}
    (hsplit : BlockSplitsNatural W laws hstd Z a) {c : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (hca : Z.p a = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ))
    (hcv : c ≫ W.V.e = c)
    (hpass : (λ_ Ks.hostObj).inv ≫ (c ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c))
    (g : Ks.KR.ι × Ks.KL.ι) :
    c ≫ stateRMul Ks.hostMul (W.support g) = frameNumber W laws hstd Z a g • c := by
  have hcomm : ∀ x : Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ,
      x ∈ hostLoopAlgebra W.hostLoopProj laws hstd → Z.p a * x = x * Z.p a := by
    intro x hx
    rw [hca]
    exact leftAction_comm_loop W laws hstd hcv hpass hx
  have h := block_mul_support W laws hstd Z hblock hsplit hcomm g
  rw [hca] at h
  exact state_rmul_eq_smul laws h

/-- **The number of the comparison code is the number of grades with a loop at a summand** (Lemma 15.17(b), step
(5a)): at a cut whose total-zero pairs pass every object, if the product `ν` of the comparison code has the Gram
`ν ν^* = n J′`, then for every summand `a` whose block unit is the value of a state `c` of grade zero passed literally
by the host, `n = |{g : L_{ag} ≠ 0}|`. -/
theorem jCutLawInputs_n_eq_card (hP : Cr.PairsPass)
    (hblock : ∀ b, Z.p b ∈ hostLoopAlgebra W.hostLoopProj laws hstd) {a : Fin Z.r}
    (hsplit : BlockSplitsNatural W laws hstd Z a) {c : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (hca : Z.p a = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ))
    (hcl : c ≫ (W.piece 0).loopProjH = c)
    (hpass : (λ_ Ks.hostObj).inv ≫ (c ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c))
    {n : ℂ} (hn : (BalObj.monoidalDagger Aw).adjoint W.jMul ≫ W.jMul = n • W.jUncutRange) :
    n = ((Finset.univ.filter fun g =>
      LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥).card : ℂ) := by
  have hcv : c ≫ W.V.e = c := W.loop_zero_vac hcl
  have hidem : c ≫ stateRMul Ks.hostMul c = c := by
    apply state_idem_of_leftAction laws
    have h := Z.idem a
    rw [hca] at h
    exact h
  have hc0 : c ≠ 0 := by
    intro h0
    apply Z.ne_zero a
    have hv : hostStateVec Ks.host c = 0 := by
      subst h0
      simp only [hostStateVec]
      exact Matrix.zero_mul _
    rw [hca, hv]
    have e1 := leftAction_smul (m := hostFlatMul Ks.host) (0 : ℂ) (0 : Matrix Ks.host.H.bo.bim.ι Unit ℂ)
    simp only [zero_smul] at e1
    exact e1
  have h := jMul_gram_eq_sum_sq hP hcl hidem hc0 _
    (support_frame_state W laws hstd Z hblock hsplit hca hcv hpass) hn
  rw [h, ← supportScale_coe W]
  have hw0 : ((supportScale W : ℂ)) ≠ 0 := by exact_mod_cast (supportScale_pos W).ne'
  have hsum : ∑ g, frameNumber W laws hstd Z a g ^ 2 =
      ((Finset.univ.filter fun g =>
        LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥).card : ℂ) *
        (((supportScale W : ℂ))⁻¹) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hb : LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g = ⊥
    · simp [frameNumber_of_bot W laws hstd Z hb, hb]
    · simp [frameNumber_of_ne_bot W laws hstd Z hb, hb]
  rw [hsum]
  field_simp

end CutFlat

end SymPlGH.Paper.Section15
