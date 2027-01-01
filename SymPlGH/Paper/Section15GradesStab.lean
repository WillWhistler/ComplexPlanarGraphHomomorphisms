module

public import SymPlGH.Paper.Section15BlockLoops
public import SymPlGH.Evaluation.Odd.Structure.StateTwoSidedCuts
public import SymPlGH.Evaluation.Odd.Fine.CutLoopNatural
public import SymPlGH.Evaluation.Odd.Selection.CentralBlocksCorner

/-!
# The grades with a loop at a summand are the grades that fix it

Let the block units `p_a` of a matching-cut algebra be given, with the loops `L`.

* `gradesWithLoopFull_eq_stabilizer`: if every grade fixing a summand has a loop there, the group of the grades with
  a loop at `a` is the stabiliser of `a`;
* `summandStabilizer_eq_of_move`: in the abelian group of the grades, two summands in one orbit have the same
  stabiliser;
* `gradesWithLoopFull_eq_of_transitive`: **so when the grades act transitively on the summands, the groups of the
  grades with a loop are one group**.

At a cut with a vacuum `W`, for a state `c` of the vacuum, natural for both strands, fixed by the loops and passed
literally by the host, whose value is the block unit `p_a`:

* `vac_lmul_eq_rmul`: the vacuum commutes with `c`, `e L_c = e R_c` (crossed centrality and the literal passage of a
  natural state in the passed slot);
* `vacTensor_cut`: `(e ⊗ X) m p (·) p = (e ⊗ X p (·) p) m`;
* `endCutCore_cut_eq_zero`: with no loop of grade `g` at `a`, the end cut `m^* (e ⊗ Λ) m` on the grade `g`, cut by
  `p_a` on both sides, is zero;
* `loopSpace_ne_bot_of_move`: **if the end cut is the diagonal cut `x ↦ Σ_b p_b x p_b` (the end cut with the
  numbering adjoined), every grade fixing the summand `a` has a loop at `a`**: a nonzero element of `p_a C_g p_a` is
  fixed by the end cut, which, without a loop of grade `g` at `a`, kills it.

Paper: Lemma 15.17(b), Section 15.12, Step 4 ("The grades with a loop": `Γ_i` is the set of the grades that fix `i`,
by the end cut and its diagonal form with the numbering adjoined).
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

/-! ### The groups of the grades with a loop -/

section Abstract

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}
  (hblock : ∀ a, Z.p a ∈ L) (hfull : FullLoops Z L)

include hblock hfull in
/-- **If every grade fixing a summand has a loop there, the grades with a loop at the summand are its
stabiliser.** -/
theorem gradesWithLoopFull_eq_stabilizer {a : Fin Z.r}
    (hstab : ∀ g, Z.move g a = a → LoopSystem.loopSpace Z L a g ≠ ⊥) :
    gradesWithLoopFull hblock hfull a = summandStabilizer Z a := by
  refine le_antisymm (gradesWithLoopFull_le_stabilizer hblock hfull a) fun g hg => ?_
  exact (mem_gradesWithLoopFull hblock hfull).mpr (hstab g hg)

/-- **Two summands in one orbit of the grades have the same stabiliser**, the group of the grades being abelian. -/
theorem summandStabilizer_eq_of_move {a b : Fin Z.r} {k : A.G} (hk : Z.move k a = b) :
    summandStabilizer Z a = summandStabilizer Z b := by
  have key : ∀ {a b : Fin Z.r} {k : A.G}, Z.move k a = b → ∀ g, Z.move g a = a → Z.move g b = b := by
    intro a b k hk g hg
    rw [← hk, Z.move_add, add_comm, ← Z.move_add, hg]
  have hk' : Z.move (-k) b = a := by rw [← hk, Z.move_add, neg_add_cancel, Z.move_zero]
  ext g
  exact ⟨fun h => key hk g h, fun h => key hk' g h⟩

include hblock hfull in
/-- **The groups of the grades with a loop are one group** when every grade fixing a summand has a loop there and
the grades act transitively on the summands. -/
theorem gradesWithLoopFull_eq_of_transitive
    (hstab : ∀ a g, Z.move g a = a → LoopSystem.loopSpace Z L a g ≠ ⊥)
    (htrans : ∀ a b : Fin Z.r, ∃ k, Z.move k a = b) (a b : Fin Z.r) :
    gradesWithLoopFull hblock hfull a = gradesWithLoopFull hblock hfull b := by
  obtain ⟨k, hk⟩ := htrans a b
  rw [gradesWithLoopFull_eq_stabilizer hblock hfull (hstab a), gradesWithLoopFull_eq_stabilizer hblock hfull (hstab b),
    summandStabilizer_eq_of_move hk]

end Abstract

/-! ### The end cut on a summand -/

section Cut

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The vacuum commutes with a natural loop state**: `e L_c = e R_c`. -/
theorem vac_lmul_eq_rmul {c : 𝟙_ C ⟶ K.hostObj} (hcn : ∀ p, (Cr.Xs p).Natural c)
    (hcl : c ≫ W.whole.loopProjH = c) :
    W.V.e ≫ stateLMul K.hostMul c = W.V.e ≫ stateRMul K.hostMul c := by
  have hx := W.whole_crossed
  have hn := Cr.hostCable_natural_state c hcn
  have e1 : W.V.e ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ c) =
      (ρ_ K.hostObj).inv ≫ (𝟙 K.hostObj ⊗ₘ c) ≫ (W.V.e ⊗ₘ W.whole.loopProjH) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, hcl, ← Category.assoc,
      MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, ← MonoidalCategory.tensorHom_def]
  unfold stateLMul stateRMul
  symm
  calc W.V.e ≫ (ρ_ K.hostObj).inv ≫ (K.hostObj ◁ c) ≫ K.hostMul
      = (ρ_ K.hostObj).inv ≫ (𝟙 K.hostObj ⊗ₘ c) ≫ (W.V.e ⊗ₘ W.whole.loopProjH) ≫ K.hostMul := by
        rw [reassoc_of% e1]
    _ = (ρ_ K.hostObj).inv ≫ (𝟙 K.hostObj ⊗ₘ c) ≫ (W.V.e ⊗ₘ W.whole.loopProjH) ≫ Cr.hostCable ≫ K.hostMul := by
        rw [hx]
    _ = W.V.e ≫ (ρ_ K.hostObj).inv ≫ ((K.hostObj ◁ c) ≫ Cr.hostCable) ≫ K.hostMul := by
        rw [← reassoc_of% e1]
        simp only [Category.assoc]
    _ = W.V.e ≫ (λ_ K.hostObj).inv ≫ (c ▷ K.hostObj) ≫ K.hostMul := by
        rw [hn]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **Cutting a product with the vacuum by `c` on both sides cuts the second factor**:
`(e ⊗ X) m L_c R_c = (e ⊗ X L_c R_c) m`, for a natural loop state `c`. -/
theorem vacTensor_cut {c : 𝟙_ C ⟶ K.hostObj} (hcn : ∀ p, (Cr.Xs p).Natural c)
    (hcl : c ≫ W.whole.loopProjH = c) (X : K.hostObj ⟶ K.hostObj) :
    (W.V.e ⊗ₘ X) ≫ K.hostMul ≫ stateLMul K.hostMul c ≫ stateRMul K.hostMul c =
      (W.V.e ⊗ₘ (X ≫ stateLMul K.hostMul c ≫ stateRMul K.hostMul c)) ≫ K.hostMul := by
  have hassoc := Cr.hostMul_assoc
  have hv := vac_lmul_eq_rmul W hcn hcl
  have tR : ∀ {X₁ Y₁ X₂ Y₂ Z₁ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : Y₁ ⟶ Z₁),
      (f ⊗ₘ g) ≫ (h ▷ Y₂) = (f ≫ h) ⊗ₘ g := fun f g h => by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have tL : ∀ {X₁ Y₁ X₂ Y₂ Z₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : Y₂ ⟶ Z₂),
      (f ⊗ₘ g) ≫ (Y₁ ◁ h) = f ⊗ₘ (g ≫ h) := fun f g h => by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  calc (W.V.e ⊗ₘ X) ≫ K.hostMul ≫ stateLMul K.hostMul c ≫ stateRMul K.hostMul c
      = ((W.V.e ⊗ₘ X) ≫ (stateLMul K.hostMul c ▷ K.hostObj)) ≫ K.hostMul ≫ stateRMul K.hostMul c := by
        rw [Category.assoc, ← reassoc_of% (stateLMul_mul_left hassoc c)]
    _ = ((W.V.e ≫ stateRMul K.hostMul c) ⊗ₘ X) ≫ K.hostMul ≫ stateRMul K.hostMul c := by rw [tR, hv]
    _ = ((W.V.e ⊗ₘ X) ≫ (K.hostObj ◁ stateLMul K.hostMul c)) ≫ K.hostMul ≫ stateRMul K.hostMul c := by
        rw [← tR, Category.assoc, reassoc_of% (whiskerRight_stateRMul_mul_eq hassoc c), Category.assoc]
    _ = ((W.V.e ⊗ₘ (X ≫ stateLMul K.hostMul c)) ≫ (K.hostObj ◁ stateRMul K.hostMul c)) ≫ K.hostMul := by
        rw [tL, ← stateRMul_mul_right hassoc c]
        simp only [Category.assoc]
    _ = (W.V.e ⊗ₘ (X ≫ stateLMul K.hostMul c ≫ stateRMul K.hostMul c)) ≫ K.hostMul := by
        rw [tL, Category.assoc]

/-- The grade of the argument of the end cut passes to its second leg: `Π_g m^* (e ⊗ Y) = m^* (e ⊗ Π_g Y)`. -/
theorem grade_comul_vac (g : K.KR.ι × K.KL.ι) (Y : K.hostObj ⟶ K.hostObj) :
    K.hostProj g ≫ D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ Y) = D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ (K.hostProj g ≫ Y)) := by
  have h := K.proj_mul_proj 0 g
  rw [sub_zero] at h
  have ha : K.hostProj g ≫ D.adjoint K.hostMul ≫ (K.hostProj 0 ▷ K.hostObj) =
      D.adjoint K.hostMul ≫ (K.hostProj 0 ⊗ₘ K.hostProj g) := by
    have h' := congrArg D.adjoint h
    simp only [D.adjoint_comp, D.adjoint_whiskerRight, adjoint_tensorHom', K.hostProj_adjoint,
      Category.assoc] at h'
    exact h'
  rw [W.e_proj_zero]
  calc K.hostProj g ≫ D.adjoint K.hostMul ≫ (K.hostProj 0 ⊗ₘ Y)
      = (K.hostProj g ≫ D.adjoint K.hostMul ≫ (K.hostProj 0 ▷ K.hostObj)) ≫ (K.hostObj ◁ Y) := by
        rw [MonoidalCategory.tensorHom_def]; simp only [Category.assoc]
    _ = (D.adjoint K.hostMul ≫ (K.hostProj 0 ⊗ₘ K.hostProj g)) ≫ (K.hostObj ◁ Y) := by rw [ha]
    _ = D.adjoint K.hostMul ≫ (K.hostProj 0 ⊗ₘ (K.hostProj g ≫ Y)) := by
        rw [Category.assoc, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- **Without a loop of the grade, the end cut on the grade cut by a summand on both sides is zero**: if
`Λ_g L_c R_c = 0`, then `Π_g m^* (e ⊗ Λ) m L_c R_c = 0`. -/
theorem endCutCore_cut_eq_zero {c : 𝟙_ C ⟶ K.hostObj} (hcn : ∀ p, (Cr.Xs p).Natural c)
    (hcl : c ≫ W.whole.loopProjH = c) (g : K.KR.ι × K.KL.ι)
    (hzero : (W.piece g).loopProjH ≫ stateLMul K.hostMul c ≫ stateRMul K.hostMul c = 0) :
    K.hostProj g ≫ (D.adjoint K.hostMul ≫ (W.V.e ⊗ₘ W.whole.loopProjH) ≫ K.hostMul) ≫
      stateLMul K.hostMul c ≫ stateRMul K.hostMul c = 0 := by
  simp only [Category.assoc]
  rw [vacTensor_cut W hcn hcl, ← Category.assoc (K.hostProj g), ← Category.assoc (K.hostProj g ≫ _),
    Category.assoc (K.hostProj g), grade_comul_vac W g]
  have e : K.hostProj g ≫ W.whole.loopProjH ≫ stateLMul K.hostMul c ≫ stateRMul K.hostMul c = 0 := by
    rw [← Category.assoc, ← W.whole_loopProjH_comm (W.hostCut_proj g), ← W.piece_loopProjH_eq', hzero]
  rw [e, MonoidalPreadditive.tensor_zero, Limits.comp_zero, Limits.zero_comp]

end Cut

/-! ### Read flat: every grade fixing a summand has a loop there -/

section CutFlat

attribute [local instance] StrandComponent.positionGroup

variable {Kk : Type} [Ring Kk] [Algebra ℂ Kk] [StarRing Kk] {Fr : RefFrobenius Kk} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} (W : CutVacuumCentre Cr) (laws : Ks.host.FrobeniusLaws) (hstd : Ks.host.FlatStandard)
  (Z : CentralBlocks (hostMatchingCut Ks.host laws hstd))

/-- The end cut through the passage of the vacuum at the scale `k² d_B`, read flat on the host. -/
def endCutFlat : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ :=
  mat (BalObj.hom (W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ))))

/-- The core `m^* (e ⊗ Λ) m` of the end cut, read flat on the host. -/
def endCutCoreFlat : Matrix Ks.host.H.bo.bim.ι Ks.host.H.bo.bim.ι ℂ :=
  mat (BalObj.hom ((BalObj.monoidalDagger Aw).adjoint Ks.hostMul ≫ (W.V.e ⊗ₘ W.whole.loopProjH) ≫ Ks.hostMul))

include laws in
/-- A vector is determined by its left multiplication. -/
theorem vec_eq_of_leftAction {u v : Matrix Ks.host.H.bo.bim.ι Unit ℂ}
    (h : frobeniusLeftAction (hostFlatMul Ks.host) u = frobeniusLeftAction (hostFlatMul Ks.host) v) : u = v := by
  rw [← leftAction_unit_eq Ks.host laws u, h, leftAction_unit_eq Ks.host laws v]

/-- A matrix killing every column is zero. -/
theorem matrix_eq_zero_of_cols {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (h : ∀ y : Matrix ι Unit ℂ, M * y = 0) : M = 0 := by
  ext i j
  have e := congrFun (congrFun (h (basisCol j)) i) ()
  simpa [Matrix.mul_apply, basisCol] using e

/-- **Without a loop of grade `g` at the summand, the loops of grade `g` cut by the summand on both sides vanish**:
`Λ_g L_c R_c = 0` for a state `c` with `L(ĉ) = p_a` commuting with the loops. -/
theorem loopGrade_cut_eq_zero {a : Fin Z.r} {c : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (hca : Z.p a = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ))
    (hblock : Z.p a ∈ hostLoopAlgebra W.hostLoopProj laws hstd)
    (hcomm : ∀ x : Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ,
      x ∈ hostLoopAlgebra W.hostLoopProj laws hstd → Z.p a * x = x * Z.p a)
    {g : Ks.KR.ι × Ks.KL.ι} (hbot : LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g = ⊥) :
    (W.piece g).loopProjH ≫ stateLMul Ks.hostMul c ≫ stateRMul Ks.hostMul c = 0 := by
  have hlaws := hostFlat_laws Ks.host laws
  suffices key : frobRight (hostFlatMul Ks.host) (hostStateVec Ks.host c) *
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * loopFlatGrade W g = 0 by
    apply mat_injective
    rw [← mat_stateRMul_eq W c, ← mat_stateLMul_eq W c] at key
    simp only [bal_mat_comp, mat_zero]
    exact key
  apply matrix_eq_zero_of_cols
  intro y
  set v := loopFlatGrade W g * y with hv
  have hvl : W.hostLoopProj.flat * v = v := by
    rw [hv, ← Matrix.mul_assoc, loopFlatGrade_eq' W g, ← Matrix.mul_assoc, loopFlat_idem W]
  have hvg : hostFlatProj Ks.host g * v = v := by
    rw [hv, ← Matrix.mul_assoc, loopFlatGrade_eq W g, ← Matrix.mul_assoc, hostFlatProj_mul, ite_eq_left rfl]
  have hmemL : (frobeniusLeftAction (hostFlatMul Ks.host) v :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) ∈
      hostLoopAlgebra W.hostLoopProj laws hstd :=
    (mem_hostLoopAlgebra W.hostLoopProj laws hstd _).mpr ⟨v, hvl, rfl⟩
  have hmemG : (frobeniusLeftAction (hostFlatMul Ks.host) v :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) ∈
      loopGrade (A := hostMatchingCut Ks.host laws hstd) (hostLoopAlgebra W.hostLoopProj laws hstd) g :=
    ⟨hmemL, (hostFlatGraded Ks.host laws hstd).leftAction_mem_part hvg⟩
  have h0 := mul_block_mem_loopSpace_of_comm hblock hcomm hmemG
  rw [hbot] at h0
  have h0' := (Submodule.mem_bot ℂ).mp h0
  have key : Z.p a * (frobeniusLeftAction (hostFlatMul Ks.host) v :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) * Z.p a = 0 := by
    rw [hcomm _ hmemL, Matrix.mul_assoc, Z.idem a]
    exact h0'
  rw [hca] at key
  have hz : frobeniusLeftAction (hostFlatMul Ks.host)
      (frobeniusLeftAction (hostFlatMul Ks.host) (frobeniusLeftAction (hostFlatMul Ks.host)
        (hostStateVec Ks.host c) * v) * hostStateVec Ks.host c) = 0 := by
    rw [leftAction_leftAction hlaws, leftAction_leftAction hlaws]
    exact key
  have hz' : frobeniusLeftAction (hostFlatMul Ks.host) (frobeniusLeftAction (hostFlatMul Ks.host)
        (hostStateVec Ks.host c) * v) * hostStateVec Ks.host c = 0 := by
    apply vec_eq_of_leftAction laws
    rw [hz]
    have e1 := leftAction_smul (m := hostFlatMul Ks.host) (0 : ℂ) (0 : Matrix Ks.host.H.bo.bim.ι Unit ℂ)
    simp only [zero_smul] at e1
    exact e1.symm
  calc frobRight (hostFlatMul Ks.host) (hostStateVec Ks.host c) *
        frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * loopFlatGrade W g * y
      = frobRight (hostFlatMul Ks.host) (hostStateVec Ks.host c) *
          (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * v) := by
        rw [hv]; simp only [Matrix.mul_assoc]
    _ = frobeniusLeftAction (hostFlatMul Ks.host)
          (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * v) * hostStateVec Ks.host c :=
        (leftAction_mul_eq_frobRight_mul _ _).symm
    _ = 0 := hz'

/-- **Every grade fixing a summand has a loop there** (Lemma 15.17(b), Step 4): for a state `c` of grade zero,
natural for both strands and passed literally by the host, whose value is the block unit `p_a`, if the end cut is the
diagonal cut `x ↦ Σ_b p_b x p_b` (the end cut with the numbering adjoined, (15.endcutdiag)), then `L_{ag} ≠ 0` for
every grade `g` fixing `a`. -/
theorem loopSpace_ne_bot_of_move (hblock : ∀ b, Z.p b ∈ hostLoopAlgebra W.hostLoopProj laws hstd) {a : Fin Z.r}
    {c : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (hca : Z.p a = (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) :
      Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ))
    (hcn : ∀ p, (Cr.Xs p).Natural c) (hcl : c ≫ (W.piece 0).loopProjH = c)
    (hpass : (λ_ Ks.hostObj).inv ≫ (c ▷ Ks.hostObj) ≫ Cr.hostCable = (ρ_ Ks.hostObj).inv ≫ (Ks.hostObj ◁ c))
    (hdiag : ∀ v : Matrix Ks.host.H.bo.bim.ι Unit ℂ,
      (frobeniusLeftAction (hostFlatMul Ks.host) (endCutFlat W * v) :
          Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) =
        ∑ b, Z.p b * (frobeniusLeftAction (hostFlatMul Ks.host) v :
          Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) * Z.p b)
    {g : Ks.KR.ι × Ks.KL.ι} (hg : Z.move g a = a) :
    LoopSystem.loopSpace Z (hostLoopAlgebra W.hostLoopProj laws hstd) a g ≠ ⊥ := by
  intro hbot
  have hlaws := hostFlat_laws Ks.host laws
  have hcv : c ≫ W.V.e = c := W.loop_zero_vac hcl
  have hcw : c ≫ W.whole.loopProjH = c := by
    have e := hcl
    rw [W.piece_loopProjH_eq'] at e
    calc c ≫ W.whole.loopProjH = (c ≫ W.whole.loopProjH ≫ Ks.hostProj 0) ≫ W.whole.loopProjH := by rw [e]
      _ = c ≫ W.whole.loopProjH ≫ (Ks.hostProj 0 ≫ W.whole.loopProjH) := by simp only [Category.assoc]
      _ = c ≫ W.whole.loopProjH ≫ (W.whole.loopProjH ≫ Ks.hostProj 0) := by
          rw [W.whole_loopProjH_comm (W.hostCut_proj 0)]
      _ = c := by rw [← Category.assoc W.whole.loopProjH, W.whole.loopProjH_idem, e]
  have hcomm : ∀ x : Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ,
      x ∈ hostLoopAlgebra W.hostLoopProj laws hstd → Z.p a * x = x * Z.p a := by
    intro x hx
    rw [hca]
    exact leftAction_comm_loop W laws hstd hcv hpass hx
  have hzero := loopGrade_cut_eq_zero W laws hstd Z hca (hblock a) hcomm hbot
  have hT := endCutCore_cut_eq_zero W hcn hcw g hzero
  obtain ⟨x, hx, hne⟩ := Z.exists_diagCorner_ne_zero hg
  have hy : Z.p a * x * Z.p a ∈ (hostMatchingCut Ks.host laws hstd).part g := by
    have h1 := (hostMatchingCut Ks.host laws hstd).mul_mem ((hostMatchingCut Ks.host laws hstd).mul_mem
      (Z.central a).1 hx) (Z.central a).1
    have e : ∀ h : (hostMatchingCut Ks.host laws hstd).G, (0 + h + 0 : (hostMatchingCut Ks.host laws hstd).G) = h :=
      fun h => by rw [zero_add, add_zero]
    rw [e g] at h1
    exact h1
  obtain ⟨u, hu, hLu⟩ := (hostFlatGraded Ks.host laws hstd).mem_part.mp hy
  have hug : hostFlatProj Ks.host g * u = u := hu
  -- the end cut fixes `u`
  have hDu : endCutFlat W * u = u := by
    apply vec_eq_of_leftAction laws
    have h := hdiag u
    have hsum : ∑ b, Z.p b * (frobeniusLeftAction (hostFlatMul Ks.host) u :
        Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) * Z.p b =
        (frobeniusLeftAction (hostFlatMul Ks.host) u :
          Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) := by
      have hLu' : (frobeniusLeftAction (hostFlatMul Ks.host) u :
          Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) =
          Z.p a * x * Z.p a := hLu
      rw [hLu', Finset.sum_eq_single a]
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Z.idem a, Matrix.mul_assoc _ (Z.p a) (Z.p a), Z.idem a]
      · intro b _ hb
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Z.orth hb, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    exact h.trans hsum
  set w : ℂ := (W.V.dB : ℂ) * (W.k : ℂ) ^ 2 with hw
  have hw0 : w ≠ 0 := by
    have hk : (W.k : ℂ) ≠ 0 := fun h0 => by
      have h1 := W.k_mul
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_ne_zero (RangeCentre.dB_ne_zero (B := W.V)) (pow_ne_zero 2 hk)
  have hD : endCutFlat W = w • endCutCoreFlat W := by
    unfold endCutFlat endCutCoreFlat
    rw [W.endCutPass_product]
    rfl
  have hD'u : endCutCoreFlat W * u = w⁻¹ • u := by
    have e : endCutCoreFlat W * u = w⁻¹ • (w • (endCutCoreFlat W * u)) := by
      rw [smul_smul, inv_mul_cancel₀ hw0, one_smul]
    rw [e, ← Matrix.smul_mul, ← hD, hDu]
  -- the cut by `c` on both sides fixes `u`
  have hcut : frobeniusLeftAction (hostFlatMul Ks.host)
      (frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * u) * hostStateVec Ks.host c = u := by
    apply vec_eq_of_leftAction laws
    rw [leftAction_leftAction hlaws, leftAction_leftAction hlaws]
    have hLu' : (frobeniusLeftAction (hostFlatMul Ks.host) u :
        Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) =
        Z.p a * x * Z.p a := hLu
    have e : Z.p a * (frobeniusLeftAction (hostFlatMul Ks.host) u :
        Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) * Z.p a =
        (frobeniusLeftAction (hostFlatMul Ks.host) u :
          Matrix (hostMatchingCut Ks.host laws hstd).ι (hostMatchingCut Ks.host laws hstd).ι ℂ) := by
      rw [hLu', ← Matrix.mul_assoc, ← Matrix.mul_assoc, Z.idem a, Matrix.mul_assoc _ (Z.p a) (Z.p a), Z.idem a]
    rw [hca] at e
    exact e
  -- read the vanishing map on `u`
  have hT' : frobRight (hostFlatMul Ks.host) (hostStateVec Ks.host c) *
      frobeniusLeftAction (hostFlatMul Ks.host) (hostStateVec Ks.host c) * endCutCoreFlat W *
        hostFlatProj Ks.host g = 0 := by
    have h := congrArg (fun f => mat (BalObj.hom f)) hT
    simp only [bal_mat_comp, mat_zero] at h
    rw [← mat_stateRMul_eq W c, ← mat_stateLMul_eq W c]
    exact h
  have hTu := congrArg (· * u) hT'
  simp only [Matrix.zero_mul] at hTu
  rw [Matrix.mul_assoc, hug, Matrix.mul_assoc, hD'u, Matrix.mul_smul, Matrix.mul_assoc,
    ← leftAction_mul_eq_frobRight_mul, hcut] at hTu
  have hu0 : u = 0 := by
    have h2 : w⁻¹ • u = 0 := hTu
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (inv_ne_zero hw0)
    · exact h3
  apply hne
  rw [← hLu, hu0]
  have e1 := leftAction_smul (m := hostFlatMul Ks.host) (0 : ℂ) (0 : Matrix Ks.host.H.bo.bim.ι Unit ℂ)
  simp only [zero_smul] at e1
  exact e1

end CutFlat

end SymPlGH.Paper.Section15
