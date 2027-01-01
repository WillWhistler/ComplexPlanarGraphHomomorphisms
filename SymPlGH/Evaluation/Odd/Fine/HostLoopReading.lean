module

public import SymPlGH.Evaluation.Odd.Fine.HostFlatCut
public import SymPlGH.Evaluation.Odd.Fine.CutLoopProjection
public import SymPlGH.Evaluation.Odd.Selection.LoopAlgebraBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The loops of the host in its regular reading (Lemma 15.17)

Lemma 15.17 (the range `L` of the loop projection is a unital adjoint-closed graded algebra, and the projection
onto `L` is actual before any individual cut; the block units, `L_(i0)` the coefficient algebra at
`p_i`; the live sets and the commutation scalars of the loops).

* `GradedFrobenius.leftStarAlgebra`: the left multiplications by the vectors of a subspace `V` of a graded standard
  Frobenius algebra form a star subalgebra of the matrices when `V` is closed under the product and the point
  adjoint and contains the unit.
* `GradedHost.LoopProj`: an endomorphism `Λ` of a graded host of the balanced word category that is self-adjoint,
  fixes the unit, has its range closed under the product, and for which the host cup is symmetric. Read flat,
  `P = mat Λ` satisfies `P m (P ⊗ P) = m (P ⊗ P)` (`hostFlat_loop_mul`), `P η = η` (`hostFlat_loop_unit`) and
  `(P ⊗ 1) mᴴ η = (1 ⊗ P) mᴴ η` (`hostFlat_loop_cup`), through `Eb_kron`: the Kronecker product of two
  intertwiners passes the balanced embedding. So the vectors fixed by `P` are closed under the product
  (`loopFixed_mul`) and the point adjoint (`loopFixed_star`), and their left multiplications form the loop algebra
  of the host (`hostLoopAlgebra`).
* With the vacuum part of the loop algebra central in the vacuum and kept by the moves, its minimal projections are
  the block units (`hostLoopBlocks`), and with the live set common to the blocks and the commutation scalars, the
  loops of the host form a system of loops (`hostLoopSystem`) over the matching-cut algebra of the host.
* At a cut, the loop projection of the whole host (`CutVacuumCentre.whole`) is a `LoopProj`
  (`CutVacuumCentre.hostLoopProj`), from the laws of the loop projection (`Fine/CutLoopProjection`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

/-! ### The left multiplications by a closed subspace -/

namespace GradedFrobenius

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  (F : GradedFrobenius X G)

/-- **The left multiplications by a closed subspace** form a star subalgebra of the matrices. -/
def leftStarAlgebra (V : Submodule ℂ (Matrix X Unit ℂ))
    (hmul : ∀ a ∈ V, ∀ b ∈ V, frobeniusLeftAction F.m a * b ∈ V) (hunit : F.η ∈ V)
    (hstar : ∀ a ∈ V, frobeniusPointAdjoint F.m F.η a ∈ V) : StarSubalgebra ℂ (Matrix X X ℂ) where
  carrier := {M | ∃ a ∈ V, frobeniusLeftAction F.m a = M}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, hmul a ha b hb, leftAction_leftAction F.laws a b⟩
  one_mem' := ⟨F.η, hunit, leftAction_unit_one F.laws⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, V.add_mem ha hb, leftAction_add a b⟩
  zero_mem' := ⟨0, V.zero_mem, leftAction_zero⟩
  algebraMap_mem' t := ⟨t • F.η, V.smul_mem t hunit, by
    rw [leftAction_smul, leftAction_unit_one F.laws, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hstar a ha, (leftAction_conjTranspose F.laws a).symm⟩

end GradedFrobenius

/-- The vectors fixed by a matrix. -/
def fixedVectors {X : Type} [Fintype X] (P : Matrix X X ℂ) : Submodule ℂ (Matrix X Unit ℂ) where
  carrier := {v | P * v = v}
  add_mem' {a b} ha hb := by
    change P * (a + b) = a + b
    rw [Matrix.mul_add, ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_zero]
  smul_mem' c a ha := by
    change P * (c • a) = c • a
    rw [Matrix.mul_smul, ha]
/-- Membership in the fixed vectors of `P`. -/
theorem mem_fixedVectors {X : Type} [Fintype X] {P : Matrix X X ℂ} {v : Matrix X Unit ℂ} :
    v ∈ fixedVectors P ↔ P * v = v := Iff.rfl


/-! ### The loop projection of a host, read flat -/

section HostLoops

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- **The Kronecker product of two intertwiners passes the balanced embedding.** -/
theorem Eb_kron {X Y X' Y' : BimCat F} (f : X ⟶ X') (g : Y ⟶ Y') :
    (mat f ⊗ₖ mat g) * Eb X Y = Eb X' Y' * mat (f ⊗ₘ g) := by
  rw [mat_tensor_Eb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Eb_range,
    RefBimodule.balancing_tensor_comm F.toSeparability f g, Matrix.mul_assoc, bal_Eb]

/-- **A loop projection of a host** (Lemma 15.17): a self-adjoint endomorphism fixing the unit, whose range is
closed under the product, with the host cup symmetric for it. -/
structure GradedHost.LoopProj (Hs : GradedHost (BalObj.monoidalDagger A) Γ) where
  Λ : Hs.H ⟶ Hs.H
  adj : (BalObj.monoidalDagger A).adjoint Λ = Λ
  unit : Hs.unit ≫ Λ = Hs.unit
  mul : (Λ ⊗ₘ Λ) ≫ Hs.mul ≫ Λ = (Λ ⊗ₘ Λ) ≫ Hs.mul
  cup : (Hs.unit ≫ (BalObj.monoidalDagger A).adjoint Hs.mul) ≫ (Λ ▷ Hs.H) =
    (Hs.unit ≫ (BalObj.monoidalDagger A).adjoint Hs.mul) ≫ (Hs.H ◁ Λ)

variable {Hs : GradedHost (BalObj.monoidalDagger A) Γ} (Lp : Hs.LoopProj)

/-- The loop projection read flat. -/
def GradedHost.LoopProj.flat : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ := mat (BalObj.hom Lp.Λ)

/-- The flat loop projection is self-adjoint. -/
theorem hostFlat_loop_herm : (Lp.flat)ᴴ = Lp.flat :=
  (bal_mat_adjoint Lp.Λ).symm.trans (congrArg (fun f => mat (BalObj.hom f)) Lp.adj)

/-- The flat loop projection fixes the unit. -/
theorem hostFlat_loop_unit : Lp.flat * hostFlatUnit Hs = hostFlatUnit Hs := by
  have e : mat (BalObj.hom Lp.Λ) * mat (BalObj.hom Hs.unit) = mat (BalObj.hom Hs.unit) :=
    congrArg (fun f => mat (BalObj.hom f)) Lp.unit
  unfold GradedHost.LoopProj.flat hostFlatUnit
  rw [← Matrix.mul_assoc, e]

/-- The flat loop projection is closed under the multiplication. -/
theorem hostFlat_loop_mul :
    Lp.flat * hostFlatMul Hs * (Lp.flat ⊗ₖ Lp.flat) = hostFlatMul Hs * (Lp.flat ⊗ₖ Lp.flat) := by
  have e0 : mat (BalObj.hom Lp.Λ) * mat (BalObj.hom Hs.mul) *
      mat (BalObj.hom Lp.Λ ⊗ₘ BalObj.hom Lp.Λ) =
      mat (BalObj.hom Hs.mul) * mat (BalObj.hom Lp.Λ ⊗ₘ BalObj.hom Lp.Λ) :=
    congrArg (fun f => mat (BalObj.hom f)) Lp.mul
  have k := Eb_adj_kron (BalObj.hom Lp.Λ) (BalObj.hom Lp.Λ)
  unfold GradedHost.LoopProj.flat hostFlatMul
  calc mat (BalObj.hom Lp.Λ) * (mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ) *
        (mat (BalObj.hom Lp.Λ) ⊗ₖ mat (BalObj.hom Lp.Λ))
      = mat (BalObj.hom Lp.Λ) * mat (BalObj.hom Hs.mul) * ((Eb Hs.H.bo Hs.H.bo)ᴴ *
          (mat (BalObj.hom Lp.Λ) ⊗ₖ mat (BalObj.hom Lp.Λ))) := by
        simp only [Matrix.mul_assoc]
    _ = mat (BalObj.hom Lp.Λ) * mat (BalObj.hom Hs.mul) * mat (BalObj.hom Lp.Λ ⊗ₘ BalObj.hom Lp.Λ) *
          (Eb Hs.H.bo Hs.H.bo)ᴴ := by
        rw [k]
        simp only [Matrix.mul_assoc]
    _ = mat (BalObj.hom Hs.mul) * ((Eb Hs.H.bo Hs.H.bo)ᴴ *
          (mat (BalObj.hom Lp.Λ) ⊗ₖ mat (BalObj.hom Lp.Λ))) := by
        rw [e0, k, Matrix.mul_assoc]
    _ = mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ *
          (mat (BalObj.hom Lp.Λ) ⊗ₖ mat (BalObj.hom Lp.Λ)) := by
        rw [Matrix.mul_assoc]

/-- **The host cup is symmetric for the loop projection, read flat.** -/
theorem hostFlat_loop_cup :
    (Lp.flat ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) * (hostFlatMul Hs)ᴴ * hostFlatUnit Hs =
      ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ Lp.flat) * (hostFlatMul Hs)ᴴ * hostFlatUnit Hs := by
  have e : mat (BalObj.hom Lp.Λ ⊗ₘ 𝟙 Hs.H.bo) * ((mat (BalObj.hom Hs.mul))ᴴ * mat (BalObj.hom Hs.unit)) =
      mat (𝟙 Hs.H.bo ⊗ₘ BalObj.hom Lp.Λ) * ((mat (BalObj.hom Hs.mul))ᴴ * mat (BalObj.hom Hs.unit)) :=
    congrArg (fun f => mat (BalObj.hom f)) Lp.cup
  have kL := Eb_kron (BalObj.hom Lp.Λ) (𝟙 Hs.H.bo)
  have kR := Eb_kron (𝟙 Hs.H.bo) (BalObj.hom Lp.Λ)
  rw [mat_id] at kL kR
  unfold GradedHost.LoopProj.flat hostFlatMul hostFlatUnit
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc (mat (BalObj.hom Lp.Λ) ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
        (Eb Hs.H.bo Hs.H.bo * (mat (BalObj.hom Hs.mul))ᴴ) * (mat (BalObj.hom Hs.unit) * refOne F)
      = Eb Hs.H.bo Hs.H.bo * (mat (BalObj.hom Lp.Λ ⊗ₘ 𝟙 Hs.H.bo) *
          ((mat (BalObj.hom Hs.mul))ᴴ * mat (BalObj.hom Hs.unit))) * refOne F := by
        rw [← Matrix.mul_assoc (mat (BalObj.hom Lp.Λ) ⊗ₖ _), kL]
        simp only [Matrix.mul_assoc]
    _ = Eb Hs.H.bo Hs.H.bo * (mat (𝟙 Hs.H.bo ⊗ₘ BalObj.hom Lp.Λ) *
          ((mat (BalObj.hom Hs.mul))ᴴ * mat (BalObj.hom Hs.unit))) * refOne F := by
        rw [e]
    _ = ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ mat (BalObj.hom Lp.Λ)) *
        (Eb Hs.H.bo Hs.H.bo * (mat (BalObj.hom Hs.mul))ᴴ) * (mat (BalObj.hom Hs.unit) * refOne F) := by
        rw [← Matrix.mul_assoc ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ _), kR]
        simp only [Matrix.mul_assoc]

variable (laws : Hs.FrobeniusLaws) (hstd : Hs.FlatStandard)

/-- **The vectors fixed by the loop projection are closed under the product.** -/
theorem loopFixed_mul {a b : Matrix Hs.H.bo.bim.ι Unit ℂ} (ha : Lp.flat * a = a) (hb : Lp.flat * b = b) :
    Lp.flat * (frobeniusLeftAction (hostFlatMul Hs) a * b) = frobeniusLeftAction (hostFlatMul Hs) a * b := by
  have hab : insertLeftUnit a * b = (Lp.flat ⊗ₖ Lp.flat) * insertLeftUnit a * b := by
    calc insertLeftUnit a * b = insertLeftUnit (Lp.flat * a) * (Lp.flat * b) := by rw [ha, hb]
      _ = (Lp.flat ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) * insertLeftUnit a * (Lp.flat * b) := by
          rw [← kron_one_insertLeftUnit]
      _ = (Lp.flat ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
            ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ Lp.flat) * insertLeftUnit a * b := by
          rw [Matrix.mul_assoc _ (insertLeftUnit a), ← Matrix.mul_assoc (insertLeftUnit a),
            GradedFrobenius.insertLeftUnit_mul_eq (R := Lp.flat) (Matrix.one_mul a)]
          simp only [Matrix.mul_assoc]
      _ = (Lp.flat ⊗ₖ Lp.flat) * insertLeftUnit a * b := by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  change Lp.flat * (hostFlatMul Hs * insertLeftUnit a * b) = hostFlatMul Hs * insertLeftUnit a * b
  rw [Matrix.mul_assoc (hostFlatMul Hs), hab]
  calc Lp.flat * (hostFlatMul Hs * ((Lp.flat ⊗ₖ Lp.flat) * insertLeftUnit a * b))
      = Lp.flat * hostFlatMul Hs * (Lp.flat ⊗ₖ Lp.flat) * (insertLeftUnit a * b) := by
        simp only [Matrix.mul_assoc]
    _ = hostFlatMul Hs * ((Lp.flat ⊗ₖ Lp.flat) * insertLeftUnit a * b) := by
        rw [hostFlat_loop_mul Lp]
        simp only [Matrix.mul_assoc]

/-- **The vectors fixed by the loop projection are closed under the point adjoint.** -/
theorem loopFixed_star {a : Matrix Hs.H.bo.bim.ι Unit ℂ} (ha : Lp.flat * a = a) :
    Lp.flat * frobeniusPointAdjoint (hostFlatMul Hs) (hostFlatUnit Hs) a =
      frobeniusPointAdjoint (hostFlatMul Hs) (hostFlatUnit Hs) a := by
  have hR : Lp.flat * (insertLeftUnit a)ᴴ =
      (insertLeftUnit a)ᴴ * ((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ Lp.flat) := by
    have h := GradedFrobenius.insertLeftUnit_mul_eq (R := Lp.flat) (Matrix.one_mul a)
    have h' := congrArg conjTranspose h
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      hostFlat_loop_herm Lp] at h'
  have hL : ((insertLeftUnit a)ᴴ * (Lp.flat ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ))) =
      (insertLeftUnit a)ᴴ := by
    have h := congrArg conjTranspose (kron_one_insertLeftUnit Lp.flat a)
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hostFlat_loop_herm Lp, ha] at h
  change Lp.flat * ((hostFlatMul Hs * insertLeftUnit a)ᴴ * hostFlatUnit Hs) =
    (hostFlatMul Hs * insertLeftUnit a)ᴴ * hostFlatUnit Hs
  rw [conjTranspose_mul]
  calc Lp.flat * ((insertLeftUnit a)ᴴ * (hostFlatMul Hs)ᴴ * hostFlatUnit Hs)
      = (insertLeftUnit a)ᴴ * (((1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) ⊗ₖ Lp.flat) *
          (hostFlatMul Hs)ᴴ * hostFlatUnit Hs) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR]
        simp only [Matrix.mul_assoc]
    _ = (insertLeftUnit a)ᴴ * ((Lp.flat ⊗ₖ (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ)) *
          (hostFlatMul Hs)ᴴ * hostFlatUnit Hs) := by
        rw [hostFlat_loop_cup Lp]
    _ = (insertLeftUnit a)ᴴ * (hostFlatMul Hs)ᴴ * hostFlatUnit Hs := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL]

/-- **The loop algebra of the host** (Lemma 15.17): the left multiplications by the vectors fixed by the loop
projection. -/
def hostLoopAlgebra : StarSubalgebra ℂ (Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) :=
  (hostFlatGraded Hs laws hstd).leftStarAlgebra (fixedVectors Lp.flat)
    (fun _ ha _ hb => loopFixed_mul Lp ha hb) (hostFlat_loop_unit Lp) (fun _ ha => loopFixed_star Lp ha)

/-- The host loop algebra consists of the left actions of vectors fixed by the loop projection. -/
theorem mem_hostLoopAlgebra (M : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) :
    M ∈ hostLoopAlgebra Lp laws hstd ↔
      ∃ v : Matrix Hs.H.bo.bim.ι Unit ℂ, Lp.flat * v = v ∧ frobeniusLeftAction (hostFlatMul Hs) v = M :=
  Iff.rfl

/-- **The block units of the host** (Lemma 15.17): the minimal projections of the vacuum part of the loop
algebra, when it is central in the vacuum and kept by the moves. -/
def hostLoopBlocks
    (hcent : ∀ x ∈ hostLoopAlgebra Lp laws hstd, x ∈ (hostMatchingCut Hs laws hstd).part 0 →
      (hostMatchingCut Hs laws hstd).Commutes x)
    (htheta : ∀ (g : Γ) (x : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ), x ∈ hostLoopAlgebra Lp laws hstd →
      x ∈ (hostMatchingCut Hs laws hstd).part 0 →
      ((hostMatchingCut Hs laws hstd).split g).theta x ∈ hostLoopAlgebra Lp laws hstd) :
    SymPlGH.Evaluation.Odd.Selection.CentralBlocks (hostMatchingCut Hs laws hstd) :=
  SymPlGH.Evaluation.Odd.Selection.CentralBlocks.ofLoopAlgebra (A := hostMatchingCut Hs laws hstd)
    (hostLoopAlgebra Lp laws hstd) hcent htheta

end HostLoops

/-! ### The loop projection of the whole host at a cut -/

section Cut

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {R : PositiveRead (BalObj.monoidalDagger A)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks}

/-- **The loop projection of the whole host at a cut is a loop projection of the host** (Lemma 15.17): it is
self-adjoint, fixes the unit, its range is closed under the product, and the host cup is symmetric for it. -/
def CutVacuumCentre.hostLoopProj (W : CutVacuumCentre Cr) : Ks.host.LoopProj where
  Λ := W.whole.loopProjH
  adj := W.whole.adjoint_loopProjH
  unit := W.hostUnit_loopProjH
  mul := W.loopProjH_mul
  cup := W.cup_loopProjH_symm

end Cut

end SymPlGH.Evaluation.Odd.Fine
