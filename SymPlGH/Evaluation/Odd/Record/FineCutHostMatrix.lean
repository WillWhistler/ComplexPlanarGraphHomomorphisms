module

public import SymPlGH.Evaluation.Odd.Record.FineCutScales
public import SymPlGH.Evaluation.Odd.Fine.PairCupClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host of a fine cut on the carriers is a standard special dagger Frobenius matrix algebra (Lemma 15.17)

Lemma 15.17 (`D_0` and `A_0` are special, their twisted tensor product `B` with `μ` is special, and the squared
norm of its unit is its dimension, as these identities multiply).

On passed carriers the tensor product is the Kronecker product and the associators and unitors are permutations, so
the laws of a special dagger Frobenius algebra of carriers are those of its matrices
(`PassedCarrier.specialDaggerFrobeniusMatrix_of_laws`). At a fine cut the host product and unit open the carrier
host (`FineCut.cHostMul`, `FineCut.cHostUnit`), whose laws follow from those of the host (`FineCut.cHost_laws`), and
its unit is the column of ones (`FineCut.cHostUnit_normSq`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

namespace PassedCarrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}

/-- **A special dagger Frobenius algebra of passed carriers is one of matrices**: the tensor product is the Kronecker
product and the associators and unitors are permutations. -/
theorem specialDaggerFrobeniusMatrix_of_laws {P : PassedCarrier R hV hp} (m : P ⊗ P ⟶ P)
    (η : 𝟙_ (PassedCarrier R hV hp) ⟶ P)
    (assoc : (m ▷ P) ≫ m = (α_ P P P).hom ≫ (P ◁ m) ≫ m)
    (unit_mul : (λ_ P).inv ≫ (η ▷ P) ≫ m = 𝟙 P)
    (mul_unit : (ρ_ P).inv ≫ (P ◁ η) ≫ m = 𝟙 P)
    (special : adj m ≫ m = 𝟙 P)
    (frob : (P ◁ adj m) ≫ (α_ P P P).inv ≫ (m ▷ P) = m ≫ adj m) :
    SpecialDaggerFrobeniusMatrix (mat m) (mat η) 1 where
  leftUnit := by
    have e := congrArg mat unit_mul
    simp only [mat_comp, mat_whiskerRight, mat_leftUnitor_inv, mat_id] at e
    rw [Matrix.mul_assoc, Coord.mul_permMatrix] at e
    exact e
  rightUnit := by
    have e := congrArg mat mul_unit
    simp only [mat_comp, mat_whiskerLeft, mat_rightUnitor_inv, mat_id] at e
    rw [Matrix.mul_assoc, Coord.mul_permMatrix] at e
    exact e
  assoc := by
    have e := congrArg mat assoc
    simp only [mat_comp, mat_whiskerRight, mat_whiskerLeft, mat_associator_hom] at e
    have e2 := congrArg (· * Coord.permMatrix (Equiv.prodAssoc P.Y P.Y P.Y).symm) e
    simp only [Matrix.mul_assoc, Coord.permMatrix_mul_symm, Matrix.mul_one] at e2
    unfold multiplyFirstPair
    rw [← Coord.mul_permMatrix]
    exact e2
  special := by
    have e := congrArg mat special
    simpa only [mat_comp, mat_adj, mat_id] using e
  frobenius := by
    have e := congrArg mat frob
    simp only [mat_comp, mat_whiskerRight, mat_whiskerLeft, mat_associator_inv, mat_adj] at e
    unfold multiplyFirstPair
    rw [← Coord.mul_permMatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact e.symm

end PassedCarrier

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The laws of the carrier host**, opened from those of the host of the fine cut. -/
theorem cHost_laws :
    (c.cHostMul ▷ c.cHost) ≫ c.cHostMul = (α_ c.cHost c.cHost c.cHost).hom ≫ (c.cHost ◁ c.cHostMul) ≫ c.cHostMul ∧
    (λ_ c.cHost).inv ≫ (c.cHostUnit ▷ c.cHost) ≫ c.cHostMul = 𝟙 c.cHost ∧
    (ρ_ c.cHost).inv ≫ (c.cHost ◁ c.cHostUnit) ≫ c.cHostMul = 𝟙 c.cHost ∧
    PassedCarrier.adj c.cHostMul ≫ c.cHostMul = 𝟙 c.cHost ∧
    (c.cHost ◁ PassedCarrier.adj c.cHostMul) ≫ (α_ c.cHost c.cHost c.cHost).inv ≫ (c.cHostMul ▷ c.cHost) =
      c.cHostMul ≫ PassedCarrier.adj c.cHostMul := by
  have L := c.laws
  have hm := c.opens_hostMul
  have hu := c.opens_hostUnit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Opens.eq c.r_pos ((hm.whiskerRight _).comp hm) ((Opens.associator _ _ _).comp ((hm.whiskerLeft _).comp hm))
      L.assoc
  · exact Opens.eq c.r_pos ((Opens.leftUnitor_inv _).comp ((hu.whiskerRight _).comp hm)) (Opens.id _) L.unit_mul
  · exact Opens.eq c.r_pos ((Opens.rightUnitor_inv _).comp ((hu.whiskerLeft _).comp hm)) (Opens.id _) L.mul_unit
  · exact Opens.eq c.r_pos (hm.adjoint.comp hm) (Opens.id _) L.special
  · exact Opens.eq c.r_pos ((hm.adjoint.whiskerLeft _).comp ((Opens.associator_inv _ _ _).comp (hm.whiskerRight _)))
      (hm.comp hm.adjoint) L.frobenius

/-- **The carrier host is a special dagger Frobenius matrix algebra.** -/
theorem cHost_matrixLaws :
    SpecialDaggerFrobeniusMatrix (PassedCarrier.mat c.cHostMul) (PassedCarrier.mat c.cHostUnit) 1 :=
  PassedCarrier.specialDaggerFrobeniusMatrix_of_laws c.cHostMul c.cHostUnit c.cHost_laws.1 c.cHost_laws.2.1
    c.cHost_laws.2.2.1 c.cHost_laws.2.2.2.1 c.cHost_laws.2.2.2.2

/-- **The carrier host unit is the column of ones**: its squared norm is the number of coordinates. -/
theorem cHostUnit_normSq :
    ((PassedCarrier.mat c.cHostUnit)ᴴ * PassedCarrier.mat c.cHostUnit) () () = Fintype.card c.cHost.Y := by
  have hm : PassedCarrier.mat c.cHostUnit = ((onesCol (FineProbeLabel S T true)) ⊗ₖ
      (onesCol (FineProbeLabel S T false))) * Coord.permMatrix (Equiv.punitProd Unit).symm := rfl
  rw [hm, Coord.mul_permMatrix]
  have e : ∀ {α β : Type} [Fintype α] (M : Matrix α β ℂ) (u : β),
      (Mᴴ * M) u u = ∑ y, star (M y u) * M y u := fun M u => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine (e _ _).trans ?_
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun y _ => by
    show star ((1 : ℂ) * 1) * ((1 : ℂ) * 1) = 1
    simp)]
  simp

end FineCut

end SymPlGH.Evaluation.Odd.Fine
