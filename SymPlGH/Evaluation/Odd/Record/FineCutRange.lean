module

public import SymPlGH.Evaluation.Odd.Record.FineCutCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The range of the comparison code on the carriers of a fine cut (Lemma 15.17)

See Lemma 15.17.

* `FineCut.cLoopPair_comm_cTotalZero`: the loop projections on two host letters commute with the total-zero projection
  on the carriers;
* `FineCut.cTotalZero_idem`, `FineCut.cJRange_idem`: the total-zero projection and the range `J′` are idempotent on
  the carriers;
* `FineCut.cJRange_eq_conj`: `J′` is the total-zero projection on both sides of the loop projections;
* `FineCut.cTotalZero_cable3`, `FineCut.cJRange_pairMulRawT`: the total-zero projection passes the host cable, and
  on the range the product with the compressed cable is the product;
* `FineCut.cUnitPair_range`: the pair of host units lies in `J′` (the scaled law `cJUnit_range` without its scale).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- The matrix of the product before scaling, from the matrices of the cable `p` and of the host product `q`. -/
def mulRawShape {A : Type} [Fintype A] [DecidableEq A] (p : Matrix (A × (A × A)) ((A × A) × A) ℂ)
    (q : Matrix A (A × A) ℂ) : Matrix (A × A) ((A × A) × (A × A)) ℂ :=
  (q ⊗ₖ q) * SymPlGH.Evaluation.Frames.Coord.permMatrix (Equiv.prodAssoc A A (A × A)).symm *
    ((1 : Matrix A A ℂ) ⊗ₖ SymPlGH.Evaluation.Frames.Coord.permMatrix (Equiv.prodAssoc A A A)) *
    SymPlGH.Evaluation.Frames.Coord.permMatrix (Equiv.prodAssoc A (A × A) A) * (p ⊗ₖ (1 : Matrix A A ℂ)) *
    SymPlGH.Evaluation.Frames.Coord.permMatrix (Equiv.prodAssoc (A × A) A A).symm

/-- The coordinates of the shape of the product. -/
theorem mat_coordMulRaw (A : SymPlGH.Evaluation.Frames.Coord) (P : (A ⊗ A) ⊗ A ⟶ A ⊗ (A ⊗ A)) (m : A ⊗ A ⟶ A) :
    SymPlGH.Evaluation.Frames.Coord.mat ((α_ (A ⊗ A) A A).inv ≫ (P ▷ A) ≫ (α_ A (A ⊗ A) A).hom ≫ (A ◁ (α_ A A A).hom) ≫
      (α_ A A (A ⊗ A)).inv ≫ (m ⊗ₘ m)) = mulRawShape (SymPlGH.Evaluation.Frames.Coord.mat P)
          (SymPlGH.Evaluation.Frames.Coord.mat m) := rfl

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The loop projections on two host letters commute with the total-zero projection on the carriers.** -/
theorem cLoopPair_comm_cTotalZero :
    (c.cLoop ⊗ₘ c.cLoop) ≫ c.cTotalZero = c.cTotalZero ≫ (c.cLoop ⊗ₘ c.cLoop) :=
  Opens.eq c.r_pos ((c.opens_loop.tensor c.opens_loop).comp c.opens_totalZero)
    (c.opens_totalZero.comp (c.opens_loop.tensor c.opens_loop)) c.vacuum.loopPair_comm_totalZero

/-- The total-zero projection is idempotent on the carriers. -/
theorem cTotalZero_idem : c.cTotalZero ≫ c.cTotalZero = c.cTotalZero :=
  Opens.eq c.r_pos (c.opens_totalZero.comp c.opens_totalZero) c.opens_totalZero c.strands.totalZero_idem

/-- The loop projection is idempotent on the carriers. -/
theorem cLoop_idem : c.cLoop ≫ c.cLoop = c.cLoop :=
  Opens.eq c.r_pos (c.opens_loop.comp c.opens_loop) c.opens_loop c.vacuum.whole.loopProjH_idem

/-- **`J′` is the total-zero projection on both sides of the loop projections** on the carriers. -/
theorem cJRange_eq_conj :
    c.cJRange = c.cTotalZero ≫ (c.cLoop ⊗ₘ c.cLoop) ≫ c.cTotalZero := by
  rw [FineCut.cJRange, ← Category.assoc, ← c.cLoopPair_comm_cTotalZero, Category.assoc, c.cTotalZero_idem]

/-- The scale `k'` of the vacuum is nonzero. -/
theorem vacuum_k'_ne_zero : c.vacuum.k' ≠ 0 := fun h0 => by
  have h := c.vacuum.k_mul
  rw [h0, mul_zero] at h
  exact zero_ne_one h

/-- The block dimension of the vacuum is nonzero. -/
theorem vacuum_dB_ne_zero : ((c.vacuum.V.dB : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast c.vacuum.V.dB_pos.ne'

/-- The scale of the unit of the comparison code on the carriers is nonzero. -/
theorem jUnitScale_ne_zero : c.vacuum.k' ^ 2 * ((c.vacuum.V.dB : ℂ))⁻¹ ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 c.vacuum_k'_ne_zero) (inv_ne_zero c.vacuum_dB_ne_zero)

/-- **The pair of host units lies in the range `J′` on the carriers.** -/
theorem cUnitPair_range : c.cUnitPair ≫ c.cJRange = c.cUnitPair := by
  have h := congrArg (fun f => (c.vacuum.k' ^ 2 * ((c.vacuum.V.dB : ℂ))⁻¹)⁻¹ • f) c.cJUnit_range
  simp only [FineCut.cJUnit, Linear.smul_comp, smul_smul, inv_mul_cancel₀ c.jUnitScale_ne_zero, one_smul] at h
  exact h

/-- **The total-zero projection of two host letters passes the host cable on the carriers.** -/
theorem cTotalZero_cable3 :
    (c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 = c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero) :=
  Opens.eq c.r_pos ((c.opens_totalZero.whiskerRight _).comp c.opens_hostCable3)
    (c.opens_hostCable3.comp (c.opens_totalZero.whiskerLeft _)) (c.crossings.totalZero_cable3 c.pairsPass)

/-- The range `J′` lies in the total-zero range on the carriers. -/
theorem cJRange_cTotalZero : c.cJRange ≫ c.cTotalZero = c.cJRange := by
  rw [FineCut.cJRange, Category.assoc, c.cTotalZero_idem]

/-- The host cable compressed to the total-zero range on both sides is the cable after the projection. -/
theorem cTotalZero_cable3_compress :
    (c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero) =
      (c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 := by
  rw [← Category.assoc, c.cTotalZero_cable3, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, c.cTotalZero_idem]

/-- The product before scaling with the host cable compressed to the total-zero range, on the carriers. -/
def cPairMulRawT : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost :=
  (α_ (c.cHost ⊗ c.cHost) c.cHost c.cHost).inv ≫
    (((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero)) ▷ c.cHost) ≫
    (α_ c.cHost (c.cHost ⊗ c.cHost) c.cHost).hom ≫ (c.cHost ◁ (α_ c.cHost c.cHost c.cHost).hom) ≫
    (α_ c.cHost c.cHost (c.cHost ⊗ c.cHost)).inv ≫ (c.cHostMul ⊗ₘ c.cHostMul)

/-- **On the range, the compressed product is the product** on the carriers. -/
theorem cJRange_pairMulRawT :
    (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw := by
  have hR : (c.cJRange ⊗ₘ c.cJRange) = (c.cJRange ⊗ₘ c.cJRange) ≫ (c.cTotalZero ▷ (c.cHost ⊗ c.cHost)) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, c.cJRange_cTotalZero,
      Category.comp_id]
  have key : ((c.cJRange ⊗ₘ c.cJRange) ≫ (α_ (c.cHost ⊗ c.cHost) c.cHost c.cHost).inv) ≫
      ((c.cTotalZero ▷ c.cHost) ▷ c.cHost) =
      (c.cJRange ⊗ₘ c.cJRange) ≫ (α_ (c.cHost ⊗ c.cHost) c.cHost c.cHost).inv := by
    rw [Category.assoc, ← MonoidalCategory.associator_inv_naturality_left, ← Category.assoc, ← hR]
  unfold FineCut.cPairMulRawT FineCut.cPairMulRaw
  rw [c.cTotalZero_cable3_compress, MonoidalCategory.comp_whiskerRight]
  simp only [← Category.assoc]
  rw [key]

/-- The coordinates of the compressed product on the carriers. -/
theorem mat_cPairMulRawT : PassedCarrier.mat c.cPairMulRawT =
    mulRawShape (PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero)))
      (PassedCarrier.mat c.cHostMul) := rfl

end FineCut

end SymPlGH.Evaluation.Odd.Fine
