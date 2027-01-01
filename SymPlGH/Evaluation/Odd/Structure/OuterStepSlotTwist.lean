module

public import SymPlGH.Evaluation.Odd.Structure.OuterStepSpectators
public import SymPlGH.Core.Physical.PhysicalRegularCopyCovariance
public import SymPlGH.Core.Physical.PhysicalExchangeLocality
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage
public import SymPlGH.Evaluation.Frames.FusedResolution

/-!
# The step merge at a position pair moved by a slot action (Lemmas 13.27 and 15.17)

Lemma 13.27, Lemma 15.17 (the merges are made one pair at a time).

The placement of the two new wires in two old slots is covariant under the exchanges of the old slots
(`physicalRegularTwoSlotCopy_covariant`); the exchange of the old slots beside the two new wires is the exchange beside
two spectators (`exchange_lift_spectators`), and the coordinates of the old frame carry the exchange of a slot action
`g` to `α_g` (`fusedOldIota_adjoint_exchange`). So:

* `stepOne_slotTwist`: **the step merge at a pair whose slots are those of `x'` moved by `g` is the `α_g`-conjugate of
  the step merge at `x'`**, `stepOne x = (α_g ⊗ 1) stepOne x' α_gᴴ`; `stepOne_slotTwist_apply`: entrywise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix Equiv SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker

section Lift

variable {n : ℕ}

/-- Extending a permutation of the old slots by one wire, then by another, extends it by two wires. -/
theorem viaEmbedding_castSucc_castSucc (σ : Perm (Fin (n + 2))) :
    Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 3) ↪ Fin (n + 4))
        (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) σ) =
      Perm.viaEmbeddingHom (Fin.castLEEmb (by omega : n + 2 ≤ n + 4)) σ := by
  ext i
  simp only [Perm.viaEmbeddingHom_apply]
  by_cases hi : i.val < n + 2
  · have e1 : i = (Fin.castSuccEmb : Fin (n + 3) ↪ Fin (n + 4))
        ((Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) ⟨i.val, hi⟩) := Fin.ext rfl
    have e2 : i = (Fin.castLEEmb (by omega : n + 2 ≤ n + 4)) ⟨i.val, hi⟩ := Fin.ext rfl
    conv_lhs => rw [e1]
    conv_rhs => rw [e2]
    rw [Perm.viaEmbedding_apply, Perm.viaEmbedding_apply, Perm.viaEmbedding_apply]
    rfl
  · have hn2 : i ∉ Set.range (Fin.castLEEmb (by omega : n + 2 ≤ n + 4)) := by
      rintro ⟨j, hj⟩; have := congrArg Fin.val hj; have := j.isLt; simp at *; omega
    rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hn2]
    by_cases hl : i.val = n + 3
    · have hn : i ∉ Set.range (Fin.castSuccEmb : Fin (n + 3) ↪ Fin (n + 4)) := by
        rintro ⟨j, rfl⟩; have := j.isLt; simp at hl; omega
      rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hn]
    · have e1 : i = (Fin.castSuccEmb : Fin (n + 3) ↪ Fin (n + 4)) ⟨i.val, by omega⟩ := Fin.ext rfl
      have hn : (⟨i.val, by omega⟩ : Fin (n + 3)) ∉ Set.range (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3)) := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      conv_lhs => rw [e1]
      rw [Perm.viaEmbedding_apply, Perm.viaEmbedding_apply_of_notMem _ _ _ hn]
      rfl

end Lift

section Conj

variable {X P : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]

end Conj

section Twist

variable (F : CodeFamily Bool) (O : OuterOpening F)

local notation "PS" => physicalRegularTwoSlotCopy (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
  F.fR_natural

/-- **The exchange of the old slots extended to the two new wires is the exchange beside two spectators.** -/
theorem exchange_lift_spectators (σ : Perm (Fin (O.n + 2))) :
    physicalExchangeRepresentation (n := O.n + 3) F.fR F.fR_square F.fR_braid
        (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (O.n + 3) ↪ Fin (O.n + 4))
          (Perm.viaEmbeddingHom (Fin.castSuccEmb : Fin (O.n + 2) ↪ Fin (O.n + 3)) σ)) =
      withSpectators 2 (by omega : O.n + 2 + 2 = O.n + 4) (by omega) (F.fρ O.n σ) := by
  rw [viaEmbedding_castSucc_castSucc, physicalExchangeRepresentation_viaEmbedding F.fR F.fR_square F.fR_braid
    (Fin.castLEEmb (by omega : O.n + 2 ≤ O.n + 4)) (fun _ => rfl) σ]
  exact localizeMatrix_castLE_eq 2 (by omega) _

/-- The coordinates of the old wires and one pair, after a map of the old wires beside two spectators. -/
theorem onePairIota_adjoint_spectators (M : Matrix (Fin (O.n + 2) → F.Pt) (Fin (O.n + 2) → F.Pt) ℂ) :
    (onePairIota F O)ᴴ * withSpectators 2 (by omega : O.n + 2 + 2 = O.n + 4) (by omega) M =
      (((fusedOldIota F O)ᴴ * M) ⊗ₖ (adjOnePairMat F)ᴴ).submatrix id
        (splitCable (O.n + 2) 2 (O.n + 4) (by omega)) := by
  unfold onePairIota withSpectators
  rw [conjTranspose_submatrix, conjTranspose_kronecker, Matrix.submatrix_mul_equiv, ← mul_kronecker_mul,
    Matrix.mul_one]

/-- **The coordinates of the old frame carry the exchange of a slot action `g` to `α_g`.** -/
theorem fusedOldIota_adjoint_exchange (g : SlotPerm (F.slotCount O.sort)) :
    (fusedOldIota F O)ᴴ * F.fρ O.n (slotPerm O.sort g) = O.res.α g * (fusedOldIota F O)ᴴ := by
  have hJ : (F.sectorMat O.sort)ᴴ * F.fρ O.n (slotPerm O.sort g) =
      F.slotExchange O.sort g * (F.sectorMat O.sort)ᴴ := by
    have e1 : (F.sectorMat O.sort)ᴴ = (F.sectorMat O.sort)ᴴ * F.sortProjection O.sort := by
      rw [← F.sectorMat_range O.sort, ← Matrix.mul_assoc, F.sectorMat_iso O.sort, Matrix.one_mul]
    calc (F.sectorMat O.sort)ᴴ * F.fρ O.n (slotPerm O.sort g)
        = (F.sectorMat O.sort)ᴴ * F.sortProjection O.sort * F.fρ O.n (slotPerm O.sort g) := by rw [← e1]
      _ = (F.sectorMat O.sort)ᴴ * F.fρ O.n (slotPerm O.sort g) * F.sortProjection O.sort := by
        rw [Matrix.mul_assoc, ← F.fρ_slotPerm_sortProjection O.sort g, Matrix.mul_assoc]
      _ = F.slotExchange O.sort g * (F.sectorMat O.sort)ᴴ := by
        rw [← F.sectorMat_range O.sort]
        simp only [CodeFamily.slotExchange, Matrix.mul_assoc]
        rfl
  have hR : (O.res.ι)ᴴ * F.slotExchange O.sort g = O.res.α g * (O.res.ι)ᴴ := by
    have e2 : (O.res.ι)ᴴ * F.regularProjectionOn O.sort = (O.res.ι)ᴴ := by
      rw [← O.res.range, ← Matrix.mul_assoc, O.res.iso, Matrix.one_mul]
    calc (O.res.ι)ᴴ * F.slotExchange O.sort g
        = (O.res.ι)ᴴ * F.regularProjectionOn O.sort * F.slotExchange O.sort g := by rw [e2]
      _ = (O.res.ι)ᴴ * (F.slotExchange O.sort g * F.regularProjectionOn O.sort) := by
        rw [Matrix.mul_assoc, F.slotExchange_regular O.sort g]
      _ = (O.res.ι)ᴴ * F.slotExchange O.sort g * O.res.ι * (O.res.ι)ᴴ := by
        rw [← O.res.range]; simp only [Matrix.mul_assoc]
      _ = O.res.α g * (O.res.ι)ᴴ := by rw [O.res.α_def]
  unfold fusedOldIota
  rw [conjTranspose_mul, Matrix.mul_assoc, hJ, ← Matrix.mul_assoc, hR, Matrix.mul_assoc]

/-- **The step merge at a pair moved by a slot action is the `α`-conjugate of the step merge at the original
pair.** -/
theorem stepOne_slotTwist (g : SlotPerm (F.slotCount O.sort)) (x x' : PositionPair F O)
    (h1 : slotPerm O.sort g (pairSlots F O x').1 = (pairSlots F O x).1)
    (h2 : slotPerm O.sort g (pairSlots F O x').2 = (pairSlots F O x).2) :
    stepOne F O x = (O.res.α g ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) * stepOne F O x' *
      (O.res.α g)ᴴ := by
  have cov := physicalRegularTwoSlotCopy_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
    (slotPerm O.sort g) (pairSlots F O x').1 (pairSlots F O x').2
  rw [h1, h2, exchange_lift_spectators] at cov
  have hU := F.fusedExchange_unitary O.n (slotPerm O.sort g)
  have hV : PS (pairSlots F O x).1 (pairSlots F O x).2 =
      HMul.hMul (α := Matrix (Fin (O.n + 4) → F.Pt) (Fin (O.n + 2) → F.Pt) ℂ)
        (HMul.hMul (α := Matrix (Fin (O.n + 4) → F.Pt) (Fin (O.n + 4) → F.Pt) ℂ)
          (withSpectators 2 (by omega : O.n + 2 + 2 = O.n + 4) (by omega) (F.fρ O.n (slotPerm O.sort g)))
          (PS (pairSlots F O x').1 (pairSlots F O x').2))
        (F.fρ O.n (slotPerm O.sort g))ᴴ := by
    rw [cov, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hL : (onePairIota F O)ᴴ * withSpectators 2 (by omega : O.n + 2 + 2 = O.n + 4) (by omega)
      (F.fρ O.n (slotPerm O.sort g)) =
      (O.res.α g ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) * (onePairIota F O)ᴴ := by
    rw [onePairIota_adjoint_spectators, fusedOldIota_adjoint_exchange]
    unfold onePairIota
    have hk : (O.res.α g * (fusedOldIota F O)ᴴ) ⊗ₖ (adjOnePairMat F)ᴴ =
        (O.res.α g ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) *
          ((fusedOldIota F O)ᴴ ⊗ₖ (adjOnePairMat F)ᴴ) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    rw [conjTranspose_submatrix, conjTranspose_kronecker, hk]
    exact (Matrix.submatrix_mul_equiv _ _ id (Equiv.refl _) _).symm
  have hRt : (F.fρ O.n (slotPerm O.sort g))ᴴ * fusedOldIota F O = fusedOldIota F O * (O.res.α g)ᴴ := by
    have e := congrArg Matrix.conjTranspose (fusedOldIota_adjoint_exchange F O g)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using e
  show (onePairIota F O)ᴴ * PS (pairSlots F O x).1 (pairSlots F O x).2 * fusedOldIota F O = _
  rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, hRt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL]
  simp only [Matrix.mul_assoc]

end Twist

end SymPlGH.Evaluation.Odd
