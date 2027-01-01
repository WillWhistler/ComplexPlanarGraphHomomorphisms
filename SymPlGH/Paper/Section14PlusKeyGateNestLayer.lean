module

public import SymPlGH.Paper.Section14PlusKeyGateInter

/-! # Moving the reader layer onto the two bends of a nested cup or cap -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K : ExactFieldPresentation} {D : RecordDatum K} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters D n H} {S : CouponSignature n} {C : GateData T S}

/-- The middle cup has empty input. The readers on its left and right
can be applied before it, retaining the readers on its own output. -/
theorem cup_layer_inner (B L I R : GateValue C) (hB : B.src = []) (hI : B.tgt = I.src) :
    ids C L.src ⊠ₗ B ⊠ₗ ids C R.src ≫ₗ L ⊠ₗ I ⊠ₗ R =
      L ⊠ₗ R ≫ₗ ids C L.tgt ⊠ₗ (B ≫ₗ I) ⊠ₗ ids C R.tgt := by
  have hs : (B ≫ₗ I).src = [] := (src_comp hI).trans hB
  rw [tensor_comp _ _ _ _ rfl (by simp [hI]), tensor_comp B _ _ _ hI rfl,
    ids_comp, ids_comp, tensor_comp L _ _ _ rfl (by simp [hs]), comp_ids]
  conv => rhs; rhs; lhs; rw [← ids_nil_tensor R, ← hs]
  rw [tensor_comp _ _ _ _ rfl rfl, ids_comp, comp_ids]

/-- The middle cap has empty output. Its readers can be applied before
the readers on the left and right. -/
theorem cap_layer_inner (A L I R : GateValue C) (hA : A.tgt = []) (hI : I.tgt = A.src) :
    L ⊠ₗ I ⊠ₗ R ≫ₗ ids C L.tgt ⊠ₗ A ⊠ₗ ids C R.tgt =
      ids C L.src ⊠ₗ (I ≫ₗ A) ⊠ₗ ids C R.src ≫ₗ L ⊠ₗ R := by
  have ht : (I ≫ₗ A).tgt = [] := (tgt_comp hI).trans hA
  rw [tensor_comp _ _ _ _ rfl (by simp [hI]), tensor_comp I _ _ _ hI rfl,
    comp_ids, comp_ids, tensor_comp _ _ L _ rfl (by simp [ht]), ids_comp]
  conv => rhs; rhs; rhs; rw [← ids_nil_tensor R, ← ht]
  rw [tensor_comp _ _ _ _ rfl rfl, comp_ids, ids_comp]

/-- Factor the read cup into the read cup of the first block and
the read cup of the remaining block, nested inside it. -/
theorem cup_layer (A B L I R : GateValue C) (hA : A.tgt = L.src ++ R.src)
    (hB : B.src = []) (hI : B.tgt = I.src) :
    (A ≫ₗ ids C L.src ⊠ₗ B ⊠ₗ ids C R.src) ≫ₗ L ⊠ₗ I ⊠ₗ R =
      (A ≫ₗ L ⊠ₗ R) ≫ₗ ids C L.tgt ⊠ₗ (B ≫ₗ I) ⊠ₗ ids C R.tgt := by
  rw [comp_assoc A _ _ (by simp [hA, hB]) (by simp [hI]),
    cup_layer_inner B L I R hB hI,
    comp_assoc A (L ⊠ₗ R) _ hA (by simp [src_comp hI, hB])]

/-- For the read cap, the first block is closed in the middle and the
remaining block is closed last. -/
theorem cap_layer (A B L I R : GateValue C) (hA : A.tgt = [])
    (hB : B.src = L.tgt ++ R.tgt) (hI : I.tgt = A.src) :
    L ⊠ₗ I ⊠ₗ R ≫ₗ ids C L.tgt ⊠ₗ A ⊠ₗ ids C R.tgt ≫ₗ B =
      ids C L.src ⊠ₗ (I ≫ₗ A) ⊠ₗ ids C R.src ≫ₗ L ⊠ₗ R ≫ₗ B := by
  rw [← comp_assoc _ _ B (by simp [hI]) (by simp [hA, hB]),
    cap_layer_inner A L I R hA hI,
    comp_assoc _ (L ⊠ₗ R) B (by simp [tgt_comp hI, hA]) hB.symm]


end SymPlGH.Paper.StepsDiscs.GateValue
