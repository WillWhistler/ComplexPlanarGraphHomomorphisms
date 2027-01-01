module

public import SymPlGH.Evaluation.Odd.Structure.OuterFineLetter
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Chains.BimPositions

/-!
# The positions of a point: orthogonal idempotents summing to one (Lemma 15.16 and Theorem 15.11)

Lemma 15.16 (the point projections `z_c = z^L_l z^R_r`), Theorem 15.11. For a point `c` of the code
family and an opening `O` of the family on its full
frame (at a support pair the joint old opening),
the positions `O.position c i` over the slots `i` are orthogonal idempotents of the reference with
sum one (the slot images of a point multiply as `δ_ij`, and their sum is the unit,
`compSlotImage_mul_point`, `sum_compSlotImage_point`):

* `OuterOpening.position_mul`, `OuterOpening.sum_position`;
* `OuterOpening.cornerPos`: the position in the corner of a component; `cornerPos_mul`,
  `sum_cornerPos`; with the point flips it is central (`cornerPosition_central`);
* `OuterOpening.unitPos`: the position as an endomorphism of the unit bimodule, with
  `unitPos_comp` (orthogonal idempotents) and `sum_unitPos` (sum one): the position fields of the
  inputs of Lemma 15.16.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)

/-- The unit column acts on the left as the identity. -/
theorem leftAction_unitCol : frobeniusLeftAction O.mul O.res.unitCol = 1 :=
  O.laws.leftUnit

/-- **The positions of a point at two slots are orthogonal idempotents.** -/
theorem position_mul (c : F.Pt) (i j : Fin (O.n + 2)) :
    (O.position c.2 i : Matrix (Fin O.k) (Fin O.k) ℂ) * O.position c.2 j =
      if i = j then (O.position c.2 i : Matrix (Fin O.k) (Fin O.k) ℂ) else 0 := by
  change frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ i) *
      frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ j) = _
  have hc : frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ i) *
      F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ j =
      O.mul * columnTensor (F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ i)
        (F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ j) := by
    rw [frobeniusLeftAction, Matrix.mul_assoc, insertLeftUnit_mul_column]
  rw [← leftAction_leftAction O.laws, hc,
    O.res.compSlotImage_mul_point (F.card_pt_of_full O.sort O.full) ⟨c.1, c.2⟩ i j]
  split_ifs
  · rfl
  · change O.mul * insertLeftUnit 0 = 0
    ext a b
    simp [insertLeftUnit, Matrix.mul_apply]

/-- **The positions of a point sum to one.** -/
theorem sum_position (c : F.Pt) :
    ∑ i, (O.position c.2 i : Matrix (Fin O.k) (Fin O.k) ℂ) = 1 := by
  change ∑ i, O.mul * insertLeftUnit (F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ i) = 1
  rw [← Matrix.mul_sum]
  have e : ∑ i, insertLeftUnit (F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ i) =
      insertLeftUnit (∑ i, F.compSlotImage O.sort O.res ⟨c.1, c.2⟩ i) := by
    ext a b
    simp [insertLeftUnit, Matrix.sum_apply, Finset.sum_mul]
  rw [e, O.res.sum_compSlotImage_point (F.card_pt_of_full O.sort O.full)]
  exact O.leftAction_unitCol

variable {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V)

/-- **The position in the corner of a component.** -/
def cornerPos {s : σ} (x : F.X s) (i : Fin (O.n + 2)) : cornerAlg hV :=
  ⟨cornerHom hV (O.position x i), O.position x i, rfl⟩

/-- The corner positions of a point are orthogonal idempotents. -/
theorem cornerPos_mul {s : σ} (x : F.X s) (i j : Fin (O.n + 2)) :
    O.cornerPos hV x i * O.cornerPos hV x j = if i = j then O.cornerPos hV x i else 0 := by
  apply Subtype.ext
  change cornerHom hV (O.position x i) * cornerHom hV (O.position x j) = _
  rw [← map_mul]
  have e : O.position x i * O.position x j = if i = j then O.position x i else 0 := by
    apply Subtype.ext
    have h := O.position_mul ⟨s, x⟩ i j
    split_ifs at h ⊢ <;> simpa using h
  rw [e]
  split_ifs <;> simp [cornerPos]

/-- The corner positions of a point sum to one. -/
theorem sum_cornerPos {s : σ} (x : F.X s) : ∑ i, O.cornerPos hV x i = 1 := by
  apply Subtype.ext
  change ((∑ i, O.cornerPos hV x i : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) = 1
  rw [show ((∑ i, O.cornerPos hV x i : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      ∑ i, cornerHom hV (O.position x i) from by simp [cornerPos], ← map_sum]
  have e : ∑ i, O.position x i = 1 := Subtype.ext (by simpa using O.sum_position ⟨s, x⟩)
  rw [e, map_one]

/-- The corner positions of a flipping point are central. -/
theorem cornerPos_central {s : σ} {x : F.X s} (flips : F.PointFlips s x) (i : Fin (O.n + 2))
    (a : cornerAlg hV) : O.cornerPos hV x i * a = a * O.cornerPos hV x i :=
  O.cornerPosition_central hV flips i a

/-- **The position as an endomorphism of the unit bimodule.** -/
def unitPos {s : σ} {x : F.X s} (flips : F.PointFlips s x) (i : Fin (O.n + 2)) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  BimCat.centralUnit (O.cornerPos hV x i) (O.cornerPos_central hV flips i)

/-- The unit positions of a flipping point are orthogonal idempotents. -/
theorem unitPos_comp {s : σ} {x : F.X s} (flips : F.PointFlips s x) (i j : Fin (O.n + 2)) :
    O.unitPos hV flips i ≫ O.unitPos hV flips j = if i = j then O.unitPos hV flips i else 0 := by
  unfold unitPos
  rw [BimCat.centralUnit_comp]
  have e := O.cornerPos_mul hV x j i
  split_ifs with h
  · subst h
    simp only [ite_true] at e
    simp only [e]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h'.symm h)] at e
    simp only [e]
    exact BimCat.centralUnit_zero

/-- The unit positions of a flipping point sum to the identity. -/
theorem sum_unitPos {s : σ} {x : F.X s} (flips : F.PointFlips s x) :
    ∑ i, O.unitPos hV flips i = 𝟙 _ := by
  unfold unitPos
  rw [BimCat.centralUnit_sum]
  simp only [O.sum_cornerPos hV x]
  exact BimCat.centralUnit_one

end OuterOpening

end SymPlGH.Evaluation.Odd
