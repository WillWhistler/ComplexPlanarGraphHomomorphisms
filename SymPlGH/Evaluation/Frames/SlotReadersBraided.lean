module

public import SymPlGH.Evaluation.Frames.SlotReadersResolution
public import SymPlGH.Evaluation.Frames.BlockBraid
public import SymPlGH.Evaluation.Frames.SlotPassage
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Core.RegularProductBraidedCommutativity
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# The slot readers of a slot resolution are braided for the fused crossing

See Lemma 13.19 (the regular product is
braided commutative), Lemma 13.19 (Lemma 13.19).

Write `γ_j` for the slot map of the fused code at slot `j` and `X_q` for the cable of `q` fused code
wires through one fused code wire.

* The slot map is natural for the passage of one wire through the code (`slotMap_passNatural` at the
  code as its own carrier, `lineCarrier`): `X_{n+2} (γ_j ⊗ 1) = (1 ⊗ γ_j) X_1`. The passages are
  unitary, so the inverse passages satisfy `X_{n+2}ᴴ (1 ⊗ γ_j) = (γ_j ⊗ 1) X_1ᴴ`, and `X_{n+2}ᴴ` is the
  passage of one wire through the frame: the slot map is natural on the carrier side
  (`frameWire_carrierNatural`).
* The exchange `T` of two frames is the cable of the frame through itself
  (`physicalCableBlockExchange_eq_frame`), so `T (γ_j ⊗ γ_{j'}) = (γ_{j'} ⊗ γ_j) K` with `K` the inverse
  crossing of two wires (`exchange_slotMaps`).
* The regular product absorbs `T` (`physicalRegularProduct_braidedCommutative`), so the product of the
  images of `a` at `j` and `b` at `j'` is the crossed sum of the products of the images in the other order
  (`fusedSlotPoint_mul_braided`), and after compression the merges into the slots are braided for the
  fused crossing (`SlotResolution.slotReaders_braided`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ}

local notation "γ" => physicalRegularSlotMap (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
  F.fR_natural
local notation "X" => orderedCablePassage F.fusedCross

/-- The slot map is natural for the passage of one fused wire through the code. -/
theorem slotMap_wireNatural (j : Fin (n + 2)) :
    X (n + 2) * (γ j ⊗ₖ (1 : Matrix F.Pt F.Pt ℂ)) = ((1 : Matrix F.Pt F.Pt ℂ) ⊗ₖ γ j) * X 1 :=
  slotMap_passNatural F.fused () (F.fused.lineCarrier ()) n j

/-- **The slot map is natural on the carrier side**: passing one wire through the frame after the
slot map is the slot map after the inverse crossing of two wires. -/
theorem frameWire_carrierNatural (j : Fin (n + 2)) :
    (X (n + 2))ᴴ * ((1 : Matrix F.Pt F.Pt ℂ) ⊗ₖ γ j) = (γ j ⊗ₖ (1 : Matrix F.Pt F.Pt ℂ)) * (X 1)ᴴ := by
  have u1 := orderedCablePassage_unitary F.fusedCross (F.fused.unitary () ()).1 (F.fused.unitary () ()).2 1
  have u2 := orderedCablePassage_unitary F.fusedCross (F.fused.unitary () ()).1 (F.fused.unitary () ()).2
    (n + 2)
  simp only at u1 u2
  calc (X (n + 2))ᴴ * ((1 : Matrix F.Pt F.Pt ℂ) ⊗ₖ γ j)
      = (X (n + 2))ᴴ * (((1 : Matrix F.Pt F.Pt ℂ) ⊗ₖ γ j) * (X 1 * (X 1)ᴴ)) := by erw [u1.2]; rw [Matrix.mul_one]
    _ = (X (n + 2))ᴴ * (X (n + 2) * (γ j ⊗ₖ (1 : Matrix F.Pt F.Pt ℂ))) * (X 1)ᴴ := by
        rw [slotMap_wireNatural]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc]; erw [u2.1]; rw [Matrix.one_mul]

/-- The inverse crossing of two fused wires, on one-wire coordinates. -/
abbrev wireCrossInv : Matrix ((Fin 1 → F.Pt) × (Fin 1 → F.Pt)) ((Fin 1 → F.Pt) × (Fin 1 → F.Pt)) ℂ :=
  orderedCablePassage (X 1)ᴴ 1

/-- The entries of the inverse wire crossing are those of the fused crossing. -/
theorem wireCrossInv_apply (y u u' y' : Fin 1 → F.Pt) :
    wireCrossInv F (y, u) (u', y') = F.fusedCross (y 0, u 0) (u' 0, y' 0) := by
  unfold wireCrossInv
  rw [orderedCablePassage_one, orderedCablePassage_one]
  conv_rhs => rw [F.fusedCross_opposite]
  simp [reindexMatrixPassage, Matrix.conjTranspose_apply, oneCodeIndex]

/-- The inverse crossing on two basis points is the fused crossing. -/
theorem wireCrossInv_mul_points (a b : F.Pt) :
    wireCrossInv F * columnTensor (oneWireBasisPoint (fun _ => a)) (oneWireBasisPoint (fun _ => b)) =
      ∑ b', ∑ a', F.fusedCross (b', a') (a, b) •
        columnTensor (oneWireBasisPoint (fun _ : Fin 1 => b')) (oneWireBasisPoint (fun _ : Fin 1 => a')) := by
  ext ⟨y, u⟩ ⟨⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((fun _ => a), (fun _ => b))]
  · simp only [columnTensor_apply, oneWireBasisPoint, Matrix.of_apply, ite_true, mul_one, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, wireCrossInv_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (y 0) (fun b' _ hb' => Finset.sum_eq_zero fun a' _ => by
        have : ¬ y = fun _ => b' := fun e => hb' (by rw [e])
        simp [this]) (by simp)]
    rw [Finset.sum_eq_single (u 0) (fun a' _ ha' => by
        have : ¬ u = fun _ => a' := fun e => ha' (by rw [e])
        simp [this]) (by simp)]
    have hy : y = fun _ => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hu : u = fun _ => u 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [← hy, ← hu]
    simp
  · rintro ⟨u', y'⟩ _ h
    simp only [columnTensor_apply, oneWireBasisPoint, Matrix.of_apply]
    by_cases h1 : u' = fun _ => a
    · have h2 : ¬ y' = fun _ => b := fun h2 => h (by rw [h1, h2])
      simp [h2]
    · simp [h1]
  · simp

local notation "T" => physicalCableBlockExchange (n := n) F.fR F.fR_square F.fR_braid

/-- **The exchange of two frames moves the slot maps past each other** (Lemma 13.19): exchanging the
images at the slots `j` and `j'` is the inverse crossing of the two wires followed by the slot maps in
the other order. -/
theorem exchange_slotMaps (j j' : Fin (n + 2)) :
    T * (γ j ⊗ₖ γ j') = (γ j' ⊗ₖ γ j) * wireCrossInv F := by
  have hT : T = orderedCablePassage (X (n + 2))ᴴ (n + 2) :=
    physicalCableBlockExchange_eq_frame F.fused () n
  have h3 : orderedCablePassage (X (n + 2))ᴴ (n + 2) * (γ j ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ γ j) * orderedCablePassage (X (n + 2))ᴴ 1 :=
    slotMap_passNatural (F.fused.single ()) () (F.fused.frameCarrier () n) n j
  have h4 : orderedCablePassage (X (n + 2))ᴴ 1 * ((1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ) ⊗ₖ γ j') =
      (γ j' ⊗ₖ (1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ)) * wireCrossInv F :=
    orderedCablePassage_carrierNaturality (X 1)ᴴ (X (n + 2))ᴴ (γ j') (frameWire_carrierNatural F j') 1
  have split : γ j ⊗ₖ γ j' = (γ j ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
      ((1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ) ⊗ₖ γ j') := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have join : γ j' ⊗ₖ γ j = ((1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) ⊗ₖ γ j) *
      (γ j' ⊗ₖ (1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hT, split, ← Matrix.mul_assoc, h3, Matrix.mul_assoc, h4, ← Matrix.mul_assoc, ← join]

local notation "Mr" => physicalRegularProduct (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
  F.fR_natural
local notation "Pr" => Subtype.val (physicalDistinctTupleProjection (n := n) F.fR F.fR_square F.fR_braid
  F.fR_adjoint F.fR_fix F.fR_natural)

/-- **The regular product of two slot points is braided** (Lemma 13.19): the product of the image of
`a` at `j` and of `b` at `j'` is the sum over the fused crossing of the products of the image of `b'` at
`j'` and of `a'` at `j`. -/
theorem fusedSlotPoint_mul_braided (a b : F.Pt) (j j' : Fin (n + 2)) :
    Mr * columnTensor (F.fusedSlotPoint (n := n) a j) (F.fusedSlotPoint (n := n) b j') =
      ∑ b', ∑ a', F.fusedCross (b', a') (a, b) •
        (Mr * columnTensor (F.fusedSlotPoint (n := n) b' j') (F.fusedSlotPoint (n := n) a' j)) := by
  have hv : (Pr ⊗ₖ Pr) * columnTensor (F.fusedSlotPoint (n := n) a j) (F.fusedSlotPoint (n := n) b j') =
      columnTensor (F.fusedSlotPoint (n := n) a j) (F.fusedSlotPoint (n := n) b j') := by
    rw [kronecker_mul_columnTensor', physicalRegularSlotPoint_supported, physicalRegularSlotPoint_supported]
  have hbr := physicalRegularProduct_braidedCommutative (n := n) F.fR F.fR_square F.fR_braid F.fR_fix
    F.fR_adjoint F.fR_natural
  have hsupp := physicalRegularProduct_supported (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint
    F.fR_fix F.fR_natural
  have hT : T * columnTensor (F.fusedSlotPoint (n := n) a j) (F.fusedSlotPoint (n := n) b j') =
      ∑ b', ∑ a', F.fusedCross (b', a') (a, b) •
        columnTensor (F.fusedSlotPoint (n := n) b' j') (F.fusedSlotPoint (n := n) a' j) := by
    simp only [fusedSlotPoint, physicalRegularSlotPoint]
    rw [← kronecker_mul_columnTensor', ← Matrix.mul_assoc, exchange_slotMaps, Matrix.mul_assoc,
      wireCrossInv_mul_points, Matrix.mul_sum]
    simp only [Matrix.mul_sum, Matrix.mul_smul, kronecker_mul_columnTensor']
  calc Mr * columnTensor (F.fusedSlotPoint (n := n) a j) (F.fusedSlotPoint (n := n) b j')
      = Mr * ((Pr ⊗ₖ Pr) * T * (Pr ⊗ₖ Pr)) *
          columnTensor (F.fusedSlotPoint (n := n) a j) (F.fusedSlotPoint (n := n) b j') := by rw [hbr]
    _ = Mr * (Pr ⊗ₖ Pr) * (T * ((Pr ⊗ₖ Pr) *
          columnTensor (F.fusedSlotPoint (n := n) a j) (F.fusedSlotPoint (n := n) b j'))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hsupp, hv, hT, Matrix.mul_sum]; simp only [Matrix.mul_sum, Matrix.mul_smul]

/-- Right multiplication is linear in the multiplier. -/
theorem rightMul_smul {Y : Type} [Fintype Y] [DecidableEq Y] (m : Matrix Y (Y × Y) ℂ) (c : ℂ)
    (u : Matrix Y Unit ℂ) : c • (m * insertRightUnit u) = m * insertRightUnit (c • u) := by
  ext i b
  simp only [Matrix.smul_apply, mul_insertRightUnit_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The fused crossing keeps the codes of the two points. -/
theorem fusedCross_sorts {S : Type} (f : σ → S) (a b a' b' : F.Pt) (h : F.fusedCross (b', a') (a, b) ≠ 0) :
    f b'.1 = f b.1 ∧ f a'.1 = f a.1 := by
  by_contra hc
  refine h (F.fusedCross_eq_zero _ _ ?_)
  by_cases h1 : a.1 = a'.1
  · right
    intro h2
    exact hc ⟨by rw [← h2], by rw [h1]⟩
  · exact Or.inl h1

variable {F} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The compressed images are braided for the fused crossing**. -/
theorem SlotResolution.compSlotImage_mul_braided (a b : F.Pt) (j j' : Fin (n + 2)) :
    F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R a j) (F.compSlotImage sort R b j') =
      ∑ b', ∑ a', F.fusedCross (b', a') (a, b) •
        (F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R b' j') (F.compSlotImage sort R a' j)) := by
  simp only [compSlotImage]
  simp only [R.compMulOf_columnTensor (F.fusedSlotPoint_supported _ _) (F.fusedSlotPoint_supported _ _)]
  rw [fusedSlotPoint_mul_braided]
  simp only [Matrix.mul_sum, Matrix.mul_smul]

/-- **The slot readers of a slot resolution are braided for the fused crossing** (Lemma 13.19: moving
`γ_j(a)` past `γ_{j'}(b)` is the fused crossing of the two points, each merged into its own slot). -/
theorem SlotResolution.slotReaders_braided (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    (R.slotReaders full).Braided F.fusedCross := by
  intro a b j j'
  change ∑ b', ∑ a', F.fusedCross (b', a') (a, b) • (R.slotRight a' j * R.slotRight b' j') =
    R.slotRight b j' * R.slotRight a j
  simp only [R.slotRight_mul_slotRight, rightMul_smul]
  rw [R.compSlotImage_mul_braided a b j j']
  simp only [rightMul_sum]

end SymPlGH.Evaluation.Frames.CodeFamily
