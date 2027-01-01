module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPositionProduct
public import SymPlGH.Evaluation.Odd.Structure.ShoreMatrices
public import SymPlGH.Evaluation.Odd.Structure.OuterWireTrace
public import SymPlGH.Evaluation.Odd.Structure.OuterSeed
public import SymPlGH.Evaluation.Odd.Structure.PositionLaws
public import SymPlGH.Evaluation.Odd.Structure.OuterPositionFull
public import SymPlGH.Evaluation.Odd.Structure.ComplexEntrance

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rank statement of the positions `z_c = z^L_l z^R_r` on the wire (Lemma 15.16; Theorem 44.3)

Lemma 15.16 (every `z_c` is a full projection of `E_s` of rank `m d_α` in the block over `M_(d_α)`, the same for
all `c`, `s` and `α`), Theorem 44.3 (`a Y z_(i,j) ≠ 0` by the rank statement at the charge of `Yᵛ`; the right support
`z_c W b ≠ 0` and the left support `b' W z_d ≠ 0`), Theorem 15.11.

On the left carrier `V = V_(L,1)` of the matrices `M : ShoreMatrices` of a support pair, opened at a passing component of
a joint old opening, with `z^L_l` the position of the copied point of `O_L` at a slot of sort `false` and `z^R_r` that
of `O_R` at a slot of sort `true`:

* `ComplexEntrance.pointBlock_offDiag`: **(Theorem 15.11)**: the blocks of a charged passage out of the copied point are
  diagonal, `Σ_k |P_(k←p)(y, x)|² = δ_(y x)` (the cap of the neutral passage at the point is the identity);
* `MaskedDoubleHadamardForm.trace_chargedBlock`: every block of a charged passage has the trace `|S|`;
* `ShoreMatrices.L1_rightBlock`, `L1_leftBlock`, `L1_rightBlock_out_diag`: the blocks of `O_R` on `V` are the blocks of
  the charged passage of the right chart transported by `U`, those of `O_L` the transposes of the opposite blocks of
  the charged passage of the left chart (grade `N − 1`), and the blocks of `O_R` into the point have the diagonal
  `|S| / q` (Section 15);
* `ShoreMatrices.trace_L1_cellBlocks`, `trace_L1_cellReaders`: the products of the blocks of the two codes have the
  trace `|S| |T| / q`, both out of the two points and into them;
* `OuterOpening.openedRight_position`: **(Lemma 13.19)**, the right action of a position on the full opening is
  `Σ_J R_K(γ_j e_J) ⊗ ρ'_J` with the opened readers `ρ'_J = (B_(p←J))^*`;
* `OuterOpening.trace_wire_cell_at`, `trace_wire_cell_right_at`: on any carrier of any code family on its full frame,
  at the positions of points `x₁`, `x₂` of two codes at two slots, the traces `Tr_W(l(z_c) r(k))`,
  `Tr_W(l(k) r(z_c))` are `a τ(k)` when the products of the blocks of the two codes out of (into) the points have the
  trace `a`;
* `ShoreMatrices.trace_wire_cell`: **The right support** (Lemma 15.16): `Tr_W(l(z_c) r(k)) = (|S| |T| / q) τ(k)`;
* `ShoreMatrices.trace_wire_cell_right`: **the left support**: `Tr_W(l(k) r(z_c)) = (|S| |T| / q) τ(k)`.

The constant `|S| |T| / q = q / (h_L h_R)` is nonzero. The route does not pass through the Murray–von Neumann
equivalence of the `z_c` in `E_s` as in the text: the passage of the product `z^L_l z^R_r` has the products of the
blocks of the two codes, and the trace of such a product is read from one diagonal factor (Theorem 15.11) and the flat
diagonal of the other (Section 15).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix ComplexOrder

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)} {C : MaskedHadamardClassNumbering H S}

/-- **(Theorem 15.11): the blocks of the charged passage out of the copied point are diagonal.** The cap of the neutral
passage at the point is the identity, and its entry at `(y, x)` is `Σ_k |P_(k←p)(y, x)|²`. -/
theorem ComplexEntrance.pointBlock_offDiag {N : ℕ} (E : ComplexEntrance C N)
    (k : Fin (Fintype.card (Fin q) / S.card)) {y x : Fin q} (h : y ≠ x) :
    passageBlock C.chargedPassage k C.referenceClass y x = 0 := by
  have t : passageBlock C.neutralPassage C.referenceClass C.referenceClass = 1 :=
    (E.transparent C.referenceClass).trans (by simp)
  rw [← C.carrierPowerPassage_zero_eq_neutral'] at t
  have e := congrFun (congrFun t y) x
  rw [Matrix.one_apply_ne h] at e
  change supportedCarrierPower (carrierCodePassageBlock C.chargedPassage y x) 0 C.referenceClass
    C.referenceClass = 0 at e
  rw [supportedCarrierPower_zero] at e
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at e
  have hnn : ∀ k' ∈ (Finset.univ : Finset (Fin (Fintype.card (Fin q) / S.card))),
      0 ≤ star (carrierCodePassageBlock C.chargedPassage y x k' C.referenceClass) *
        carrierCodePassageBlock C.chargedPassage y x k' C.referenceClass :=
    fun k' _ => star_mul_self_nonneg _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp e k (Finset.mem_univ _)
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact star_eq_zero.mp h1
  · exact h1

namespace MaskedDoubleHadamardForm

/-- **Every block of the charged passage has the trace `|S|`** (Section 15). -/
theorem trace_chargedBlock (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J I₀ : Fin (Fintype.card (Fin q) / S.card)) :
    (passageBlock C.chargedPassage J I₀).trace = S.card := by
  rw [F.passageBlock_chargedPassage_eq_Q hadamard I₀ J, trace_submatrix_equiv]
  have : Nonempty S := ⟨C.anchor⟩
  rw [SForm.trace_Q (F.gaugedSForm_gauged hadamard)]
  simp

end MaskedDoubleHadamardForm

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

/-- `(Uᴴ Xᵀ U)_(j j) = (Uᵀ X Uᵀᴴ)_(j j)`. -/
theorem diag_conjTranspose_transpose {n : Type} [Fintype n] (U X : Matrix n n ℂ) (j : n) :
    (Uᴴ * Xᵀ * U) j j = (Uᵀ * X * Uᵀᴴ) j j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The product of two sums of Kronecker products.** -/
theorem sum_kron_mul_sum {X Y : Type} [Fintype X] [Fintype Y] {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (A : ι₁ → Matrix X X ℂ) (B : ι₁ → Matrix Y Y ℂ) (A' : ι₂ → Matrix X X ℂ) (B' : ι₂ → Matrix Y Y ℂ) :
    (∑ i, A i ⊗ₖ B i) * (∑ j, A' j ⊗ₖ B' j) = ∑ ij : ι₁ × ι₂, (A ij.1 * A' ij.2) ⊗ₖ (B ij.1 * B' ij.2) := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp_rw [← mul_kronecker_mul]

namespace OuterOpening

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F) {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- **(Lemma 13.19): the opened reader at a position**: the right action of the position of the point `x₀` at the slot
`j` of sort `s` on the full opening `K ⊗ Y` is `Σ_x R_K(γ_j e_x) ⊗ (B_(x₀ ← x))^*`, the blocks of the passage of the
code `s` into its point read through the inverse passage. -/
theorem openedRight_position_at (P : F.Carrier Y) {s : σ} (x₀ : F.X s) (j : Fin (F.slotCount O.sort s)) :
    openedRight O.mul O.res.unitCol (F.compPass P O.sort O.res.ι)
        (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s, x₀⟩ (F.slotAt O.sort s j))) =
      ∑ x : F.X s, rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ (F.slotAt O.sort s j) t ()) ⊗ₖ
        (passageBlock (P.pass s) x₀ x)ᴴ := by
  have cu := (O.pass_unitary P).1
  have cu' := (O.pass_unitary P).2
  rw [openedRight_eq_rightActM cu cu' (O.pass_mul P), leftAction_unit O.laws]
  exact (F.slotPointedAt O.res O.full x₀).rightAct_point cu ((P.unitary s).2)
    (Even.Record.slotPointedAt_passes O.res O.full x₀ P) j

/-- **The right multiplications by the images of the points of one code at one slot sum to one.** -/
theorem sum_rightMulM_slot (s : σ) (i : Fin (O.n + 2)) (hi : O.sort i = s) :
    ∑ x : F.X s, rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ i t ()) = 1 := by
  rw [← rightMulM_sum]
  have e : (∑ x : F.X s, fun t => F.compSlotImage O.sort O.res ⟨s, x⟩ i t ()) =
      fun t => O.res.unitCol t () := by
    funext t
    rw [Finset.sum_apply]
    have h := congrFun (congrFun (O.res.sum_compSlotImage_sort hi) t) ()
    rw [Matrix.sum_apply] at h
    exact h
  rw [e]
  exact frobRight_unit O.laws

variable {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)

/-- The corner image of the product of two positions is the compression of the product of the two left
multiplications. -/
theorem cornerPos_mul_coe {s₁ s₂ : σ} (x₁ : F.X s₁) (x₂ : F.X s₂) (j l : Fin (O.n + 2)) :
    ((O.cornerPos hV x₁ j * O.cornerPos hV x₂ l : cornerAlg hV) : Matrix (Fin r) (Fin r) ℂ) =
      Vᴴ * ((O.position x₁ j : Matrix (Fin O.k) (Fin O.k) ℂ) *
        (O.position x₂ l : Matrix (Fin O.k) (Fin O.k) ℂ)) * V := by
  change Vᴴ * (O.position x₁ j : Matrix (Fin O.k) (Fin O.k) ℂ) * V *
    (Vᴴ * (O.position x₂ l : Matrix (Fin O.k) (Fin O.k) ℂ) * V) = _
  set A := (O.position x₁ j : Matrix (Fin O.k) (Fin O.k) ℂ)
  set B := (O.position x₂ l : Matrix (Fin O.k) (Fin O.k) ℂ)
  have hB : V * Vᴴ * B = B * (V * Vᴴ) := hV.central B (O.position x₂ l).2
  calc Vᴴ * A * V * (Vᴴ * B * V) = Vᴴ * A * (V * Vᴴ * B) * V := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * A * (B * (V * Vᴴ)) * V := by rw [hB]
    _ = Vᴴ * (A * B) * (V * (Vᴴ * V)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV.iso, Matrix.mul_one]

/-- **The right support of a carrier at the positions of two codes** (Lemma 15.16): at a passing component, for the
position of the point `x₁` of the code `s₁` at the slot `j` and that of the point `x₂` of the code `s₂` at the slot
`l`, if every product of a block of `s₁` out of `x₁` with a block of `s₂` out of `x₂` has the trace `a`, then
`Tr_W(l(z_j z_l) r(k)) = a τ(k)` for every `k` of the corner. -/
theorem trace_wire_cell_at (W : F.Carrier Y) (pW : CPass O.res V W) {s₁ s₂ : σ} (x₁ : F.X s₁) (x₂ : F.X s₂)
    (j l : Fin (O.n + 2)) (hj : O.sort j = s₁) (hl : O.sort l = s₂) (a : ℂ)
    (hB : ∀ b₁ b₂, (passageBlock (W.pass s₁) b₁ x₁ * passageBlock (W.pass s₂) b₂ x₂).trace = a)
    (k : cornerAlg hV) :
    ((carrierData O.res W hV hp pW).letter.bim.left (O.cornerPos hV x₁ j * O.cornerPos hV x₂ l) *
      (carrierData O.res W hV hp pW).letter.bim.right (op k)).trace = a * (cornerRefFrobenius hV).τ k := by
  refine OpenedCarrierData.trace_left_right _
    (z := frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s₁, x₁⟩ j) *
      F.compSlotImage O.sort O.res ⟨s₂, x₂⟩ l)
    (B := fun b : F.X s₁ × F.X s₂ => passageBlock (W.pass s₁) b.1 x₁ * passageBlock (W.pass s₂) b.2 x₂)
    (zb := fun b : F.X s₁ × F.X s₂ => frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s₁, b.1⟩ j) *
      F.compSlotImage O.sort O.res ⟨s₂, b.2⟩ l)
    ?_ (fun b => hB b.1 b.2) ?_ _ ?_ k
  · intro e
    exact pass_point_mul (carrierData O.res W hV hp pW).passMul
      (fun e => SlotResolution.compPass_compSlotImage_code F W O.res s₁ x₁ j e)
      (fun e => SlotResolution.compPass_compSlotImage_code F W O.res s₂ x₂ l e) e
  · have h₁ : ∑ b : F.X s₁, F.compSlotImage O.sort O.res ⟨s₁, b⟩ j = O.res.unitCol := by
      rw [O.res.sum_compSlotImage_sort hj]
      rfl
    have h₂ : ∑ b : F.X s₂, F.compSlotImage O.sort O.res ⟨s₂, b⟩ l = O.res.unitCol := by
      rw [O.res.sum_compSlotImage_sort hl]
      rfl
    exact sum_point_mul (m := O.mul)
      (zb₁ := fun b : F.X s₁ => F.compSlotImage O.sort O.res ⟨s₁, b⟩ j)
      (zb₂ := fun b : F.X s₂ => F.compSlotImage O.sort O.res ⟨s₂, b⟩ l)
      O.laws.leftUnit h₁ h₂
  · rw [O.cornerPos_mul_coe hV x₁ x₂ j l, leftAction_leftAction O.laws]
    rfl

/-- **The left support of a carrier at the positions of two codes** (Theorem 44.3, the dual of Lemma 15.16): if every
product of a block of `s₂` into `x₂` with a block of `s₁` into `x₁` has the real trace `a`, then
`Tr_W(l(k) r(z_j z_l)) = a τ(k)` for every `k` of the corner. The right action of each position is the opened reader
of Lemma 13.19 (`openedRight_position_at`), so the right action of the product is
`Σ_(x, y) R_K(γ_l e_x) R_K(γ_j e_y) ⊗ ρ'_x ρ'_y`. -/
theorem trace_wire_cell_right_at (W : F.Carrier Y) (pW : CPass O.res V W) {s₁ s₂ : σ} (x₁ : F.X s₁) (x₂ : F.X s₂)
    (j l : Fin (O.n + 2)) (hj : O.sort j = s₁) (hl : O.sort l = s₂) (a : ℂ) (ha : star a = a)
    (hR : ∀ x y, (passageBlock (W.pass s₂) x₂ x * passageBlock (W.pass s₁) x₁ y).trace = a)
    (k : cornerAlg hV) :
    ((carrierData O.res W hV hp pW).letter.bim.left k *
      (carrierData O.res W hV hp pW).letter.bim.right (op (O.cornerPos hV x₁ j * O.cornerPos hV x₂ l))).trace =
      a * (cornerRefFrobenius hV).τ k := by
  have hjR : F.slotAt O.sort s₁ (Fin.cast (congrArg (F.slotCount O.sort) hj) (slotSigma O.sort j).2) = j :=
    slotAt_slotSigma F O.sort j hj
  have hjL : F.slotAt O.sort s₂ (Fin.cast (congrArg (F.slotCount O.sort) hl) (slotSigma O.sort l).2) = l :=
    slotAt_slotSigma F O.sort l hl
  have eR : openedRight O.mul O.res.unitCol (F.compPass W O.sort O.res.ι)
      (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s₁, x₁⟩ j)) =
      ∑ y : F.X s₁, rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s₁, y⟩ j t ()) ⊗ₖ
        (passageBlock (W.pass s₁) x₁ y)ᴴ := by
    have e := O.openedRight_position_at W x₁ (Fin.cast (congrArg (F.slotCount O.sort) hj) (slotSigma O.sort j).2)
    rw [hjR] at e
    exact e
  have eL : openedRight O.mul O.res.unitCol (F.compPass W O.sort O.res.ι)
      (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s₂, x₂⟩ l)) =
      ∑ x : F.X s₂, rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s₂, x⟩ l t ()) ⊗ₖ
        (passageBlock (W.pass s₂) x₂ x)ᴴ := by
    have e := O.openedRight_position_at W x₂ (Fin.cast (congrArg (F.slotCount O.sort) hl) (slotSigma O.sort l).2)
    rw [hjL] at e
    exact e
  have hAR : (O.position x₁ j : Matrix (Fin O.k) (Fin O.k) ℂ) ∈ O.res.refAlg := (O.position x₁ j).2
  have hAL : (O.position x₂ l : Matrix (Fin O.k) (Fin O.k) ℂ) ∈ O.res.refAlg := (O.position x₂ l).2
  refine OpenedCarrierData.trace_left_right_of_sum (carrierData O.res W hV hp pW)
    (O.res.refAlg.mul_mem hAR hAL)
    (fun xy : F.X s₂ × F.X s₁ =>
      rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s₂, xy.1⟩ l t ()) *
        rightMulM O.mul (fun t => F.compSlotImage O.sort O.res ⟨s₁, xy.2⟩ j t ()))
    (fun xy : F.X s₂ × F.X s₁ => (passageBlock (W.pass s₂) x₂ xy.1)ᴴ * (passageBlock (W.pass s₁) x₁ xy.2)ᴴ)
    ?_ ?_ (a := a) ?_ _ (O.cornerPos_mul_coe hV x₁ x₂ j l) k
  · rw [openedRight_mul O.laws (carrierData O.res W hV hp pW).cu' hAR]
    change openedRight O.mul O.res.unitCol (F.compPass W O.sort O.res.ι)
        (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s₂, x₂⟩ l)) *
      openedRight O.mul O.res.unitCol (F.compPass W O.sort O.res.ι)
        (frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res ⟨s₁, x₁⟩ j)) = _
    rw [eL, eR, sum_kron_mul_sum]
    rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, O.sum_rightMulM_slot s₁ j hj, Matrix.mul_one]
    exact O.sum_rightMulM_slot s₂ l hl
  · intro xy
    have e : ((passageBlock (W.pass s₂) x₂ xy.1)ᴴ * (passageBlock (W.pass s₁) x₁ xy.2)ᴴ).trace = a := by
      rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Matrix.trace_mul_comm, hR xy.1 xy.2, ha]
    exact e

end OuterOpening

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The blocks of `O_R` on `V`** are the blocks of the charged passage of the right chart transported by the
normalized source `U` (Theorem 15.11). -/
theorem L1_rightBlock (b a : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    passageBlock (M.L1.pass true) b a =
      MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *
        passageBlock charts.right.chargedPassage b a *
        (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))ᴴ := by
  obtain ⟨-, -, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  rw [M.L1_true, lawsPL.power_one]
  exact transportCodePassage_block _ _ b a

/-- **The blocks of `O_L` on `V`** (grade `N − 1`) are the transposes of the opposite blocks of the charged passage of
the left chart (Theorem 15.11, the mates at opposite grades). -/
theorem L1_leftBlock (a c : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    passageBlock (M.L1.pass false) a c = (passageBlock charts.left.chargedPassage c a)ᵀ := by
  obtain ⟨-, lawsQL, -, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have hN : 1 ≤ period := C.entryPositive
  rw [M.L1_false, Nat.mul_one]
  refine (passageBlock_mate_grade hN lawsQL hN a c).trans ?_
  rw [lawsQL.power_one]

/-- **The blocks of `O_R` on `V` into its point have the diagonal `|S| / q`** (Section 15). -/
theorem L1_rightBlock_out_diag (b : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (y : Fin q) :
    passageBlock (M.L1.pass true) charts.right.referenceClass b y y =
      (pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  rw [M.L1_true]
  exact (MaskedDoubleHadamardForm.transportedBlock_diag charts.rightForm M.hadamard
    charts.right.referenceClass b y).trans (by rw [Fintype.card_fin])

include M in
/-- **The transported blocks of the left chart have the diagonal `|T| / q`** (Theorem 15.11 on the left shore), read
on the transposed coordinates of `V`: `(Uᴴ Xᵀ U)_(j j) = |T| / q` for every block `X` of the charged passage of the
left chart. -/
theorem left_transported_diag (J I₀ : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (j : Fin q) :
    ((MaskedDoubleHadamardForm.normalizedSource (core D.presentation))ᴴ *
        (passageBlock charts.left.chargedPassage J I₀)ᵀ *
        MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) j j =
      (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  obtain ⟨-, -, -, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have hU : MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ =
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))ᵀ := by
    unfold MaskedDoubleHadamardForm.normalizedSource
    rw [Matrix.transpose_smul]
  have h := MaskedDoubleHadamardForm.transportedBlock_diag charts.leftForm M.hadamard.transpose J I₀ j
  rw [lawsQR.power_one, transportCodePassage_block, hU] at h
  rw [diag_conjTranspose_transpose]
  exact h.trans (by rw [Fintype.card_fin])

/-- **The products of the blocks out of the two points have the trace `|S| |T| / q`** (for
Lemma 15.17): the block of `O_R`
out of its point is `U D Uᴴ` with `D` diagonal of trace `|S|` (Section 15), and the block of `O_L` out of its
point has the transported diagonal `|T| / q`. -/
theorem trace_L1_cellBlocks (b₁ : Fin (Fintype.card (Fin q) / pair.rightSupport.card))
    (b₂ : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    (passageBlock (M.L1.pass true) b₁ charts.right.referenceClass *
        passageBlock (M.L1.pass false) b₂ charts.left.referenceClass).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  rw [M.L1_rightBlock, M.L1_leftBlock]
  set U := MaskedDoubleHadamardForm.normalizedSource (core D.presentation)
  set Dm := passageBlock charts.right.chargedPassage b₁ charts.right.referenceClass
  set Xm := passageBlock charts.left.chargedPassage charts.left.referenceClass b₂
  have hoff : ∀ y x, y ≠ x → Dm y x = 0 := fun y x h => entR.pointBlock_offDiag b₁ h
  calc (U * Dm * Uᴴ * Xmᵀ).trace = (Dm * (Uᴴ * Xmᵀ * U)).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ j, Dm j j * (Uᴴ * Xmᵀ * U) j j := trace_diag_mul _ _ hoff
    _ = ∑ j, Dm j j * ((pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [M.left_transported_diag]
    _ = Dm.trace * ((pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹) := by
        rw [← Finset.sum_mul]
        rfl
    _ = _ := by
        rw [MaskedDoubleHadamardForm.trace_chargedBlock charts.rightForm M.hadamard b₁
          charts.right.referenceClass]
        ring

/-- **The products of the blocks into the two points have the trace `|S| |T| / q`**: the block of `O_L` into its
point is the transpose of a block of the left chart out of its point, diagonal of trace `|T|` (Theorem 15.11), and the
block of `O_R` into its point has the diagonal `|S| / q` (Section 15). -/
theorem trace_L1_cellReaders (x : Fin (Fintype.card (Fin q) / pair.leftSupport.card))
    (y : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    (passageBlock (M.L1.pass false) charts.left.referenceClass x *
        passageBlock (M.L1.pass true) charts.right.referenceClass y).trace =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ := by
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  have hoff : ∀ a b, a ≠ b → passageBlock (M.L1.pass false) charts.left.referenceClass x a b = 0 := by
    intro a b h
    rw [M.L1_leftBlock, Matrix.transpose_apply]
    exact entL.pointBlock_offDiag x (Ne.symm h)
  rw [trace_diag_mul _ _ hoff]
  calc ∑ j, passageBlock (M.L1.pass false) charts.left.referenceClass x j j *
        passageBlock (M.L1.pass true) charts.right.referenceClass y j j
      = ∑ j, passageBlock (M.L1.pass false) charts.left.referenceClass x j j *
          ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [M.L1_rightBlock_out_diag]
    _ = (passageBlock (M.L1.pass false) charts.left.referenceClass x).trace *
          ((pair.rightSupport.card : ℂ) * (q : ℂ)⁻¹) := by
        rw [← Finset.sum_mul]
        rfl
    _ = _ := by
        rw [M.L1_leftBlock, Matrix.trace_transpose,
          MaskedDoubleHadamardForm.trace_chargedBlock charts.leftForm M.hadamard.transpose x
            charts.left.referenceClass]
        ring

/-- The outer code family of the matrices of the shore. -/
abbrev outerFamily : CodeFamily Bool := outerCodeFamily _ _ M.hL M.hR

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (pL1 : CPass O.res V M.L1)

/-- **The right support of the wire at the positions `z_c`** (Lemma 15.16): on `W = F(V_(L,1))` at a passing
component, for the position `z^L_l` of the copied point of `O_L` at a slot of sort `false` and `z^R_j` of `O_R` at a
slot of sort `true`, `Tr_W(l(z^R_j z^L_l) r(k)) = (|S| |T| / q) τ(k)` for every `k` of the corner. -/
theorem trace_wire_cell (l j : Fin (O.n + 2)) (hl : O.sort l = false) (hj : O.sort j = true)
    (k : cornerAlg hV) :
    ((carrierData O.res M.L1 hV hp pL1).letter.bim.left
        (O.cornerPos hV (s := true) charts.right.referenceClass j * O.cornerPos hV (s := false) charts.left.referenceClass l) *
      (carrierData O.res M.L1 hV hp pL1).letter.bim.right (op k)).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ k :=
  O.trace_wire_cell_at hV hp M.L1 pL1 (s₁ := true) (s₂ := false) charts.right.referenceClass
    charts.left.referenceClass j l hj hl _ (fun b₁ b₂ => M.trace_L1_cellBlocks b₁ b₂) k

/-- **The left support of the wire at the positions `z_c`** (Theorem 44.3, the dual of Lemma 15.16 at the charge of
`Wᵛ`): `Tr_W(l(k) r(z^R_j z^L_l)) = (|S| |T| / q) τ(k)` for every `k` of the corner. The right action of each position
is the opened reader of Lemma 13.19 (`openedRight_position`), so the right action of the product is
`Σ_(x, y) R_K(γ_l e_x) R_K(γ_j e_y) ⊗ ρ'^L_x ρ'^R_y`, and `Tr(ρ'^L_x ρ'^R_y) = |S| |T| / q`. -/
theorem trace_wire_cell_right (l j : Fin (O.n + 2)) (hl : O.sort l = false) (hj : O.sort j = true)
    (k : cornerAlg hV) :
    ((carrierData O.res M.L1 hV hp pL1).letter.bim.left k *
      (carrierData O.res M.L1 hV hp pL1).letter.bim.right
        (op (O.cornerPos hV (s := true) charts.right.referenceClass j * O.cornerPos hV (s := false) charts.left.referenceClass l))).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ k :=
  O.trace_wire_cell_right_at hV hp M.L1 pL1 (s₁ := true) (s₂ := false) charts.right.referenceClass
    charts.left.referenceClass j l hj hl _ (by simp) (fun x y => M.trace_L1_cellReaders x y) k

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
