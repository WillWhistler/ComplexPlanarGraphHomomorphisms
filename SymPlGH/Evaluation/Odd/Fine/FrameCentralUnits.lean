module

public import SymPlGH.Evaluation.Odd.Fine.OpenedFrameActual
public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Frames.RegularCentral
public import SymPlGH.Evaluation.Frames.SlotImageLiteral
public import SymPlGH.Evaluation.Frames.SlotPointed
public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.PositionSeed

/-!
# Central units from member frame states are actual maps of the opened words Lemma 15.16, Section 13

Lemma 15.16 (the point projections `z_c = z^L_l z^R_r`; the positions are actual), Section 13 (for a pattern,
`o : 1 → A` is its indicator. Its multiplication is a central orthogonal projection even in
the original algebra; slot products, units, adjoints and permutations on the full frame are actual),
Lemma 13.19 (opened points: each coordinate embedding `γ_i` intertwines the passages).

For a frame state `w` (a column on the frame tuples), the left multiplication `L(w) = m (w ⊗ 1)` of the frame commutes
with the regular projection `ι ιᴴ` (`frameLeft_regular`, from the centrality of the regular projection for the frame
product), and its compression `ιᴴ L(w) ι` is the left multiplication of the reference by the compressed state `ιᴴ w`
(`compress_frameLeft`). The compressed image of a point at a slot is the compression of its literal slot column
(`compSlotImage_literal`). So when `L(w) ⊗ 1` is a member of a frame bank at the empty word and the compressed element
`z = ιᴴ L(w) ι` is central, the central unit of the corner image of `z` is an actual endomorphism of the empty word
(`frameAct_centralUnit`): its transport to the opening of the unit carrier is the left multiplication by the corner
image, the compression of `z ⊗ 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces
open scoped Kronecker

/-- Placing a unit before the input commutes a map on the input to the second factor. -/
theorem insertLeftUnit_mul_right {X : Type} [Fintype X] [DecidableEq X] (a : Matrix X Unit ℂ) (B : Matrix X X ℂ) :
    insertLeftUnit a * B = ((1 : Matrix X X ℂ) ⊗ₖ B) * insertLeftUnit a := by
  ext ⟨x, y⟩ z
  simp only [insertLeftUnit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The left multiplication of the frame by a state commutes with the regular projection** (Section 13: the regular
projection is central for the frame product). -/
theorem frameLeft_regular (w : Matrix (F.Tup sort) Unit ℂ) :
    frobeniusLeftAction (F.frameMul sort) w * (R.ι * R.ιᴴ) =
      R.ι * R.ιᴴ * frobeniusLeftAction (F.frameMul sort) w := by
  unfold frobeniusLeftAction
  rw [Matrix.mul_assoc, insertLeftUnit_mul_right, ← Matrix.mul_assoc, R.frameMul_regular_right, Matrix.mul_assoc]

/-- **The compression of the left multiplication by a state** is the left multiplication of the reference by the
compressed state: `ιᴴ L(w) ι = L(ιᴴ w)`. -/
theorem compress_frameLeft (w : Matrix (F.Tup sort) Unit ℂ) :
    R.ιᴴ * frobeniusLeftAction (F.frameMul sort) w * R.ι =
      frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) := by
  unfold frobeniusLeftAction
  have hreg : R.ιᴴ * (R.ι * R.ιᴴ) = R.ιᴴ := by rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  calc R.ιᴴ * (F.frameMul sort * insertLeftUnit w) * R.ι
      = R.ιᴴ * (R.ι * R.ιᴴ) * F.frameMul sort * insertLeftUnit w * R.ι := by
        rw [hreg]; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (F.frameMul sort * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ))) *
          insertLeftUnit w * R.ι := by
        rw [R.frameMul_regular_left]; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * F.frameMul sort * (insertLeftUnit (R.ι * (R.ιᴴ * w)) * R.ι) := by
        rw [← Matrix.mul_assoc R.ι, insertLeftUnit_mul']; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * F.frameMul sort * (R.ι ⊗ₖ R.ι) * insertLeftUnit (R.ιᴴ * w) := by
        rw [← kron_self_mul_insertLeftUnit]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [R.compMulOf_eq]

/-- **The compressed image of a point at a slot is the compression of its literal slot column** (Lemma 13.19, opened
points). -/
theorem compSlotImage_literal (j : Fin (n + 2)) (s : σ) (x : F.X s) :
    F.compSlotImage sort R ⟨s, x⟩ j = R.ιᴴ * (F.slotColumn sort j s).submatrix id (fun _ : Unit => x) := by
  change R.ιᴴ * F.slotImageOn sort j ⟨s, x⟩ = _
  rw [F.slotImageOn_eq_regular sort j s x, ← R.range, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.iso,
    Matrix.one_mul]

end Frame

section Actual

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The transport of a central unit to the opening of the unit carrier** is the left multiplication by its element:
the compression of `z ⊗ 1` when the element is the corner image `Vᴴ z V` of a central element `z` of the reference. -/
theorem wordTransport_centralUnit (c : cornerAlg hV) (hc : ∀ a, c * a = a * c) {z : Matrix (Fin k) (Fin k) ℂ}
    (hz : z ∈ R.refAlg) (central : ∀ A ∈ R.refAlg, z * A = A * z)
    (hcz : (c : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * z * V) :
    wordTransport R hV hp P pass (u := .empty) (v := .empty) (BimCat.centralUnit c hc) =
      OpenedCarrierData.cmpHom (D₁ := wordData R hV hp P pass .empty) (D₂ := wordData R hV hp P pass .empty)
        (z ⊗ₖ (1 : Matrix Unit Unit ℂ)) (OpenedCarrierData.isBimMat_left _ hz central) := by
  unfold wordTransport
  rw [← unitLeft_unit (BimCat.centralUnit c hc), ← Category.assoc, ← unitLeft_natural, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply BimCat.mat_injective
  rw [BimCat.mat_unitLeft]
  refine (OpenedCarrierData.letter_left_val (wordData R hV hp P pass .empty) c).trans ?_
  refine Eq.trans ?_ (OpenedCarrierData.mat_cmpHom (D₁ := wordData R hV hp P pass .empty)
    (D₂ := wordData R hV hp P pass .empty) _ _).symm
  have key : (Vᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (z ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (V ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      (Vᴴ * z * V) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [OpenedCarrierData.W_adj, OpenedCarrierData.W, hcz]
  exact key.symm

/-- **A central unit given by a member frame state is actual** Lemma 15.16, Section 13: if `L(w) ⊗ 1` is a member of the
frame bank at the empty word and the compressed element `z = L(ιᴴ w)` is central in the reference, the central unit of
the corner image `Vᴴ z V` is an actual endomorphism of the empty word. -/
theorem frameAct_centralUnit (B : FrameBank (sort := sort) (Y := Y) P) (w : Matrix (F.Tup sort) Unit ℂ)
    (mem : (frobeniusLeftAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∈ B.mem .empty .empty)
    (central : ∀ A ∈ R.refAlg, frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) * A =
      A * frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w))
    (c : cornerAlg hV) (hc : ∀ a, c * a = a * c)
    (hcz : (c : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) * V) :
    (InducedCategory.homMk (BimCat.centralUnit c hc) :
        @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty) ∈
      (frameAct R hV hp P pass B).actual := by
  have hz : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) ∈ R.refAlg :=
    frobeniusLeftAction_intertwines _ _ R.specialDaggerFrobenius.assoc
  have hreg : FrameBank.Regular (R := R) (frobeniusLeftAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change frobeniusLeftAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ) *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * frobeniusLeftAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frameLeft_regular, Matrix.mul_one]
  have hcmp : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      FrameBank.cmp (R := R) (frobeniusLeftAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change _ = R.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ) * (frobeniusLeftAction (F.frameMul sort) w ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) * (R.ι ⊗ₖ (1 : Matrix Unit Unit ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, compress_frameLeft]
  exact ⟨frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) ⊗ₖ (1 : Matrix Unit Unit ℂ),
    ⟨OpenedCarrierData.isBimMat_left _ hz central, _, mem, hreg, hcmp⟩,
    wordTransport_centralUnit R hV hp P pass c hc hz central hcz⟩

end Actual

end SymPlGH.Evaluation.Odd.Fine
