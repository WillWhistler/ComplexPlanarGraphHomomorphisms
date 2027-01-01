module

public import SymPlGH.Evaluation.Odd.Fine.BankActual
public import SymPlGH.Evaluation.Odd.Fine.WordInstances
public import SymPlGH.Evaluation.Odd.Fine.BimMatTensor
public import SymPlGH.Evaluation.Frames.FrameBims
public import SymPlGH.Evaluation.Odd.Fine.ChainWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterMats

/-!
# The transports of the tensor rules of the word readings at the whole reference (Lemma 13.25)

Section 13 (the tensor rule: the second branch is carried past `F(Y)` by the passage), Lemma 13.19 (the coherence of
the comparison of the words).

At the whole reference the transport of a map of word readings to the openings of the word carriers is a bimodule
matrix equal to its compression (`wmat_cmpHom_words`); the transport of a right whiskering is the right tensor rule
of the transport (`mat_wordTransport_whiskerRight`), of a left whiskering the left tensor rule through the passage of
the frame past the word (`mat_wordTransport_whiskerLeft`), and of a tensor product the left tensor rule of the second
after the right tensor rule of the first (`mat_wordTransport_tensorHom`). The inverse left unitor and the inverse
associator transport to the adjoints of the unit map and of the reassociation beside the reference
(`mat_wordTransport_leftUnitor_inv`, `mat_wordTransport_associator_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section WholeTransport

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) ((1 : Matrix (Fin k) (Fin k) ℂ) * (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ))

local notation "rd" => Words.real (letterRead R (corner_one R) (one_mem_refAlg' R) P pass)
local notation "WT" => wordTransport R (corner_one R) (one_mem_refAlg' R) P pass
local notation "DD" => wordData R (corner_one R) (one_mem_refAlg' R) P pass

/-- At the whole reference the compression of a bimodule matrix on the words is the matrix itself. -/
theorem wmat_cmpHom_words {u v : Word L} {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hg : OpenedCarrierData.IsBimMat (DD u) (DD v) g) :
    OpenedCarrierData.wmat (OpenedCarrierData.cmpHom (D₁ := DD u) (D₂ := DD v) g hg) = g := by
  refine (OpenedCarrierData.mat_cmpHom _ hg).trans ?_
  simp only [OpenedCarrierData.W_whole, conjTranspose_one, Matrix.mul_one]
  exact Matrix.one_mul _

/-- At the whole reference the right tensor rule of a bimodule matrix of the words is a bimodule matrix. -/
theorem isBimMat_rtensor_words {u v : Word L} (w : Word L)
    {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ} (hg : OpenedCarrierData.IsBimMat (DD u) (DD v) g) :
    OpenedCarrierData.IsBimMat (DD (.tensor u w)) (DD (.tensor v w)) (rtensor w g) :=
  OpenedCarrierData.isBimMat_rtensor (DD u) (DD v) (DD w)
    (F.compPass ((wordCar P u).tensor (wordCar P w)) sort R.ι) (CodeFamily.compPass_tensor R _ _)
    (R.compPass_mul' _) (pass (.tensor u w))
    (F.compPass ((wordCar P v).tensor (wordCar P w)) sort R.ι) (CodeFamily.compPass_tensor R _ _)
    (R.compPass_mul' _) (pass (.tensor v w)) hg

/-- At the whole reference the left tensor rule of a bimodule matrix of the words is a bimodule matrix. -/
theorem isBimMat_ltensor_words (w : Word L) {u v : Word L}
    {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ} (hg : OpenedCarrierData.IsBimMat (DD u) (DD v) g) :
    OpenedCarrierData.IsBimMat (DD (.tensor w u)) (DD (.tensor w v)) (ltensor R P w g) :=
  OpenedCarrierData.isBimMat_ltensor (DD w) (DD u) (DD v)
    (F.compPass ((wordCar P w).tensor (wordCar P u)) sort R.ι) (CodeFamily.compPass_tensor R _ _)
    (R.compPass_mul' _) (pass (.tensor w u))
    (F.compPass ((wordCar P w).tensor (wordCar P v)) sort R.ι) (CodeFamily.compPass_tensor R _ _)
    (R.compPass_mul' _) (pass (.tensor w v)) hg

/-- **The transport of a right whiskering at the whole reference is the right tensor rule** of the transport. -/
theorem mat_wordTransport_whiskerRight {u v : Word L} (f : rd u ⟶ rd v) (w : Word L)
    (hg' : OpenedCarrierData.IsBimMat (DD (.tensor u w)) (DD (.tensor v w))
      (rtensor w (OpenedCarrierData.wmat (WT f)))) :
    OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u w)
      (v := .tensor v w) (f ▷ rd w)) = rtensor w (OpenedCarrierData.wmat (WT f)) := by
  have hg := OpenedCarrierData.isBimMat_mat (D₁ := DD u) (D₂ := DD v) (WT f)
  have hr := (word_tensor_rules R (corner_one R) (one_mem_refAlg' R) P pass).right w hg hg'
  rw [OpenedCarrierData.cmpHom_mat] at hr
  have e : wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u w) (v := .tensor v w)
      (f ▷ rd w) = OpenedCarrierData.cmpHom _ hg' := by
    rw [← MonoidalCategory.tensorHom_id, wordTransport_tensor, wordTransport_id, MonoidalCategory.tensorHom_id,
      ← hr, Iso.inv_hom_id_assoc]
  rw [e]
  exact wmat_cmpHom_words R P pass hg'

/-- **The transport of a left whiskering at the whole reference is the left tensor rule** of the transport: the
transport carried past the word by the passage of the frame. -/
theorem mat_wordTransport_whiskerLeft (w : Word L) {u v : Word L} (f : rd u ⟶ rd v)
    (hg' : OpenedCarrierData.IsBimMat (DD (.tensor w u)) (DD (.tensor w v))
      (ltensor R P w (OpenedCarrierData.wmat (WT f)))) :
    OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor w u)
      (v := .tensor w v) (rd w ◁ f)) = ltensor R P w (OpenedCarrierData.wmat (WT f)) := by
  have hg := OpenedCarrierData.isBimMat_mat (D₁ := DD u) (D₂ := DD v) (WT f)
  have hl := (word_tensor_rules R (corner_one R) (one_mem_refAlg' R) P pass).left w hg hg'
  rw [OpenedCarrierData.cmpHom_mat] at hl
  have e : wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor w u) (v := .tensor w v)
      (rd w ◁ f) = OpenedCarrierData.cmpHom _ hg' := by
    rw [← MonoidalCategory.id_tensorHom, wordTransport_tensor, wordTransport_id, MonoidalCategory.id_tensorHom,
      ← hl, Iso.inv_hom_id_assoc]
  rw [e]
  exact wmat_cmpHom_words R P pass hg'

/-- **The transport of a tensor product at the whole reference** (Lemma 13.25, the tensor rule): the left tensor rule of
the transport of the second map, after the right tensor rule of the transport of the first. -/
theorem mat_wordTransport_tensorHom {u v u' v' : Word L} (f : rd u ⟶ rd v) (g : rd u' ⟶ rd v') :
    OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u u')
      (v := .tensor v v') (f ⊗ₘ g)) =
      ltensor R P v (OpenedCarrierData.wmat (WT g)) * rtensor u' (OpenedCarrierData.wmat (WT f)) := by
  have hf := OpenedCarrierData.isBimMat_mat (D₁ := DD u) (D₂ := DD v) (WT f)
  have hg := OpenedCarrierData.isBimMat_mat (D₁ := DD u') (D₂ := DD v') (WT g)
  have e : wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u u') (v := .tensor v v')
      (f ⊗ₘ g) = wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u u') (v := .tensor v u')
        (f ▷ rd u') ≫ wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor v u')
          (v := .tensor v v') (rd v ◁ g) := by
    rw [MonoidalCategory.tensorHom_def]
    exact wordTransport_comp (u := .tensor u u') (v := .tensor v u') (w := .tensor v v') (f ▷ rd u') (rd v ◁ g)
  have h1 := mat_wordTransport_whiskerLeft R P pass v g (isBimMat_ltensor_words R P pass v hg)
  have h2 := mat_wordTransport_whiskerRight R P pass f u' (isBimMat_rtensor_words R P pass u' hf)
  rw [e]
  exact (BimCat.mat_comp _ _).trans (congrArg₂ (· * ·) h1 h2)

/-- A matrix inverse on the right to a matrix with orthonormal columns is its adjoint. -/
theorem eq_conjTranspose_of_mul_eq_one {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℂ} {B : Matrix n m ℂ} (hA : Aᴴ * A = 1) (h : A * B = 1) : B = Aᴴ := by
  calc B = Aᴴ * A * B := by rw [hA, Matrix.one_mul]
    _ = Aᴴ * (A * B) := Matrix.mul_assoc _ _ _
    _ = Aᴴ := by rw [h, Matrix.mul_one]

/-- **The transport of the inverse left unitor at the whole reference** is the adjoint of the unit map, beside the
reference. -/
theorem mat_wordTransport_leftUnitor_inv (u : Word L) :
    OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := u) (v := .tensor .empty u)
      (λ_ (rd u)).inv) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat (wordTy Y u))ᴴ := by
  have h1 : OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor .empty u)
      (v := u) (λ_ (rd u)).hom) = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :=
    (congrArg BimCat.mat (wordTransport_leftUnitor (word_coherence R (corner_one R) (one_mem_refAlg' R) P pass) u)).trans
      (mat_carrierHom _ _ _ _ _ _)
  have h2 : OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor .empty u)
      (v := u) (λ_ (rd u)).hom) * OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass
        (u := u) (v := .tensor .empty u) (λ_ (rd u)).inv) = 1 := by
    have e := wordTransport_comp (R := R) (hV := corner_one R) (hp := one_mem_refAlg' R) (P := P) (pass := pass)
      (u := u) (v := .tensor .empty u) (w := u) (λ_ (rd u)).inv (λ_ (rd u)).hom
    rw [Iso.inv_hom_id, wordTransport_id] at e
    exact ((BimCat.mat_comp _ _).symm.trans (congrArg BimCat.mat e.symm)).trans (BimCat.mat_id _)
  rw [h1] at h2
  exact eq_conjTranspose_of_mul_eq_one (Record.one_kron_leftUnitorMat_adj_mul (A := Fin k) (Y := wordTy Y u)) h2

/-- The reassociation beside the reference has orthonormal columns. -/
theorem one_kron_assocMat_adj_iso {A X₁ X₂ X₃ : Type} [Fintype A] [DecidableEq A] [Fintype X₁] [DecidableEq X₁]
    [Fintype X₂] [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃] :
    ((1 : Matrix A A ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat X₁ X₂ X₃)ᴴ)ᴴ *
      ((1 : Matrix A A ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat X₁ X₂ X₃)ᴴ) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← mul_kronecker_mul, Matrix.one_mul,
    assocMat_mul_conjTranspose, one_kronecker_one]

/-- **The transport of the inverse associator at the whole reference** is the reassociation of the coordinates, beside
the reference. -/
theorem mat_wordTransport_associator_inv (u v w : Word L) :
    OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u (.tensor v w))
      (v := .tensor (.tensor u v) w) (α_ (rd u) (rd v) (rd w)).inv) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ)ᴴ := by
  have h1 : OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass
      (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w)) (α_ (rd u) (rd v) (rd w)).hom) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ :=
    (congrArg BimCat.mat (wordTransport_associator (word_coherence R (corner_one R) (one_mem_refAlg' R) P pass)
      u v w)).trans (mat_carrierHom _ _ _ _ _ _)
  have h2 : OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass
      (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w)) (α_ (rd u) (rd v) (rd w)).hom) *
      OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u (.tensor v w))
        (v := .tensor (.tensor u v) w) (α_ (rd u) (rd v) (rd w)).inv) = 1 := by
    have e := wordTransport_comp (R := R) (hV := corner_one R) (hp := one_mem_refAlg' R) (P := P) (pass := pass)
      (u := .tensor u (.tensor v w)) (v := .tensor (.tensor u v) w) (w := .tensor u (.tensor v w))
      (α_ (rd u) (rd v) (rd w)).inv (α_ (rd u) (rd v) (rd w)).hom
    rw [Iso.inv_hom_id, wordTransport_id] at e
    exact ((BimCat.mat_comp _ _).symm.trans (congrArg BimCat.mat e.symm)).trans (BimCat.mat_id _)
  rw [h1] at h2
  exact eq_conjTranspose_of_mul_eq_one (one_kron_assocMat_adj_iso (A := Fin k)) h2

end WholeTransport

end SymPlGH.Evaluation.Odd.Fine
