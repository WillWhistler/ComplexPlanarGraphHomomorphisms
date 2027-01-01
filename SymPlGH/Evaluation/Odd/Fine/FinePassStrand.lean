module

public import SymPlGH.Evaluation.Odd.Fine.MergePass
public import SymPlGH.Evaluation.Odd.Fine.FineStrandMembers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the copies through the opened fine strand (Lemma 15.16)

Lemma 15.16 (under the merges, the product, unit and passages of `K_i` are the
coordinate COPY, its unit and the exchange of copies).

The passage of the copies of the opened code through the opened strand is the opening of the exchange
of the copies with the strand carrier, between the two tensor comparisons (`copiesPass_strand_eq`): both
sides take the position `δ_a` beside the strand to the strand beside `δ_a` (`strandCopiesSwap_point`).
Read through the merges, the exchange of the copies with the strand is the passage of the code through
the strand (`merge_swap_eq`), a member of the palette, so the exchange is a member of the opened bank of the
fine strand (`passStrandMat_mem`) and the passage is in its point class (`passStrand_act`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool}
  {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- The opened exchange of the copies of the code of `p` with the strand `p`. -/
def strandCopiesSwap (p : Bool) :
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⊗
        (carrierData R (d.strandCarrier p) hV hp (pass p)).letter ⟶
      (carrierData R (d.strandCarrier p) hV hp (pass p)).letter ⊗
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter :=
  (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) (d.strandCarrier p) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p)
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p))).hom ≫
    carrierHom R hV hp (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort p))
      (d.strandCarrier p)) (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (pass p))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) ≫
    (carrierTensorIso R (d.strandCarrier p) (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).inv

/-- Swapping a position vector across `Z` exchanges the left and right unitor forms. -/
theorem swap_posVec_unitor (Y Z : Type) [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (a : Y) :
    swapMat Y Z * ((posVec Y a ⊗ₖ (1 : Matrix Z Z ℂ)) * (CodeFamily.Carrier.leftUnitorMat Z)ᴴ) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ posVec Y a) * (CodeFamily.Carrier.rightUnitorMat Z)ᴴ := by
  ext ⟨z, y⟩ z'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, swapMat, Matrix.of_apply,
    posVec, Matrix.one_apply, CodeFamily.Carrier.leftUnitorMat, CodeFamily.Carrier.rightUnitorMat,
    Matrix.conjTranspose_apply, Fintype.univ_punit, Finset.sum_singleton]
  simp only [apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Prod.mk.injEq, ite_and]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  try (by_cases h1 : z = z' <;> by_cases h2 : y = a <;> simp [h1, h2, eq_comm])

/-- **The position beside the strand, exchanged, is the strand beside the position.** -/
theorem strandCopiesSwap_point (p : Bool) (a : Fin (d.codeFamily.slotCount sort p)) :
    (λ_ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter).inv ≫
        ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed
            (copies_passesLiterally R hV hp _ (posVec _ a)) ▷
          (carrierData R (d.strandCarrier p) hV hp (pass p)).letter) ≫
        d.strandCopiesSwap R hV hp pass p =
      (ρ_ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter).inv ≫
        ((carrierData R (d.strandCarrier p) hV hp (pass p)).letter ◁
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed
              (copies_passesLiterally R hV hp _ (posVec _ a))) := by
  have pU := d.passes_unitC R hV
  have hL := seed_whiskerRight_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p)
    (passesCarrier_tensor R hV hp _ _ pU (pass p)) (passesCarrier_tensor R hV hp _ _
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  have hR := seed_whiskerLeft_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p)
    (passesCarrier_tensor R hV hp _ _ (pass p) pU) (passesCarrier_tensor R hV hp _ _ (pass p)
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  unfold strandCopiesSwap
  have eR : (ρ_ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter).inv ≫
        ((carrierData R (d.strandCarrier p) hV hp (pass p)).letter ◁
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed
              (copies_passesLiterally R hV hp _ (posVec _ a))) =
      carrierHom R hV hp ((CodeFamily.Carrier.hom_rightUnitor (d.strandCarrier p)).adjoint.comp
          ((CodeFamily.Carrier.Hom.id (d.strandCarrier p)).kron (hom_posVec (F := d.codeFamily) a)))
        (pass p) (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
            ≫
      (carrierTensorIso R (d.strandCarrier p) (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV
            (Fin (d.codeFamily.slotCount sort p))))).inv := by
    rw [← hR]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [eR]
  simp only [← Category.assoc]
  rw [Category.assoc (λ_ _).inv, hL, carrierHom_comp]
  congr 1
  exact carrierHom_congr R hV hp _ _ (swap_posVec_unitor _ _ a) _ _

/-- **The passage of the copies through the opened strand is the opened exchange.** -/
theorem copiesPass_strand_eq (p : Bool) :
    copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p) (d.codeAlgebra R hV hp pass p).obj =
      (show d.codeLine R hV hp pass p ⊗ d.strandLine R hV hp pass p ⟶
          d.strandLine R hV hp pass p ⊗ d.codeLine R hV hp pass p from d.strandCopiesSwap R hV hp pass p) :=
  Eq.symm (eq_copiesPass (d.codePos_complete R hV hp pass p) _ _ fun a => d.strandCopiesSwap_point R hV hp pass p a)

variable (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The exchange of the copies with the strand is a member of the opened bank of the fine strand**:
through the merges it is the passage of the code through the strand (Lemma 15.16). -/
theorem passStrandMat_mem (p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p)) (FineProbeLabel S T p) :
      Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p)) (.letter (.inr p))))
        (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inl p)))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.tensor (.letter (.inr p)) (.letter (.inl p)))
        (.tensor (.letter (.inl p)) (.letter (.inr p))) := by
  have key := merge_swap_eq R full d.root (d.strandCarrier p) p
  have hU := wordU_unitary R (d.codeCar sort) (d.letterU R) (d.letterU_unitary R full)
  have hm : OpenedCarrierData.IsBimMat
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p)) (FineProbeLabel S T p)) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp
      (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort p)) (d.strandCarrier p)) _ _)
  have hWv := wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))
  have hWu := (wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))).adjoint
  have hb := (hWu.comp hm).comp hWv
  have key' : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p)) (FineProbeLabel S T p) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕
            Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕
            Bool))) ℂ) =
      (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.pass p p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) *
        wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕
            Bool)) := key.symm
  have e : wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)) *
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p)) (FineProbeLabel S T p) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕
            Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕
            Bool))) ℂ) *
        (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕
            Bool)))ᴴ) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.pass p p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) := by
    rw [key', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (hU (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).2, Matrix.one_mul,
      Matrix.mul_assoc, (hU (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))).2, Matrix.mul_one]
  have hb2 : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.pass p p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) := e ▸ hb
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.lineData_slotPasses (.inl p) p)
  refine ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.pass p p,
    ⟨hb2, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ d.pass p p, hw,
      FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, ?_⟩
  exact key.symm

/-- **The passage of the copies through the opened strand is in the point class of the opened bank of
the fine strand.** -/
theorem passStrand_act (p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) p).mem
      (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p) (d.codeAlgebra R hV hp pass p).obj) := by
  rw [d.copiesPass_strand_eq R hV hp pass p]
  refine mem_bankPointClass_of_cmp _ p _ (d.passStrandMat_mem R hV hp pass full p) ?_
  have i1 : d.codeWordIso R hV hp pass (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕
      Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i2 : d.codeWordIso R hV hp pass (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕
      Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inr p)) (.letter (.inl p)) : Word (Bool ⊕ Bool))).inv =
      (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
        (.letter (.inl p))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) := rfl
  have i4 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inl p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).hom =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))
        (.letter (.inr p))).hom := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.tensorIso_inv,
    MonoidalCategory.tensorIso_hom]
  erw [i3, i4]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  change (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
      (.letter (.inl p))).inv ≫ d.strandCopiesSwap R hV hp pass p ≫
    (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))
      (.letter (.inr p))).hom = _
  unfold strandCopiesSwap
  change (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) (d.strandCarrier p) hV
      hp (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p)
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p))).inv ≫
    ((carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) (d.strandCarrier p) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p)
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) (pass p))).hom ≫
    carrierHom R hV hp (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort p))
      (d.strandCarrier p)) (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (pass p))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) ≫
    (carrierTensorIso R (d.strandCarrier p) (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).inv) ≫
    (carrierTensorIso R (d.strandCarrier p) (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (OpenedCarrierData.cmpHom_opening _).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
