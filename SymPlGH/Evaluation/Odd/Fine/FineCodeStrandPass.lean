module

public import SymPlGH.Evaluation.Odd.Fine.FinePassStrand

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the copies of one code through the opened strand of the other (Lemma 15.16)

Lemma 15.16 (under the merges, the product, unit and passages of `K_i` are the
coordinate COPY, its unit and the exchange of copies).

The passage of the copies of the code of `c` through the opened strand `p` is the opening of the exchange of the
copies of `c` with the strand carrier of `p`, between the two tensor comparisons (`copiesPass_codeStrand_eq`): both
sides take the position `δ_a` beside the strand to the strand beside `δ_a` (`codeStrandSwap_point`). Read through the
merges, the exchange is the passage `γ` of the code of `c` through the strand `p` (`merge_swap_eq`), a member of the
palette, so it is a member of the opened bank of the fine strands (`codeStrandMat_mem`), and the passage is in the
point class of the code of `c` (`codePassStrand_act`). At `c = p` this is `passStrand_act`.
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

/-- The opened exchange of the copies of the code of `c` with the strand `p`. -/
def codeStrandSwap (c p : Bool) :
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).letter ⊗
        (carrierData R (d.strandCarrier p) hV hp (pass p)).letter ⟶
      (carrierData R (d.strandCarrier p) hV hp (pass p)).letter ⊗
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).letter :=
  (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) (d.strandCarrier p) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p)
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p))).hom ≫
    carrierHom R hV hp (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort c))
      (d.strandCarrier p)) (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
          (pass p))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))) ≫
    (carrierTensorIso R (d.strandCarrier p) (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
        (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))).inv

/-- **The position beside the strand, exchanged, is the strand beside the position.** -/
theorem codeStrandSwap_point (c p : Bool) (a : Fin (d.codeFamily.slotCount sort c)) :
    (λ_ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter).inv ≫
        ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).seed
            (copies_passesLiterally R hV hp _ (posVec _ a)) ▷
          (carrierData R (d.strandCarrier p) hV hp (pass p)).letter) ≫
        d.codeStrandSwap R hV hp pass c p =
      (ρ_ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter).inv ≫
        ((carrierData R (d.strandCarrier p) hV hp (pass p)).letter ◁
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).seed
              (copies_passesLiterally R hV hp _ (posVec _ a))) := by
  have pU := d.passes_unitC R hV
  have hL := seed_whiskerRight_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p)
    (passesCarrier_tensor R hV hp _ _ pU (pass p)) (passesCarrier_tensor R hV hp _ _
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  have hR := seed_whiskerLeft_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p)
    (passesCarrier_tensor R hV hp _ _ (pass p) pU) (passesCarrier_tensor R hV hp _ _ (pass p)
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  unfold codeStrandSwap
  have eR : (ρ_ (carrierData R (d.strandCarrier p) hV hp (pass p)).letter).inv ≫
        ((carrierData R (d.strandCarrier p) hV hp (pass p)).letter ◁
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).seed
              (copies_passesLiterally R hV hp _ (posVec _ a))) =
      carrierHom R hV hp ((CodeFamily.Carrier.hom_rightUnitor (d.strandCarrier p)).adjoint.comp
          ((CodeFamily.Carrier.Hom.id (d.strandCarrier p)).kron (hom_posVec (F := d.codeFamily) a)))
        (pass p) (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))
            ≫
      (carrierTensorIso R (d.strandCarrier p) (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
          (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
        (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV
            (Fin (d.codeFamily.slotCount sort c))))).inv := by
    rw [← hR]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [eR]
  simp only [← Category.assoc]
  rw [Category.assoc (λ_ _).inv, hL, carrierHom_comp]
  congr 1
  exact carrierHom_congr R hV hp _ _ (swap_posVec_unitor _ _ a) _ _

/-- **The passage of the copies of the code of `c` through the opened strand `p` is the opened exchange.** -/
theorem copiesPass_codeStrand_eq (c p : Bool) :
    copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass c) (d.codeAlgebra R hV hp pass p).obj =
      (show d.codeLine R hV hp pass c ⊗ d.strandLine R hV hp pass p ⟶
          d.strandLine R hV hp pass p ⊗ d.codeLine R hV hp pass c from d.codeStrandSwap R hV hp pass c p) :=
  Eq.symm (eq_copiesPass (d.codePos_complete R hV hp pass c) _ _ fun a => d.codeStrandSwap_point R hV hp pass c p a)

variable (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The exchange of the copies of the code of `c` with the strand `p` is a member of the opened bank of the fine
strands**: through the merges it is the passage of the code of `c` through the strand `p` (Lemma 15.16). -/
theorem codeStrandMat_mem (c p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c)) (FineProbeLabel S T p) :
      Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p)) (.letter (.inr c))))
        (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr c)) (.letter (.inl p)))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.tensor (.letter (.inr c)) (.letter (.inl p)))
        (.tensor (.letter (.inl p)) (.letter (.inr c))) := by
  have key := merge_swap_eq R full d.root (d.strandCarrier p) c
  have hU := wordU_unitary R (d.codeCar sort) (d.letterU R) (d.letterU_unitary R full)
  have hm : OpenedCarrierData.IsBimMat
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c)) (FineProbeLabel S T p)) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp
      (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort c)) (d.strandCarrier p)) _ _)
  have hWv := wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))
  have hWu := (wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕ Bool))).adjoint
  have hb := (hWu.comp hm).comp hWv
  have key' : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c)) (FineProbeLabel S T p) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕
            Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕
            Bool))) ℂ) =
      (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool)))ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.pass c p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) *
        wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕
            Bool)) := key.symm
  have e : wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool)) *
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c)) (FineProbeLabel S T p) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕
            Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕
            Bool))) ℂ) *
        (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕
            Bool)))ᴴ) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.pass c p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) := by
    rw [key', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (hU (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))).2, Matrix.one_mul,
      Matrix.mul_assoc, (hU (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕ Bool))).2, Matrix.mul_one]
  have hb2 : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.pass c p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕ Bool))) ℂ) := e ▸ hb
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.lineData_slotPasses (.inl p) c)
  refine ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.pass c p,
    ⟨hb2, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ d.pass c p, hw,
      FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, ?_⟩
  exact key.symm

/-- **The passage of the copies of the code of `c` through the opened strand `p` is in the point class of the
opened bank of the fine strands.** -/
theorem codePassStrand_act (c p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) c).mem
      (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass c) (d.codeAlgebra R hV hp pass p).obj) := by
  rw [d.copiesPass_codeStrand_eq R hV hp pass c p]
  refine mem_bankPointClass_of_cmp _ c _ (d.codeStrandMat_mem R hV hp pass full c p) ?_
  have i1 : d.codeWordIso R hV hp pass (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕
      Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i2 : d.codeWordIso R hV hp pass (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕
      Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inr c)) (.letter (.inl p)) : Word (Bool ⊕ Bool))).inv =
      (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr c))
        (.letter (.inl p))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) := rfl
  have i4 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inl p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))).hom =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))
        (.letter (.inr c))).hom := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.tensorIso_inv,
    MonoidalCategory.tensorIso_hom]
  erw [i3, i4]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  change (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr c))
      (.letter (.inl p))).inv ≫ d.codeStrandSwap R hV hp pass c p ≫
    (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inl p))
      (.letter (.inr c))).hom = _
  unfold codeStrandSwap
  change (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) (d.strandCarrier p) hV
      hp (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p)
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p))).inv ≫
    ((carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) (d.strandCarrier p) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p)
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))) (pass p))).hom ≫
    carrierHom R hV hp (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort c))
      (d.strandCarrier p)) (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
          (pass p))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))) ≫
    (carrierTensorIso R (d.strandCarrier p) (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
        (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))).inv) ≫
    (carrierTensorIso R (d.strandCarrier p) (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
        (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (passesCarrier_tensor R hV hp _ _ (pass p) (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (OpenedCarrierData.cmpHom_opening _).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
