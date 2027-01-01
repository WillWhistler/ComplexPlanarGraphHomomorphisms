module

public import SymPlGH.Evaluation.Odd.Fine.FinePassStrand
public import SymPlGH.Evaluation.Odd.Fine.MergeSelf

@[expose] public section

attribute [local simp] Function.swap

/-!
# The self-passage of the copies of the opened code (Lemma 15.16)

Lemma 15.16 (under the merges, the product, unit and passages of `K_i` are
the coordinate COPY, its unit and the exchange of copies).

The passage of the copies of the opened code through themselves is the opening of the exchange of the
copies, between the tensor comparisons (`copiesPass_code_eq`). Read through the merges on both factors,
the exchange of the copies is the self-passage `σ` of the code (`passCode_key`: the merge identity for
the line, the interchange of the tensor rules, and the literal passage of the copies), a member of the
palette, so the self-passage of the copies is in the point class of the opened bank (`passCode_act`).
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

/-- The opened exchange of the copies of the code of `p` with themselves. -/
def codeCopiesSwap (p : Bool) :
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⊗
        (carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⟶
      (carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⊗
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter :=
  (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
      ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom ≫
    carrierHom R hV hp (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort p))
      ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))))
          (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) ≫
    (carrierTensorIso R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).inv

/-- **The position beside the copies, exchanged, is the copies beside the position.** -/
theorem codeCopiesSwap_point (p : Bool) (a : Fin (d.codeFamily.slotCount sort p)) :
    (λ_ (carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter).inv ≫
        ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed
            (copies_passesLiterally R hV hp _ (posVec _ a)) ▷
          (carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter) ≫
        d.codeCopiesSwap R hV hp p =
      (ρ_ (carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter).inv ≫
        ((carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ◁
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed
              (copies_passesLiterally R hV hp _ (posVec _ a))) := by
  have pU := d.passes_unitC R hV
  have hL := seed_whiskerRight_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
    (passesCarrier_tensor R hV hp _ _ pU (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
        (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  have hR := seed_whiskerLeft_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
    (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) pU)
        (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  unfold codeCopiesSwap
  have eR : (ρ_ (carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter).inv ≫
        ((carrierData R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ◁
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed
              (copies_passesLiterally R hV hp _ (posVec _ a))) =
      carrierHom R hV hp ((CodeFamily.Carrier.hom_rightUnitor
          ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))))).adjoint.comp
          ((CodeFamily.Carrier.Hom.id ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))))).kron
              (hom_posVec (F := d.codeFamily) a)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
            (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) ≫
      (carrierTensorIso R ((d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))))
          (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).inv := by
    rw [← hR]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [eR]
  simp only [← Category.assoc]
  rw [Category.assoc (λ_ _).inv, hL, carrierHom_comp]
  congr 1
  exact carrierHom_congr R hV hp _ _ (swap_posVec_unitor _ _ a) _ _

/-- **The passage of the copies through themselves is the opened exchange.** -/
theorem copiesPass_code_eq (p : Bool) :
    copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p) (d.codeLine R hV hp pass p) =
      (show d.codeLine R hV hp pass p ⊗ d.codeLine R hV hp pass p ⟶
          d.codeLine R hV hp pass p ⊗ d.codeLine R hV hp pass p from d.codeCopiesSwap R hV hp p) :=
  Eq.symm (eq_copiesPass (d.codePos_complete R hV hp pass p) _ _ fun a => d.codeCopiesSwap_point R hV hp p a)

variable (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

include hV hp pass full in
/-- **The merges on both factors carry the self-passage of the code to the exchange of its copies.** -/
theorem passCode_key (p : Bool) :
    (rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X p) *
        ltensorMat (d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) sort R.ι)
        (codeMergeMat R p)ᴴ)ᴴ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross p p) *
      (rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X p) *
          ltensorMat (d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) sort R.ι)
        (codeMergeMat R p)ᴴ) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p))
          (Fin (d.codeFamily.slotCount sort p)) := by
  obtain ⟨u₁, u₂⟩ := codeMergeMat_unitary R full p
  have hA := merge_swap_eq R full d.root (d.codeFamily.lineCarrier p) p
  rw [rtensorMat_one, Matrix.one_mul, ltensorMat_one _ (R.compPass_unitary' _).1, Matrix.mul_one,
    ltensorMat_adjoint, conjTranspose_conjTranspose] at hA
  set cl := d.codeFamily.compPass (d.codeFamily.lineCarrier p) sort R.ι
  set lit := d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) sort R.ι
  have hcl := R.compPass_unitary' (d.codeFamily.lineCarrier p)
  have hlit := R.compPass_unitary' (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
  have hinv : ltensorMat cl (codeMergeMat R p)ᴴ * ltensorMat cl (codeMergeMat R p) = 1 := by
    rw [← ltensorMat_mul _ hcl.2, u₁, ltensorMat_one _ hcl.1]
  have hA' : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross p p) *
      rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X p) =
      ltensorMat cl (codeMergeMat R p)ᴴ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat
          (Fin (d.codeFamily.slotCount sort p)) (d.codeFamily.X p)) := by
    rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rfl
  have hN : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inr p)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))) (codeMergeMat R p) :=
    ⟨fun A hA => codeMergeMat_left R p hA, fun T _ => codeMergeMat_right R p T⟩
  have hX := OpenedCarrierData.rtensor_ltensor_interchange _ _ _ _ hN hN.adjoint
  have hX' : rtensorMat (codeMergeMat R p) (d.codeFamily.X p) * ltensorMat cl (codeMergeMat R p)ᴴ =
      ltensorMat lit (codeMergeMat R p)ᴴ * rtensorMat (codeMergeMat R p) (Fin (d.codeFamily.slotCount sort p)) := hX
  have hL : (ltensorMat lit (codeMergeMat R p)ᴴ)ᴴ * ltensorMat lit (codeMergeMat R p)ᴴ = 1 := by
    rw [ltensorMat_adjoint, conjTranspose_conjTranspose, ← ltensorMat_mul _ hlit.2, u₂,
      ltensorMat_one _ hlit.1]
  have hfin := rtensor_swap_ltensor_literal (codeMergeMat R p) u₂
  rw [← CodeFamily.compPass_copiesCarrier sort R.ι R.iso] at hfin
  calc (rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X p) *
      ltensorMat lit (codeMergeMat R p)ᴴ)ᴴ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross p p) *
        (rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X p) * ltensorMat lit (codeMergeMat R p)ᴴ)
      = (ltensorMat lit (codeMergeMat R p)ᴴ)ᴴ * rtensorMat (codeMergeMat R p) (d.codeFamily.X p) *
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross p p) *
              rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X p)) * ltensorMat lit (codeMergeMat R p)ᴴ := by
        rw [conjTranspose_mul, rtensorMat_adjoint, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = (ltensorMat lit (codeMergeMat R p)ᴴ)ᴴ * (rtensorMat (codeMergeMat R p) (d.codeFamily.X p) *
        ltensorMat cl (codeMergeMat R p)ᴴ) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p)) (d.codeFamily.X p)) *
              ltensorMat lit (codeMergeMat R p)ᴴ := by
        rw [hA']
        simp only [Matrix.mul_assoc]
    _ = ((ltensorMat lit (codeMergeMat R p)ᴴ)ᴴ * ltensorMat lit (codeMergeMat R p)ᴴ) *
        (rtensorMat (codeMergeMat R p) (Fin (d.codeFamily.slotCount sort p)) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p)) (d.codeFamily.X p)) *
              ltensorMat lit (codeMergeMat R p)ᴴ) := by
        rw [hX']
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hL, Matrix.one_mul, hfin]

/-- **The exchange of the copies with themselves is a member of the opened bank of the fine strand**:
through the merges it is the self-passage of the code (Lemma 15.16). -/
theorem passCodeMat_mem (p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p))
        (Fin (d.codeFamily.slotCount sort p)) :
      Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p))))
        (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p)))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.tensor (.letter (.inr p)) (.letter (.inr p)))
        (.tensor (.letter (.inr p)) (.letter (.inr p))) := by
  have key := d.passCode_key R hV hp pass full p
  have hU := wordU_unitary R (d.codeCar sort) (d.letterU R) (d.letterU_unitary R full)
  have hm : OpenedCarrierData.IsBimMat
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p))
          (Fin (d.codeFamily.slotCount sort p))) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp
      (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort p))
          (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) _ _)
  have hWv := wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))
  have hWu := (wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).adjoint
  have hb := (hWu.comp hm).comp hWv
  have key' : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p))
      (Fin (d.codeFamily.slotCount sort p)) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕
            Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕
            Bool))) ℂ) =
      (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross p p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) ℂ) *
        wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕
            Bool)) := key.symm
  have e : wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)) *
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort p))
          (Fin (d.codeFamily.slotCount sort p)) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕
            Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕
            Bool))) ℂ) *
        (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕
            Bool)))ᴴ) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross p p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) ℂ) := by
    rw [key', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (hU (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).2, Matrix.one_mul,
      Matrix.mul_assoc, (hU (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).2, Matrix.mul_one]
  have hb2 : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross p p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) ℂ) := e ▸ hb
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.lineData_slotPasses (.inr p) p)
  refine ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross p p,
    ⟨hb2, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ d.codeFamily.cross p p, hw,
      FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, ?_⟩
  exact key.symm

/-- **The self-passage of the copies is in the point class of the opened bank of
the fine strand.** -/
theorem passCode_act (p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) p).mem
      (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p) (d.codeLine R hV hp pass p)) := by
  rw [d.copiesPass_code_eq R hV hp pass p]
  refine mem_bankPointClass_of_cmp _ p _ (d.passCodeMat_mem R hV hp pass full p) ?_
  have i1 : d.codeWordIso R hV hp pass (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕
      Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i2 : d.codeWordIso R hV hp pass (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕
      Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).inv =
      (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
        (.letter (.inr p))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) := rfl
  have i4 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).hom =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
        (.letter (.inr p))).hom := rfl
  erw [i1]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.tensorIso_inv,
    MonoidalCategory.tensorIso_hom]
  erw [i3, i4]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  change (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
      (.letter (.inr p))).inv ≫ d.codeCopiesSwap R hV hp p ≫
    (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
      (.letter (.inr p))).hom = _
  unfold codeCopiesSwap
  change (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).inv ≫
    ((carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom ≫
    carrierHom R hV hp (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort p))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))))
          (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) ≫
    (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).inv) ≫
    (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (OpenedCarrierData.cmpHom_opening _).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
