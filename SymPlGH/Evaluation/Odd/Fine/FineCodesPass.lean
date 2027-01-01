module

public import SymPlGH.Evaluation.Odd.Fine.FinePassCode

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the copies of one code through the opened copies of the other (Lemma 15.16)

Lemma 15.16 (under the merges, the product, unit and passages of `K_i` are the
coordinate COPY, its unit and the exchange of copies).

The passage of the copies of the code of `c` through the opened code of `p` is the opening of the exchange of the
two families of copies, between the tensor comparisons (`copiesPass_codes_eq`). Read through the merges on both
factors, the exchange is the passage `σ` of the code of `c` through the code of `p` (`codesCross_key`: the merge
identity for the line of `p`, the interchange of the two tensor actions, and the literal passage of the copies,
`rtensor_swap_ltensor_copies`), a member of the palette, so the passage of the copies is in the point class of the
opened bank (`codePassCode_act`). At `c = p` this is `passCode_act`.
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

/-- **A unitary beside the copies of a second code, passed literally, conjugates the exchange of the copies of a
first code with points to the exchange of the two families of copies.** -/
theorem rtensor_swap_ltensor_copies {K A C C' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] (N : Matrix (K × C') (K × A) ℂ) (hN : N * Nᴴ = 1) :
    rtensorMat N C * ((1 : Matrix K K ℂ) ⊗ₖ swapMat C A) *
        ltensorMat (coordinateCodeExchange (D := K) (X := C)) Nᴴ =
      (1 : Matrix K K ℂ) ⊗ₖ swapMat C C' := by
  ext ⟨k', c1, c2⟩ ⟨k, d1, d2⟩
  have hNe := congrFun (congrFun hN (k', c1)) (k, d2)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq] at hNe
  simp only [ltensorMat, passInMat, rtensorMat, coordinateCodeExchange, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, swapMat, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id, Prod.mk.injEq, ite_and, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, apply_ite star, star_one, star_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  have e : ∀ x x1 x2, (if c2 = x1 then N (k', c1) (x, x2) else 0) *
      (if d1 = x1 then star (N (k, d2) (x, x2)) else 0) =
      if x1 = c2 then (if c2 = d1 then N (k', c1) (x, x2) * star (N (k, d2) (x, x2)) else 0) else 0 := by
    intro x x1 x2
    by_cases h1 : x1 = c2 <;> by_cases h2 : c2 = d1 <;> simp_all [eq_comm]
  simp only [e, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  by_cases h : c2 = d1
  · simp only [h, ite_true]
    rw [hNe]
    by_cases h3 : k' = k <;> by_cases h4 : c1 = d2 <;> simp [h3, h4]
  · simp [h]

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool}
  {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- The opened exchange of the copies of the code of `c` with the copies of the code of `p`. -/
def codesCopiesSwap (c p : Bool) :
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).letter ⊗
        (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⟶
      (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⊗
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).letter :=
  (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c)))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom ≫
    carrierHom R hV hp (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort c))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))))
          (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))) ≫
    (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))).inv

/-- **The position beside the copies of the other code, exchanged, is those copies beside the position.** -/
theorem codesCopiesSwap_point (c p : Bool) (a : Fin (d.codeFamily.slotCount sort c)) :
    (λ_ (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter).inv ≫
        ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).seed
            (copies_passesLiterally R hV hp _ (posVec _ a)) ▷
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter) ≫
        d.codesCopiesSwap R hV hp c p =
      (ρ_ (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter).inv ≫
        ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ◁
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).seed
              (copies_passesLiterally R hV hp _ (posVec _ a))) := by
  have pU := d.passes_unitC R hV
  have hL := seed_whiskerRight_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
    (passesCarrier_tensor R hV hp _ _ pU (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
        (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  have hR := seed_whiskerLeft_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
    (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) pU)
        (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  unfold codesCopiesSwap
  have eR : (ρ_ (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter).inv ≫
        ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ◁
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))).seed
              (copies_passesLiterally R hV hp _ (posVec _ a))) =
      carrierHom R hV hp ((CodeFamily.Carrier.hom_rightUnitor
          (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))).adjoint.comp
          ((CodeFamily.Carrier.Hom.id (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))).kron
              (hom_posVec (F := d.codeFamily) a)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
            (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))) ≫
      (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
          (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
        (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))).inv := by
    rw [← hR]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [eR]
  simp only [← Category.assoc]
  rw [Category.assoc (λ_ _).inv, hL, carrierHom_comp]
  congr 1
  exact carrierHom_congr R hV hp _ _ (swap_posVec_unitor _ _ a) _ _

/-- **The passage of the copies of the code of `c` through the opened code of `p` is the opened exchange.** -/
theorem copiesPass_codes_eq (c p : Bool) :
    copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass c) (d.codeLine R hV hp pass p) =
      (show d.codeLine R hV hp pass c ⊗ d.codeLine R hV hp pass p ⟶
          d.codeLine R hV hp pass p ⊗ d.codeLine R hV hp pass c from d.codesCopiesSwap R hV hp c p) :=
  Eq.symm (eq_copiesPass (d.codePos_complete R hV hp pass c) _ _ fun a => d.codesCopiesSwap_point R hV hp c p a)

variable (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

include hV hp pass full in
/-- **The merges on both factors carry the passage of the code of `c` through the code of `p` to the exchange of
their copies** (Lemma 15.16): the merge identity for the line of `p`, the interchange of the two tensor actions, and
the literal passage of the copies of `c`. -/
theorem codesCross_key (c p : Bool) :
    (rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X c) *
        ltensorMat (d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) sort R.ι)
          (codeMergeMat R c)ᴴ)ᴴ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross c p) *
      (rtensorMat (codeMergeMat R c)ᴴ (d.codeFamily.X p) *
        ltensorMat (d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) sort R.ι)
          (codeMergeMat R p)ᴴ) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
        swapMat (Fin (d.codeFamily.slotCount sort c)) (Fin (d.codeFamily.slotCount sort p)) := by
  obtain ⟨u₁c, u₂c⟩ := codeMergeMat_unitary R full c
  obtain ⟨_, u₂p⟩ := codeMergeMat_unitary R full p
  have hA := merge_swap_eq R full d.root (d.codeFamily.lineCarrier p) c
  rw [rtensorMat_one, Matrix.one_mul, ltensorMat_one _ (R.compPass_unitary' _).1, Matrix.mul_one,
    ltensorMat_adjoint, conjTranspose_conjTranspose] at hA
  set cl := d.codeFamily.compPass (d.codeFamily.lineCarrier p) sort R.ι
  set litc := d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) sort R.ι
  set litp := d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) sort R.ι
  have hcl := R.compPass_unitary' (d.codeFamily.lineCarrier p)
  have hlitp := R.compPass_unitary' (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
  have hinv : ltensorMat cl (codeMergeMat R c)ᴴ * ltensorMat cl (codeMergeMat R c) = 1 := by
    rw [← ltensorMat_mul _ hcl.2, u₁c, ltensorMat_one _ hcl.1]
  have hA' : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross c p) *
        rtensorMat (codeMergeMat R c)ᴴ (d.codeFamily.X p) =
      ltensorMat cl (codeMergeMat R c)ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c)) (d.codeFamily.X p)) := by
    rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rfl
  have hNp : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inr p)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))) (codeMergeMat R p) :=
    ⟨fun A hA => codeMergeMat_left R p hA, fun T _ => codeMergeMat_right R p T⟩
  have hNc : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inr c)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr c))) (codeMergeMat R c) :=
    ⟨fun A hA => codeMergeMat_left R c hA, fun T _ => codeMergeMat_right R c T⟩
  have hX := OpenedCarrierData.rtensor_ltensor_interchange _ _ _ _ hNp hNc.adjoint
  have hX' : rtensorMat (codeMergeMat R p) (d.codeFamily.X c) * ltensorMat cl (codeMergeMat R c)ᴴ =
      ltensorMat litp (codeMergeMat R c)ᴴ * rtensorMat (codeMergeMat R p) (Fin (d.codeFamily.slotCount sort c)) := hX
  have hL : (ltensorMat litp (codeMergeMat R c)ᴴ)ᴴ * ltensorMat litp (codeMergeMat R c)ᴴ = 1 := by
    rw [ltensorMat_adjoint, conjTranspose_conjTranspose, ← ltensorMat_mul _ hlitp.2, u₂c,
      ltensorMat_one _ hlitp.1]
  have hfin := rtensor_swap_ltensor_copies (C := Fin (d.codeFamily.slotCount sort c)) (codeMergeMat R p) u₂p
  rw [← CodeFamily.compPass_copiesCarrier sort R.ι R.iso] at hfin
  calc (rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X c) * ltensorMat litp (codeMergeMat R c)ᴴ)ᴴ *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross c p) *
        (rtensorMat (codeMergeMat R c)ᴴ (d.codeFamily.X p) * ltensorMat litc (codeMergeMat R p)ᴴ)
      = (ltensorMat litp (codeMergeMat R c)ᴴ)ᴴ * rtensorMat (codeMergeMat R p) (d.codeFamily.X c) *
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross c p) *
            rtensorMat (codeMergeMat R c)ᴴ (d.codeFamily.X p)) * ltensorMat litc (codeMergeMat R p)ᴴ := by
        rw [conjTranspose_mul, rtensorMat_adjoint, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = (ltensorMat litp (codeMergeMat R c)ᴴ)ᴴ *
          (rtensorMat (codeMergeMat R p) (d.codeFamily.X c) * ltensorMat cl (codeMergeMat R c)ᴴ) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c)) (d.codeFamily.X p)) *
          ltensorMat litc (codeMergeMat R p)ᴴ := by
        rw [hA']
        simp only [Matrix.mul_assoc]
    _ = ((ltensorMat litp (codeMergeMat R c)ᴴ)ᴴ * ltensorMat litp (codeMergeMat R c)ᴴ) *
          (rtensorMat (codeMergeMat R p) (Fin (d.codeFamily.slotCount sort c)) *
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c)) (d.codeFamily.X p)) *
            ltensorMat litc (codeMergeMat R p)ᴴ) := by
        rw [hX']
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hL, Matrix.one_mul, hfin]


/-- **The exchange of the copies of the codes of `c` and `p` is a member of the opened bank of the fine strands**:
through the merges it is the passage of the code of `c` through the code of `p` (Lemma 15.16). -/
theorem codesCopiesMat_mem (c p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c))
        (Fin (d.codeFamily.slotCount sort p)) :
      Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr c))))
        (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr c)) (.letter (.inr p)))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.tensor (.letter (.inr c)) (.letter (.inr p)))
        (.tensor (.letter (.inr p)) (.letter (.inr c))) := by
  have key := d.codesCross_key R hV hp pass full c p
  have hU := wordU_unitary R (d.codeCar sort) (d.letterU R) (d.letterU_unitary R full)
  have hm : OpenedCarrierData.IsBimMat
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c))
          (Fin (d.codeFamily.slotCount sort p))) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp
      (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort c))
          (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))) _ _)
  have hWv := wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))
  have hWu := (wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).adjoint
  have hb := (hWu.comp hm).comp hWv
  have key' : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c))
      (Fin (d.codeFamily.slotCount sort p)) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕
            Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕
            Bool))) ℂ) =
      (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool)))ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross c p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) ℂ) *
        wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕
            Bool)) := key.symm
  have e : wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool)) *
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ swapMat (Fin (d.codeFamily.slotCount sort c))
          (Fin (d.codeFamily.slotCount sort p)) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕
            Bool))) (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕
            Bool))) ℂ) *
        (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕
            Bool)))ᴴ) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross c p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) ℂ) := by
    rw [key', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (hU (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))).2, Matrix.one_mul,
      Matrix.mul_assoc, (hU (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).2, Matrix.mul_one]
  have hb2 : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross c p :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))) (Fin k ×
              wordTy d.lineTy (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕ Bool))) ℂ) := e ▸ hb
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.lineData_slotPasses (.inr p) c)
  refine ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ d.codeFamily.cross c p,
    ⟨hb2, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ d.codeFamily.cross c p, hw,
      FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, ?_⟩
  exact key.symm

/-- **The passage of the copies of the code of `c` through the opened code of `p` is in the point class of the
opened bank of the fine strands.** -/
theorem codePassCode_act (c p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) c).mem
      (copiesPass (d.codeDagger R hV hp pass) (d.codePos R hV hp pass c) (d.codeLine R hV hp pass p)) := by
  rw [d.copiesPass_codes_eq R hV hp pass c p]
  refine mem_bankPointClass_of_cmp _ c _ (d.codesCopiesMat_mem R hV hp pass full c p) ?_
  have i1 : d.codeWordIso R hV hp pass (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕
      Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i2 : d.codeWordIso R hV hp pass (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕
      Bool)) = MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inr c)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).inv =
      (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr c))
        (.letter (.inr p))).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) := rfl
  have i4 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inr p)) (.letter (.inr c)) : Word (Bool ⊕ Bool))).hom =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
        (.letter (.inr c))).hom := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.tensorIso_inv,
    MonoidalCategory.tensorIso_hom]
  erw [i3, i4]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  change (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr c))
      (.letter (.inr p))).inv ≫ d.codesCopiesSwap R hV hp c p ≫
    (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
      (.letter (.inr c))).hom = _
  unfold codesCopiesSwap
  change (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c)))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).inv ≫
    ((carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c)))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom ≫
    carrierHom R hV hp (hom_swapCopies (F := d.codeFamily) (Y := Fin (d.codeFamily.slotCount sort c))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))))
          (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))) ≫
    (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))).inv) ≫
    (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort c))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort c)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort c))))).hom = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (OpenedCarrierData.cmpHom_opening _).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
