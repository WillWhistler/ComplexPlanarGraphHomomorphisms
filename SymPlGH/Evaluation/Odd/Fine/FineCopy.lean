module

public import SymPlGH.Evaluation.Odd.Fine.FinePassCode
public import SymPlGH.Evaluation.Odd.Fine.MergeCopy
public import SymPlGH.Evaluation.Odd.Fine.FineCodeProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# The COPY of the copies of the opened code (Section 15)

See Section 15.

The COPY of the copies of the opened code is the opening of the coordinate COPY of the copies followed by
the inverse tensor comparison (`copiesCopy_eq`): both send the position `δ_a` to `δ_a ⊗ δ_a`. Read through
the merges, the COPY of the copies is the COPY of the points of the code (`merge_copy_eq`), a member of the
palette, so the COPY of the copies is in the point class of the opened bank (`copy_act`).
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
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Typed

/-- The coordinate COPY of the copies is natural. -/
theorem hom_copyCopies {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    CodeFamily.Carrier.Hom (F.copiesCarrier Y) ((F.copiesCarrier Y).tensor (F.copiesCarrier Y))
      (coordinateCopy (C := Y)) := by
  have h := (CodeFamily.Carrier.hom_copy_of_carrierMagic (F.copiesCarrier Y)
    (fun _ => carrierMagic_literal)).adjoint
  rwa [conjTranspose_conjTranspose] at h

/-- The COPY applied to a position vector is `1 ⊗ₖ` the position vector, after the adjoint right
    unitor, applied to the position vector. -/
theorem copy_posVec (Y : Type) [Fintype Y] [DecidableEq Y] (a : Y) :
    coordinateCopy (C := Y) * posVec Y a =
      ((1 : Matrix Y Y ℂ) ⊗ₖ posVec Y a) * (CodeFamily.Carrier.rightUnitorMat Y)ᴴ * posVec Y a := by
  ext ⟨y1, y2⟩ ⟨⟩
  simp only [coordinateCopy, posVec, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.of_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.conjTranspose_apply,
    Fintype.univ_punit, Finset.sum_singleton]
  by_cases h1 : y1 = a <;> by_cases h2 : y2 = a <;> simp [h1, h2, eq_comm]

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool}
  {k : ℕ} (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))

/-- The opened COPY of the copies of the code of `p`. -/
def codeCopiesCopy (p : Bool) :
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⟶
      (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ⊗
          (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter :=
  carrierHom R hV hp (hom_copyCopies (F := d.codeFamily) (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) ≫
    (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
        (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).inv

/-- **The opened COPY of the copies sends a position to its square.** -/
theorem codeCopiesCopy_point (p : Bool) (a : (Fin (d.codeFamily.slotCount sort p))) :
    (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed (copies_passesLiterally R hV hp _ (posVec _ a))
        ≫
        d.codeCopiesCopy R hV hp p =
      ptensor ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed
          (copies_passesLiterally R hV hp _ (posVec _ a)))
        ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed
            (copies_passesLiterally R hV hp _ (posVec _ a))) := by
  have pU := d.passes_unitC R hV
  have hR := seed_whiskerLeft_tensorIso R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
    (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))) pU)
        (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
        (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) (copies_passesLiterally R hV hp _ (posVec _ a))
  have hseed := unit_seed_comp_carrierHom R hV hp (hom_posVec (F := d.codeFamily) a) pU
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
    (copies_passesLiterally R hV hp _ (posVec _ a))
  set δa := (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).seed (copies_passesLiterally R hV hp _ (posVec _ a))
  apply (cancel_mono (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom).mp
  have eL : (δa ≫ d.codeCopiesCopy R hV hp p) ≫ (carrierTensorIso R
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom =
      (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp
        ((hom_posVec (F := d.codeFamily) a).comp (hom_copyCopies (F := d.codeFamily)
            (Fin (d.codeFamily.slotCount sort p)))) pU (passesCarrier_tensor R hV hp _ _
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
            (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) := by
    unfold codeCopiesCopy
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hseed, Category.assoc, carrierHom_comp]
  have hR' : ((carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter ◁ δa) ≫
      (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom =
      (ρ_ (carrierData R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
          (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))).letter).hom ≫ carrierHom R hV hp
        ((CodeFamily.Carrier.hom_rightUnitor (d.codeFamily.copiesCarrier
            (Fin (d.codeFamily.slotCount sort p)))).adjoint.comp
          ((CodeFamily.Carrier.Hom.id (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))).kron
              (hom_posVec (F := d.codeFamily) a))) (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
              (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) := by
    rw [← hR]
    simp only [Iso.hom_inv_id_assoc]
  have eR : ptensor δa δa ≫ (carrierTensorIso R (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))
      (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) hV hp
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (passesCarrier_tensor R hV hp _ _ (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p))))).hom =
      (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp
        ((hom_posVec (F := d.codeFamily) a).comp ((CodeFamily.Carrier.hom_rightUnitor
            (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))).adjoint.comp
          ((CodeFamily.Carrier.Hom.id (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p)))).kron
              (hom_posVec (F := d.codeFamily) a)))) pU (passesCarrier_tensor R hV hp _ _
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
              (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))) := by
    unfold ptensor
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [hR', ← Category.assoc (δa ▷ _), MonoidalCategory.rightUnitor_naturality,
      ← MonoidalCategory.unitors_equal]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← hseed, Category.assoc, carrierHom_comp]
  rw [eL, eR]
  congr 1
  exact carrierHom_congr R hV hp _ _ (copy_posVec _ a) _ _

/-- **The COPY of the copies is the opened coordinate COPY.** -/
theorem copiesCopy_eq (p : Bool) :
    copiesCopy (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p) =
      (show d.codeLine R hV hp pass p ⟶ d.codeLine R hV hp pass p ⊗ d.codeLine R hV hp pass p from
        d.codeCopiesCopy R hV hp p) :=
  (eq_copiesCopy (d.codePos_complete R hV hp pass p) _ fun a => d.codeCopiesCopy_point R hV hp p a).symm

/-- The COPY of the points of a code at its word chart, up to the atom length. -/
theorem copy_word_mem (b : Bool) :
    coordinateCopy (C := d.codeFamily.X b) ∈ X.palette.ScaledMem (shores (d.codePl b).word)
      (Fin.append (shores (d.codePl b).word) (shores (d.codePl b).word)) (currents (d.codePl b).word)
      (Fin.append (currents (d.codePl b).word) (currents (d.codePl b).word))
      (d.codePl b).wordChart (orderedProductChart (d.codePl b).wordChart (d.codePl b).wordChart) := by
  set L := d.codePl b
  have h0 := d.copyAdj_code_mem b
  have h1 : (coordinateCopy (C := d.codeFamily.X b))ᴴ ∈ X.palette.ScaledMem (Fin.append L.shore L.shore) L.shore
      (Fin.append L.current L.current) L.current (orderedProductChart L.chart L.chart) L.chart := by
    have h0' : ((d.D b).atomColumnLength (d.root b))⁻¹ • (coordinateCopy (C := d.codeFamily.X b))ᴴ ∈
        X.palette.currentCodeMapBank (Fin.append (neutralChannelWord (d.F.shore b)) (neutralChannelWord (d.F.shore b)))
          (neutralChannelWord (d.F.shore b)) (Fin.append (0 : Fin 2 → X.palette.PortCurrent) 0) 0
          (orderedProductChart L.chart L.chart) L.chart := by
      rw [zeroAppend_currents 2 2]
      exact h0
    exact ⟨((d.D b).atomColumnLength (d.root b))⁻¹, inv_ne_zero ((d.D b).atomColumnLength_ne_zero _), h0'⟩
  have hLL : len L.word + len L.word = L.n + L.n := by rw [L.len_word]
  have k := ResiduePalette.scaledMem_recastCuts (u' := Fin.append (shores L.word) (shores L.word))
    (v' := shores L.word) (p' := Fin.append (currents L.word) (currents L.word)) (q' := currents L.word)
    h1 hLL L.len_word
    (by rw [L.shores_word, PortPlacement.append_comp_cast₂ L.len_word L.len_word _ _ hLL])
    L.shores_word.symm
    (by rw [L.currents_word, PortPlacement.append_comp_cast₂ L.len_word L.len_word _ _ hLL])
    L.currents_word.symm (Equiv.refl _) (Equiv.refl _)
    (A' := orderedProductChart L.wordChart L.wordChart) (B' := L.wordChart)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (len L.word) (len L.word)).surjective z
      change orderedProductChart L.chart L.chart (Fin.append u v ∘ Fin.cast hLL.symm) (x, y) =
        orderedProductChart L.wordChart L.wordChart (Fin.append u v) (x, y)
      rw [← PortPlacement.append_comp_cast₂ L.len_word.symm L.len_word.symm u v hLL.symm,
        PortPlacement.orderedProductChart_apply_append, PortPlacement.orderedProductChart_apply_append]
      rfl)
    rfl
  have k' := ResiduePalette.scaledMem_adjoint' X.adjoint_closed k
  rw [Equiv.coe_refl, Equiv.coe_refl, Matrix.submatrix_id_id, conjTranspose_conjTranspose] at k'
  exact k'

variable (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The COPY of the copies is a member of the opened bank of the fine strand**: through the merges it
is the COPY of the points of the code (Lemma 15.16). -/
theorem copiesCopyMat_mem (p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := (Fin (d.codeFamily.slotCount sort p))) :
      Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
          (Fin k × wordTy (d.codeTy sort) (.letter (.inr p) : Word (Bool ⊕ Bool))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.letter (.inr p) : Word (Bool ⊕ Bool))
          (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)) := by
  have key := merge_copy_eq R full p
  rw [← CodeFamily.compPass_copiesCarrier sort R.ι R.iso] at key
  have hU := wordU_unitary R (d.codeCar sort) (d.letterU R) (d.letterU_unitary R full)
  obtain ⟨u₁, u₂⟩ := codeMergeMat_unitary R full p
  set W := (rtensorMat (codeMergeMat R p)ᴴ (d.codeFamily.X p) *
      ltensorMat (d.codeFamily.compPass (d.codeFamily.copiesCarrier (Fin (d.codeFamily.slotCount sort p))) sort R.ι)
      (codeMergeMat R p)ᴴ) with hWdef
  have hW : Wᴴ * W = 1 := (hU (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).1
  have k2 : (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := (Fin (d.codeFamily.slotCount sort p))) =
      Wᴴ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := d.codeFamily.X p)) * (codeMergeMat R p)ᴴ := by
    rw [← key]
    simp only [Matrix.mul_assoc]
    rw [u₂, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have key' : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := (Fin (d.codeFamily.slotCount sort p))) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
            (Fin k × wordTy (d.codeTy sort) (.letter (.inr p) : Word (Bool ⊕ Bool))) ℂ) =
      (wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))ᴴ *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := d.codeFamily.X p) :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
              (Fin k × wordTy d.lineTy (.letter (.inr p) : Word (Bool ⊕ Bool))) ℂ) *
        wordU R (d.codeCar sort) (d.letterU R) (.letter (.inr p) : Word (Bool ⊕ Bool)) := k2
  have hm : OpenedCarrierData.IsBimMat
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p) : Word (Bool ⊕ Bool)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
          (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := (Fin (d.codeFamily.slotCount sort p)))) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp
        (hom_copyCopies (F := d.codeFamily) (Fin (d.codeFamily.slotCount sort p))) _ _)
  have hWv := wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))
  have hWu := (wordU_bim R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) d.lineCar
    (d.line_word_pass R hV hp pass full) (d.letterU R) (d.letterU_bim R hV hp pass full)
        (.letter (.inr p) : Word (Bool ⊕ Bool))).adjoint
  have hb := (hWu.comp hm).comp hWv
  have e : wordU R (d.codeCar sort) (d.letterU R) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)) *
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := (Fin (d.codeFamily.slotCount sort p))) :
        Matrix (Fin k × wordTy (d.codeTy sort) (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
            (Fin k × wordTy (d.codeTy sort) (.letter (.inr p) : Word (Bool ⊕ Bool))) ℂ) *
        (wordU R (d.codeCar sort) (d.letterU R) (.letter (.inr p) : Word (Bool ⊕ Bool)))ᴴ) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := d.codeFamily.X p) :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
              (Fin k × wordTy d.lineTy (.letter (.inr p) : Word (Bool ⊕ Bool))) ℂ) := by
    rw [key', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (hU (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).2, Matrix.one_mul,
      Matrix.mul_assoc, (hU (.letter (.inr p) : Word (Bool ⊕ Bool))).2, Matrix.mul_one]
  have hb2 : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inr p) : Word (Bool ⊕ Bool)))
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full)
          (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := d.codeFamily.X p) :
          Matrix (Fin k × wordTy d.lineTy (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)))
              (Fin k × wordTy d.lineTy (.letter (.inr p) : Word (Bool ⊕ Bool))) ℂ) := e ▸ hb
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.copy_word_mem p)
  exact ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ coordinateCopy (C := d.codeFamily.X p),
    ⟨hb2, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ coordinateCopy (C := d.codeFamily.X p),
      hw, FrameBank.regular_one_kron (R := R) _, (FrameBank.cmp_one_kron (R := R) _).symm⟩, key'⟩

/-- **The COPY of the copies is in the point class of the opened bank of the fine strand.** -/
theorem copy_act (p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) p).mem
      (copiesCopy (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)) := by
  rw [d.copiesCopy_eq R hV hp pass p]
  refine mem_bankPointClass_of_cmp _ p _ (d.copiesCopyMat_mem R hV hp pass full p) ?_
  have i1 : d.codeWordIso R hV hp pass (.letter (.inr p) : Word (Bool ⊕ Bool)) = Iso.refl _ := rfl
  have i2 : d.codeWordIso R hV hp pass (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool)) =
      MonoidalCategory.tensorIso (Iso.refl _) (Iso.refl _) := rfl
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p) : Word (Bool ⊕ Bool))).inv
      = 𝟙 _ := rfl
  have i4 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
      (.tensor (.letter (.inr p)) (.letter (.inr p)) : Word (Bool ⊕ Bool))).hom =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ (wordTensorIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))
        (.letter (.inr p))).hom := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.tensorIso_hom]
  erw [i3, i4]
  simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp]
  erw [Category.id_comp, Category.comp_id]
  unfold codeCopiesCopy
  erw [Category.id_comp]
  change (carrierHom R hV hp (hom_copyCopies (F := d.codeFamily) (Fin (d.codeFamily.slotCount sort p)))
      (copies_passes R hV (Fin (d.codeFamily.slotCount sort p)))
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
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (OpenedCarrierData.cmpHom_opening _).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
