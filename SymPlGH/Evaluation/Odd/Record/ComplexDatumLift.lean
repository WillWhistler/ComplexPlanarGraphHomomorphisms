module

public import SymPlGH.Evaluation.Odd.Record.ComplexDatumLaws

/-!
# The laws of the lifted record datum

See Section 13. `ComplexRecordData.lift_laws`: if `f` is a
section of the complex embedding of `L` on the entries of `C` and `conj` is compatible with complex
conjugation, then `C.lift L f conj` satisfies `RecordDatum.Laws` whenever `C` satisfies
`ComplexRecordData.Laws`. Each law is read through the injective complex embedding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker Matrix

namespace ComplexRecordData

variable (C : ComplexRecordData) (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (hf : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (claws : C.Laws)

include hf claws

include hc in
/-- **The lifted datum satisfies the laws of the record datum.** -/
theorem lift_laws : (C.lift L f conj).Laws where
  conj_embedding := hc
  mul_assoc i a b c := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.mul_assoc i a b c
  unit_mul i b := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.unit_mul i b
  mul_unit i a := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.mul_unit i a
  special := by
    ext i j
    apply L.complexEmbedding.injective
    have h := congrFun₂ claws.special i j
    simp only [Matrix.mul_apply, ComplexRecordData.comul, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, RecordDatum.comul, RecordDatum.adj, Matrix.transpose_apply, Matrix.one_apply,
      hc, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    simpa only [starRingEnd_apply] using h
  frobenius i j a b := by
    apply L.complexEmbedding.injective
    have h := claws.frobenius i j a b
    simp only [ComplexRecordData.comul, Matrix.conjTranspose_apply] at h
    simp only [RecordDatum.comul, RecordDatum.adj, Matrix.transpose_apply, hc, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    simpa only [starRingEnd_apply] using h
  slotAction_one := by
    ext i j
    apply L.complexEmbedding.injective
    have h := congrFun₂ claws.slotAction_one i j
    simp only [Matrix.one_apply, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf] at h ⊢
    exact h
  slotAction_mul g g' := by
    ext i j
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.slotAction_mul g g') i j
    simp only [Matrix.mul_apply] at h
    simp only [Matrix.mul_apply, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact h
  slotAction_unitary g := by
    ext i j
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.slotAction_unitary g) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.one_apply, hc, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    simpa only [starRingEnd_apply] using h
  slotAction_mul_hom g i a b := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.slotAction_mul_hom g i a b
  slotAction_unit g := by
    funext i
    apply L.complexEmbedding.injective
    have h := congrFun (claws.slotAction_unit g) i
    simp only [Matrix.mulVec, dotProduct] at h
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact h
  pi_orth g g' := by
    ext i j
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.pi_orth g g') i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.transpose_apply, hc, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf,
      emb_pi C L f conj hf]
    split_ifs with e
    · subst e; simpa only [starRingEnd_apply, ↓reduceIte, Matrix.one_apply, apply_ite L.complexEmbedding,
        map_one, map_zero] using h
    · simpa only [starRingEnd_apply, e, ↓reduceIte, Matrix.zero_apply, map_zero] using h
  pi_complete := by
    ext i j
    apply L.complexEmbedding.injective
    have h := congrFun₂ claws.pi_complete i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simp only [Matrix.sum_apply, Matrix.mul_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.one_apply,
      hc, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf, emb_pi C L f conj hf]
    simpa only [starRingEnd_apply] using h
  passage_unitary_left a := by
    ext i j
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.passage_unitary_left a) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.one_apply, hc, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    simpa only [starRingEnd_apply] using h
  passage_unitary_right a := by
    ext i j
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.passage_unitary_right a) i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.one_apply, hc, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    simpa only [starRingEnd_apply] using h
  passage_mul a y' v x y y'' := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.passage_mul a y' v x y y''
  passage_unit a y' v y := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.passage_unit a y' v y
  passage_slotAction a g y' v u y := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.passage_slotAction a g y' v u y
  reader_left a i p a₀ b₀ y := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.reader_left a i p a₀ b₀ y
  reader_right a i := by
    ext p q
    apply L.complexEmbedding.injective
    have h : ∑ j, C.reader a i p j * C.rightAct a j q =
        ∑ j, C.rightAct a p j * (C.reader a i ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ)) j q :=
      congrFun₂ (claws.reader_right a i) p q
    change L.complexEmbedding (∑ j, (C.lift L f conj).reader a i p j * (C.lift L f conj).rightAct a j q) =
      L.complexEmbedding (∑ j, (C.lift L f conj).rightAct a p j *
        ((C.lift L f conj).reader a i ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) L.K)) j q)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply] at h
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf, emb_rightAct C L f conj hf hc]
    exact h
  reader_herm a i := by
    ext p q
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.reader_herm a i) p q
    simp only [Matrix.conjTranspose_apply] at h
    simp only [RecordDatum.adj, Matrix.transpose_apply, hc, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    simpa only [starRingEnd_apply] using h
  reader_orth a i j := by
    ext p q
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.reader_orth a i j) p q
    simp only [Matrix.mul_apply] at h
    simp only [Matrix.mul_apply, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    split_ifs with e
    · subst e; simpa only [↓reduceIte, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf] using h
    · simpa only [e, ↓reduceIte, Matrix.zero_apply, map_zero] using h
  reader_sum a := by
    ext p q
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.reader_sum a) p q
    simp only [Matrix.sum_apply, Matrix.one_apply] at h
    simp only [Matrix.sum_apply, Matrix.one_apply, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact h
  reader_slotAction a i g := by
    ext p q
    apply L.complexEmbedding.injective
    have h := congrFun₂ (claws.reader_slotAction a i g) p q
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact h
  cup_natural a p q := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul]
    have h := claws.cup_natural a p q
    convert h using 2 <;> rename_i x _ <;>
      first
      | exact congrArg₂ (· * ·) (emb_wordC C L f conj hf _ _ _) (emb_cup C L f hf a _ _)
      | exact congrArg₂ (· * ·) (emb_cup C L f hf a _ _) (emb_wordC C L f conj hf _ _ _)
  cap_natural a p q := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul]
    have h := claws.cap_natural a p q
    convert h using 2 <;> rename_i x _ <;>
      first
      | exact congrArg₂ (· * ·) (emb_wordC C L f conj hf _ _ _) (emb_cap C L f hf a _ _)
      | exact congrArg₂ (· * ·) (emb_cap C L f hf a _ _) (emb_wordC C L f conj hf _ _ _)
  root_central := by
    rw [isCentral_iff C L f conj hf]
    simpa only [emb_root C L f hf] using claws.root_central
  root_idem := by
    funext i
    apply L.complexEmbedding.injective
    rw [emb_prod C L f conj hf]
    simpa only [emb_root C L f hf] using congrFun claws.root_idem i
  reading_mul z z' hz hz' := by
    apply L.complexEmbedding.injective
    rw [isCentral_iff C L f conj hf] at hz hz'
    simp only [map_sum, map_mul, emb_prod C L f conj hf, emb_reading C L f hf]
    exact claws.reading_mul _ _ hz hz'
  reading_unit := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.reading_unit
  reading_star z hz := by
    apply L.complexEmbedding.injective
    rw [isCentral_iff C L f conj hf] at hz
    have e1 : L.complexEmbedding (∑ i, (C.lift L f conj).reading i * (C.lift L f conj).star z i) =
        ∑ i, C.reading i * C.star (fun a => L.complexEmbedding (z a)) i := by
      simp only [map_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (emb_reading C L f hf i)
        (emb_star C L f conj hf hc z i)
    have e2 : L.complexEmbedding ((C.lift L f conj).conj (∑ i, (C.lift L f conj).reading i * z i)) =
        starRingEnd ℂ (∑ i, C.reading i * L.complexEmbedding (z i)) := by
      change L.complexEmbedding (conj _) = _
      rw [hc]
      simp only [map_sum, map_mul, emb_reading C L f hf]
    rw [e1, e2]
    exact claws.reading_star _ hz
  reading_root := by
    apply L.complexEmbedding.injective
    simp only [map_sum, map_mul, map_one, map_zero, Matrix.map_apply, apply_ite L.complexEmbedding, starRingEnd_apply, emb_mul C L f hf, emb_unit C L f hf, emb_slotAction C L f hf, emb_passage C L f hf, emb_reader C L f hf, emb_cup C L f hf, emb_cap C L f hf, emb_root C L f hf, emb_reading C L f hf]
    exact claws.reading_root

end ComplexRecordData

end SymPlGH.Evaluation.Odd.Record
