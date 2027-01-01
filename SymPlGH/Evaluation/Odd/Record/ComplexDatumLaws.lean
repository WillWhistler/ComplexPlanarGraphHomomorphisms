module

public import SymPlGH.Evaluation.Odd.Record.ComplexDatum

/-!
# The lifted record datum satisfies the laws

Section 13 and Theorem 15.20: the identities of the record datum hold in
any exact field in which its entries are read. If `f` is a section of the complex embedding of `L`
on the entries of complex data `C` and `conj` is compatible with complex conjugation, then
`C.lift L f conj` satisfies `RecordDatum.Laws` whenever `C` satisfies `ComplexRecordData.Laws`
(`ComplexRecordData.lift_laws`): every law is an identity between polynomials in the entries and
their conjugates, and the complex embedding is injective.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker Matrix

namespace ComplexRecordData

variable (C : ComplexRecordData) (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (hf : ∀ z ∈ C.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf

/-- The complex embedding of the lifted multiplication is the multiplication. -/
theorem emb_mul (i : Fin C.rdim) (p : Fin C.rdim × Fin C.rdim) :
    L.complexEmbedding (f (C.mul i p)) = C.mul i p := hf _ (C.mul_mem i p)

/-- The complex embedding of the lifted unit is the unit. -/
theorem emb_unit (i : Fin C.rdim) : L.complexEmbedding (f (C.unit i)) = C.unit i :=
  hf _ (C.unit_mem i)

/-- The complex embedding of the lifted slot action is the slot action. -/
theorem emb_slotAction (g : SlotPerm C.slots) (i j : Fin C.rdim) :
    L.complexEmbedding (f (C.slotAction g i j)) = C.slotAction g i j :=
  hf _ (C.slotAction_mem g i j)

/-- The complex embedding of the lifted passage is the passage. -/
theorem emb_passage (a : Fin C.letters) (p : Fin (C.letterDim a) × Fin C.rdim)
    (q : Fin C.rdim × Fin (C.letterDim a)) :
    L.complexEmbedding (f (C.passage a p q)) = C.passage a p q := hf _ (C.passage_mem a p q)

/-- The complex embedding of the lifted reader is the reader. -/
theorem emb_reader (a : Fin C.letters) (i : Fin (C.slots (C.letterSort a)))
    (p q : Fin C.rdim × Fin (C.letterDim a)) :
    L.complexEmbedding (f (C.reader a i p q)) = C.reader a i p q := hf _ (C.reader_mem a i p q)

/-- The complex embedding of the lifted cup is the cup. -/
theorem emb_cup (a : Fin C.letters) (p : WordIdx C.letterDim [a, C.dual a]) (q : WordIdx C.letterDim []) :
    L.complexEmbedding (f (C.cup a p q)) = C.cup a p q := hf _ (C.cup_mem a p q)

/-- The complex embedding of the lifted cap is the cap. -/
theorem emb_cap (a : Fin C.letters) (p : WordIdx C.letterDim []) (q : WordIdx C.letterDim [C.dual a, a]) :
    L.complexEmbedding (f (C.cap a p q)) = C.cap a p q := hf _ (C.cap_mem a p q)

/-- The complex embedding of the lifted root is the root. -/
theorem emb_root (i : Fin C.rdim) : L.complexEmbedding (f (C.root i)) = C.root i :=
  hf _ (C.root_mem i)

/-- The complex embedding of the lifted reading is the reading. -/
theorem emb_reading (i : Fin C.rdim) : L.complexEmbedding (f (C.reading i)) = C.reading i :=
  hf _ (C.reading_mem i)

/-- The complex embedding of the lifted left multiplication by `z` is the left multiplication by
    the embedding of `z`. -/
theorem emb_leftMul (z : Fin C.rdim → L.K) (i b : Fin C.rdim) :
    L.complexEmbedding ((C.lift L f conj).leftMul z i b) =
      C.leftMul (fun a => L.complexEmbedding (z a)) i b := by
  change L.complexEmbedding (∑ a, (C.lift L f conj).mul i (a, b) * z a) = ∑ a, C.mul i (a, b) * _
  simp only [map_sum, map_mul, lift, Matrix.map_apply, emb_mul C L f hf]

/-- The complex embedding of the lifted right multiplication by `z` is the right multiplication by
    the embedding of `z`. -/
theorem emb_rightMul (z : Fin C.rdim → L.K) (i a : Fin C.rdim) :
    L.complexEmbedding ((C.lift L f conj).rightMul z i a) =
      C.rightMul (fun b => L.complexEmbedding (z b)) i a := by
  change L.complexEmbedding (∑ b, (C.lift L f conj).mul i (a, b) * z b) = ∑ b, C.mul i (a, b) * _
  simp only [map_sum, map_mul, lift, Matrix.map_apply, emb_mul C L f hf]

/-- The complex embedding of the lifted product is the product of the embeddings. -/
theorem emb_prod (z z' : Fin C.rdim → L.K) (i : Fin C.rdim) :
    L.complexEmbedding ((C.lift L f conj).prod z z' i) =
      C.prod (fun a => L.complexEmbedding (z a)) (fun a => L.complexEmbedding (z' a)) i := by
  change L.complexEmbedding (∑ a, ∑ b, (C.lift L f conj).mul i (a, b) * z a * z' b) =
    ∑ a, ∑ b, C.mul i (a, b) * _ * _
  simp only [map_sum, map_mul, lift, Matrix.map_apply, emb_mul C L f hf]

/-- An element of the lifted datum is central iff its embedding is. -/
theorem isCentral_iff (z : Fin C.rdim → L.K) :
    (C.lift L f conj).IsCentral z ↔ C.IsCentral (fun a => L.complexEmbedding (z a)) := by
  constructor
  · intro h
    ext i b
    exact (emb_leftMul C L f conj hf z i b).symm.trans
      ((congrArg L.complexEmbedding (congrFun₂ h i b)).trans (emb_rightMul C L f conj hf z i b))
  · intro h
    ext i b
    apply L.complexEmbedding.injective
    exact (emb_leftMul C L f conj hf z i b).trans
      ((congrFun₂ h i b).trans (emb_rightMul C L f conj hf z i b).symm)

include hc in
/-- The complex embedding of the lifted star is the star of the embedding. -/
theorem emb_star (z : Fin C.rdim → L.K) (i : Fin C.rdim) :
    L.complexEmbedding ((C.lift L f conj).star z i) = C.star (fun a => L.complexEmbedding (z a)) i := by
  change L.complexEmbedding (∑ j, conj ((C.lift L f conj).leftMul z j i) * (C.lift L f conj).unit j) =
    ∑ j, starRingEnd ℂ (C.leftMul _ j i) * C.unit j
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hc]
  exact congrArg₂ _ (congrArg _ (emb_leftMul C L f conj hf z j i)) (emb_unit C L f hf j)

/-- The complex embedding of the lifted slot permutation is the slot permutation. -/
theorem emb_pi (g : SlotPerm C.slots) (i : Fin C.rdim) (ab : Fin C.rdim × Fin C.rdim) :
    L.complexEmbedding ((C.lift L f conj).pi g i ab) = C.pi g i ab := by
  change L.complexEmbedding (∑ t, (C.lift L f conj).mul i (ab.1, t) * (C.lift L f conj).slotAction g t ab.2) =
    ∑ t, C.mul i (ab.1, t) * C.slotAction g t ab.2
  simp only [map_sum, map_mul, lift, Matrix.map_apply, emb_mul C L f hf, emb_slotAction C L f hf]

include hc in
/-- The complex embedding of the lifted right action is the right action. -/
theorem emb_rightAct (a : Fin C.letters) (p : Fin C.rdim × Fin (C.letterDim a))
    (q : (Fin C.rdim × Fin (C.letterDim a)) × Fin C.rdim) :
    L.complexEmbedding ((C.lift L f conj).rightAct a p q) = C.rightAct a p q := by
  change L.complexEmbedding (∑ s, (C.lift L f conj).mul p.1 (q.1.1, s) *
      conj ((C.lift L f conj).passage a (q.1.2, q.2) (s, p.2))) =
    ∑ s, C.mul p.1 (q.1.1, s) * starRingEnd ℂ (C.passage a (q.1.2, q.2) (s, p.2))
  simp only [map_sum, map_mul, hc, lift, Matrix.map_apply, emb_mul C L f hf, emb_passage C L f hf]

/-- The complex embedding of the lifted word cable is the word cable. -/
theorem emb_wordC : ∀ (w : List (Fin C.letters)) (p : WordIdx C.letterDim w × Fin C.rdim)
    (q : Fin C.rdim × WordIdx C.letterDim w),
    L.complexEmbedding (wordC (C.lift L f conj).passage w p q) = wordC C.passage w p q
  | [], p, q => by
    change L.complexEmbedding (if p.2 = q.1 then 1 else 0) = if p.2 = q.1 then 1 else 0
    split_ifs <;> simp
  | a :: w, p, q => by
    change L.complexEmbedding (∑ t, (C.lift L f conj).passage a (p.1.1, t) (q.1, q.2.1) *
        wordC (C.lift L f conj).passage w (p.1.2, p.2) (t, q.2.2)) =
      ∑ t, C.passage a (p.1.1, t) (q.1, q.2.1) * wordC C.passage w (p.1.2, p.2) (t, q.2.2)
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (emb_passage C L f hf a _ _) (emb_wordC w _ _)

end ComplexRecordData

end SymPlGH.Evaluation.Odd.Record
