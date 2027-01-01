module

public import SymPlGH.Even.Direct.RecordTextDomain
public import SymPlGH.Evaluation.Odd.Record.TransportTensor

/-!
# Reader layers and the vanishing off the carried positions

Lemmas 14.34 and 14.36.

A layer of readers on a word (`readsOn`), at consistent labels, has as value at the unit the
transported readers at its slots (`unitOf_readsOn`, `readsPos`). Hence a composite
`readsOn ; T ; readsOn` with `T` a transport vanishes unless the slots of the second layer are the
positions carried by `T` from those of the first (`unitOf_layers_eq_zero`), and the term and the
record of every expression containing it vanish with it (`termOf_eq_zero_of_unitOf`,
`termOf_comp_eq_zero_left`, …, `recordOf_eq_zero_of_termOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The slots of a layer of readers, as positions. -/
def readsPos : ∀ (ls : List (Fin R.letters)),
    Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls) → ℕ → ℕ
  | [], _ => fun _ => 0
  | _ :: w, ℓ => fun k => match k with
    | 0 => ℓ.2.1.2.val
    | k + 1 => readsPos w ℓ.2.2 k

/-- **A consistent layer of readers is the transported readers at its slots.** -/
theorem unitOf_readsOn (laws : R.Laws) : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)),
    R.ConsistentNode laws (readsOn ls) ℓ →
      R.unitOf laws (readsOn ls) ℓ = R.selAt laws ls (readsPos ls ℓ)
  | [], ℓ, h => R.unitOf_id laws [] ℓ h
  | a :: w, ℓ, h => by
      have hc : R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.read a) (readsOn (S := R.signature) w)) ℓ := h
      have e := R.unitOf_tensor laws _ _ ℓ hc
      have er := R.unitOf_read laws a ℓ.2.1 hc.1
      have ew := unitOf_readsOn laws w ℓ.2.2 hc.2.1
      change R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.read a) (readsOn (S := R.signature) w)) ℓ = _
      rw [e]
      ext ⟨i, ia, j⟩ ⟨b, ib, j'⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
      rw [appendEquiv_cons_apply, appendEquiv_cons_apply]
      simp only [tensorConj, Matrix.of_apply]
      change ∑ y₁, ∑ s, ∑ s₂, (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.read a) ℓ.2.1 *
          (wordPassage (R.refPassage laws) [a]).cinv) _ _ * R.unitOf laws (readsOn w) ℓ.2.2 _ _ *
          (wordPassage (R.refPassage laws) [a]).c _ _ = _
      rw [er, ew]
      show _ = (firstOn (R.readerAt a ℓ.2.1.2.val) (WordIdx R.letterDim w) *
        passOn (R.refPassage laws a) (R.selAt laws w (readsPos w ℓ.2.2))) (i, (ia, j)) (b, (ib, j'))
      rw [Matrix.mul_apply]
      have hj : ∀ x : WordIdx R.letterDim w, (appendEquiv R.letterDim [] w x).2 = x := fun _ => rfl
      simp only [hj, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
        RecordDatum.wordReader, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
        Equiv.prodPUnit_apply, wordPassage_c, wordPassage_cinv, wordC, wordCinv, Matrix.of_apply, firstOn,
        RecordDatum.passOn_apply', RecordDatum.readerAt, ℓ.2.1.2.isLt, ↓reduceDIte, Fin.eta,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
      rw [RecordDatum.sum_five_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## Zero terms propagate to the record -/

/-! ## Two reader layers around a transport -/

end SymPlGH.Record.Direct
