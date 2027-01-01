module

public import SymPlGH.Evaluation.Odd.Structure.ChargedPassage
public import SymPlGH.Evaluation.Odd.Opened.MagicRank
public import SymPlGH.Problem.Masked.MaskedHadamardSourceTransport
public import SymPlGH.Core.CyclicCarrierPowers

/-!
# Every block of the outer passage through the left charged carrier has rank `a` (Section 15)

Theorem 15.11 (`U Q_(I J) U^*` is the direct sum over `λ` of `|v^λ_(I J)⟩⟨v^λ_(I J)|`, and the same holds for
the passage of `O_R` through the left carriers, transported by `U`), Lemma 15.16 (the rank `q d_α / h_R` of a right
position).

The passage of the right outer code through the left charged carrier at grade one is the charged
passage `P` transported by the normalized source `U = q^{-1/2} H`, read as its first normal power.
Its block between two outer classes is `U Q_{IJ} U^*` with the magic block `Q_{IJ}`, whose
trace is `|S| = a` (`SForm.trace_Q`): every block has the trace `a = q / h_R`.

* `carrierPowerPassage_one_eq`: the first normal power of a passage with normal carrier blocks and
  idempotent Grams is the passage;
* `trace_transportedBlock`: `Tr B_{J I} = |S|` for every pair of outer classes;
* `card_mul_classCount`: `|S| · (q / |S|) = q`, so `|S| = q / h_R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **The first normal power of a passage is the passage**, when its carrier blocks are normal with
idempotent Grams. -/
theorem carrierPowerPassage_one_eq {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]
    [DecidableEq D] (T : Matrix (X × D) (D × X) ℂ)
    (normal : ∀ a b, (carrierCodePassageBlock T a b)ᴴ * carrierCodePassageBlock T a b =
      carrierCodePassageBlock T a b * (carrierCodePassageBlock T a b)ᴴ)
    (gram : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock T))) :
    carrierPowerPassage T 1 = T := by
  ext ⟨y, j⟩ ⟨i, x⟩
  have idem : IsIdempotentElem ((carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x) := by
    have h := gram.idempotent y x
    rw [carrierSupportPassage_block] at h
    exact h
  have e := supportedCarrierPower_one (carrierCodePassageBlock T y x) (normal y x) idem
  have e' := congrFun (congrFun e j) i
  exact e'

/-- The trace is invariant under reindexing along an equivalence. -/
theorem trace_submatrix_equiv {α β : Type} [Fintype α] [Fintype β] (M : Matrix α α ℂ) (e : β ≃ α) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun a => M a a)

/-- **(Section 15): every block of the transported charged passage has trace `|S|`.** -/
theorem trace_transportedBlock (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J I₀ : Fin (Fintype.card I / S.card)) :
    (passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1)
      J I₀).trace = S.card := by
  have : Nonempty I := ⟨C.anchor.val⟩
  obtain ⟨normal, gram⟩ := F.chargedSourceTransport_support hadamard
  rw [carrierPowerPassage_one_eq _ normal gram, transportCodePassage_block, Matrix.trace_mul_cycle]
  have u : (normalizedSource H)ᴴ * normalizedSource H = 1 := (normalizedHadamard_unitary H hadamard).1
  rw [u, Matrix.one_mul, F.passageBlock_chargedPassage_eq_Q hadamard I₀ J, trace_submatrix_equiv]
  have : Nonempty S := ⟨C.anchor⟩
  rw [SForm.trace_Q (F.gaugedSForm_gauged hadamard)]
  simp

/-- `|S| · (q / |S|) = q`: the classes of the numbering have `|S|` colours each. -/
theorem card_mul_classCount (C : MaskedHadamardClassNumbering H S) : S.card * (Fintype.card I / S.card) = Fintype.card I := by
  have h := Fintype.card_congr C.column
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h
  rw [mul_comm]
  exact h.symm

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm
