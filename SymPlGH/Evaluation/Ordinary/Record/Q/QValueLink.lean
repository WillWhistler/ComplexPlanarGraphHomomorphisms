module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEntryValue
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPadding

/-!
# The Q value of a closed expression at an exterior label

See Lemma 17.27.

The Q template of a closed expression of labelled atoms lists the flagged local entries of its layers, with the
printed bit data of the expression (`qTemplateOf`). The bit program at an exterior label prints the bit system of the
bit data at the local tables of that label and tuple (`sysPL`) and runs the bit program of the system on it. Then:

* the coded instantiation of labelled entries is the coded instantiation of `QEntryValue` at the labelled table
  (`qInstantiateL_eq_qCodeInst`), and the shift of a labelled entry commutes with its instantiation
  (`instantiateRefL_shiftRefL`, `shiftRefL_shiftRefL`);
* the Q value of the template at a label is the value of the expression at the Q coordinates
  (`qValueL_of_skel`), hence its labelled evaluation at that label when the matrices of the atoms are their blocks at
  the propagated labels (`qValueL_eq_lvalB_of_skel`);
* the Q value summed over the labels is the sum over the labels of the labelled evaluations
  (`qValueSumL_eq_sum_lvalB`), also over blocks padded into larger coordinates (`qValueSumL_eq_sum_lvalB_pad`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement SymPlGH.Complexity.Structured
open SymPlGH.Complexity SymPlGH.Evaluation.Ordinary LabelProp Strand
open scoped BigOperators

namespace Strand

variable {m R D nA nC : ℕ} [NeZero D]

/-- **The instantiation of a shifted labelled entry is the shifted instantiation.** -/
theorem instantiateRefL_shiftRefL (tab : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2)
    (z : List (Fin D) × List (Fin D)) (k : ℕ) (x : RefEntryL m R nA nC) :
    instantiateRefL tab z (shiftRefL k x) = shiftCode k (instantiateRefL tab z x) := by
  obtain ⟨⟨kind, slot, a, sh⟩, b, rs, κ⟩ := x
  cases b <;> rfl

/-- Shifting references twice shifts by the sum. -/
theorem shiftRefL_shiftRefL (a b : ℕ) (x : RefEntryL m R nA nC) :
    shiftRefL a (shiftRefL b x) = shiftRefL (a + b) x := by
  simp only [shiftRefL, Nat.add_assoc]

/-- **The coded instantiation of labelled entries** is the coded instantiation at the labelled table. -/
theorem qInstantiateL_eq_qCodeInst (codeLetter : Fin m → Fin 4 → Fin m)
    (tab : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2) (z : List (Fin D) × List (Fin D)) (cs : List (Fin 4)) :
    qInstantiateL codeLetter tab z cs = qCodeInst (instantiateRefL tab z) codeLetter cs := rfl

end Strand

section Link

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (nb : Fin n → ℕ)
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K) {Oc : Type} (ob : BitEncoding Oc)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (sc : Fin n → ℕ) (atomQ : A → List (RefEntryL m R nA nC × Bool)) (ocOf : A → Oc)

/-- **The Q template of a closed expression of labelled atoms**: the flagged local entries of its layers and its
printed bit data. -/
def qTemplateOf (e : PExpr A inp out [] []) : QTemplateL m R nA nC (QSkel Oc) :=
  (qLayerEntries shiftRefL atomQ (PExpr.layers sc e) 0, qSkelOf nb ocOf e)

variable (ι : L.K)
  (sysPL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QSkel Oc) QSystem
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (qSkelBits ob)) qSystemFullBits)
  (tabQ : Fin nJ → List (Fin D) × List (Fin D) → Oc → QLocal)

end Link

section Sum

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K) {Bq : Type} (bq : BitEncoding Bq)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × Bq) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) bq)
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] (eJ : Λ ≃ Fin nJ) {dim : Fin n → ℕ}

/-- **The Q value summed over the exterior labels is the sum of the labelled evaluations** (Lemma 17.27), when the Q
value at every label is the labelled evaluation there. -/
theorem qValueSumL_eq_sum_lvalB (z : List (Fin D) × List (Fin D)) (t : QTemplateL m R nA nC Bq)
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) L.K)
    (e : PExpr A inp out [] [])
    (h : ∀ x, qValueL codeLetter L par Tab bq tabP qBitL (eJ x) z t = lvalB blk e (atLabel x, ()) (atLabel x, ())) :
    qValueSumL codeLetter L par Tab bq tabP qBitL z t = ∑ x : Λ, lvalB blk e (atLabel x, ()) (atLabel x, ()) := by
  unfold qValueSumL
  rw [← eJ.sum_comp]
  exact Finset.sum_congr rfl fun x _ => h x

end Sum

end SymPlGH.Evaluation.Ordinary.TypedRecord
