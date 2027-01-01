module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.KeyedReorder
public import SymPlGH.Bridge.PlaneNumericPhaseSemantics
public import SymPlGH.Bridge.PlaneNumericPhaseMachine
public import SymPlGH.Statement.FieldArithmeticProgram

/-!
# The Koszul sign of a list of positions as a program

See Lemma 10.8 and Theorem 15.22.

The Koszul exponent `kz q l` of a list of positions with parities `q` is the parity of the number
of inverted pairs of odd entries (`Koszul.kz_eq_sum`). It is computed by the pairwise inversion
parity of the list of (position, parity bit) entries (`inversionPhase_kzLetters`), hence its sign
`(-1)^{kz q l}` by one program (`inversionSignProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- **The Koszul exponent as a sum over the inverted pairs.** -/
theorem Koszul.kz_eq_sum (q : ℕ → ZMod 2) : ∀ l : List ℕ,
    Koszul.kz q l = ∑ a : Fin l.length, ∑ b : Fin l.length,
      if a < b ∧ l[b] < l[a] then q l[a] * q l[b] else 0
  | [] => by simp [Koszul.kz]
  | p :: l => by
    have ih := Koszul.kz_eq_sum q l
    change _ = ∑ a : Fin (l.length + 1), ∑ b : Fin (l.length + 1),
      (if a < b ∧ (p :: l)[b] < (p :: l)[a] then q (p :: l)[a] * q (p :: l)[b] else 0)
    simp only [Fin.sum_univ_succ, false_and, ↓reduceIte, Fin.succ_pos,
      true_and, Fin.succ_lt_succ_iff, Fin.not_lt_zero, zero_add]
    simp only [Fin.getElem_fin, Fin.val_succ, Fin.val_zero, List.getElem_cons_succ,
      List.getElem_cons_zero] at ih ⊢
    rw [← ih, Koszul.kz]
    congr 1
    exact (Fin.sum_univ_fun_getElem l fun y => if y < p then q p * q y else 0).symm

/-- The bit of an element of `ZMod 2`. -/
def zbit (z : ZMod 2) : Bool := decide (z = 1)

/-- Reading back the bit of an element of `ZMod 2` returns it. -/
theorem boolFlipBit_zbit (z : ZMod 2) : boolFlipBit (zbit z) = z := by
  fin_cases z <;> rfl

/-- The entries (position, parity bit) of a list of positions. -/
def kzLetters (q : ℕ → ZMod 2) (l : List ℕ) : List (ℕ × Bool) := l.map fun x => (x, zbit (q x))

/-- The indicator that both bits `zbit a` and `zbit b` are true is the product `a * b` in `ZMod 2`. -/
theorem zbit_mul (a b : ZMod 2) : (if zbit a = true ∧ zbit b = true then (1 : ZMod 2) else 0) = a * b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- **The pairwise inversion parity of the entries is the Koszul exponent.** -/
theorem inversionPhase_kzLetters (q : ℕ → ZMod 2) (l : List ℕ) :
    boolFlipBit (numericOddInversionPhase (kzLetters q l)) = Koszul.kz q l := by
  rw [numericOddInversionPhase_eq_count, Finset.natCast_card_filter, Koszul.kz_eq_sum,
    ← Finset.sum_product']
  have hlen : (kzLetters q l).length = l.length := by simp [kzLetters]
  refine Fintype.sum_equiv ((finCongr hlen).prodCongr (finCongr hlen)) _ _ ?_
  rintro ⟨i, j⟩
  simp only [Equiv.prodCongr_apply, Prod.map, finCongr_apply]
  have hi : (kzLetters q l)[i.val] = (l[i.val]'(hlen ▸ i.isLt), zbit (q l[i.val])) := by
    simp [kzLetters]
  have hj : (kzLetters q l)[j.val] = (l[j.val]'(hlen ▸ j.isLt), zbit (q l[j.val])) := by
    simp [kzLetters]
  simp only [hi, hj, Fin.getElem_fin, Fin.val_cast, gt_iff_lt]
  have hlt : (Fin.cast hlen i < Fin.cast hlen j) ↔ i < j := Iff.rfl
  rw [← zbit_mul]
  by_cases h1 : i < j <;> by_cases h2 : l[j.val] < l[i.val] <;> simp [h1, h2, hlt]

abbrev InversionSign.NBo := prodBitEncoding natBitEncoding boolBitEncoding
open InversionSign

/-- **The sign `(-1)^{kz}` of a list of (position, parity bit) entries.** -/
def inversionSignProgram (L : ExactFieldPresentation) :
    Program (List (ℕ × Bool)) L.K (listBitEncoding NBo) L.toValueCodecPresentation.bitEncoding :=
  let V := L.toValueCodecPresentation.bitEncoding
  (selectByBool V).comp (numericOddInversionPhaseProgram.fanout
    ((constant (listBitEncoding NBo) V (-1)).fanout (constant (listBitEncoding NBo) V 1)))

/-- The inversion sign program computes the sign of the odd inversion phase. -/
theorem inversionSignProgram_run (L : ExactFieldPresentation) (letters : List (ℕ × Bool)) :
    (inversionSignProgram L).run letters =
      signOf L (boolFlipBit (numericOddInversionPhase letters)) := by
  simp only [inversionSignProgram, Program.comp_run, Program.fanout_run, selectByBool_run,
    constant_run, numericOddInversionPhaseProgram_run]
  cases numericOddInversionPhase letters <;> rfl

/-- The inversion sign program outputs the Koszul sign of the list. -/
theorem inversionSignProgram_kz (L : ExactFieldPresentation) (q : ℕ → ZMod 2) (l : List ℕ) :
    (inversionSignProgram L).run (kzLetters q l) = signOf L (Koszul.kz q l) := by
  rw [inversionSignProgram_run, inversionPhase_kzLetters]

end SymPlGH.Evaluation.Odd.Overlap
