module

public import SymPlGH.Even.Direct.EdgeState

/-!
# The row strings of the entrance

Lemmas 14.13 and 14.21. The row carry
`W_(L,-j)` is presented by `j` letters `W_(L,-1)`, each the genuine dual `W^v` through `conj(B)`
(Lemma 14.13); the table stores the word its receiver reads, the dual of the emitted word: `j` letters `W` of power one,
each on the path `3 → 1` and preceded by the pad `N_R[1 → 3]` of `Bank_R`, closed by the pad `N_R[1 → 1]`. So the
string of degree one is the padded row word of the edge coupon, and the string of degree `j` is the string of degree
`j - 1` without its last pad followed by the string of degree one.

The decoder of a row vertex reads its carry as letters `W` of power one on consecutive paths from the source one
(`carryFrom`), without pads.

* `carryFrom`: the carry of a power starting at a given source.
* `rowLetter`, `rowPad`, `rowPadEnd`, `rowStringWord`, `EvenTableLetters.rowStringChain`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope
open scoped BigOperators Matrix Kronecker

section Labels

variable {period phasePeriod : ℕ}

/-- The even shift of a row is coprime to the phase period. -/
theorem coprime_evenShift_row (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a) (s : NativeSourceUnit period phasePeriod)
    (k : ℕ) : (2 * k + s.val.val).Coprime phasePeriod := by
  obtain ⟨a, rfl⟩ := twoPower
  cases a with
  | zero => simp
  | succ a =>
      have reorder : Nat.Coprime s.val.val 2 :=
        (Nat.coprime_pow_right_iff (Nat.succ_pos a) _ _).1 s.property
      have odd : Odd (2 * k + s.val.val) := (even_two.mul_right k).add_odd reorder.odd_of_right
      exact (Nat.coprime_pow_right_iff (Nat.succ_pos a) _ _).2 odd.coprime_two_right

/-- **The carry of power `k` starting at the source `first`** (Lemmas 14.13 and 14.21): the path `first → first - 2k`,
the power read in `Fin period` as in `RightCarryLabel.endsAt`. -/
def carryFrom (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (first : NativeSourceUnit period phasePeriod) (k : ℕ) : RightCarryLabel period phasePeriod := by
  have positive := Nat.zero_lt_of_lt first.val.isLt
  let power : Fin period := ⟨k % period, Nat.mod_lt k positive⟩
  let raw := 2 * (period - k % period) + first.val.val
  let lastVal := raw % period
  have bounded : lastVal < period := Nat.mod_lt raw positive
  have sourceEq := Nat.mod_modEq raw period
  have reduced : (lastVal : ZMod phasePeriod) = (raw : ZMod phasePeriod) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (sourceEq.of_dvd divides)
  have unit : lastVal.Coprime phasePeriod := by
    apply (ZMod.isUnit_iff_coprime _ _).1
    rw [reduced]
    exact (ZMod.isUnit_iff_coprime _ _).2 (coprime_evenShift_row twoPower first _)
  refine ⟨(power, (first, ⟨⟨lastVal, bounded⟩, unit⟩)), ?_⟩
  change first.val.val ≡ 2 * (k % period) + lastVal [MOD period]
  have le : k % period ≤ period := (Nat.mod_lt k positive).le
  have total : 2 * (k % period) + raw = 2 * period + first.val.val := by
    simp only [raw]
    omega
  calc first.val.val ≡ 2 * period + first.val.val [MOD period] := by
        simp [Nat.ModEq, Nat.add_mod]
    _ = 2 * (k % period) + raw := total.symm
    _ ≡ 2 * (k % period) + lastVal [MOD period] := (sourceEq.symm.add_left _)

/-- The carry from a start starts there. -/
@[simp] theorem carryFrom_start (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (first : NativeSourceUnit period phasePeriod) (k : ℕ) :
    (carryFrom divides twoPower first k).start = first := rfl

/-- The power of the carry from `k` is `k` modulo the period. -/
@[simp] theorem carryFrom_power (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (first : NativeSourceUnit period phasePeriod) (k : ℕ) :
    (carryFrom divides twoPower first k).power.val = k % period := rfl

end Labels

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

variable {D DR} in
/-- The letter `W` of the row strings: the carry of power one on the path `3 → 1`. -/
abbrev rowLetter : RightCarryLabel period phasePeriod := stringLabel C divides twoPower 1

/-- The pad `N_R[1 → 3]` before each letter of a row string. -/
abbrev rowPad : EntranceTableKey D period phasePeriod DL DR :=
  padKeyR D DL DR (nativeSourceOne C.large) (rowLetter C divides twoPower).start

/-- The pad `N_R[1 → 1]` closing a row string. -/
abbrev rowPadEnd : EntranceTableKey D period phasePeriod DL DR :=
  padKeyR D DL DR (rowLetter C divides twoPower).finish (nativeSourceOne C.large)

/-- **The stored row string of degree `j`** (Section 14): `j` times the pad `N_R[1 → 3]` and the letter `W`
on `3 → 1`, closed by the pad `N_R[1 → 1]`. -/
def rowStringWord : ℕ → Word
  | 0 => [(tableLetterIndex D DL DR (rowPadEnd D DL DR C divides twoPower), false)]
  | j + 1 => (tableLetterIndex D DL DR (rowPad D DL DR C divides twoPower), false) ::
      (tableLetterIndex D DL DR (carryKey D DL DR (rowLetter C divides twoPower)), false) ::
        rowStringWord j

variable {D DL DR C}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The letters of a row string are old letters. -/
theorem rowStringWord_old (j : ℕ) : ∀ a ∈ rowStringWord D DL DR C divides twoPower j, a.1 ∈ E.oldLetters := by
  induction j with
  | zero =>
      intro a ha
      simp only [rowStringWord, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩
  | succ j ih =>
      intro a ha
      simp only [rowStringWord, List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩
      · exact (E.mem_oldLetters _).mpr ⟨_, rfl⟩
      · exact ih a ha

/-- **The row string of degree `j` as one word packet** (Section 14). -/
def rowStringChain : (j : ℕ) → E.WordPacket (rowStringWord D DL DR C divides twoPower j)
  | 0 => E.singleChain (tableLetterIndex D DL DR (rowPadEnd D DL DR C divides twoPower), false)
      (orientedSegment D DL DR C (rowPadEnd D DL DR C divides twoPower) false).packet
      (E.orientedCoord (rowPadEnd D DL DR C divides twoPower) false)
      (E.orientedSegment_spec (rowPadEnd D DL DR C divides twoPower) false).1
      (E.orientedSegment_spec (rowPadEnd D DL DR C divides twoPower) false).2.1
      (E.orientedSegment_spec (rowPadEnd D DL DR C divides twoPower) false).2.2.1
      (E.orientedSegment_spec (rowPadEnd D DL DR C divides twoPower) false).2.2.2
  | j + 1 => E.consChain (rowPad D DL DR C divides twoPower) false
      (E.consChain (carryKey D DL DR (rowLetter C divides twoPower)) false (rowStringChain j))

end EvenTableLetters

end SymPlGH.Record.Direct
