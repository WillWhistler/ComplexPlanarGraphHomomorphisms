module

public import SymPlGH.Bridge.Challenge.ChallengeClosedRawFormula
public import SymPlGH.Complexity.TM2.NatShift
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# A concrete machine for the closed diagram's edge pairing

Flags `2i` and `2i+1` are paired. Their canonical natural-number encodings
are little-endian, so the pairing changes only the first bit. The empty
encoding of zero and the single-bit encoding of one need separate cases.
-/

@[expose] public section

namespace SymPlGH.Bridge.ClosedPartnerTM

open Turing
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2Run

/-- Exact transformation of a canonical binary word. -/
def partnerWord : List Bool → List Bool
  | [] => [true]
  | false :: tail => true :: tail
  | true :: [] => []
  | true :: head :: tail => false :: head :: tail

/-- The word transformation encodes the numeric flag-pairing formula. -/
theorem encodeNat_partnerIndex (n : ℕ) :
    Computability.encodeNat (closedPartnerIndex n) =
      partnerWord (Computability.encodeNat n) := by
  by_cases heven : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    have hpartner : closedPartnerIndex n = 2 * (n / 2) + 1 := by
      simp [closedPartnerIndex, heven]
      omega
    calc
      Computability.encodeNat (closedPartnerIndex n) =
          true :: Computability.encodeNat (n / 2) := by
        rw [hpartner, TM2NatShift.encodeNat_double_add_one]
      _ = partnerWord (Computability.encodeNat (2 * (n / 2))) := by
        rw [TM2NatShift.encodeNat_double]
        by_cases hzero : n / 2 = 0
        · have henc0 : Computability.encodeNat 0 = [] := rfl
          simp [hzero, partnerWord, henc0]
        · simp [hzero, partnerWord]
      _ = partnerWord (Computability.encodeNat n) := by rw [← hn]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hpartner : closedPartnerIndex n = 2 * (n / 2) := by
      simp [closedPartnerIndex, heven]
      omega
    calc
      Computability.encodeNat (closedPartnerIndex n) =
          Computability.encodeNat (2 * (n / 2)) := by rw [hpartner]
      _ = partnerWord (true :: Computability.encodeNat (n / 2)) := by
        rw [TM2NatShift.encodeNat_double]
        by_cases hzero : n / 2 = 0
        · have henc0 : Computability.encodeNat 0 = [] := rfl
          simp [hzero, partnerWord, henc0]
        · have hword : Computability.encodeNat (n / 2) ≠ [] := by
            exact (TM2NatShift.encodeNat_eq_nil_iff (n / 2)).not.mpr hzero
          cases hbits : Computability.encodeNat (n / 2) with
          | nil => exact (hword hbits).elim
          | cons head tail => simp only [partnerWord, ite_eq_right hzero]
      _ = partnerWord (Computability.encodeNat n) := by
        have hcode : Computability.encodeNat n =
            true :: Computability.encodeNat (n / 2) :=
          (congrArg Computability.encodeNat hn).trans
            (TM2NatShift.encodeNat_double_add_one (n / 2))
        rw [hcode]

/-- One-stack machine: remove the first bit, inspect whether another bit
remains, then replace the first bit or handle the canonical empty word. -/
abbrev machine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ :=
    .pop () (fun _ first => first)
      (.branch Option.isSome
        (.branch (fun first => first.getD false)
          (.peek () (fun _ next => next)
            (.branch Option.isSome
              (.push () (fun _ => false)
                (.load (fun _ => none) .halt))
              (.load (fun _ => none) .halt)))
          (.push () (fun _ => true)
            (.load (fun _ => none) .halt)))
        (.push () (fun _ => true)
          (.load (fun _ => none) .halt)))

/-- From the initial configuration on `word`, the closed partner machine halts after one step with
    the partner word. -/
theorem machine_step (word : List Bool) :
    machine.step (Turing.initList machine word) =
      some (Turing.haltList machine (partnerWord word)) := by
  cases word with
  | nil => rfl
  | cons bit tail =>
      cases bit with
      | false => rfl
      | true =>
          cases tail with
          | nil => rfl
          | cons head rest => rfl

/-- The timed run of the pairing machine on a word. -/
def evalsInTime (word : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine word)
      (some (Turing.haltList machine (partnerWord word))) 1 :=
  evalsToInTimeOne machine.step (machine_step word)

/-- A one-step standard TM2 witness for the numeric pairing operation. -/
noncomputable def polytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode natBitEncoding.encode
      closedPartnerIndex where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun n := by
    unfold Turing.TM2OutputsInTime
    simpa [natBitEncoding_encode, encodeNat_partnerIndex] using
      evalsInTime (Computability.encodeNat n)

/-- The edge pairing of the closed shape, pairing flags `2i` and `2i + 1`, is polynomial-time
    computable. -/
theorem polytime :
    PolytimeComputable natBitEncoding natBitEncoding
      closedPartnerIndex :=
  ⟨polytimeWitness⟩

/-- The partner word is at most one letter longer. -/
theorem partnerWord_length_le (word : List Bool) :
    (partnerWord word).length ≤ word.length + 1 := by
  cases word with
  | nil => simp [partnerWord]
  | cons bit tail =>
      cases bit with
      | false => simp [partnerWord]
      | true =>
          cases tail with
          | nil => simp [partnerWord]
          | cons head rest => simp [partnerWord]

/-- The closed partner index has polynomial output size. -/
theorem polynomialOutputSize :
    PolynomialOutputSize natBitEncoding natBitEncoding
      closedPartnerIndex := by
  refine ⟨1, 1, ?_⟩
  intro n
  change (Computability.encodeNat (closedPartnerIndex n)).length ≤
    1 * ((Computability.encodeNat n).length + 1) ^ 1
  simp only [one_mul, pow_one, encodeNat_partnerIndex]
  exact partnerWord_length_le (Computability.encodeNat n)

/-- The flag-pairing primitive at the structured program interface. -/
noncomputable def program :
    Structured.Program ℕ ℕ natBitEncoding natBitEncoding where
  run := closedPartnerIndex
  outputSize := polynomialOutputSize
  polytime := polytime

end SymPlGH.Bridge.ClosedPartnerTM
