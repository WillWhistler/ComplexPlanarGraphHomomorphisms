module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOuterFold
public import Mathlib.Tactic.Linarith

/-!
# Bound the literal state of a measured fan fold

The bound accounts for the word rows, register indices, and both
path banks, including shadowed path versions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_blackBigonFanStorageBound := natBitEncoding
abbrev BlackBigonFanStorageBound.Names := listBitEncoding N_blackBigonFanStorageBound
open BlackBigonFanStorageBound
private abbrev Rows := listBitEncoding Names
abbrev BlackBigonFanStorageBound.Clock := prodBitEncoding fieldedCheckerboardStepBits (prodBitEncoding rootRosterBits N_blackBigonFanStorageBound)
private abbrev Carry := prodBitEncoding (prodBitEncoding addressedWordBits Names) (prodBitEncoding decoderStripPathsBits Names)
private abbrev OptionalCarry := optionBitEncoding Carry
private abbrev Thread := prodBitEncoding Clock OptionalCarry
private abbrev State := prodBitEncoding Thread decoderStripPathsBits

/-- A list of addresses has bounded length and bounded entries. -/
def FanAddressListWithin (room : ℕ) (values : List ℕ) : Prop :=
  values.length ≤ room ∧ ∀ a ∈ values, N_blackBigonFanStorageBound.size a ≤ room

/-- A path bank retains all earlier rows beneath the newest ones. -/
def FanPathBankWithin (room : ℕ) (paths : DecoderStripPaths) : Prop :=
  FanAddressListWithin room paths.1 ∧ paths.2.length ≤ room ∧
    ∀ path ∈ paths.2, FanAddressListWithin room path

/-- Word constructors and numeric references are measured independently
of the length of the expanded words. -/
def FanCarryWithin (room : ℕ) (carry : BlackBigonStackFanCarry) : Prop :=
  carry.1.1.length ≤ room ∧
    (∀ row ∈ carry.1.1, addressedWordRowBits.size row ≤ 3*room+12) ∧
    FanAddressListWithin room carry.1.2 ∧ FanPathBankWithin room carry.2.1 ∧ FanAddressListWithin room carry.2.2

/-- The option may be empty on a rejected input. The clock and the
outer path bank still occupy space in that case. -/
def FanStateWithin (room : ℕ) (state : BlackBigonStackFanOuterState) : Prop :=
  Clock.size state.1.1 ≤ room ∧ FanPathBankWithin room state.2 ∧
    ∀ carry, state.1.2 = some carry → FanCarryWithin room carry

namespace FanAddressListWithin

/-- A storage bound on an address list is monotone in the room. -/
theorem mono {room next : ℕ} {values : List ℕ} (fit : FanAddressListWithin room values) (grows : room ≤ next) :
    FanAddressListWithin next values := ⟨fit.1.trans grows,fun a member => (fit.2 a member).trans grows⟩

/-- A list of numbers whose encoded size is at most `room` is an address list within the room. -/
theorem from_bits (values : List ℕ) (room : ℕ) (fits : Names.size values ≤ room) : FanAddressListWithin room values :=
  ⟨(length_le_listBitEncodingSize N_blackBigonFanStorageBound _).trans fits,
    fun a member => (bitEncoding_size_le_listBitEncoding_size_of_mem N_blackBigonFanStorageBound _ a member).trans fits⟩

/-- An address list within the room has encoded size at most `2 (room (room + 1) + 1)`. -/
theorem size_le {room : ℕ} {values : List ℕ} (fit : FanAddressListWithin room values) :
    Names.size values ≤ 2*(room*(room+1)+1) :=
  (listBitEncoding_size_le N_blackBigonFanStorageBound values room fit.2).trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ fit.1) 1))

end FanAddressListWithin

namespace FanPathBankWithin

/-- A storage bound on a path bank is monotone in the room. -/
theorem mono {room next : ℕ} {paths : DecoderStripPaths} (fit : FanPathBankWithin room paths) (grows : room ≤ next) :
    FanPathBankWithin next paths := ⟨fit.1.mono grows,fit.2.1.trans grows,fun a member => (fit.2.2 a member).mono grows⟩

/-- Decoder strip paths whose encoded size is at most `room` form a path bank within the room. -/
theorem from_bits (paths : DecoderStripPaths) (room : ℕ) (fits : decoderStripPathsBits.size paths ≤ room) :
    FanPathBankWithin room paths := by
  change (prodBitEncoding Names Rows).size paths ≤ room at fits
  rw [prodBitEncoding_size] at fits
  have keys : Names.size paths.1 ≤ room := by omega
  have rows : Rows.size paths.2 ≤ room := by omega
  exact ⟨FanAddressListWithin.from_bits _ _ keys,(length_le_listBitEncodingSize Names _).trans rows,
    fun path present => FanAddressListWithin.from_bits _ _
      ((bitEncoding_size_le_listBitEncoding_size_of_mem Names _ path present).trans rows)⟩

/-- A path bank within the room has encoded size at most `4 (room (room + 1) + 1) + 1 + 2 (room (2
    (room (room + 1) + 1) + 1) + 1)`. -/
theorem size_le {room : ℕ} {paths : DecoderStripPaths} (fit : FanPathBankWithin room paths) :
    decoderStripPathsBits.size paths ≤ 4*(room*(room+1)+1)+1 + 2*(room*(2*(room*(room+1)+1)+1)+1) := by
  have keys := fit.1.size_le
  have rows := listBitEncoding_size_le Names paths.2 _ (fun row written => (fit.2.2 row written).size_le)
  have all : Rows.size paths.2 ≤ 2*(room*(2*(room*(room+1)+1)+1)+1) :=
    rows.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ fit.2.1) 1))
  change (prodBitEncoding Names Rows).size paths ≤ _
  rw [prodBitEncoding_size]
  omega

end FanPathBankWithin

namespace FanStateWithin

/-- A fan outer state whose encoded size is at most `room` is a fan state within the room. -/
theorem from_bits (state : BlackBigonStackFanOuterState) (room : ℕ) (fits : blackBigonStackFanOuterStateBits.size state ≤ room) :
    FanStateWithin room state := by
  change State.size state ≤ room at fits
  rw [prodBitEncoding_size,prodBitEncoding_size Clock OptionalCarry] at fits
  refine ⟨by omega,FanPathBankWithin.from_bits _ _ (by omega),?_⟩
  intro carry printed
  rw [printed,optionBitEncoding_size_some] at fits
  rw [prodBitEncoding_size _ _ carry,prodBitEncoding_size addressedWordBits Names,
    prodBitEncoding_size decoderStripPathsBits Names] at fits
  have wordBits : addressedWordBits.size carry.1.1 ≤ room := by omega
  have withinWords := length_le_listBitEncodingSize addressedWordRowBits carry.1.1
  refine ⟨withinWords.trans wordBits,?_,FanAddressListWithin.from_bits _ _ (by omega),
    FanPathBankWithin.from_bits _ _ (by omega),FanAddressListWithin.from_bits _ _ (by omega)⟩
  intro row member
  have encoded : addressedWordRowBits.size row ≤ room :=
    (bitEncoding_size_le_listBitEncoding_size_of_mem addressedWordRowBits _ row member).trans wordBits
  omega

/-- A fan state within the room has encoded size at most `256 (room + 1)³`. -/
theorem size_le {room : ℕ} {state : BlackBigonStackFanOuterState} (fit : FanStateWithin room state) :
    blackBigonStackFanOuterStateBits.size state ≤ 256*(room+1)^3 := by
  obtain ⟨clock,outer,inside⟩ := fit
  have old := outer.size_le
  change State.size state ≤ _
  rw [prodBitEncoding_size,prodBitEncoding_size Clock OptionalCarry]
  cases read : state.1.2 with
  | none =>
    simp only [optionBitEncoding_size_none]
    nlinarith [Nat.zero_le (room^2), Nat.zero_le (room^3)]
  | some carry =>
    obtain ⟨width,table,corners,decoder,registry⟩ := inside carry read
    have words : addressedWordBits.size carry.1.1 ≤ 2*(room*(3*room+13)+1) :=
      (listBitEncoding_size_le addressedWordRowBits carry.1.1 (3*room+12) table).trans
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right (3*room+13) width) 1))
    have cornerBits := corners.size_le
    have decoderBits := decoder.size_le
    have registryBits := registry.size_le
    rw [optionBitEncoding_size_some,prodBitEncoding_size _ _ carry,prodBitEncoding_size addressedWordBits Names,
      prodBitEncoding_size decoderStripPathsBits Names]
    nlinarith [Nat.zero_le (room^2), Nat.zero_le (room^3)]

end FanStateWithin

end SymPlGH.Record
