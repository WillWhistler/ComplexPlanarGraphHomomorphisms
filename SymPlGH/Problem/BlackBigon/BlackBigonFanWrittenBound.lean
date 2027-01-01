module

public import SymPlGH.Problem.BlackBigon.BlackBigonFanStorageBound

/-!
# Count the address and path rows written at one fan visit

Both path banks retain their earlier rows. Each new row stores
one old path with one additional address. The word tape adds a
mate and one pair instruction per retained corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev Letter := optionBitEncoding (prodBitEncoding N boolBitEncoding)

private theorem index_size {a room : ℕ} (fits : a ≤ room) : N.size a ≤ room := by
  rw [natBitEncoding_size_eq_natSize]
  exact (natSize_le_self a).trans fits

private theorem FanAddressListWithin.append {room extra width : ℕ} {old added : List ℕ}
    (prior : FanAddressListWithin room old) (newLength : added.length ≤ extra)
    (newValues : ∀ a ∈ added, N.size a ≤ width) (enough : room+extra ≤ width) :
    FanAddressListWithin width (old ++ added) := by
  have oldLength := prior.1
  refine ⟨by rw [List.length_append]; omega,?_⟩
  intro a used
  exact (List.mem_append.mp used).elim (fun existing => (prior.2 a existing).trans (by omega)) (newValues a)

private theorem FanAddressListWithin.getD {room : ℕ} {values : List ℕ} (fits : FanAddressListWithin room values)
    (i : ℕ) :
    N.size (values[i]?.getD 0) ≤ room := by
  cases read : values[i]? with
  | none => exact index_size (Nat.zero_le room)
  | some a => exact fits.2 a (List.mem_of_getElem? read)

private theorem FanPathBankWithin.prepend {room extra width : ℕ} {paths : DecoderStripPaths}
    {keys : List ℕ} {rows : List (List ℕ)} (prior : FanPathBankWithin room paths)
    (keyCount : keys.length ≤ extra) (rowCount : rows.length ≤ extra)
    (names : ∀ a ∈ keys, N.size a ≤ width) (fresh : ∀ row ∈ rows, FanAddressListWithin width row)
    (enough : room+extra ≤ width) :
    FanPathBankWithin width (keys ++ paths.1,rows ++ paths.2) := by
  have oldKeys := prior.1.1
  have oldRows := prior.2.1
  refine ⟨⟨by rw [List.length_append]; omega,?_⟩,by rw [List.length_append]; omega,?_⟩
  · intro a used
    exact (List.mem_append.mp used).elim (names a) (fun old => (prior.1.2 a old).trans (by omega))
  · intro row present
    exact (List.mem_append.mp present).elim (fresh row) (fun old => (prior.2.2 row old).mono (by omega))

private theorem FanAddressListWithin.extend {room width : ℕ} {path : List ℕ} (prior : FanAddressListWithin room path)
    (address : ℕ) (valid : address ≤ width) (enough : room+1 ≤ width) (atEnd : Bool) :
    FanAddressListWithin width (if atEnd then path ++ [address] else address :: path) := by
  have oldLength := prior.1
  cases atEnd
  · refine ⟨by simp only [Bool.false_eq_true,ite_false,List.length_cons]; omega,?_⟩
    intro i member
    simp only [Bool.false_eq_true,ite_false,List.mem_cons] at member
    exact member.elim (fun e => e ▸ index_size valid) (fun old => (prior.2 i old).trans (by omega))
  · apply prior.append (extra := 1) (by simp) _ enough
    intro i member
    exact (List.mem_singleton.mp member).symm ▸ index_size valid

attribute [local irreducible] copyFanOuterStepProgram copyFanStepReadProgram
  blackBigonSeamFanReplayProgram blackBigonOneStripCornerFanProgram blackBigonOneStripDecoderFanProgram
  cornerFanStripReplayProgram decoderFanStripReplayProgram blackBigonFanOuterPathsProgram

private abbrev Clock := FieldedCheckerboardStep × (RootRoster × ℕ)

end SymPlGH.Record
