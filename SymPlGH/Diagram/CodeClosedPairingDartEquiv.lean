module

public import SymPlGH.Diagram.CodeClosedPortLookup

/-!
# A code-only signed dart enumeration

The lower-numbered flag of each pairing orbit is given side `false`;
its mate is given side `true`. This side is only a canonical numeric
orientation, not a palette variance. For a closed well-formed shape,
ordered vertex ports and `(wire, side)` pairs are computably
equivalent. A typed decoder can subsequently compare these sides
with the variances read from finite palette signatures.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- The canonical side of a numeric physical flag: `false` at the
lower-numbered member of its pairing orbit. -/
def pairingWireSide (code : ShapeCode)
    (flag : Fin code.flag_count) : Bool :=
  decide ((code.pairing flag).val < flag.val)

/-- The pairing flips the wire side. -/
theorem pairingWireSide_pairing
    (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flag_count) :
    code.pairingWireSide (code.pairing flag) =
      !(code.pairingWireSide flag) := by
  have hinv : code.pairing (code.pairing flag) = flag :=
    hwell.pairing_involutive flag
  have hneq : flag.val ≠ (code.pairing flag).val := by
    intro heq
    exact hwell.pairing_fixedPointFree flag (Fin.ext heq.symm)
  by_cases hlt : flag.val < (code.pairing flag).val
  · have hnot : ¬ (code.pairing flag).val < flag.val := by omega
    simp [pairingWireSide, hinv, hlt, hnot]
  · have hrev : (code.pairing flag).val < flag.val := by omega
    simp [pairingWireSide, hinv, hlt, hrev]

/-- Every canonical listed representative is the lower flag. -/
theorem pairingWireFlag_lt_pairing
    (code : ShapeCode)
    (wire : Fin code.pairingWireList.length) :
    (code.pairingWireFlag wire).val <
      (code.pairing (code.pairingWireFlag wire)).val := by
  have hmem : code.pairingWireFlag wire ∈ code.pairingWireList :=
    List.get_mem _ _
  simp only [pairingWireList, List.mem_filter] at hmem
  exact of_decide_eq_true hmem.2

/-- The wire flag is on side `false`. -/
@[simp] theorem pairingWireSide_wireFlag
    (code : ShapeCode)
    (wire : Fin code.pairingWireList.length) :
    code.pairingWireSide (code.pairingWireFlag wire) = false := by
  simp [pairingWireSide, Nat.not_lt.mpr
    (code.pairingWireFlag_lt_pairing wire).le]

/-- The partner of the wire flag is on side `true`. -/
@[simp] theorem pairingWireSide_pair_wireFlag
    (code : ShapeCode) (hwell : code.WellFormed)
    (wire : Fin code.pairingWireList.length) :
    code.pairingWireSide
      (code.pairing (code.pairingWireFlag wire)) = true := by
  rw [code.pairingWireSide_pairing hwell,
    code.pairingWireSide_wireFlag]
  rfl

/-- A physical flag's canonical numeric wire name and side. -/
def pairingWireDart
    (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flag_count) :
    Fin code.pairingWireList.length × Bool :=
  (code.pairingWireIndex hwell flag, code.pairingWireSide flag)

/-- The pairing involution becomes Boolean side reversal at one
fixed canonical wire name. -/
theorem pairingWireDart_pairing
    (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flag_count) :
    code.pairingWireDart hwell (code.pairing flag) =
      ((code.pairingWireDart hwell flag).1,
        !(code.pairingWireDart hwell flag).2) := by
  simp [pairingWireDart, code.pairingWireIndex_pairing hwell,
    code.pairingWireSide_pairing hwell]

/-- Recover a physical flag from its canonical wire name and side. -/
def pairingWireFlagOfDart
    (code : ShapeCode)
    (dart : Fin code.pairingWireList.length × Bool) :
    Fin code.flag_count :=
  if dart.2 then code.pairing (code.pairingWireFlag dart.1)
  else code.pairingWireFlag dart.1

/-- The code-only flag enumeration and its inverse form an explicit
equivalence, with no quotient or choice. -/
def pairingWireDartEquiv
    (code : ShapeCode) (hwell : code.WellFormed) :
    Fin code.flag_count ≃ Fin code.pairingWireList.length × Bool where
  toFun := code.pairingWireDart hwell
  invFun := code.pairingWireFlagOfDart
  left_inv := by
    intro flag
    rcases code.flag_or_pairing_eq_wireFlag hwell flag with hrep | hrep
    · have hside : code.pairingWireSide flag = false := by
        rw [hrep, code.pairingWireSide_wireFlag]
      simp only [pairingWireDart, pairingWireFlagOfDart,
        hside, Bool.false_eq_true, ↓reduceIte]
      exact hrep.symm
    · have hflag : flag = code.pairing
          (code.pairingWireFlag (code.pairingWireIndex hwell flag)) := by
        have h := congrArg code.pairing hrep
        rwa [hwell.pairing_involutive] at h
      have hside : code.pairingWireSide flag = true := by
        rw [hflag, code.pairingWireSide_pair_wireFlag hwell]
      simp only [pairingWireDart, pairingWireFlagOfDart,
        hside, ↓reduceIte]
      exact hflag.symm
  right_inv := by
    rintro ⟨wire, side⟩
    cases side
    · simp [pairingWireDart, pairingWireFlagOfDart,
        code.pairingWireIndex_flag hwell]
    · simp [pairingWireDart, pairingWireFlagOfDart,
        code.pairingWireIndex_pairing hwell,
        code.pairingWireIndex_flag hwell,
        code.pairingWireSide_pair_wireFlag hwell]

end SymPlGH.Diagram.ShapeCode
