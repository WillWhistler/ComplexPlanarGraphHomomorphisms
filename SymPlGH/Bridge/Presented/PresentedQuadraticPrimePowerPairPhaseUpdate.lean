module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairSchurRow
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhaseUpdate

/-!
# Two-generator prime-power Schur phase update

The inverse of a unit two-generator Gram block gives two canonical
shift coefficients. The normalized phase of a surviving generator is
computed by two paid cyclic phase updates, retaining both generator
phases and all three pivot polarization values. This formulation is
valid at `p = 2` without selecting a square root of the Gram table.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerPairPhaseUpdate := natBitEncoding
abbrev PresentedQuadraticPrimePowerPairPhaseUpdate.FourEncoding :=
  prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseUpdate (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseUpdate (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseUpdate N_presentedQuadraticPrimePowerPairPhaseUpdate))
open PresentedQuadraticPrimePowerPairPhaseUpdate
abbrev ShiftInput :=
  prodBitEncoding FourEncoding N_presentedQuadraticPrimePowerPairPhaseUpdate
abbrev ShiftOutput := prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseUpdate N_presentedQuadraticPrimePowerPairPhaseUpdate

/-- The two canonical shift coefficients for the orthogonal generator
`v + k • x + l • y` against a unit Gram block `[[b,c],[c,d]]`. -/
def primePowerPairSchurShiftValue
    (p a : ℕ) (_hp : p.Prime) (_ha : 0 < a)
    (b c d u v : ℕ) : ℕ × ℕ := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos _hp.pos a)⟩
  let delta : ZMod (p ^ a) :=
    (b : ZMod (p ^ a)) * d - (c : ZMod (p ^ a)) * c
  exact
    ((-delta⁻¹ *
      ((d : ZMod (p ^ a)) * u -
        (c : ZMod (p ^ a)) * v)).val,
     (-delta⁻¹ *
      ((b : ZMod (p ^ a)) * v -
        (c : ZMod (p ^ a)) * u)).val)

/-- The pair Schur shift value is below the modulus. -/
theorem primePowerPairSchurShiftValue_lt
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d u v : ℕ) :
    (primePowerPairSchurShiftValue p a hp ha
      b c d u v).1 < p ^ a ∧
    (primePowerPairSchurShiftValue p a hp ha
      b c d u v).2 < p ^ a := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

/-- Modulo `p ^ a`, the two pair Schur shift values are `-(bd - c²)⁻¹ (du - cv)` and `-(bd - c²)⁻¹
    (bv - cu)`. -/
theorem primePowerPairSchurShiftValue_cast
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d u v : ℕ) :
    ((primePowerPairSchurShiftValue p a hp ha
      b c d u v).1 : ZMod (p ^ a)) =
        -((b : ZMod (p ^ a)) * d -
          (c : ZMod (p ^ a)) * c)⁻¹ *
          ((d : ZMod (p ^ a)) * u -
            (c : ZMod (p ^ a)) * v) ∧
    ((primePowerPairSchurShiftValue p a hp ha
      b c d u v).2 : ZMod (p ^ a)) =
        -((b : ZMod (p ^ a)) * d -
          (c : ZMod (p ^ a)) * c)⁻¹ *
          ((b : ZMod (p ^ a)) * v -
            (c : ZMod (p ^ a)) * u) := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  simp [primePowerPairSchurShiftValue]

/-- The printed shifts clear both pairings with the selected block. -/
theorem primePowerPairSchurShiftValue_orthogonal
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d u v : ℕ)
    (hdelta : IsUnit
      ((b : ZMod (p ^ a)) * d -
        (c : ZMod (p ^ a)) * c)) :
    let shift := primePowerPairSchurShiftValue
      p a hp ha b c d u v
    (b : ZMod (p ^ a)) * (shift.1 : ZMod (p ^ a)) +
      (c : ZMod (p ^ a)) * (shift.2 : ZMod (p ^ a)) +
        (u : ZMod (p ^ a)) = 0 ∧
    (c : ZMod (p ^ a)) * (shift.1 : ZMod (p ^ a)) +
      (d : ZMod (p ^ a)) * (shift.2 : ZMod (p ^ a)) +
        (v : ZMod (p ^ a)) = 0 := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  obtain ⟨hfirst, hsecond⟩ :=
    primePowerPairSchur_inverse_equations
      p a hp ha (b : ZMod (p ^ a)) c d u v hdelta
  obtain ⟨hcastFirst, hcastSecond⟩ :=
    primePowerPairSchurShiftValue_cast
      p a hp ha b c d u v
  dsimp
  rw [hcastFirst, hcastSecond]
  constructor
  · calc
      (b : ZMod (p ^ a)) *
          (-((b : ZMod (p ^ a)) * d - c * c)⁻¹ *
            (d * u - c * v)) +
          (c : ZMod (p ^ a)) *
            (-((b : ZMod (p ^ a)) * d - c * c)⁻¹ *
              (b * v - c * u)) + u =
        -(b * (((b : ZMod (p ^ a)) * d - c * c)⁻¹ *
          (d * u - c * v)) +
          c * (((b : ZMod (p ^ a)) * d - c * c)⁻¹ *
            (b * v - c * u))) + u := by ring
      _ = 0 := by rw [hfirst]; ring
  · calc
      (c : ZMod (p ^ a)) *
          (-((b : ZMod (p ^ a)) * d - c * c)⁻¹ *
            (d * u - c * v)) +
          (d : ZMod (p ^ a)) *
            (-((b : ZMod (p ^ a)) * d - c * c)⁻¹ *
              (b * v - c * u)) + v =
        -(c * (((b : ZMod (p ^ a)) * d - c * c)⁻¹ *
          (d * u - c * v)) +
          d * (((b : ZMod (p ^ a)) * d - c * c)⁻¹ *
            (b * v - c * u))) + v := by ring
      _ = 0 := by rw [hsecond]; ring

/-- Five printed Gram residues form the fixed lookup key. -/
def primePowerPairSchurShiftKeys
    (modulus : ℕ) :
    List ((ℕ × (ℕ × (ℕ × ℕ))) × ℕ) :=
  (primePowerSchurEntryKeys modulus).product
    (List.range modulus)

/-- Every tuple of residues is a pair shift key. -/
theorem mem_primePowerPairSchurShiftKeys
    (modulus b c d u v : ℕ)
    (hb : b < modulus) (hc : c < modulus)
    (hd : d < modulus) (hu : u < modulus)
    (hv : v < modulus) :
    ((b, (c, (d, u))), v) ∈
      primePowerPairSchurShiftKeys modulus := by
  simp [primePowerPairSchurShiftKeys,
    primePowerSchurEntryKeys, List.mem_range,
    hb, hc, hd, hu, hv]

/-- Standard-TM2 table for both canonical shift coefficients. -/
noncomputable def primePowerPairSchurShiftProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ((ℕ × (ℕ × (ℕ × ℕ))) × ℕ)
      (ℕ × ℕ) ShiftInput ShiftOutput :=
  fixedFiniteValueTableProgram ShiftInput ShiftOutput
    (primePowerPairSchurShiftKeys (p ^ a))
    (fun key => primePowerPairSchurShiftValue p a hp ha
      key.1.1 key.1.2.1 key.1.2.2.1
      key.1.2.2.2 key.2) (0, 0)

/-- The pair Schur shift program computes the canonical value. -/
theorem primePowerPairSchurShiftProgram_canonical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d u v : ℕ)
    (hb : b < p ^ a) (hc : c < p ^ a)
    (hd : d < p ^ a) (hu : u < p ^ a)
    (hv : v < p ^ a) :
    (primePowerPairSchurShiftProgram p a hp ha).run
        ((b, (c, (d, u))), v) =
      primePowerPairSchurShiftValue
        p a hp ha b c d u v := by
  exact fixedFiniteValueTableProgram_mem
    ShiftInput ShiftOutput
    (primePowerPairSchurShiftKeys (p ^ a))
    (fun key => primePowerPairSchurShiftValue p a hp ha
      key.1.1 key.1.2.1 key.1.2.2.1
      key.1.2.2.2 key.2) (0, 0)
    ((b, (c, (d, u))), v)
    (mem_primePowerPairSchurShiftKeys
      (p ^ a) b c d u v hb hc hd hu hv)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
