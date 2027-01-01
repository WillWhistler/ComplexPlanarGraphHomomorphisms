module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurEntry

/-!
# Fixed prime-power Schur entry for a two-generator Gram pivot

When a symmetric two-generator principal block has unit determinant,
the inverse block gives the exact orthogonal remainder. For a fixed
prime power, all eight canonical residues needed by one remainder
entry form a finite lookup table. This module prints that entry with a
standard-TM2 program and proves the two pivot equations used by the
block projection. The row scanner and phase writer are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerPairSchurEntry := natBitEncoding
abbrev PresentedQuadraticPrimePowerPairSchurEntry.Four := ℕ × (ℕ × (ℕ × ℕ))
open PresentedQuadraticPrimePowerPairSchurEntry
abbrev PairKey := Four × Four
abbrev PresentedQuadraticPrimePowerPairSchurEntry.FourEncoding :=
  prodBitEncoding N_presentedQuadraticPrimePowerPairSchurEntry (prodBitEncoding N_presentedQuadraticPrimePowerPairSchurEntry (prodBitEncoding N_presentedQuadraticPrimePowerPairSchurEntry N_presentedQuadraticPrimePowerPairSchurEntry))
abbrev PairKeyEncoding :=
  prodBitEncoding FourEncoding FourEncoding

/-- The fixed table contains all eight-tuples of canonical residues. -/
def primePowerPairSchurEntryKeys (modulus : ℕ) :
    List PairKey :=
  (primePowerSchurEntryKeys modulus).product
    (primePowerSchurEntryKeys modulus)

/-- Every tuple of residues is a pair entry key. -/
theorem mem_primePowerPairSchurEntryKeys
    (modulus b c d u v w z e : ℕ)
    (hb : b < modulus) (hc : c < modulus)
    (hd : d < modulus) (hu : u < modulus)
    (hv : v < modulus) (hw : w < modulus)
    (hz : z < modulus) (he : e < modulus) :
    ((b, (c, (d, u))), (v, (w, (z, e)))) ∈
      primePowerPairSchurEntryKeys modulus := by
  simp [primePowerPairSchurEntryKeys,
    primePowerSchurEntryKeys, List.mem_range,
    hb, hc, hd, hu, hv, hw, hz, he]

/-- Canonical residue of the two-generator Schur update. The pivot
block is `[[b,c],[c,d]]`; `(u,v)` and `(w,z)` are its pairings with
the two surviving generators. Its determinant inverse is used only
when the determinant is a unit. -/
def primePowerPairSchurEntryValue
    (p a : ℕ) (_hp : p.Prime) (_ha : 0 < a)
    (b c d u v w z e : ℕ) : ℕ := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos _hp.pos a)⟩
  let delta : ZMod (p ^ a) :=
    (b : ZMod (p ^ a)) * d - (c : ZMod (p ^ a)) * c
  exact ((e : ZMod (p ^ a)) - delta⁻¹ *
    ((u : ZMod (p ^ a)) *
      ((d : ZMod (p ^ a)) * w - (c : ZMod (p ^ a)) * z) +
     (v : ZMod (p ^ a)) *
      ((b : ZMod (p ^ a)) * z - (c : ZMod (p ^ a)) * w))).val

/-- The pair Schur entry value is below the modulus. -/
theorem primePowerPairSchurEntryValue_lt
    (p a : ℕ) (_hp : p.Prime) (ha : 0 < a)
    (b c d u v w z e : ℕ) :
    primePowerPairSchurEntryValue p a _hp ha
      b c d u v w z e < p ^ a := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos _hp.pos a)⟩
  exact ZMod.val_lt _

/-- Modulo `p ^ a`, the pair Schur entry value is `e - (b d - c²)⁻¹ (u (d w - c z) + v (b z - c
    w))`. -/
theorem primePowerPairSchurEntryValue_cast
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d u v w z e : ℕ) :
    (primePowerPairSchurEntryValue p a hp ha
      b c d u v w z e : ZMod (p ^ a)) =
      (e : ZMod (p ^ a)) -
        ((b : ZMod (p ^ a)) * d -
          (c : ZMod (p ^ a)) * c)⁻¹ *
        ((u : ZMod (p ^ a)) *
          ((d : ZMod (p ^ a)) * w -
            (c : ZMod (p ^ a)) * z) +
         (v : ZMod (p ^ a)) *
          ((b : ZMod (p ^ a)) * z -
            (c : ZMod (p ^ a)) * w)) := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  simp [primePowerPairSchurEntryValue]

/-- The two coordinates of the inverse-block projection solve both
Gram equations whenever the pivot determinant is a unit. -/
theorem primePowerPairSchur_inverse_equations
    (p a : ℕ) (_hp : p.Prime) (_ha : 0 < a)
    (b c d w z : ZMod (p ^ a))
    (hdelta : IsUnit (b * d - c * c)) :
    let x := (b * d - c * c)⁻¹ * (d * w - c * z)
    let y := (b * d - c * c)⁻¹ * (b * z - c * w)
    b * x + c * y = w ∧ c * x + d * y = z := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos _hp.pos a)⟩
  dsimp
  have hcancel :
      (b * d - c * c)⁻¹ * (b * d - c * c) = 1 :=
    ZMod.inv_mul_of_unit _ hdelta
  constructor
  · calc
      b * ((b * d - c * c)⁻¹ * (d * w - c * z)) +
          c * ((b * d - c * c)⁻¹ * (b * z - c * w)) =
        (b * d - c * c)⁻¹ * (b * d - c * c) * w := by ring
      _ = w := by rw [hcancel, one_mul]
  · calc
      c * ((b * d - c * c)⁻¹ * (d * w - c * z)) +
          d * ((b * d - c * c)⁻¹ * (b * z - c * w)) =
        (b * d - c * c)⁻¹ * (b * d - c * c) * z := by ring
      _ = z := by rw [hcancel, one_mul]

/-- Standard-TM2 finite-table program for one fixed-modulus pair
Schur entry. Its large table is constant for a fixed prime power. -/
noncomputable def primePowerPairSchurEntryProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program PairKey ℕ PairKeyEncoding N_presentedQuadraticPrimePowerPairSchurEntry :=
  fixedFiniteValueTableProgram PairKeyEncoding N_presentedQuadraticPrimePowerPairSchurEntry
    (primePowerPairSchurEntryKeys (p ^ a))
    (fun key => primePowerPairSchurEntryValue p a hp ha
      key.1.1 key.1.2.1 key.1.2.2.1 key.1.2.2.2
      key.2.1 key.2.2.1 key.2.2.2.1 key.2.2.2.2) 0

/-- The pair Schur entry program computes the canonical value. -/
theorem primePowerPairSchurEntryProgram_canonical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d u v w z e : ℕ)
    (hb : b < p ^ a) (hc : c < p ^ a)
    (hd : d < p ^ a) (hu : u < p ^ a)
    (hv : v < p ^ a) (hw : w < p ^ a)
    (hz : z < p ^ a) (he : e < p ^ a) :
    (primePowerPairSchurEntryProgram p a hp ha).run
        ((b, (c, (d, u))), (v, (w, (z, e)))) =
      primePowerPairSchurEntryValue p a hp ha
        b c d u v w z e := by
  exact fixedFiniteValueTableProgram_mem PairKeyEncoding N_presentedQuadraticPrimePowerPairSchurEntry
    (primePowerPairSchurEntryKeys (p ^ a))
    (fun key => primePowerPairSchurEntryValue p a hp ha
      key.1.1 key.1.2.1 key.1.2.2.1 key.1.2.2.2
      key.2.1 key.2.2.1 key.2.2.2.1 key.2.2.2.2) 0
    ((b, (c, (d, u))), (v, (w, (z, e))))
    (mem_primePowerPairSchurEntryKeys (p ^ a)
      b c d u v w z e hb hc hd hu hv hw hz he)

/-- A paid nested row map for pair Schur entries whose eight source
residues have already been printed. -/
noncomputable def primePowerPairSchurEntryRowsProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program (List (List PairKey)) (List (List ℕ))
      (listBitEncoding (listBitEncoding PairKeyEncoding))
      (listBitEncoding (listBitEncoding N_presentedQuadraticPrimePowerPairSchurEntry)) :=
  mapFramedList (mapFramedList
    (primePowerPairSchurEntryProgram p a hp ha))

/-- The pair Schur entry rows program applies the entry program to each entry. -/
@[simp] theorem primePowerPairSchurEntryRowsProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List PairKey)) :
    (primePowerPairSchurEntryRowsProgram p a hp ha).run rows =
      rows.map fun row => row.map
        (primePowerPairSchurEntryProgram p a hp ha).run := by
  simp [primePowerPairSchurEntryRowsProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
