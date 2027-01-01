module

public import SymPlGH.Core.Finite.FinitePrimaryNoUnitExponentDrop
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticPivot
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerGramSourceSymmetry
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerUnitEntrySelector
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid descent of a no-unit prime-power Gram word

When all canonical `p^a` residues are nonunits, each is divisible
by `p`. A fixed natural-division TM2 divides every framed cell and
the new root is `root^p`. The numeric square and symmetry invariants
survive, and every root-power polarization value stays exact.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerLevelDrop := natBitEncoding
abbrev PresentedQuadraticPrimePowerLevelDrop.NL := listBitEncoding N_presentedQuadraticPrimePowerLevelDrop
open PresentedQuadraticPrimePowerLevelDrop
abbrev PresentedQuadraticPrimePowerLevelDrop.NLL := listBitEncoding NL

/-- Exact binary quotient by a fixed prime, with the divisor built
into the machine. -/
noncomputable def fixedPrimeQuotientProgram (p : ℕ) :
    Program ℕ ℕ N_presentedQuadraticPrimePowerLevelDrop N_presentedQuadraticPrimePowerLevelDrop := by
  let input : Program ℕ ℕ N_presentedQuadraticPrimePowerLevelDrop N_presentedQuadraticPrimePowerLevelDrop := Program.identity N_presentedQuadraticPrimePowerLevelDrop
  let divisor : Program ℕ ℕ N_presentedQuadraticPrimePowerLevelDrop N_presentedQuadraticPrimePowerLevelDrop := constant N_presentedQuadraticPrimePowerLevelDrop N_presentedQuadraticPrimePowerLevelDrop p
  exact (projectFirst N_presentedQuadraticPrimePowerLevelDrop N_presentedQuadraticPrimePowerLevelDrop).comp
    (naturalDivMod.comp (input.fanout divisor))

/-- The quotient program divides by `p`. -/
@[simp] theorem fixedPrimeQuotientProgram_run
    (p value : ℕ) :
    (fixedPrimeQuotientProgram p).run value =
      value / p := by
  simp [fixedPrimeQuotientProgram]

/-- Divide every cell of a complete framed numeric Gram by the
fixed prime. Both list dimensions remain physically present. -/
noncomputable def primePowerGramLevelDropProgram (p : ℕ) :
    Program (List (List ℕ)) (List (List ℕ))
      NLL NLL :=
  mapFramedList
    (mapFramedList (fixedPrimeQuotientProgram p))

/-- The level drop program divides every Gram entry by `p`. -/
@[simp] theorem primePowerGramLevelDropProgram_run
    (p : ℕ) (rows : List (List ℕ)) :
    (primePowerGramLevelDropProgram p).run rows =
      rows.map fun row => row.map fun entry => entry / p := by
  simp [primePowerGramLevelDropProgram]

/-- If the paid minimum-valuation selector returns a nonunit cell,
every actual source cell is a nonunit. A unit anywhere would force
the selector to return a unit by its checked soundness theorem. -/
theorem primePowerRawGramSelectProgram_noUnit_of_selected
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (hselected : ¬ IsUnit
      (((primePowerRawGramSelectProgram p a).run
        rows).2.2.2 : ZMod (p ^ a))) :
    ∀ row ∈ rows, ∀ entry ∈ row,
      ¬ IsUnit (entry : ZMod (p ^ a)) := by
  intro row hrow entry hentry hunit
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hentry
  obtain ⟨first, hfirst, second, hsecond,
      hposition, hchosen⟩ :=
    primePowerRawGramSelectProgram_unitPivot_of_entry
      p a width hp ha rows hrows i j hi hj hunit
  have hvalue := congrArg
    (fun selected : ℕ × (ℕ × ℕ) => selected.2.2)
    hposition
  apply hselected
  rw [hvalue]
  exact hchosen

/-- The total read of a divided Gram is the quotient of the old
total read, including out-of-range zero defaults. -/
theorem primePowerGramLevelDrop_read
    (p : ℕ) (rows : List (List ℕ))
    (i j : ℕ) :
    primePowerGramRead
      ((primePowerGramLevelDropProgram p).run rows)
      i j = primePowerGramRead rows i j / p := by
  simp only [primePowerGramRead,
    primePowerGramLevelDropProgram_run,
    List.getElem?_map]
  cases hrow : rows[i]? with
  | none => simp
  | some row =>
      simp only [Option.map_some,
        Option.getD_some]
      cases hentry : row[j]? <;> simp [hentry]

/-- The paid quotient preserves square width and makes the numeric
entries canonical for the smaller modulus. -/
theorem primePowerGramLevelDrop_square
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (hnoUnit : ∀ row ∈ rows, ∀ entry ∈ row,
      ¬ IsUnit (entry : ZMod (p ^ a))) :
    PrimePowerSquareGramWord
      (p ^ (a - 1)) width
      ((primePowerGramLevelDropProgram p).run rows) := by
  rw [primePowerGramLevelDropProgram_run]
  constructor
  · simpa using hrows.1
  · intro newRow hnewRow
    obtain ⟨row, hrow, rfl⟩ :=
      List.mem_map.mp hnewRow
    constructor
    · simpa using (hrows.2 row hrow).1
    · intro quotient hquotient
      obtain ⟨entry, hentry, rfl⟩ :=
        List.mem_map.mp hquotient
      have hdiv := nonunit_primePower_residue_dvd
        p a entry hp ha (hnoUnit row hrow entry hentry)
      have hbound := (hrows.2 row hrow).2 entry hentry
      apply (Nat.div_lt_iff_lt_mul hp.pos).2
      rw [← pow_succ, Nat.sub_add_cancel ha]
      exact hbound

/-- Physical symmetry is unchanged by dividing every canonical
entry by the same fixed prime. -/
theorem primePowerGramLevelDrop_symmetric
    (p : ℕ) (rows : List (List ℕ))
    (hsymm : PrimePowerSymmetricGramWord rows) :
    PrimePowerSymmetricGramWord
      ((primePowerGramLevelDropProgram p).run rows) := by
  intro i j
  change primePowerGramRead
      ((primePowerGramLevelDropProgram p).run rows) i j =
    primePowerGramRead
      ((primePowerGramLevelDropProgram p).run rows) j i
  rw [primePowerGramLevelDrop_read,
    primePowerGramLevelDrop_read]
  exact congrArg (fun x => x / p) (hsymm i j)

/-- Every total Gram read, including malformed out-of-range reads,
is divisible by `p` when every physical cell is a nonunit. -/
theorem primePowerGramRead_dvd_of_noUnit
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hnoUnit : ∀ row ∈ rows, ∀ entry ∈ row,
      ¬ IsUnit (entry : ZMod (p ^ a)))
    (i j : ℕ) :
    p ∣ primePowerGramRead rows i j := by
  by_cases hi : i < rows.length
  · by_cases hj : j < rows[i].length
    · have hentry : p ∣ rows[i][j] :=
        nonunit_primePower_residue_dvd
          p a rows[i][j] hp ha
          (hnoUnit rows[i] (List.getElem_mem hi)
            rows[i][j] (List.getElem_mem hj))
      simpa [primePowerGramRead,
        List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj]
        using hentry
    · have hnone : rows[i][j]? = none :=
        List.getElem?_eq_none (Nat.le_of_not_gt hj)
      simp [primePowerGramRead,
        List.getElem?_eq_getElem hi, hnone]
  · have hnone : rows[i]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_gt hi)
    simp [primePowerGramRead, hnone]

/-- The level-drop program preserves every total root-power Gram
value, so the semantic polarization row applies again
without reparsing the source field table. -/
theorem primePowerGramLevelDrop_total_rootPower
    {C : Type*} [Monoid C]
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : C) (rows : List (List ℕ))
    (hnoUnit : ∀ row ∈ rows, ∀ entry ∈ row,
      ¬ IsUnit (entry : ZMod (p ^ a)))
    (i j : ℕ) :
    (root ^ p) ^
      primePowerGramRead
        ((primePowerGramLevelDropProgram p).run rows)
        i j =
      root ^ primePowerGramRead rows i j := by
  rw [primePowerGramLevelDrop_read]
  exact primePower_rootPower_divide p _ root
    (primePowerGramRead_dvd_of_noUnit
      p a hp ha rows hnoUnit i j)

/-- A primitive root for the current layer remains primitive after
the fixed-prime exponent descent. This is stronger than the torsion
equation used by the physical Gram writer: the next layer can still
recover unique canonical residues from field polarization values. -/
theorem primePower_rootPower_lower_primitive
    {C : Type*} [CommMonoid C]
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : C) (hroot : IsPrimitiveRoot root (p ^ a)) :
    IsPrimitiveRoot (root ^ p) (p ^ (a - 1)) := by
  have hdiv : p ∣ p ^ a :=
    dvd_pow_self p (Nat.ne_zero_of_lt ha)
  have h := hroot.pow_of_dvd hp.ne_zero hdiv
  convert h using 1
  rw [show a = a - 1 + 1 from
    (Nat.sub_add_cancel ha).symm, pow_succ]
  exact (Nat.mul_div_cancel (p ^ (a - 1)) hp.pos).symm

/-- The paid no-unit branch also lowers the semantic generator
presentation. The next word is surjective onto the same remainder,
with exactly the same ordered generator elements over `ZMod p^(a-1)`.
This is the mixed-order restart interface for another pivot round. -/
theorem primePowerNoUnitSelect_lowerPresentation
    {A C : Type*} [AddCommGroup A] [CommMonoid C]
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (generatorMap :
      (Fin width → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (pairing : A → A → C)
    (hleft : ∀ k : ℕ, ∀ u v,
      pairing (k • u) v = pairing u v ^ k)
    (hdetect : ∀ z : A,
      (∀ i : Fin width,
        pairing z
          (generatorMap
            (groupCopyCyclicUnit (p ^ a) width i)) = 1) →
        z = 0)
    (root : C) (hroot : root ^ (p ^ a) = 1)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (hgram : ∀ i j : Fin width,
      pairing
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) width i))
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) width j)) =
          root ^ primePowerGramRead rows i.val j.val)
    (hselected : ¬ IsUnit
      (((primePowerRawGramSelectProgram p a).run
        rows).2.2.2 : ZMod (p ^ a))) :
    ∃ lowerMap :
        (Fin width → ZMod (p ^ (a - 1))) →+ A,
      Function.Surjective lowerMap ∧
      ∀ i : Fin width,
        lowerMap
          (groupCopyCyclicUnit (p ^ (a - 1)) width i) =
          generatorMap
            (groupCopyCyclicUnit (p ^ a) width i) := by
  have hnoUnit :=
    primePowerRawGramSelectProgram_noUnit_of_selected
      p a width hp ha rows hrows hselected
  have hnoUnitRead (i j : Fin width) :
      ¬ IsUnit
        (primePowerGramRead rows i.val j.val :
          ZMod (p ^ a)) := by
    have hi : i.val < rows.length := by
      rw [hrows.1]
      exact i.isLt
    have hj : j.val < rows[i.val].length := by
      rw [(hrows.2 rows[i.val]
        (List.getElem_mem hi)).1]
      exact j.isLt
    simpa [primePowerGramRead,
      List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj]
      using hnoUnit rows[i.val]
        (List.getElem_mem hi)
        rows[i.val][j.val]
        (List.getElem_mem hj)
  exact noUnitGramEntry_has_lowerPresentation
    p a width hp ha generatorMap hsurj
    pairing hleft hdetect root hroot
    (fun i j => primePowerGramRead rows i.val j.val)
    hgram hnoUnitRead

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
