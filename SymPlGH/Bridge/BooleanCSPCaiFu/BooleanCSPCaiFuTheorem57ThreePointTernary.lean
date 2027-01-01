module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourMatchgateDeterminant
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualTriggeredSignCap
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualPin
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTwoCopyPhysical
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps

/-!
# A non-fourth-root diagonal from a three-point even ternary

The missing nonvacuum word has one zero. Rotation makes that port the
exposed port in the two-copy contraction. Its crossed inner pairs then
give coefficients one and two.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

private def rotateThree (steps : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => false) :=
  (source.rotateN steps).relabelColour (caiFuAllNegative_rotateWord steps 3)

private theorem rotateThree_value (steps : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false)) (word : Fin 3 → Fin 2) :
    (rotateThree steps source).sourceValue word = source.sourceValue (rotateAssignmentN steps word) := by
  rw [rotateThree, PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]

private theorem ternaryThreePoint_aligned
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (scale u v : K)
    (vacuum : source.sourceValue ![0,0,0] = scale)
    (missing :
      (source.sourceValue ![0,1,1] = 0 ∧ source.sourceValue ![1,0,1] = u ∧ source.sourceValue ![1,1,0] = v) ∨
      (source.sourceValue ![0,1,1] = v ∧ source.sourceValue ![1,0,1] = 0 ∧ source.sourceValue ![1,1,0] = u) ∨
      (source.sourceValue ![0,1,1] = u ∧ source.sourceValue ![1,0,1] = v ∧ source.sourceValue ![1,1,0] = 0)) :
    ∃ row : PaletteFormalBoundary palette (fun _ : Fin 3 => false),
      row.sourceValue ![0,0,0] = scale ∧ row.sourceValue ![0,1,1] = 0 ∧
      row.sourceValue ![1,0,1] = u ∧ row.sourceValue ![1,1,0] = v ∧
      ∀ word, booleanHammingWeight word % 2 = 1 → row.sourceValue word = 0 := by
  rcases missing with first | second | third
  · exact ⟨source, vacuum, first.1, first.2.1, first.2.2, even⟩
  · refine ⟨rotateThree 2 source, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rotateThree_value, show rotateAssignmentN 2 (![0,0,0] : Fin 3 → Fin 2) = ![0,0,0] by decide]
      exact vacuum
    · rw [rotateThree_value, show rotateAssignmentN 2 (![0,1,1] : Fin 3 → Fin 2) = ![1,0,1] by decide]
      exact second.2.1
    · rw [rotateThree_value, show rotateAssignmentN 2 (![1,0,1] : Fin 3 → Fin 2) = ![1,1,0] by decide]
      exact second.2.2
    · rw [rotateThree_value, show rotateAssignmentN 2 (![1,1,0] : Fin 3 → Fin 2) = ![0,1,1] by decide]
      exact second.1
    · intro word odd
      rw [rotateThree_value]
      exact even _ (by rwa [booleanHammingWeight_rotateAssignmentN])
  · refine ⟨rotateThree 1 source, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rotateThree_value, show rotateAssignmentN 1 (![0,0,0] : Fin 3 → Fin 2) = ![0,0,0] by decide]
      exact vacuum
    · rw [rotateThree_value, show rotateAssignmentN 1 (![0,1,1] : Fin 3 → Fin 2) = ![1,1,0] by decide]
      exact third.2.2
    · rw [rotateThree_value, show rotateAssignmentN 1 (![1,0,1] : Fin 3 → Fin 2) = ![0,1,1] by decide]
      exact third.1
    · rw [rotateThree_value, show rotateAssignmentN 1 (![1,1,0] : Fin 3 → Fin 2) = ![1,0,1] by decide]
      exact third.2.1
    · intro word odd
      rw [rotateThree_value]
      exact even _ (by rwa [booleanHammingWeight_rotateAssignmentN])


/-- The two-copy diagonal for an aligned three-point table with
vacuum `s` and other supported entries `u,v` is `[s²,0,2uv]`. -/
theorem caiFuAlignedThreePointEvenTernary_diagonal_entries
    (row : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (scale u v : K)
    (v000 : row.sourceValue ![0,0,0] = scale)
    (v011 : row.sourceValue ![0,1,1] = 0)
    (v101 : row.sourceValue ![1,0,1] = u)
    (v110 : row.sourceValue ![1,1,0] = v)
    (rowEven : ∀ word, booleanHammingWeight word % 2 = 1 → row.sourceValue word = 0)
    (x y : Fin 2) :
    (caiFuTwoCopyPhysical palette row row wire wire).sourceValue ![x,y] =
      if x = y then if x = 0 then scale ^ 2 else 2 * u * v else 0 := by
  rw [caiFuTwoCopyPhysical_copyValue palette row row wire wire wireValue wireValue]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_two, v000, v011, v101, v110, pow_two,
      rowEven ![0,0,1] (by decide), rowEven ![0,1,0] (by decide),
      rowEven ![1,0,0] (by decide), rowEven ![1,1,1] (by decide)]
  ring

/-- With the missing word at `011`, a scaled three-point table
gives the actual two-copy diagonal `[s²,0,2s²]`. -/
theorem caiFuAlignedThreePointEvenTernary_diagonal
    (row : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (scale : K)
    (v000 : row.sourceValue ![0,0,0] = scale)
    (v011 : row.sourceValue ![0,1,1] = 0)
    (v101 : row.sourceValue ![1,0,1] = scale)
    (v110 : row.sourceValue ![1,1,0] = scale)
    (rowEven : ∀ word, booleanHammingWeight word % 2 = 1 → row.sourceValue word = 0)
    (x y : Fin 2) :
    (caiFuTwoCopyPhysical palette row row wire wire).sourceValue ![x,y] =
      if x = y then if x = 0 then scale ^ 2 else 2 * scale ^ 2 else 0 := by
  rw [caiFuAlignedThreePointEvenTernary_diagonal_entries row wire wireValue
    scale scale scale v000 v011 v101 v110 rowEven]
  ring_nf


/-- Rotate the missing word to the first even slice and read the
exact scaled diagonal with two copies and a unit left equality. -/
theorem caiFuThreePointEvenTernary_exists_scaledDiagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (scale u v : K)
    (vacuum : source.sourceValue ![0,0,0] = scale)
    (missing :
      (source.sourceValue ![0,1,1] = 0 ∧ source.sourceValue ![1,0,1] = u ∧ source.sourceValue ![1,1,0] = v) ∨
      (source.sourceValue ![0,1,1] = v ∧ source.sourceValue ![1,0,1] = 0 ∧ source.sourceValue ![1,1,0] = u) ∨
      (source.sourceValue ![0,1,1] = u ∧ source.sourceValue ![1,0,1] = v ∧ source.sourceValue ![1,1,0] = 0)) :
    ∃ cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, cap.sourceValue ![x,y] = if x = y then if x = 0 then scale ^ 2 else 2 * u * v else 0 := by
  obtain ⟨row, v000, v011, v101, v110, rowEven⟩ :=
    ternaryThreePoint_aligned source even scale u v vacuum missing
  exact ⟨caiFuTwoCopyPhysical palette row row wire wire,
    caiFuAlignedThreePointEvenTernary_diagonal_entries row wire wireValue scale u v
      v000 v011 v101 v110 rowEven⟩

/-- Any even ternary with three unit support entries including the
vacuum realizes the literal right diagonal `[1,0,2]` using only
two copies and the actual left equality wire. -/
theorem caiFuThreePointEvenTernary_exists_diagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (vacuum : source.sourceValue ![0,0,0] = 1)
    (missing :
      (source.sourceValue ![0,1,1] = 0 ∧ source.sourceValue ![1,0,1] = 1 ∧ source.sourceValue ![1,1,0] = 1) ∨
      (source.sourceValue ![0,1,1] = 1 ∧ source.sourceValue ![1,0,1] = 0 ∧ source.sourceValue ![1,1,0] = 1) ∨
      (source.sourceValue ![0,1,1] = 1 ∧ source.sourceValue ![1,0,1] = 1 ∧ source.sourceValue ![1,1,0] = 0)) :
    ∃ cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, cap.sourceValue ![x,y] = if x = y then if x = 0 then 1 else 2 else 0 := by
  obtain ⟨cap, read⟩ := caiFuThreePointEvenTernary_exists_scaledDiagonal source wire wireValue
    even 1 1 1 vacuum missing
  exact ⟨cap, fun x y => by simpa using read x y⟩

private theorem different_boolean_coefficients (a b : K)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (different : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  rcases ha with h | h <;> rcases hb with k | k <;> simp_all

private theorem diagonal_of_mixed_unitOuter
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : CaiFuZeroPinResource palette)
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (booleanPairs : ∀ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 →
      source.sourceValue word = 0 ∨ source.sourceValue word = 1)
    (choice :
      (source.sourceValue ![0,0,1,1] = 1 ∧
        (source.sourceValue ![0,1,1,0] ≠ source.sourceValue ![0,1,0,1] ∨
          source.sourceValue ![1,0,1,0] ≠ source.sourceValue ![1,0,0,1])) ∨
      (source.sourceValue ![1,1,0,0] = 1 ∧
        (source.sourceValue ![0,1,0,1] ≠ source.sourceValue ![1,0,0,1] ∨
          source.sourceValue ![0,1,1,0] ≠ source.sourceValue ![1,0,1,0]))) :
    ∃ cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, cap.sourceValue ![x,y] = if x = y then if x = 0 then 1 else 2 else 0 := by
  let alpha := source.sourceValue ![0,1,1,0]
  let beta := source.sourceValue ![0,1,0,1]
  let gamma := source.sourceValue ![1,0,1,0]
  let delta := source.sourceValue ![1,0,0,1]
  have hA : alpha = 0 ∨ alpha = 1 := booleanPairs _ (by decide)
  have hB : beta = 0 ∨ beta = 1 := booleanPairs _ (by decide)
  have hG : gamma = 0 ∨ gamma = 1 := booleanPairs _ (by decide)
  have hD : delta = 0 ∨ delta = 1 := booleanPairs _ (by decide)
  let row (cut : Fin 4) := caiFuActualOrderedZeroPin 2 source pin cut
  have read (cut : Fin 4) (word : Fin 3 → Fin 2) :
      (row cut).sourceValue word = source.sourceValue (Fin.insertNth cut 0 word) :=
    caiFuActualOrderedZeroPin_value 2 source pin cut word
  have rowVacuum (cut : Fin 4) : (row cut).sourceValue ![0,0,0] = 1 := by
    rw [read, (by decide : ∀ i : Fin 4, Fin.insertNth i (0 : Fin 2) ![0,0,0] = ![0,0,0,0]) cut]
    exact vacuum
  have rowEven (cut : Fin 4) (word : Fin 3 → Fin 2) (odd : booleanHammingWeight word % 2 = 1) :
      (row cut).sourceValue word = 0 := by
    rw [read]
    apply even
    rw [(by decide : ∀ (i : Fin 4) (w : Fin 3 → Fin 2),
      booleanHammingWeight (Fin.insertNth i 0 w) = booleanHammingWeight w) cut word]
    exact odd
  rcases choice with ⟨outerRight, ab | gd⟩ | ⟨outerLeft, bd | ag⟩
  · refine caiFuThreePointEvenTernary_exists_diagonal (row 0) wire wireValue (rowEven _) (rowVacuum _) ?_
    simp only [read, show Fin.insertNth (0 : Fin 4) (0 : Fin 2) ![0,1,1] = ![0,0,1,1] by decide,
      show Fin.insertNth (0 : Fin 4) (0 : Fin 2) ![1,0,1] = ![0,1,0,1] by decide,
      show Fin.insertNth (0 : Fin 4) (0 : Fin 2) ![1,1,0] = ![0,1,1,0] by decide]
    rw [outerRight]
    change ((1 : K) = 0 ∧ beta = 1 ∧ alpha = 1) ∨ ((1 : K) = 1 ∧ beta = 0 ∧ alpha = 1) ∨
      ((1 : K) = 1 ∧ beta = 1 ∧ alpha = 0)
    rcases different_boolean_coefficients alpha beta hA hB ab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha, hb]
  · refine caiFuThreePointEvenTernary_exists_diagonal (row 1) wire wireValue (rowEven _) (rowVacuum _) ?_
    simp only [read, show Fin.insertNth (1 : Fin 4) (0 : Fin 2) ![0,1,1] = ![0,0,1,1] by decide,
      show Fin.insertNth (1 : Fin 4) (0 : Fin 2) ![1,0,1] = ![1,0,0,1] by decide,
      show Fin.insertNth (1 : Fin 4) (0 : Fin 2) ![1,1,0] = ![1,0,1,0] by decide]
    rw [outerRight]
    change ((1 : K) = 0 ∧ delta = 1 ∧ gamma = 1) ∨ ((1 : K) = 1 ∧ delta = 0 ∧ gamma = 1) ∨
      ((1 : K) = 1 ∧ delta = 1 ∧ gamma = 0)
    rcases different_boolean_coefficients gamma delta hG hD gd with ⟨hg,hd⟩ | ⟨hg,hd⟩ <;> simp [hg, hd]
  · refine caiFuThreePointEvenTernary_exists_diagonal (row 2) wire wireValue (rowEven _) (rowVacuum _) ?_
    simp only [read, show Fin.insertNth (2 : Fin 4) (0 : Fin 2) ![0,1,1] = ![0,1,0,1] by decide,
      show Fin.insertNth (2 : Fin 4) (0 : Fin 2) ![1,0,1] = ![1,0,0,1] by decide,
      show Fin.insertNth (2 : Fin 4) (0 : Fin 2) ![1,1,0] = ![1,1,0,0] by decide]
    rw [outerLeft]
    change (beta = 0 ∧ delta = 1 ∧ (1 : K) = 1) ∨ (beta = 1 ∧ delta = 0 ∧ (1 : K) = 1) ∨
      (beta = 1 ∧ delta = 1 ∧ (1 : K) = 0)
    rcases different_boolean_coefficients beta delta hB hD bd with ⟨hb,hd⟩ | ⟨hb,hd⟩ <;> simp [hb, hd]
  · refine caiFuThreePointEvenTernary_exists_diagonal (row 3) wire wireValue (rowEven _) (rowVacuum _) ?_
    simp only [read, show Fin.insertNth (3 : Fin 4) (0 : Fin 2) ![0,1,1] = ![0,1,1,0] by decide,
      show Fin.insertNth (3 : Fin 4) (0 : Fin 2) ![1,0,1] = ![1,0,1,0] by decide,
      show Fin.insertNth (3 : Fin 4) (0 : Fin 2) ![1,1,0] = ![1,1,0,0] by decide]
    rw [outerLeft]
    change (alpha = 0 ∧ gamma = 1 ∧ (1 : K) = 1) ∨ (alpha = 1 ∧ gamma = 0 ∧ (1 : K) = 1) ∨
      (alpha = 1 ∧ gamma = 1 ∧ (1 : K) = 0)
    rcases different_boolean_coefficients alpha gamma hA hG ag with ⟨ha,hg⟩ | ⟨ha,hg⟩ <;> simp [ha, hg]


/-- With two unit outer pair entries, nonuniform Boolean middle
coefficients expose a three-point even section. -/
theorem caiFuTheorem57UnitOuter_mixedMiddle_exists_diagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : CaiFuZeroPinResource palette)
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outerRight : source.sourceValue ![0,0,1,1] = 1)
    (outerLeft : source.sourceValue ![1,1,0,0] = 1)
    (booleanPairs : ∀ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 →
      source.sourceValue word = 0 ∨ source.sourceValue word = 1)
    (mixed : ¬ (source.sourceValue ![0,1,1,0] = source.sourceValue ![0,1,0,1] ∧
      source.sourceValue ![0,1,1,0] = source.sourceValue ![1,0,1,0] ∧
      source.sourceValue ![0,1,1,0] = source.sourceValue ![1,0,0,1])) :
    ∃ cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, cap.sourceValue ![x,y] = if x = y then if x = 0 then 1 else 2 else 0 := by
  apply diagonal_of_mixed_unitOuter source pin wire wireValue even vacuum booleanPairs
  by_contra! empty
  obtain ⟨ab, gd⟩ := empty.1 outerRight
  obtain ⟨bd, ag⟩ := empty.2 outerLeft
  exact mixed ⟨ab, ag, ab.trans bd⟩

/-- A zero top and zero lower outer entry leave an invertible
middle block in the outside-matchgate case. The exposed zero
section yields the literal diagonal `[1,0,2]`. -/
theorem caiFuTheorem57ZeroLowerAndTop_exists_diagonal [CharZero K]
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (pin : CaiFuZeroPinResource palette)
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outerRight : source.sourceValue ![0,0,1,1] = 1)
    (outerLeft : source.sourceValue ![1,1,0,0] = 0)
    (top : source.sourceValue ![1,1,1,1] = 0)
    (booleanPairs : ∀ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 →
      source.sourceValue word = 0 ∨ source.sourceValue word = 1) :
    ∃ cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, cap.sourceValue ![x,y] = if x = y then if x = 0 then 1 else 2 else 0 := by
  apply diagonal_of_mixed_unitOuter source pin wire wireValue
    (CaiFuCoefficientEvenParity.actual_even_bits source even) vacuum booleanPairs
  left
  refine ⟨outerRight, ?_⟩
  by_contra! rows
  apply outside
  apply (caiFuActualEvenFour_matchgate_iff_determinants source even vacuum).mpr
  rw [top, outerLeft, rows.1, rows.2]
  ring

end SymPlGH.Bridge
