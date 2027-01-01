module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTCosetMerge
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithCosetRing

/-!
# Membership in a merged CRT coset

The component cosets have the same width. Generator lists are paired
with zero padding, and a single product-modulus coefficient supplies
independent coefficients in the two coprime components.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

def FiniteNetworkCyclicCRTCosetMembership.wordAt (word : List ℕ) (index : ℕ) : ℕ :=
  word[index]?.getD 0
open FiniteNetworkCyclicCRTCosetMembership

private theorem wordAt_map_mod
    (modulus : ℕ) (word : List ℕ) (index : ℕ) :
    wordAt (word.map fun value => value % modulus) index =
      wordAt word index % modulus := by
  by_cases hindex : index < word.length
  · have hmap : index < (word.map fun value => value % modulus).length := by
      simpa using hindex
    simp [wordAt, List.getElem?_eq_getElem hindex,
      List.getElem?_eq_getElem hmap]
  · have hout : word.length ≤ index := Nat.le_of_not_gt hindex
    have hmap : (word.map fun value => value % modulus).length ≤ index := by
      simpa using hout
    simp [wordAt, List.getElem?_eq_none hout,
      List.getElem?_eq_none hmap]

private theorem wordAt_lt_of_bounds
    (modulus : ℕ) (word : List ℕ)
    (hbound : ∀ value ∈ word, value < modulus)
    (index : ℕ) (hindex : index < word.length) :
    wordAt word index < modulus := by
  simp only [wordAt, List.getElem?_eq_getElem hindex,
    Option.getD_some]
  exact hbound _ (List.getElem_mem hindex)

private theorem sum_range_eq_of_zero_tail
    {R : Type*} [AddMonoid R]
    (f : ℕ → R) (small large : ℕ)
    (hle : small ≤ large)
    (hzero : ∀ index, small ≤ index → index < large → f index = 0) :
    ((List.range large).map f).sum =
      ((List.range small).map f).sum := by
  induction large, hle using Nat.le_induction with
  | base => rfl
  | succ large hle ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      have hprefix : ((List.range large).map f).sum =
          ((List.range small).map f).sum := by
        apply ih
        intro index hsmall hlarge
        exact hzero index hsmall (Nat.lt_trans hlarge (Nat.lt_succ_self large))
      simp [hprefix, hzero large hle (Nat.lt_succ_self large)]

private theorem sum_range_mod_eq
    (modulus count : ℕ) (left right : ℕ → ℕ)
    (hpoint : ∀ index < count,
      left index % modulus = right index % modulus) :
    ((List.range count).map left).sum % modulus =
      ((List.range count).map right).sum % modulus := by
  induction count with
  | zero => simp
  | succ count ih =>
      have hprefix : ((List.range count).map left).sum % modulus =
          ((List.range count).map right).sum % modulus := by
        apply ih
        intro index hindex
        exact hpoint index (Nat.lt_trans hindex (Nat.lt_succ_self count))
      simp only [List.range_succ, List.map_append,
        List.map_singleton, List.sum_append, List.sum_singleton]
      simp only [Nat.add_mod, Nat.mod_mod, hprefix,
        hpoint count (Nat.lt_succ_self count)]

def cosetCoordinateValue
    (coset : CosetWord) (coefficients : List ℕ)
    (coordinate : ℕ) : ℕ :=
  wordAt coset.2.1 coordinate +
    ((List.range coset.2.2.length).map fun generator =>
      wordAt coefficients generator *
        wordAt (coset.2.2[generator]?.getD []) coordinate).sum

private theorem cosetContains_iff_value
    (modulus : ℕ) (coset : CosetWord) (labels : List ℕ) :
    CosetContains modulus coset labels ↔
      CosetValid modulus coset ∧
      labels.length = coset.1 ∧
      (∀ value ∈ labels, value < modulus) ∧
      ∃ coefficients : List ℕ,
        coefficients.length = coset.2.2.length ∧
        (∀ value ∈ coefficients, value < modulus) ∧
        ∀ coordinate : Fin coset.1,
          wordAt labels coordinate.val =
            cosetCoordinateValue coset coefficients coordinate.val % modulus := by
  rfl

private theorem cosetCoordinateValue_coeff_mod_eq
    (modulus : ℕ) (coset : CosetWord)
    (left right : List ℕ) (coordinate : ℕ)
    (hcoeff : ∀ generator < coset.2.2.length,
      wordAt left generator % modulus =
        wordAt right generator % modulus) :
    cosetCoordinateValue coset left coordinate % modulus =
      cosetCoordinateValue coset right coordinate % modulus := by
  have hsum :
      ((List.range coset.2.2.length).map fun generator =>
        wordAt left generator *
          wordAt (coset.2.2[generator]?.getD []) coordinate).sum % modulus =
      ((List.range coset.2.2.length).map fun generator =>
        wordAt right generator *
          wordAt (coset.2.2[generator]?.getD []) coordinate).sum % modulus := by
    apply sum_range_mod_eq
    intro generator hgenerator
    exact Nat.ModEq.mul (hcoeff generator hgenerator)
      (Nat.ModEq.refl _)
  exact Nat.ModEq.add (Nat.ModEq.refl _) hsum

/-- Restrict and reduce a physical coefficient word to a component
generator count. -/
def crtComponentCoefficients (modulus count : ℕ)
    (coefficients : List ℕ) : List ℕ :=
  List.ofFn fun generator : Fin count =>
    wordAt coefficients generator.val % modulus

/-- The component coefficients have the given length. -/
@[simp] theorem crtComponentCoefficients_length
    (modulus count : ℕ) (coefficients : List ℕ) :
    (crtComponentCoefficients modulus count coefficients).length = count := by
  simp [crtComponentCoefficients]

/-- The component coefficients are less than the modulus. -/
theorem crtComponentCoefficients_bound
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (coefficients : List ℕ) :
    ∀ value ∈ crtComponentCoefficients modulus count coefficients,
      value < modulus := by
  intro value hvalue
  obtain ⟨generator, rfl⟩ := List.mem_ofFn.mp hvalue
  exact Nat.mod_lt _ hpositive

/-- The component coefficients agree with the coefficients reduced modulo the modulus. -/
theorem crtComponentCoefficients_getD
    (modulus count : ℕ) (coefficients : List ℕ)
    (generator : ℕ) (hgenerator : generator < count) :
    wordAt (crtComponentCoefficients modulus count coefficients)
      generator = wordAt coefficients generator % modulus := by
  have hindex : generator <
      (crtComponentCoefficients modulus count coefficients).length := by
    simpa only [crtComponentCoefficients_length] using hgenerator
  unfold wordAt
  rw [List.getElem?_eq_getElem hindex, Option.getD_some]
  simp only [crtComponentCoefficients, List.getElem_ofFn]
  rfl

/-- The coset coordinate of the component coefficients reduces correctly modulo the modulus. -/
theorem crtComponentCoefficients_coordinate_mod
    (modulus : ℕ) (coset : CosetWord)
    (coefficients : List ℕ) (coordinate : ℕ) :
    cosetCoordinateValue coset
      (crtComponentCoefficients modulus coset.2.2.length coefficients)
      coordinate % modulus =
      cosetCoordinateValue coset coefficients coordinate % modulus := by
  apply cosetCoordinateValue_coeff_mod_eq
  intro generator hgenerator
  rw [crtComponentCoefficients_getD modulus coset.2.2.length
    coefficients generator hgenerator, Nat.mod_mod]

/-- A coordinate of a merged word has the supplied left residue,
including when the supplied word is too short and the lookup is zero. -/
theorem crtMergeWord_getD_mod_left
    (m n : ℕ) (hcoprime : m.Coprime n)
    (width : ℕ) (left right : List ℕ)
    (coordinate : Fin width) :
    ((crtMergeWord m n hcoprime width left right)[coordinate.val]?.getD 0) % m =
      (left[coordinate.val]?.getD 0) % m := by
  have hindex : coordinate.val <
      (crtMergeWord m n hcoprime width left right).length := by
    simpa only [crtMergeWord_length] using coordinate.isLt
  rw [List.getElem?_eq_getElem hindex,
    Option.getD_some]
  simp only [crtMergeWord, List.getElem_ofFn]
  exact crtResidue_mod_left m n hcoprime _ _

/-- The corresponding coordinate identity in the right component. -/
theorem crtMergeWord_getD_mod_right
    (m n : ℕ) (hcoprime : m.Coprime n)
    (width : ℕ) (left right : List ℕ)
    (coordinate : Fin width) :
    ((crtMergeWord m n hcoprime width left right)[coordinate.val]?.getD 0) % n =
      (right[coordinate.val]?.getD 0) % n := by
  have hindex : coordinate.val <
      (crtMergeWord m n hcoprime width left right).length := by
    simpa only [crtMergeWord_length] using coordinate.isLt
  rw [List.getElem?_eq_getElem hindex,
    Option.getD_some]
  simp only [crtMergeWord, List.getElem_ofFn]
  exact crtResidue_mod_right m n hcoprime _ _

/-- Project a generator of the merged coset to its left input,
including a missing generator from the zero-padded tail. -/
theorem crtMergeCoset_generator_mod_left
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord)
    (generator : ℕ)
    (hgenerator : generator <
      max left.2.2.length right.2.2.length)
    (coordinate : Fin left.1) :
    wordAt ((crtMergeCoset m n hcoprime left right).2.2[generator]?.getD [])
      coordinate.val % m =
      wordAt (left.2.2[generator]?.getD []) coordinate.val % m := by
  simp only [wordAt]
  have hindex : generator <
      (crtMergeCoset m n hcoprime left right).2.2.length := by
    simpa [crtMergeCoset] using hgenerator
  rw [List.getElem?_eq_getElem hindex, Option.getD_some]
  simp only [crtMergeCoset, List.getElem_map, List.getElem_range]
  exact crtMergeWord_getD_mod_left m n hcoprime left.1
    (left.2.2[generator]?.getD [])
    (right.2.2[generator]?.getD []) coordinate

/-- The generators of a merged coset reduce modulo `n` to those of the right coset. -/
theorem crtMergeCoset_generator_mod_right
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord)
    (generator : ℕ)
    (hgenerator : generator <
      max left.2.2.length right.2.2.length)
    (coordinate : Fin left.1) :
    wordAt ((crtMergeCoset m n hcoprime left right).2.2[generator]?.getD [])
      coordinate.val % n =
      wordAt (right.2.2[generator]?.getD []) coordinate.val % n := by
  simp only [wordAt]
  have hindex : generator <
      (crtMergeCoset m n hcoprime left right).2.2.length := by
    simpa [crtMergeCoset] using hgenerator
  rw [List.getElem?_eq_getElem hindex, Option.getD_some]
  simp only [crtMergeCoset, List.getElem_map, List.getElem_range]
  exact crtMergeWord_getD_mod_right m n hcoprime left.1
    (left.2.2[generator]?.getD [])
    (right.2.2[generator]?.getD []) coordinate

/-- The merged affine expression projects to the left expression
using the same physical coefficient list; padded generators vanish. -/
theorem crtMergeCoset_coordinate_mod_left
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord) (coefficients : List ℕ)
    (coordinate : Fin left.1) :
    cosetCoordinateValue
      (crtMergeCoset m n hcoprime left right)
      coefficients coordinate.val % m =
      (wordAt left.2.1 coordinate.val +
        ((List.range left.2.2.length).map fun generator =>
          wordAt coefficients generator *
            wordAt (left.2.2[generator]?.getD []) coordinate.val).sum) % m := by
  let count := max left.2.2.length right.2.2.length
  let leftTerm := fun generator =>
    wordAt coefficients generator *
      wordAt (left.2.2[generator]?.getD []) coordinate.val
  let mergedTerm := fun generator =>
    wordAt coefficients generator *
      wordAt ((crtMergeCoset m n hcoprime left right).2.2[generator]?.getD [])
        coordinate.val
  have hsum : ((List.range count).map mergedTerm).sum % m =
      ((List.range left.2.2.length).map leftTerm).sum % m := by
    calc
      _ = ((List.range count).map leftTerm).sum % m := by
        apply sum_range_mod_eq
        intro generator hgenerator
        dsimp [mergedTerm, leftTerm]
        exact Nat.ModEq.mul (Nat.ModEq.refl _)
          (crtMergeCoset_generator_mod_left m n hcoprime
            left right generator hgenerator coordinate)
      _ = _ := by
        congr 1
        apply sum_range_eq_of_zero_tail
        · exact Nat.le_max_left _ _
        · intro generator hsmall hlarge
          simp [leftTerm, wordAt, List.getElem?_eq_none hsmall]
  have hoffset := crtMergeWord_getD_mod_left m n hcoprime
    left.1 left.2.1 right.2.1 coordinate
  have htotal := Nat.ModEq.add hoffset hsum
  simpa only [Nat.ModEq, wordAt, cosetCoordinateValue, crtMergeCoset,
    List.length_map, List.length_range,
    count, mergedTerm, leftTerm] using htotal

/-- The right projection uses its own generator count; the remaining
merged generator tail vanishes after reduction. -/
theorem crtMergeCoset_coordinate_mod_right
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord) (coefficients : List ℕ)
    (coordinate : Fin left.1) :
    cosetCoordinateValue
      (crtMergeCoset m n hcoprime left right)
      coefficients coordinate.val % n =
      (wordAt right.2.1 coordinate.val +
        ((List.range right.2.2.length).map fun generator =>
          wordAt coefficients generator *
            wordAt (right.2.2[generator]?.getD []) coordinate.val).sum) % n := by
  let count := max left.2.2.length right.2.2.length
  let rightTerm := fun generator =>
    wordAt coefficients generator *
      wordAt (right.2.2[generator]?.getD []) coordinate.val
  let mergedTerm := fun generator =>
    wordAt coefficients generator *
      wordAt ((crtMergeCoset m n hcoprime left right).2.2[generator]?.getD [])
        coordinate.val
  have hsum : ((List.range count).map mergedTerm).sum % n =
      ((List.range right.2.2.length).map rightTerm).sum % n := by
    calc
      _ = ((List.range count).map rightTerm).sum % n := by
        apply sum_range_mod_eq
        intro generator hgenerator
        dsimp [mergedTerm, rightTerm]
        exact Nat.ModEq.mul (Nat.ModEq.refl _)
          (crtMergeCoset_generator_mod_right m n hcoprime
            left right generator hgenerator coordinate)
      _ = _ := by
        congr 1
        apply sum_range_eq_of_zero_tail
        · exact Nat.le_max_right _ _
        · intro generator hsmall hlarge
          simp [rightTerm, wordAt, List.getElem?_eq_none hsmall]
  have hoffset := crtMergeWord_getD_mod_right m n hcoprime
    left.1 left.2.1 right.2.1 coordinate
  have htotal := Nat.ModEq.add hoffset hsum
  simpa only [Nat.ModEq, wordAt, cosetCoordinateValue, crtMergeCoset,
    List.length_map, List.length_range,
    count, mergedTerm, rightTerm] using htotal

/-- A product-coset witness supplies independent witnesses in both
coprime components. -/
theorem crtMergeCoset_contains_components
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord)
    (hleft : CosetValid m left)
    (hright : CosetValid n right)
    (hwidth : right.1 = left.1)
    (labels : List ℕ)
    (hcontains : CosetContains (m * n)
      (crtMergeCoset m n hcoprime left right) labels) :
    CosetContains m left (labels.map fun value => value % m) ∧
      CosetContains n right (labels.map fun value => value % n) := by
  obtain ⟨_, hlabelsLength, hlabelsBound,
    coefficients, _, _, hcoordinates⟩ :=
    (cosetContains_iff_value (m * n)
      (crtMergeCoset m n hcoprime left right) labels).1 hcontains
  have hlength : labels.length = left.1 := by
    simpa only [crtMergeCoset] using hlabelsLength
  constructor
  · apply (cosetContains_iff_value m left _).2
    refine ⟨hleft, by simpa using hlength, ?_,
      crtComponentCoefficients m left.2.2.length coefficients,
      crtComponentCoefficients_length _ _ _,
      crtComponentCoefficients_bound _ _ hleft.1 _, ?_⟩
    · intro value hvalue
      obtain ⟨original, _, rfl⟩ := List.mem_map.mp hvalue
      exact Nat.mod_lt _ hleft.1
    · intro coordinate
      have hindex : coordinate.val < labels.length := by
        simpa only [hlength] using coordinate.isLt
      have hlabel := wordAt_lt_of_bounds (m * n) labels
        hlabelsBound coordinate.val hindex
      have hproduct : wordAt labels coordinate.val % (m * n) =
          cosetCoordinateValue
            (crtMergeCoset m n hcoprime left right)
            coefficients coordinate.val % (m * n) := by
        rw [Nat.mod_eq_of_lt hlabel]
        exact hcoordinates coordinate
      have hcomponent :=
        (mod_product_iff_mod_components m n _ _ hcoprime).1 hproduct |>.1
      calc
        wordAt (labels.map fun value => value % m) coordinate.val =
            wordAt labels coordinate.val % m :=
          wordAt_map_mod m labels coordinate.val
        _ = cosetCoordinateValue
            (crtMergeCoset m n hcoprime left right)
            coefficients coordinate.val % m := hcomponent
        _ = cosetCoordinateValue left coefficients coordinate.val % m :=
          crtMergeCoset_coordinate_mod_left m n hcoprime
            left right coefficients coordinate
        _ = cosetCoordinateValue left
            (crtComponentCoefficients m left.2.2.length coefficients)
            coordinate.val % m :=
          (crtComponentCoefficients_coordinate_mod m left
            coefficients coordinate.val).symm
  · apply (cosetContains_iff_value n right _).2
    refine ⟨hright, by simpa [hwidth] using hlength, ?_,
      crtComponentCoefficients n right.2.2.length coefficients,
      crtComponentCoefficients_length _ _ _,
      crtComponentCoefficients_bound _ _ hright.1 _, ?_⟩
    · intro value hvalue
      obtain ⟨original, _, rfl⟩ := List.mem_map.mp hvalue
      exact Nat.mod_lt _ hright.1
    · intro coordinate
      let leftCoordinate : Fin left.1 :=
        ⟨coordinate.val, by rw [← hwidth]; exact coordinate.isLt⟩
      have hindex : coordinate.val < labels.length := by
        simpa only [hlength, ← hwidth] using coordinate.isLt
      have hlabel := wordAt_lt_of_bounds (m * n) labels
        hlabelsBound coordinate.val hindex
      have hproduct : wordAt labels coordinate.val % (m * n) =
          cosetCoordinateValue
            (crtMergeCoset m n hcoprime left right)
            coefficients coordinate.val % (m * n) := by
        rw [Nat.mod_eq_of_lt hlabel]
        exact hcoordinates leftCoordinate
      have hcomponent :=
        (mod_product_iff_mod_components m n _ _ hcoprime).1 hproduct |>.2
      calc
        wordAt (labels.map fun value => value % n) coordinate.val =
            wordAt labels coordinate.val % n :=
          wordAt_map_mod n labels coordinate.val
        _ = cosetCoordinateValue
            (crtMergeCoset m n hcoprime left right)
            coefficients coordinate.val % n := hcomponent
        _ = cosetCoordinateValue right coefficients coordinate.val % n :=
          crtMergeCoset_coordinate_mod_right m n hcoprime
            left right coefficients leftCoordinate
        _ = cosetCoordinateValue right
            (crtComponentCoefficients n right.2.2.length coefficients)
            coordinate.val % n :=
          (crtComponentCoefficients_coordinate_mod n right
            coefficients coordinate.val).symm

/-- Independent component witnesses combine into one product-modulus
coefficient word. The component coefficients occupy the same indices,
with the shorter list padded by zero lookups. -/
theorem crtMergeCoset_contains_of_components
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord)
    (hleft : CosetValid m left)
    (hright : CosetValid n right)
    (hwidth : right.1 = left.1)
    (labels : List ℕ)
    (hlabelsLength : labels.length = left.1)
    (hlabelsBound : ∀ value ∈ labels, value < m * n)
    (hleftContains : CosetContains m left
      (labels.map fun value => value % m))
    (hrightContains : CosetContains n right
      (labels.map fun value => value % n)) :
    CosetContains (m * n)
      (crtMergeCoset m n hcoprime left right) labels := by
  obtain ⟨_, _, _, leftCoefficients, _, _, hleftCoordinates⟩ :=
    (cosetContains_iff_value m left _).1 hleftContains
  obtain ⟨_, _, _, rightCoefficients, _, _, hrightCoordinates⟩ :=
    (cosetContains_iff_value n right _).1 hrightContains
  let count := max left.2.2.length right.2.2.length
  let coefficients := crtMergeWord m n hcoprime count
    leftCoefficients rightCoefficients
  apply (cosetContains_iff_value (m * n)
    (crtMergeCoset m n hcoprime left right) labels).2
  refine ⟨crtMergeCoset_valid m n hcoprime left right
      hleft hright hwidth,
    by simpa only [crtMergeCoset] using hlabelsLength,
    hlabelsBound, coefficients, ?_, ?_, ?_⟩
  · simpa only [crtMergeCoset, List.length_map,
      List.length_range] using
      crtMergeWord_length m n hcoprime count
        leftCoefficients rightCoefficients
  · exact crtMergeWord_bound m n hcoprime
      hleft.1 hright.1 count
      leftCoefficients rightCoefficients
  · intro coordinate
    have hcoordLeft : coordinate.val < left.1 := by
      simpa only [crtMergeCoset] using coordinate.isLt
    have hindex : coordinate.val < labels.length := by
      rw [hlabelsLength]
      exact hcoordLeft
    have hlabel := wordAt_lt_of_bounds (m * n) labels
      hlabelsBound coordinate.val hindex
    have hleftCoeff :
        cosetCoordinateValue left coefficients coordinate.val % m =
          cosetCoordinateValue left leftCoefficients coordinate.val % m := by
      apply cosetCoordinateValue_coeff_mod_eq
      intro generator hgenerator
      have hcount : generator < count :=
        lt_of_lt_of_le hgenerator (Nat.le_max_left _ _)
      exact crtMergeWord_getD_mod_left m n hcoprime count
        leftCoefficients rightCoefficients ⟨generator, hcount⟩
    have hleftMod : wordAt labels coordinate.val % m =
        cosetCoordinateValue
          (crtMergeCoset m n hcoprime left right)
          coefficients coordinate.val % m := by
      calc
        _ = wordAt (labels.map fun value => value % m)
            coordinate.val :=
          (wordAt_map_mod m labels coordinate.val).symm
        _ = cosetCoordinateValue left leftCoefficients
            coordinate.val % m := hleftCoordinates coordinate
        _ = cosetCoordinateValue left coefficients coordinate.val % m :=
          hleftCoeff.symm
        _ = _ := (crtMergeCoset_coordinate_mod_left
          m n hcoprime left right coefficients coordinate).symm
    let rightCoordinate : Fin right.1 :=
      ⟨coordinate.val, by rw [hwidth]; exact hcoordLeft⟩
    have hrightCoeff :
        cosetCoordinateValue right coefficients coordinate.val % n =
          cosetCoordinateValue right rightCoefficients coordinate.val % n := by
      apply cosetCoordinateValue_coeff_mod_eq
      intro generator hgenerator
      have hcount : generator < count :=
        lt_of_lt_of_le hgenerator (Nat.le_max_right _ _)
      exact crtMergeWord_getD_mod_right m n hcoprime count
        leftCoefficients rightCoefficients ⟨generator, hcount⟩
    have hrightMod : wordAt labels coordinate.val % n =
        cosetCoordinateValue
          (crtMergeCoset m n hcoprime left right)
          coefficients coordinate.val % n := by
      calc
        _ = wordAt (labels.map fun value => value % n)
            coordinate.val :=
          (wordAt_map_mod n labels coordinate.val).symm
        _ = cosetCoordinateValue right rightCoefficients
            coordinate.val % n := hrightCoordinates rightCoordinate
        _ = cosetCoordinateValue right coefficients coordinate.val % n :=
          hrightCoeff.symm
        _ = _ := (crtMergeCoset_coordinate_mod_right
          m n hcoprime left right coefficients coordinate).symm
    have hproduct :=
      (mod_product_iff_mod_components m n _ _ hcoprime).2
        ⟨hleftMod, hrightMod⟩
    rwa [Nat.mod_eq_of_lt hlabel] at hproduct

/-- Exact membership characterization for the canonical merged
coset. Product-canonical labels are included explicitly because
component projection alone does not enforce that bound. -/
theorem crtMergeCoset_contains_iff
    (m n : ℕ) (hcoprime : m.Coprime n)
    (left right : CosetWord)
    (hleft : CosetValid m left)
    (hright : CosetValid n right)
    (hwidth : right.1 = left.1)
    (labels : List ℕ) :
    CosetContains (m * n)
      (crtMergeCoset m n hcoprime left right) labels ↔
      labels.length = left.1 ∧
      (∀ value ∈ labels, value < m * n) ∧
      CosetContains m left (labels.map fun value => value % m) ∧
      CosetContains n right (labels.map fun value => value % n) := by
  constructor
  · intro hcontains
    have hparts := crtMergeCoset_contains_components m n
      hcoprime left right hleft hright hwidth labels hcontains
    obtain ⟨_, hlength, hbound, _⟩ :=
      (cosetContains_iff_value (m * n)
        (crtMergeCoset m n hcoprime left right) labels).1 hcontains
    exact ⟨by simpa only [crtMergeCoset] using hlength,
      hbound, hparts.1, hparts.2⟩
  · rintro ⟨hlength, hbound, hleftContains, hrightContains⟩
    exact crtMergeCoset_contains_of_components m n hcoprime
      left right hleft hright hwidth labels hlength hbound
      hleftContains hrightContains

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
