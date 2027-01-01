module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithRadicalPhaseTermsProgram
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoordinateValue

/-!
# Semantic value of the physical quadratic word printer

The paid field product is aligned with the closed finite coordinate
formula for a normalized quadratic phase. Strict-upper pairs occur
once; all even-primary diagonal binomial powers remain present.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open scoped Classical BigOperators

private theorem upper_indexed_power_product
    {M : Type*} [CommMonoid M]
    (coefficients : List ℕ)
    (polar : ℕ → ℕ → M) :
    (((coefficients.mapIdx fun index value =>
          (index, value)).flatMap fun first =>
        (coefficients.mapIdx fun index value =>
          (index, value)).map fun second =>
            (first, second)).filter
              (fun pair => pair.1.1 < pair.2.1) |>.map
        (fun pair =>
          polar pair.1.1 pair.2.1 ^
            (pair.1.2 * pair.2.2))).prod =
      ∏ first : Fin coefficients.length,
        ∏ second : Fin coefficients.length,
          if first < second then
            polar first.val second.val ^
              (coefficients[first.val] *
                coefficients[second.val])
          else 1 := by
  let indexed := coefficients.mapIdx fun index value =>
    (index, value)
  let pairs := indexed.flatMap fun first =>
    indexed.map fun second => (first, second)
  let entry : ((ℕ × ℕ) × (ℕ × ℕ)) → M :=
    fun pair => polar pair.1.1 pair.2.1 ^
      (pair.1.2 * pair.2.2)
  have hfilter :
      ((pairs.filter (fun pair =>
        pair.1.1 < pair.2.1)).map entry).prod =
      (pairs.map fun pair =>
        if pair.1.1 < pair.2.1 then
          entry pair else 1).prod := by
    have h := List.prod_map_ite
      (fun pair : (ℕ × ℕ) × (ℕ × ℕ) =>
        pair.1.1 < pair.2.1)
      entry (fun _ => (1 : M)) pairs
    simpa using h.symm
  change ((pairs.filter (fun pair =>
    pair.1.1 < pair.2.1)).map entry).prod = _
  rw [hfilter]
  simp [pairs, indexed, entry, List.mapIdx_eq_ofFn,
    List.flatMap,
    List.prod_flatten, List.prod_ofFn]

/-- The physical term list has exactly the three ordered factors of
the finite quadratic coordinate formula. -/
theorem quadraticPhaseWordTerms_powerProduct
    {d : ℕ} (P : Presentation d)
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ)
    (hcanonical : ∀ value ∈ coefficients,
      value < modulus) :
    ((quadraticPhaseWordTerms P modulus
      field coefficients).map fun term =>
        term.1 ^ term.2).prod =
      (∏ i : Fin coefficients.length,
        (field.2[i.val]?.getD 0) ^
          coefficients[i.val]) *
      (∏ i : Fin coefficients.length,
        ((field.1[i.val]?.getD [])[i.val]?.getD 0) ^
          (coefficients[i.val].choose 2)) *
      (∏ i : Fin coefficients.length,
        ∏ j : Fin coefficients.length,
          if i < j then
            ((field.1[i.val]?.getD [])[j.val]?.getD 0) ^
              (coefficients[i.val] * coefficients[j.val])
          else 1) := by
  let indexed := coefficients.mapIdx fun index value =>
    (index, value)
  have hindex (i : Fin coefficients.length) :
      (quadraticChooseTwoProgram modulus).run
          coefficients[i.val] =
        coefficients[i.val].choose 2 :=
    quadraticChooseTwoProgram_canonical
      modulus coefficients[i.val]
        (hcanonical _ (List.getElem_mem i.isLt))
  have hcross := upper_indexed_power_product coefficients
    (fun i j =>
      ((field.1[i]?.getD [])[j]?.getD 0))
  unfold quadraticPhaseWordTerms
  simp only [List.map_append, List.prod_append,
    List.map_map, Function.comp_def]
  rw [show (indexed.map fun pair =>
      ((field.2[pair.1]?.getD 0, pair.2).1 ^
        (field.2[pair.1]?.getD 0, pair.2).2)).prod =
      ∏ i : Fin coefficients.length,
        (field.2[i.val]?.getD 0) ^ coefficients[i.val] by
      simp [indexed, List.mapIdx_eq_ofFn,
        List.prod_ofFn],
    show (indexed.map fun pair =>
      (((((field.1[pair.1]?.getD [])[pair.1]?.getD 0),
        (quadraticChooseTwoProgram modulus).run pair.2)).1 ^
        (((field.1[pair.1]?.getD [])[pair.1]?.getD 0),
        (quadraticChooseTwoProgram modulus).run pair.2).2)).prod =
      ∏ i : Fin coefficients.length,
        ((field.1[i.val]?.getD [])[i.val]?.getD 0) ^
          coefficients[i.val].choose 2 by
      simp [indexed, List.mapIdx_eq_ofFn,
        List.prod_ofFn, hindex]]
  rw [hcross]

/-- An exact embedded phase row and Gram square make the physical
fixed-field product equal the phase of the corresponding additive
generator word. The presentation may have redundant generators. -/
theorem quadraticPhaseWordValueProgram_embeds_coordinatePhase
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (L : AddSubgroup A) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ)
    (generator : Fin coefficients.length → L)
    (hcanonical : ∀ value ∈ coefficients,
      value < modulus)
    (hunit : ∀ i : Fin coefficients.length,
      embedding (field.2[i.val]?.getD 0) =
        phase (generator i))
    (hpolar : ∀ i j : Fin coefficients.length,
      embedding
        ((field.1[i.val]?.getD [])[j.val]?.getD 0) =
        groupCopyPolarization L phase
          (generator i) (generator j)) :
    embedding
      ((quadraticPhaseWordValueProgram P modulus).run
        (field, coefficients)) =
      phase (∑ i : Fin coefficients.length,
        coefficients[i.val] • generator i) := by
  rw [quadraticPhaseWordValueProgram_exact_powerTerms
    P modulus field coefficients hcanonical,
    quadraticPhaseWordTerms_powerProduct
      P modulus field coefficients hcanonical]
  rw [hphase.phase_coordinate_sum]
  simp only [map_mul, map_prod, map_pow]
  unfold groupCopyQuadraticCoordinateValue
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      rw [hunit i]
    · apply Finset.prod_congr rfl
      intro i _
      rw [hpolar i i]
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    split_ifs with hij
    · simp [hpolar i j]
    · simp

/-- In a Smith coefficient presentation, the semantic sum printed
above is precisely the lifted numeric coefficient vector. -/
theorem quadraticPhaseWordValueProgram_embeds_generatorLift
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (L : AddSubgroup A) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ)
    (generatorLift :
      (Fin coefficients.length → ZMod modulus) →+ L)
    (hcanonical : ∀ value ∈ coefficients,
      value < modulus)
    (hunit : ∀ i : Fin coefficients.length,
      embedding (field.2[i.val]?.getD 0) =
        phase (generatorLift
          (groupCopyCyclicUnit modulus
            coefficients.length i)))
    (hpolar : ∀ i j : Fin coefficients.length,
      embedding
        ((field.1[i.val]?.getD [])[j.val]?.getD 0) =
        groupCopyPolarization L phase
          (generatorLift
            (groupCopyCyclicUnit modulus
              coefficients.length i))
          (generatorLift
            (groupCopyCyclicUnit modulus
              coefficients.length j))) :
    embedding
      ((quadraticPhaseWordValueProgram P modulus).run
        (field, coefficients)) =
      phase (generatorLift
        (fun i : Fin coefficients.length =>
          (coefficients[i.val] : ZMod modulus))) := by
  let unit := groupCopyCyclicUnit modulus
    coefficients.length
  have hdecompose :
      (fun i : Fin coefficients.length =>
        (coefficients[i.val] : ZMod modulus)) =
      ∑ i : Fin coefficients.length,
        coefficients[i.val] • unit i := by
    calc
      _ = ∑ i : Fin coefficients.length,
          (coefficients[i.val] : ZMod modulus) •
            unit i := pi_eq_sum_univ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        funext j
        simp [unit, groupCopyCyclicUnit]
  have hsum :
      generatorLift
          (fun i : Fin coefficients.length =>
            (coefficients[i.val] : ZMod modulus)) =
        ∑ i : Fin coefficients.length,
          coefficients[i.val] • generatorLift (unit i) := by
    rw [hdecompose]
    simp only [map_sum, map_nsmul]
  rw [hsum]
  exact quadraticPhaseWordValueProgram_embeds_coordinatePhase
    P L phase hphase embedding modulus field coefficients
    (fun i => generatorLift (unit i))
    hcanonical hunit hpolar

private theorem embedding_getD_zero
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (row : List P.K) (index : ℕ) :
    embedding (row[index]?.getD 0) =
      (row.map embedding)[index]?.getD 0 := by
  simp only [List.getElem?_map]
  cases h : row[index]? with
  | none => simp
  | some value => simp

private theorem embedding_matrix_getD_zero
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (rows : List (List P.K)) (first second : ℕ) :
    embedding ((rows[first]?.getD [])[second]?.getD 0) =
      ((rows.map (List.map embedding))[first]?.getD
        [])[second]?.getD 0 := by
  simp only [List.getElem?_map]
  cases h : rows[first]? with
  | none => simp
  | some row =>
      simpa using
        embedding_getD_zero P embedding row second

/-- The complete left-major embedded table supplies every lookup
premise needed by the costed word evaluator. -/
theorem quadraticPhaseWordValueProgram_embeds_fullTable
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (L : AddSubgroup A) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (modulus : ℕ)
    (field : List (List P.K) × List P.K)
    (coefficients : List ℕ)
    (generatorLift :
      (Fin coefficients.length → ZMod modulus) →+ L)
    (hcanonical : ∀ value ∈ coefficients,
      value < modulus)
    (hshape :
      (field.1.map (List.map embedding),
        field.2.map embedding) =
      (List.ofFn fun i : Fin coefficients.length =>
        List.ofFn fun j : Fin coefficients.length =>
          groupCopyPolarization L phase
            (generatorLift
              (groupCopyCyclicUnit modulus
                coefficients.length i))
            (generatorLift
              (groupCopyCyclicUnit modulus
                coefficients.length j)),
       List.ofFn fun i : Fin coefficients.length =>
         phase (generatorLift
           (groupCopyCyclicUnit modulus
             coefficients.length i)))) :
    embedding
      ((quadraticPhaseWordValueProgram P modulus).run
        (field, coefficients)) =
      phase (generatorLift
        (fun i : Fin coefficients.length =>
          (coefficients[i.val] : ZMod modulus))) := by
  have hunit (i : Fin coefficients.length) :
      embedding (field.2[i.val]?.getD 0) =
        phase (generatorLift
          (groupCopyCyclicUnit modulus
            coefficients.length i)) := by
    have h := congrArg
      (fun pair : List (List ℂ) × List ℂ =>
        pair.2.getD i.val 0) hshape
    rw [embedding_getD_zero P embedding]
    simpa [List.getD_eq_getElem] using h
  have hpolar (i j : Fin coefficients.length) :
      embedding
        ((field.1[i.val]?.getD [])[j.val]?.getD 0) =
        groupCopyPolarization L phase
          (generatorLift
            (groupCopyCyclicUnit modulus
              coefficients.length i))
          (generatorLift
            (groupCopyCyclicUnit modulus
              coefficients.length j)) := by
    have h := congrArg
      (fun pair : List (List ℂ) × List ℂ =>
        (pair.1.getD i.val []).getD j.val 0) hshape
    rw [embedding_matrix_getD_zero P embedding]
    simpa [List.getD_eq_getElem] using h
  exact quadraticPhaseWordValueProgram_embeds_generatorLift
    P L phase hphase embedding modulus field coefficients
      generatorLift hcanonical hunit hpolar

end SymPlGH.Bridge
