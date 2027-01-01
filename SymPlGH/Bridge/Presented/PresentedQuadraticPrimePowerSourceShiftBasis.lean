module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPaidSourceBlockSum
/-!
# Physical Schur survivors as source-word images

The paid correction row extends additively from the surviving basis.
These identities connect its actual source-word image to the
generator family used by the semantic phase and Gram step theorems.
No full coefficient-word equivalence is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Encoding.FinRemoval
open scoped Classical BigOperators

/-- On the unit vector of a survivor, the shifted cyclic source word is the survivor's generator
    plus the Schur shift multiple of the pivot generator. -/
theorem primePowerCyclicSource_shift_basis
    {A : Type*} [AddCommGroup A]
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (n : ℕ) (pivot : Fin (n + 1))
    (rows : List (List ℕ))
    (generatorMap :
      (Fin (n + 1) → ZMod (p ^ a)) →+ A)
    (i : Fin n) :
    let old := ((removeOneEquivOfIndex pivot).symm i).val
    let k := primePowerSchurShiftValue p a hp ha
      (primePowerGramRead rows pivot.val pivot.val)
      (primePowerGramRead rows old pivot.val)
    (primePowerCyclicSourceWord
      (p ^ a) n pivot generatorMap)
      (primePowerPhysicalCyclicShiftVectorHom
        p a hp ha n pivot rows
          (groupCopyCyclicUnit (p ^ a) n i),
        groupCopyCyclicUnit (p ^ a) n i) =
      generatorMap
        (groupCopyCyclicUnit (p ^ a) (n + 1) old) +
        k • generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 1) pivot) := by
  let m := p ^ a
  let old := ((removeOneEquivOfIndex pivot).symm i).val
  let k := primePowerSchurShiftValue p a hp ha
    (primePowerGramRead rows pivot.val pivot.val)
    (primePowerGramRead rows old pivot.val)
  let word := primePowerCyclicSourceWord
    m n pivot generatorMap
  let basis := groupCopyCyclicUnit m n i
  have hshift :
      primePowerPhysicalCyclicShiftVectorHom
        p a hp ha n pivot rows basis =
      k • groupCopyCyclicUnit m 1 0 := by
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst j
    have hright :
        (k • groupCopyCyclicUnit m 1 0) 0 =
          (k : ZMod m) := by
      simp [groupCopyCyclicUnit]
    rw [hright]
    exact primePowerPhysicalCyclicShiftVectorHom_basis
      p a hp ha n pivot rows i
  have hpair :
      (primePowerPhysicalCyclicShiftVectorHom
          p a hp ha n pivot rows basis, basis) =
        ((0 : Fin 1 → ZMod m), basis) +
          k • (groupCopyCyclicUnit m 1 0,
            (0 : Fin n → ZMod m)) := by
    apply Prod.ext
    · simp [hshift]
    · simp
  change word
      (primePowerPhysicalCyclicShiftVectorHom
        p a hp ha n pivot rows basis, basis) = _
  rw [hpair, map_add, map_nsmul,
    primePowerCyclicSourceWord_survivor,
    primePowerCyclicSourceWord_pivot]

/-- On the unit vector of a survivor, the shifted pair source word is the survivor's generator plus
    the two pair Schur shift multiples of the two pivot generators. -/
theorem primePowerPairSource_shift_basis
    {A : Type*} [AddCommGroup A]
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (rows : List (List ℕ))
    (generatorMap :
      (Fin (n + 2) → ZMod (p ^ a)) →+ A)
    (i : Fin n) :
    let old := ((removeTwoEquivOfDistinct
      first second hdistinct).symm i).val
    let shifts := primePowerPairSchurShiftValue
      p a hp ha
      (primePowerGramRead rows first.val first.val)
      (primePowerGramRead rows first.val second.val)
      (primePowerGramRead rows second.val second.val)
      (primePowerGramRead rows old first.val)
      (primePowerGramRead rows old second.val)
    (primePowerPairSourceWord
      (p ^ a) n first second hdistinct generatorMap)
      (primePowerPhysicalPairShiftHom
        p a hp ha n first second hdistinct rows
          (groupCopyCyclicUnit (p ^ a) n i),
        groupCopyCyclicUnit (p ^ a) n i) =
      generatorMap
        (groupCopyCyclicUnit (p ^ a) (n + 2) old) +
        shifts.1 • generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 2) first) +
        shifts.2 • generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 2) second) := by
  let m := p ^ a
  let old := ((removeTwoEquivOfDistinct
    first second hdistinct).symm i).val
  let shifts := primePowerPairSchurShiftValue
    p a hp ha
    (primePowerGramRead rows first.val first.val)
    (primePowerGramRead rows first.val second.val)
    (primePowerGramRead rows second.val second.val)
    (primePowerGramRead rows old first.val)
    (primePowerGramRead rows old second.val)
  let word := primePowerPairSourceWord
    m n first second hdistinct generatorMap
  let basis := groupCopyCyclicUnit m n i
  have hshift :
      primePowerPhysicalPairShiftHom
        p a hp ha n first second hdistinct rows basis =
      shifts.1 • groupCopyCyclicUnit m 2 0 +
        shifts.2 • groupCopyCyclicUnit m 2 1 := by
    rw [primePowerPhysicalPairShiftHom_basis]
    funext j
    fin_cases j <;>
      simp [shifts, old, groupCopyCyclicUnit]
  have hpair :
      (primePowerPhysicalPairShiftHom
          p a hp ha n first second hdistinct
          rows basis, basis) =
        ((0 : Fin 2 → ZMod m), basis) +
          shifts.1 • (groupCopyCyclicUnit m 2 0,
            (0 : Fin n → ZMod m)) +
          shifts.2 • (groupCopyCyclicUnit m 2 1,
            (0 : Fin n → ZMod m)) := by
    apply Prod.ext
    · simp [hshift]
    · simp
  change word
      (primePowerPhysicalPairShiftHom
        p a hp ha n first second hdistinct
        rows basis, basis) = _
  rw [hpair, map_add, map_add, map_nsmul,
    map_nsmul, primePowerPairSourceWord_survivor,
    primePowerPairSourceWord_first,
    primePowerPairSourceWord_second]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
