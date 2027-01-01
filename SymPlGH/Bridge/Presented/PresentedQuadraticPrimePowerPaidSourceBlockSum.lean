module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairSourceFactor
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPaidBlockSum

/-!
# Paid block values from a redundant source generator word

The physical direct-sum programs evaluate the selected generator
block. These lemmas identify the actual paid output with its semantic
complex phase sum, using the source generator phase row and Gram
power table. This supplies the printed-value premise of the source
orthogonal factor theorems.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open scoped Classical BigOperators

/-- The actual paid cyclic block output is the selected source
generator sum, even when the full source word is redundant. -/
theorem Presentation.quadraticAutomaticBlockValue_cyclic_source_sum
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (embedding : P.K →+* ℂ)
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    [NeZero (p ^ a)]
    (pivot : Fin (n + 1)) (second : ℕ)
    (generatorMap :
      (Fin (n + 1) → ZMod (p ^ a)) →+ A)
    (root : P.K)
    (rows : List (List ℕ)) (phases : List P.K)
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 1) rows)
    (htag : (primePowerAutomaticPivotProgram
      p a hp ha).run rows =
        (false, (pivot.val, second)))
    (hqx : embedding (phases[pivot.val]?.getD 1) =
      phase (generatorMap
        (groupCopyCyclicUnit
          (p ^ a) (n + 1) pivot)))
    (hsourceGram :
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) pivot), trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) pivot), trivial⟩ =
        (embedding root) ^
          primePowerGramRead rows pivot.val pivot.val) :
    embedding
      ((P.quadraticAutomaticBlockValueProgram
        p a hp ha root).run (rows, phases)) =
      ∑ coefficients : Fin 1 → ZMod (p ^ a),
        phase
          (sourceWordSelectedBlockHom
            (primePowerCyclicSourceWord
              (p ^ a) n pivot generatorMap)
            coefficients) := by
  classical
  let word := primePowerCyclicSourceWord
    (p ^ a) n pivot generatorMap
  let includeBlock := sourceWordSelectedBlockHom word
  let includeTop : (Fin 1 → ZMod (p ^ a)) →+
      (⊤ : AddSubgroup A) :=
    (AddSubgroup.topEquiv.symm.toAddMonoidHom).comp
      includeBlock
  have hunit :
      includeBlock
        (groupCopyCyclicUnit (p ^ a) 1 0) =
      generatorMap
        (groupCopyCyclicUnit
          (p ^ a) (n + 1) pivot) := by
    exact primePowerCyclicSourceWord_pivot
      (p ^ a) n pivot generatorMap
  have hqxTop :
      embedding (phases[pivot.val]?.getD 1) =
        (fun x : (⊤ : AddSubgroup A) => phase x.val)
          (includeTop
            (groupCopyCyclicUnit (p ^ a) 1 0)) := by
    change embedding (phases[pivot.val]?.getD 1) =
      phase (includeBlock
        (groupCopyCyclicUnit (p ^ a) 1 0))
    exact hqx.trans (congrArg phase hunit.symm)
  have hselfTop :
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        (includeTop
          (groupCopyCyclicUnit (p ^ a) 1 0))
        (includeTop
          (groupCopyCyclicUnit (p ^ a) 1 0)) =
        (embedding root) ^
          primePowerGramRead rows pivot.val pivot.val := by
    change groupCopyPolarization
      (⊤ : AddSubgroup A) (fun x => phase x.val)
      ⟨includeBlock (groupCopyCyclicUnit (p ^ a) 1 0),
        trivial⟩
      ⟨includeBlock (groupCopyCyclicUnit (p ^ a) 1 0),
        trivial⟩ = _
    rw [hunit]
    exact hsourceGram
  have hpaid :=
    Presentation.quadraticAutomaticBlockValue_cyclic_selected_sum P
      hphase embedding p a (n + 1) hp ha
      pivot second rows phases hrows htag root
      includeTop hqxTop hselfTop
  change embedding
    ((P.quadraticAutomaticBlockValueProgram
      p a hp ha root).run (rows, phases)) =
    ∑ coefficients : Fin 1 → ZMod (p ^ a),
      phase (includeBlock coefficients) at hpaid
  exact hpaid

/-- The paid pair block output is the selected two-generator source
sum, with the full quadratic phase and both diagonal polarizations
retained. -/
theorem Presentation.quadraticAutomaticBlockValue_pair_source_sum
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (embedding : P.K →+* ℂ)
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    [NeZero (p ^ a)]
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod (p ^ a)) →+ A)
    (root : P.K)
    (rows : List (List ℕ)) (phases : List P.K)
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 2) rows)
    (htag : (primePowerAutomaticPivotProgram
      p a hp ha).run rows =
        (true, (first.val, second.val)))
    (hqx : embedding (phases[first.val]?.getD 1) =
      phase (generatorMap
        (groupCopyCyclicUnit
          (p ^ a) (n + 2) first)))
    (hqy : embedding (phases[second.val]?.getD 1) =
      phase (generatorMap
        (groupCopyCyclicUnit
          (p ^ a) (n + 2) second)))
    (hsourceGram : ∀ i j : Fin (n + 2),
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 2) i), trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 2) j), trivial⟩ =
        (embedding root) ^
          primePowerGramRead rows i.val j.val) :
    embedding
      ((P.quadraticAutomaticBlockValueProgram
        p a hp ha root).run (rows, phases)) =
      ∑ coefficients : Fin 2 → ZMod (p ^ a),
        phase
          (sourceWordSelectedBlockHom
            (primePowerPairSourceWord
              (p ^ a) n first second hdistinct
              generatorMap)
            coefficients) := by
  classical
  let word := primePowerPairSourceWord
    (p ^ a) n first second hdistinct generatorMap
  let includeBlock := sourceWordSelectedBlockHom word
  let includeTop : (Fin 2 → ZMod (p ^ a)) →+
      (⊤ : AddSubgroup A) :=
    (AddSubgroup.topEquiv.symm.toAddMonoidHom).comp
      includeBlock
  have hunitFirst :
      includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 0) =
      generatorMap
        (groupCopyCyclicUnit
          (p ^ a) (n + 2) first) := by
    exact primePowerPairSourceWord_first
      (p ^ a) n first second hdistinct generatorMap
  have hunitSecond :
      includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 1) =
      generatorMap
        (groupCopyCyclicUnit
          (p ^ a) (n + 2) second) := by
    exact primePowerPairSourceWord_second
      (p ^ a) n first second hdistinct generatorMap
  have hqxTop :
      embedding (phases[first.val]?.getD 1) =
        (fun x : (⊤ : AddSubgroup A) => phase x.val)
          (includeTop
            (groupCopyCyclicUnit (p ^ a) 2 0)) := by
    change embedding (phases[first.val]?.getD 1) =
      phase (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 0))
    exact hqx.trans (congrArg phase hunitFirst.symm)
  have hqyTop :
      embedding (phases[second.val]?.getD 1) =
        (fun x : (⊤ : AddSubgroup A) => phase x.val)
          (includeTop
            (groupCopyCyclicUnit (p ^ a) 2 1)) := by
    change embedding (phases[second.val]?.getD 1) =
      phase (includeBlock
        (groupCopyCyclicUnit (p ^ a) 2 1))
    exact hqy.trans (congrArg phase hunitSecond.symm)
  have hfirstFirst :
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        (includeTop
          (groupCopyCyclicUnit (p ^ a) 2 0))
        (includeTop
          (groupCopyCyclicUnit (p ^ a) 2 0)) =
        (embedding root) ^
          primePowerGramRead rows first.val first.val := by
    change groupCopyPolarization
      (⊤ : AddSubgroup A) (fun x => phase x.val)
      ⟨includeBlock (groupCopyCyclicUnit (p ^ a) 2 0),
        trivial⟩
      ⟨includeBlock (groupCopyCyclicUnit (p ^ a) 2 0),
        trivial⟩ = _
    rw [hunitFirst]
    exact hsourceGram first first
  have hfirstSecond :
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        (includeTop
          (groupCopyCyclicUnit (p ^ a) 2 0))
        (includeTop
          (groupCopyCyclicUnit (p ^ a) 2 1)) =
        (embedding root) ^
          primePowerGramRead rows first.val second.val := by
    change groupCopyPolarization
      (⊤ : AddSubgroup A) (fun x => phase x.val)
      ⟨includeBlock (groupCopyCyclicUnit (p ^ a) 2 0),
        trivial⟩
      ⟨includeBlock (groupCopyCyclicUnit (p ^ a) 2 1),
        trivial⟩ = _
    rw [hunitFirst, hunitSecond]
    exact hsourceGram first second
  have hsecondSecond :
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        (includeTop
          (groupCopyCyclicUnit (p ^ a) 2 1))
        (includeTop
          (groupCopyCyclicUnit (p ^ a) 2 1)) =
        (embedding root) ^
          primePowerGramRead rows second.val second.val := by
    change groupCopyPolarization
      (⊤ : AddSubgroup A) (fun x => phase x.val)
      ⟨includeBlock (groupCopyCyclicUnit (p ^ a) 2 1),
        trivial⟩
      ⟨includeBlock (groupCopyCyclicUnit (p ^ a) 2 1),
        trivial⟩ = _
    rw [hunitSecond]
    exact hsourceGram second second
  have hpaid :=
    Presentation.quadraticAutomaticBlockValue_pair_selected_sum P
      hphase embedding p a (n + 2) hp ha
      first second rows phases hrows htag root
      includeTop hqxTop hqyTop
      hfirstFirst hfirstSecond hsecondSecond
  change embedding
    ((P.quadraticAutomaticBlockValueProgram
      p a hp ha root).run (rows, phases)) =
    ∑ coefficients : Fin 2 → ZMod (p ^ a),
      phase (includeBlock coefficients) at hpaid
  exact hpaid

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
