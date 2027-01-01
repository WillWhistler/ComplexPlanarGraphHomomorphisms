module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourceKernelNondegenerate

/-!
# Orthogonal-kernel source state after a paid Schur step

The physical row writer and the source projection describe the same
surviving generators. This module packages a surjective next word
whose codomain is the true orthogonal kernel together with its exact
semantic phase and Gram rows.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open scoped Classical Matrix BigOperators

/-- With a unit pivot, the cyclic Schur step yields a square symmetric Gram word and phases
    describing the phase restricted to the kernel of a one-block projection: the restriction is
    nondegenerate, the shifted survivors generate the kernel, and the new phases and polarizations
    match the step's output. -/
theorem Presentation.exists_cyclicSource_kernelState
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (hzeroRadical : hphase.radical = ⊥)
    (embedding : P.K →+* ℂ)
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : IsPrimitiveRoot root (p ^ a))
    (pivot : Fin (n + 1))
    (generatorMap :
      (Fin (n + 1) → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (rows : List (List ℕ)) (phases : List P.K)
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 1) rows)
    (hphases : phases.length = n + 1)
    (hsymm : PrimePowerSymmetricGramWord rows)
    (hself : IsUnit
      (primePowerGramRead rows pivot.val pivot.val :
        ZMod (p ^ a)))
    (hphaseRows : ∀ i : Fin (n + 1),
      embedding phases[i.val] =
        phase (generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) i)))
    (hsourceGram : ∀ i j : Fin (n + 1),
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) i), trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 1) j), trivial⟩ =
        (embedding root) ^
          primePowerGramRead rows i.val j.val) :
    ∃ projection : A →+ (Fin 1 → ZMod (p ^ a)),
      ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
        projection
          ((primePowerCyclicSourceWord
            (p ^ a) n pivot generatorMap)
            (primePowerPhysicalCyclicShiftVectorHom
              p a hp ha n pivot rows c, c)) = 0,
      let nextWord := unitGramShiftedSurvivorHom
        (primePowerCyclicSourceWord
          (p ^ a) n pivot generatorMap)
        projection
        (primePowerPhysicalCyclicShiftVectorHom
          p a hp ha n pivot rows) hshiftKer
      let next := (P.quadraticSchurCyclicStepProgram
        p a hp ha root).run (pivot.val, (rows, phases))
      PrimePowerSquareGramWord (p ^ a) n next.1 ∧
      next.2.length = n ∧
      PrimePowerSymmetricGramWord next.1 ∧
      GroupCopyQuadraticPhase
        (⊤ : AddSubgroup projection.ker)
        (fun x => phase x.val.val) ∧
      (GroupCopyQuadraticPhase.restrict_top_kernel
        hphase projection).radical = ⊥ ∧
      Function.Surjective nextWord ∧
      next.2.map embedding =
        List.ofFn (fun i : Fin n =>
          phase (nextWord
            (groupCopyCyclicUnit (p ^ a) n i)).val) ∧
      ∀ i j : Fin n,
        groupCopyPolarization
          (⊤ : AddSubgroup projection.ker)
          (fun x => phase x.val.val)
          ⟨nextWord
            (groupCopyCyclicUnit (p ^ a) n i), trivial⟩
          ⟨nextWord
            (groupCopyCyclicUnit (p ^ a) n j), trivial⟩ =
          (embedding root) ^
            primePowerGramRead next.1 i.val j.val := by
  let m := p ^ a
  have hm : 0 < m := pow_pos hp.pos a
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let pairing : A → A → ℂ := fun x y =>
    groupCopyPolarization (⊤ : AddSubgroup A)
      (fun z => phase z.val)
      ⟨x, trivial⟩ ⟨y, trivial⟩
  have hphaseZero : phase (0 : A) = 1 :=
    hphase.at_zero
  have hzero : ∀ y, pairing 0 y = 1 := by
    intro y
    have hy : phase y ≠ 0 :=
      hphase.ne_zero ⟨y, trivial⟩
    simp [pairing, groupCopyPolarization,
      hphaseZero, hy]
  have hadd : ∀ x z y,
      pairing (x + z) y =
        pairing x y * pairing z y := by
    intro x z y
    exact hphase.polar_add_left
      ⟨x, trivial⟩ ⟨z, trivial⟩ ⟨y, trivial⟩
  have hpower : ∀ x y,
      pairing x y ^ m = 1 := by
    have hkill := sourceZModWord_killed m (n + 1)
      generatorMap hsurj
    intro x y
    rw [← hphase.polar_nsmul_left]
    have hkillTop :
        m • (⟨x, trivial⟩ : (⊤ : AddSubgroup A)) = 0 := by
      ext
      exact hkill x
    rw [hkillTop]
    exact hzero y
  have hrootComplex : IsPrimitiveRoot
      (embedding root) m :=
    hroot.map_of_injective
      (f := embedding) (RingHom.injective embedding)
  obtain ⟨projection, hpair, hgramLaw,
      hshiftKer, hsurjNext⟩ :=
    exists_primePowerCyclicSource_survivingSpan
      p a n hp ha pivot generatorMap hsurj
      pairing hzero hadd hpower
      (embedding root) hrootComplex
      rows hrows hsourceGram hself
  let includeBlock := sourceWordSelectedBlockHom
    (primePowerCyclicSourceWord
      m n pivot generatorMap)
  let selected : Fin 1 → A := fun _ =>
    generatorMap
      (groupCopyCyclicUnit m (n + 1) pivot)
  have hinclude : ∀ j : Fin 1,
      includeBlock (Pi.single j 1) = selected j := by
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst j
    have hword :
        (Pi.single (0 : Fin 1) 1 :
          Fin 1 → ZMod m) =
        groupCopyCyclicUnit m 1 0 := by
      funext i
      fin_cases i
      simp [groupCopyCyclicUnit]
    rw [hword]
    exact primePowerCyclicSourceWord_pivot
      m n pivot generatorMap
  let gram : Matrix (Fin 1) (Fin 1) (ZMod m) :=
    fun _ _ => primePowerGramRead rows pivot.val pivot.val
  have hgramUnit : IsUnit gram := by
    apply (Matrix.isUnit_iff_isUnit_det gram).2
    rw [Matrix.det_fin_one]
    exact hself
  have hnextNondegenerate :=
    GroupCopyQuadraticPhase.unitGram_kernel_radical_eq_bot
      hphase hzeroRadical m hm (embedding root)
      selected includeBlock hinclude projection
      hpair gram hgramUnit hgramLaw
  let nextWord := unitGramShiftedSurvivorHom
    (primePowerCyclicSourceWord
      m n pivot generatorMap)
    projection
    (primePowerPhysicalCyclicShiftVectorHom
      p a hp ha n pivot rows) hshiftKer
  have hsourceState :=
    Presentation.quadraticSchurCyclicStep_source_state P
      phase hphase embedding p a n hp ha root
      hrootComplex.pow_eq_one pivot generatorMap
      rows phases hrows hphases hsymm hself
      hphaseRows hsourceGram
  have hshape := P.quadraticSchurCyclicStepProgram_shape
    p a hp ha root (n + 1) pivot.val
    rows phases hrows hphases pivot.isLt
  have hsymmNext : PrimePowerSymmetricGramWord
      ((P.quadraticSchurCyclicStepProgram
        p a hp ha root).run
          (pivot.val, (rows, phases))).1 := by
    rw [P.quadraticSchurCyclicStepProgram_run]
    exact primePowerSchurMatrixProgram_symmetric
      p a (n + 1) pivot.val hp ha
      rows hrows hsymm pivot.isLt
  refine ⟨projection, hshiftKer,
    hshape.1, hshape.2, hsymmNext,
    GroupCopyQuadraticPhase.restrict_top_kernel
      hphase projection,
    hnextNondegenerate,
    hsurjNext, ?_, ?_⟩
  · change
      ((P.quadraticSchurCyclicStepProgram
        p a hp ha root).run
          (pivot.val, (rows, phases))).2.map embedding =
      List.ofFn (fun i : Fin n =>
        phase (nextWord
          (groupCopyCyclicUnit m n i)).val)
    simpa only [nextWord,
      unitGramShiftedSurvivorHom_val] using
      hsourceState.1
  · intro i j
    change groupCopyPolarization
      (⊤ : AddSubgroup projection.ker)
      (fun x => phase x.val.val)
      ⟨nextWord (groupCopyCyclicUnit m n i), trivial⟩
      ⟨nextWord (groupCopyCyclicUnit m n j), trivial⟩ = _
    change groupCopyPolarization
      (⊤ : AddSubgroup A)
      (fun x => phase x.val)
      ⟨(nextWord (groupCopyCyclicUnit m n i)).val,
        trivial⟩
      ⟨(nextWord (groupCopyCyclicUnit m n j)).val,
        trivial⟩ = _
    simpa only [nextWord,
      unitGramShiftedSurvivorHom_val] using
      hsourceState.2 i j

/-- With an invertible pair pivot block, the pair Schur step yields a square symmetric Gram word
    and phases describing the phase restricted to the kernel of a two-block projection: the
    restriction is nondegenerate, the shifted survivors generate the kernel, and the new phases and
    polarizations match the step's output. -/
theorem Presentation.exists_pairSource_kernelState
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (hzeroRadical : hphase.radical = ⊥)
    (embedding : P.K →+* ℂ)
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : IsPrimitiveRoot root (p ^ a))
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (rows : List (List ℕ)) (phases : List P.K)
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 2) rows)
    (hphases : phases.length = n + 2)
    (hsymm : PrimePowerSymmetricGramWord rows)
    (hdet : IsUnit
      ((primePowerGramRead rows first.val first.val :
          ZMod (p ^ a)) *
        primePowerGramRead rows second.val second.val -
        (primePowerGramRead rows first.val second.val :
          ZMod (p ^ a)) *
        primePowerGramRead rows first.val second.val))
    (hphaseRows : ∀ i : Fin (n + 2),
      embedding phases[i.val] =
        phase (generatorMap
          (groupCopyCyclicUnit
            (p ^ a) (n + 2) i)))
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
    ∃ projection : A →+ (Fin 2 → ZMod (p ^ a)),
      ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
        projection
          ((primePowerPairSourceWord
            (p ^ a) n first second hdistinct generatorMap)
            (primePowerPhysicalPairShiftHom
              p a hp ha n first second hdistinct
              rows c, c)) = 0,
      let nextWord := unitGramShiftedSurvivorHom
        (primePowerPairSourceWord
          (p ^ a) n first second hdistinct generatorMap)
        projection
        (primePowerPhysicalPairShiftHom
          p a hp ha n first second hdistinct rows)
        hshiftKer
      let next := (P.quadraticSchurPairStepProgram
        p a hp ha root).run
          ((first.val, second.val), (rows, phases))
      PrimePowerSquareGramWord (p ^ a) n next.1 ∧
      next.2.length = n ∧
      PrimePowerSymmetricGramWord next.1 ∧
      GroupCopyQuadraticPhase
        (⊤ : AddSubgroup projection.ker)
        (fun x => phase x.val.val) ∧
      (GroupCopyQuadraticPhase.restrict_top_kernel
        hphase projection).radical = ⊥ ∧
      Function.Surjective nextWord ∧
      next.2.map embedding =
        List.ofFn (fun i : Fin n =>
          phase (nextWord
            (groupCopyCyclicUnit (p ^ a) n i)).val) ∧
      ∀ i j : Fin n,
        groupCopyPolarization
          (⊤ : AddSubgroup projection.ker)
          (fun x => phase x.val.val)
          ⟨nextWord
            (groupCopyCyclicUnit (p ^ a) n i), trivial⟩
          ⟨nextWord
            (groupCopyCyclicUnit (p ^ a) n j), trivial⟩ =
          (embedding root) ^
            primePowerGramRead next.1 i.val j.val := by
  let m := p ^ a
  have hm : 0 < m := pow_pos hp.pos a
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let pairing : A → A → ℂ := fun x y =>
    groupCopyPolarization (⊤ : AddSubgroup A)
      (fun z => phase z.val)
      ⟨x, trivial⟩ ⟨y, trivial⟩
  have hphaseZero : phase (0 : A) = 1 :=
    hphase.at_zero
  have hzero : ∀ y, pairing 0 y = 1 := by
    intro y
    have hy : phase y ≠ 0 :=
      hphase.ne_zero ⟨y, trivial⟩
    simp [pairing, groupCopyPolarization,
      hphaseZero, hy]
  have hadd : ∀ x z y,
      pairing (x + z) y =
        pairing x y * pairing z y := by
    intro x z y
    exact hphase.polar_add_left
      ⟨x, trivial⟩ ⟨z, trivial⟩ ⟨y, trivial⟩
  have hpower : ∀ x y,
      pairing x y ^ m = 1 := by
    have hkill := sourceZModWord_killed m (n + 2)
      generatorMap hsurj
    intro x y
    rw [← hphase.polar_nsmul_left]
    have hkillTop :
        m • (⟨x, trivial⟩ : (⊤ : AddSubgroup A)) = 0 := by
      ext
      exact hkill x
    rw [hkillTop]
    exact hzero y
  have hrootComplex : IsPrimitiveRoot
      (embedding root) m :=
    hroot.map_of_injective
      (f := embedding) (RingHom.injective embedding)
  obtain ⟨projection, hpair, hgramLaw,
      hshiftKer, hsurjNext⟩ :=
    exists_primePowerPairSource_survivingSpan
      p a n hp ha first second hdistinct
      generatorMap hsurj pairing hzero hadd hpower
      (embedding root) hrootComplex rows hrows hsymm
      hsourceGram hdet
  let includeBlock := sourceWordSelectedBlockHom
    (primePowerPairSourceWord
      m n first second hdistinct generatorMap)
  let selected : Fin 2 → A :=
    ![generatorMap
        (groupCopyCyclicUnit m (n + 2) first),
      generatorMap
        (groupCopyCyclicUnit m (n + 2) second)]
  have hinclude : ∀ j : Fin 2,
      includeBlock (Pi.single j 1) = selected j := by
    intro j
    fin_cases j
    · change includeBlock (Pi.single 0 1) = selected 0
      have hword :
          (Pi.single (0 : Fin 2) 1 :
            Fin 2 → ZMod m) =
          groupCopyCyclicUnit m 2 0 := by
        funext i
        fin_cases i <;> simp [groupCopyCyclicUnit]
      rw [hword]
      exact primePowerPairSourceWord_first
        m n first second hdistinct generatorMap
    · change includeBlock (Pi.single 1 1) = selected 1
      have hword :
          (Pi.single (1 : Fin 2) 1 :
            Fin 2 → ZMod m) =
          groupCopyCyclicUnit m 2 1 := by
        funext i
        fin_cases i <;> simp [groupCopyCyclicUnit]
      rw [hword]
      exact primePowerPairSourceWord_second
        m n first second hdistinct generatorMap
  let b : ZMod m :=
    primePowerGramRead rows first.val first.val
  let c : ZMod m :=
    primePowerGramRead rows first.val second.val
  let d' : ZMod m :=
    primePowerGramRead rows second.val second.val
  let gram : Matrix (Fin 2) (Fin 2) (ZMod m) :=
    !![b, c; c, d']
  have hgramUnit : IsUnit gram := by
    apply (Matrix.isUnit_iff_isUnit_det gram).2
    rw [Matrix.det_fin_two]
    simpa [gram, b, c, d'] using hdet
  have hnextNondegenerate :=
    GroupCopyQuadraticPhase.unitGram_kernel_radical_eq_bot
      hphase hzeroRadical m hm (embedding root)
      selected includeBlock hinclude projection
      hpair gram hgramUnit hgramLaw
  let nextWord := unitGramShiftedSurvivorHom
    (primePowerPairSourceWord
      m n first second hdistinct generatorMap)
    projection
    (primePowerPhysicalPairShiftHom
      p a hp ha n first second hdistinct rows)
    hshiftKer
  have hsourceState :=
    Presentation.quadraticSchurPairStep_source_state P
      phase hphase embedding p a n hp ha root
      hrootComplex.pow_eq_one first second hdistinct
      generatorMap rows phases hrows hphases hsymm
      hdet hphaseRows hsourceGram
  have hshape := P.quadraticSchurPairStepProgram_shape
    p a hp ha root (n + 2) first.val second.val
    rows phases hrows hphases first.isLt
    second.isLt (by
      intro h
      exact hdistinct (Fin.ext h))
  have hsymmNext : PrimePowerSymmetricGramWord
      ((P.quadraticSchurPairStepProgram
        p a hp ha root).run
          ((first.val, second.val), (rows, phases))).1 := by
    rw [P.quadraticSchurPairStepProgram_run]
    exact primePowerPairSchurMatrixProgram_symmetric
      p a (n + 2) first.val second.val hp ha
      rows hrows hsymm first.isLt second.isLt
      (by
        intro h
        exact hdistinct (Fin.ext h))
  refine ⟨projection, hshiftKer,
    hshape.1, hshape.2, hsymmNext,
    GroupCopyQuadraticPhase.restrict_top_kernel
      hphase projection,
    hnextNondegenerate,
    hsurjNext, ?_, ?_⟩
  · change
      ((P.quadraticSchurPairStepProgram
        p a hp ha root).run
          ((first.val, second.val), (rows, phases))).2.map
            embedding =
      List.ofFn (fun i : Fin n =>
        phase (nextWord
          (groupCopyCyclicUnit m n i)).val)
    simpa only [nextWord,
      unitGramShiftedSurvivorHom_val] using
      hsourceState.1
  · intro i j
    change groupCopyPolarization
      (⊤ : AddSubgroup projection.ker)
      (fun x => phase x.val.val)
      ⟨nextWord (groupCopyCyclicUnit m n i), trivial⟩
      ⟨nextWord (groupCopyCyclicUnit m n j), trivial⟩ = _
    change groupCopyPolarization
      (⊤ : AddSubgroup A)
      (fun x => phase x.val)
      ⟨(nextWord (groupCopyCyclicUnit m n i)).val,
        trivial⟩
      ⟨(nextWord (groupCopyCyclicUnit m n j)).val,
        trivial⟩ = _
    simpa only [nextWord,
      unitGramShiftedSurvivorHom_val] using
      hsourceState.2 i j

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
