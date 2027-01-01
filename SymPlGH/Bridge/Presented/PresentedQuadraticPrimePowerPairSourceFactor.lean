module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerCyclicSourceFactor
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairSourceProjection

/-!
# Exact factor and survivor span at a source-presented pair pivot

The selected two-generator block can have two nonunit diagonal Gram
entries, including at the even prime. A unit determinant supplies the
orthogonal projection, and the paid inverse-block Schur shift spans
its kernel. The block value is an exact direct field sum.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open scoped Classical Matrix BigOperators

/-- A prime power pair source has an exact factor. -/
theorem exists_primePowerPairSource_exactFactor
    {A K : Type*} [AddCommGroup A] [Fintype A]
    [CommRing K]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (embedding : K →+* ℂ)
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    [NeZero (p ^ a)]
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (root : ℂ) (hroot : IsPrimitiveRoot root (p ^ a))
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 2) rows)
    (hsymm : PrimePowerSymmetricGramWord rows)
    (hsourceGram : ∀ i j : Fin (n + 2),
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 2) i),
          trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 2) j),
          trivial⟩ =
        root ^ primePowerGramRead rows i.val j.val)
    (hdet : IsUnit
      ((primePowerGramRead rows first.val first.val :
          ZMod (p ^ a)) *
        primePowerGramRead rows second.val second.val -
        (primePowerGramRead rows first.val second.val :
          ZMod (p ^ a)) *
        primePowerGramRead rows first.val second.val))
    (printed : K)
    (hprinted : embedding printed =
      ∑ coefficients : Fin 2 → ZMod (p ^ a),
        phase
          (sourceWordSelectedBlockHom
            (primePowerPairSourceWord
              (p ^ a) n first second hdistinct
              generatorMap)
            coefficients)) :
    letI : DecidableEq (ZMod (p ^ a)) := Classical.decEq _
    ∃ pairWithBlock : A →+
        (Fin 2 → ZMod (p ^ a)),
      ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
          pairWithBlock
            ((primePowerPairSourceWord
              (p ^ a) n first second hdistinct
              generatorMap)
              (primePowerPhysicalPairShiftHom
                p a hp ha n first second hdistinct
                rows c, c)) = 0,
        Function.Surjective
          (unitGramShiftedSurvivorHom
            (primePowerPairSourceWord
              (p ^ a) n first second hdistinct
              generatorMap)
            pairWithBlock
            (primePowerPhysicalPairShiftHom
              p a hp ha n first second hdistinct
              rows)
            hshiftKer) ∧
        2 * Nat.card pairWithBlock.ker ≤ Nat.card A ∧
        (∑ x : A, phase x) =
          embedding printed *
            ∑ remainder : pairWithBlock.ker,
              phase remainder.val := by
  classical
  let m := p ^ a
  have hm : 0 < m := pow_pos hp.pos a
  let word := primePowerPairSourceWord
    m n first second hdistinct generatorMap
  let includeBlock := sourceWordSelectedBlockHom word
  let selected : Fin 2 → A :=
    ![generatorMap
        (groupCopyCyclicUnit m (n + 2) first),
      generatorMap
        (groupCopyCyclicUnit m (n + 2) second)]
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
  obtain ⟨pairWithBlock, hpair, hgramLaw,
      hshiftKer, hsurjLower⟩ :=
    exists_primePowerPairSource_survivingSpan
      p a n hp ha first second hdistinct
      generatorMap hsurj pairing hzero hadd hpower
      root hroot rows hrows hsymm hsourceGram hdet
  let b : ZMod m :=
    primePowerGramRead rows first.val first.val
  let c : ZMod m :=
    primePowerGramRead rows first.val second.val
  let d : ZMod m :=
    primePowerGramRead rows second.val second.val
  let gram : Matrix (Fin 2) (Fin 2) (ZMod m) :=
    !![b, c; c, d]
  have hgramUnit : IsUnit gram := by
    apply (Matrix.isUnit_iff_isUnit_det gram).2
    rw [Matrix.det_fin_two]
    simpa [gram, b, c, d] using hdet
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
  have hzeroRight : ∀ x, pairing x 0 = 1 := by
    intro x
    have hx : phase x ≠ 0 :=
      hphase.ne_zero ⟨x, trivial⟩
    simp [pairing, groupCopyPolarization,
      hphaseZero, hx]
  have haddRight : ∀ x y z,
      pairing x (y + z) =
        pairing x y * pairing x z := by
    intro x y z
    exact hphase.polar_add_right
      ⟨x, trivial⟩ ⟨y, trivial⟩ ⟨z, trivial⟩
  have horth : ∀ coefficients remainder,
      pairWithBlock remainder = 0 →
        groupCopyPolarization
          (⊤ : AddSubgroup A)
          (fun x => phase x.val)
          ⟨includeBlock coefficients, trivial⟩
          ⟨remainder, trivial⟩ = 1 := by
    intro coefficients remainder hv
    have hreverse :=
      pairing_one_on_block_of_residue_zero
        m hm root selected includeBlock hinclude
        pairing hzeroRight haddRight pairWithBlock
        hpair remainder hv coefficients
    change pairing (includeBlock coefficients)
      remainder = 1
    rw [show pairing (includeBlock coefficients)
        remainder =
      pairing remainder (includeBlock coefficients) from
        groupCopyPolarization_symm
          (⊤ : AddSubgroup A)
          (fun x => phase x.val)
          ⟨includeBlock coefficients, trivial⟩
          ⟨remainder, trivial⟩]
    exact hreverse
  refine ⟨pairWithBlock, hshiftKer,
    hsurjLower, ?_, ?_⟩
  · have hmodulus : 1 < m :=
      Nat.one_lt_pow (by omega) hp.one_lt
    have hcard :
        Fintype.card A =
          m ^ 2 * Fintype.card pairWithBlock.ker :=
      printedBlock_card_of_addEquiv m 2 (by omega)
        (unitGramOrthogonalAddEquiv
          gram hgramUnit includeBlock pairWithBlock
          hgramLaw)
    have hcardNat :
        Nat.card A =
          m ^ 2 * Nat.card pairWithBlock.ker := by
      simpa only [Nat.card_eq_fintype_card] using hcard
    have hblock : 2 ≤ m ^ 2 := by
      have hpow : 1 < m ^ 2 :=
        Nat.one_lt_pow (by omega) hmodulus
      omega
    rw [hcardNat]
    exact Nat.mul_le_mul_right _ hblock
  · have hfactor := unitGram_quadratic_orthogonal_sum_factor
      gram hgramUnit includeBlock pairWithBlock hgramLaw
      phase hphase horth
    have hprinted' : embedding printed =
        ∑ coefficients : Fin 2 → ZMod m,
          phase (includeBlock coefficients) := hprinted
    rw [← hprinted'] at hfactor
    exact hfactor

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
