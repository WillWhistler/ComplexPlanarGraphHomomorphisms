module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerCyclicSourceProjection
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerComplexSourceProjection
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPaidBlockSum
public import SymPlGH.Core.Finite.FiniteUnitGramOrthogonalSplit
public import SymPlGH.Core.Finite.FinitePrimaryPrintedBlockCardinality
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGramSymmetry

/-!
# Exact factor and survivor span at a source-presented cyclic pivot

This theorem joins the source-derived additive pairing projection,
the paid Schur survivor word, and exact orthogonal quadratic-sum
factorization. The printed block's field value is supplied as an
explicit source premise, so the result applies to any exact direct
cyclic block program.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open scoped Classical Matrix BigOperators

/-- With a unit pivot on the diagonal of the Gram word, there is a homomorphism to one cyclic block
    whose kernel has at most half the size of the group, onto which the shifted survivors map
    surjectively, and the phase sum over the group is the printed block value times the phase sum
    over that kernel. -/
theorem exists_primePowerCyclicSource_exactFactor
    {A K : Type*} [AddCommGroup A] [Fintype A]
    [CommRing K]
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup A) (fun x => phase x.val))
    (embedding : K →+* ℂ)
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    [NeZero (p ^ a)]
    (pivot : Fin (n + 1))
    (generatorMap :
      (Fin (n + 1) → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (root : ℂ) (hroot : IsPrimitiveRoot root (p ^ a))
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 1) rows)
    (hsourceGram : ∀ i j : Fin (n + 1),
      groupCopyPolarization
        (⊤ : AddSubgroup A)
        (fun x => phase x.val)
        ⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 1) i),
          trivial⟩
        ⟨generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 1) j),
          trivial⟩ =
        root ^ primePowerGramRead rows i.val j.val)
    (hself : IsUnit
      (primePowerGramRead rows pivot.val pivot.val :
        ZMod (p ^ a)))
    (printed : K)
    (hprinted : embedding printed =
      ∑ coefficients : Fin 1 → ZMod (p ^ a),
        phase
          (sourceWordSelectedBlockHom
            (primePowerCyclicSourceWord
              (p ^ a) n pivot generatorMap)
            coefficients)) :
    letI : DecidableEq (ZMod (p ^ a)) := Classical.decEq _
    ∃ pairWithBlock : A →+
        (Fin 1 → ZMod (p ^ a)),
      ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
          pairWithBlock
            ((primePowerCyclicSourceWord
              (p ^ a) n pivot generatorMap)
              (primePowerPhysicalCyclicShiftVectorHom
                p a hp ha n pivot rows c, c)) = 0,
        Function.Surjective
          (unitGramShiftedSurvivorHom
            (primePowerCyclicSourceWord
              (p ^ a) n pivot generatorMap)
            pairWithBlock
            (primePowerPhysicalCyclicShiftVectorHom
              p a hp ha n pivot rows)
            hshiftKer) ∧
        2 * Nat.card pairWithBlock.ker ≤ Nat.card A ∧
        (∑ x : A, phase x) =
          embedding printed *
            ∑ remainder : pairWithBlock.ker,
              phase remainder.val := by
  classical
  let m := p ^ a
  have hm : 0 < m := pow_pos hp.pos a
  let word := primePowerCyclicSourceWord
    m n pivot generatorMap
  let includeBlock := sourceWordSelectedBlockHom word
  let pairing : A → A → ℂ := fun x y =>
    groupCopyPolarization (⊤ : AddSubgroup A)
      (fun z => phase z.val)
      ⟨x, trivial⟩ ⟨y, trivial⟩
  have hzero : ∀ y, pairing 0 y = 1 := by
    intro y
    have hy : phase y ≠ 0 :=
      hphase.ne_zero ⟨y, trivial⟩
    have hphaseZero : phase (0 : A) = 1 :=
      hphase.at_zero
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
  obtain ⟨pairWithBlock, hpair, hgramLaw,
      hshiftKer, hsurjLower⟩ :=
    exists_primePowerCyclicSource_survivingSpan
      p a n hp ha pivot generatorMap hsurj
      pairing hzero hadd hpower root hroot
      rows hrows hsourceGram hself
  let gram : Matrix (Fin 1) (Fin 1) (ZMod m) :=
    fun _ _ => primePowerGramRead rows pivot.val pivot.val
  have hgramUnit : IsUnit gram := by
    apply (Matrix.isUnit_iff_isUnit_det gram).2
    rw [Matrix.det_fin_one]
    exact hself
  have hinclude : ∀ j : Fin 1,
      includeBlock (Pi.single j 1) =
        generatorMap
          (groupCopyCyclicUnit m (n + 1) pivot) := by
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst j
    have hword : (Pi.single (0 : Fin 1) 1 :
        Fin 1 → ZMod m) =
        groupCopyCyclicUnit m 1 0 := by
      funext i
      fin_cases i
      simp [groupCopyCyclicUnit]
    rw [hword]
    exact primePowerCyclicSourceWord_pivot
      m n pivot generatorMap
  have hzeroRight : ∀ x, pairing x 0 = 1 := by
    intro x
    have hx : phase x ≠ 0 :=
      hphase.ne_zero ⟨x, trivial⟩
    have hphaseZero : phase (0 : A) = 1 :=
      hphase.at_zero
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
        m hm root
        (fun _ : Fin 1 =>
          generatorMap
            (groupCopyCyclicUnit m (n + 1) pivot))
        includeBlock hinclude pairing
        hzeroRight haddRight pairWithBlock hpair
        remainder hv coefficients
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
          m ^ 1 * Fintype.card pairWithBlock.ker :=
      printedBlock_card_of_addEquiv m 1 (by omega)
        (unitGramOrthogonalAddEquiv
          gram hgramUnit includeBlock pairWithBlock
          hgramLaw)
    have hcardNat :
        Nat.card A =
          m ^ 1 * Nat.card pairWithBlock.ker := by
      simpa only [Nat.card_eq_fintype_card] using hcard
    have hblock : 2 ≤ m ^ 1 := by
      simpa only [pow_one] using (show 2 ≤ m by omega)
    rw [hcardNat]
    exact Nat.mul_le_mul_right _ hblock
  · have hfactor := unitGram_quadratic_orthogonal_sum_factor
      gram hgramUnit includeBlock pairWithBlock hgramLaw
      phase hphase horth
    have hprinted' : embedding printed =
        ∑ coefficients : Fin 1 → ZMod m,
          phase (includeBlock coefficients) := hprinted
    rw [← hprinted'] at hfactor
    exact hfactor

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
