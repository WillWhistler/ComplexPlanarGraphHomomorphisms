module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramCanonicalRadicalProgram
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGram
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPolarDual

/-!
# From a numeric Gram row kernel to the semantic quadratic radical

An accepted numeric Gram entry is an exponent of a fixed primitive
root and denotes the polarization of the corresponding two semantic
generators. Under a surjective additive generator lift, the printed
row equations then characterize the semantic polar radical.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open scoped Classical BigOperators

private theorem root_pow_one_iff_zmod_zero
    (modulus : ℕ) (root : ℂ)
    (hroot : IsPrimitiveRoot root modulus)
    (exponent : ℕ) :
    root ^ exponent = 1 ↔
      (exponent : ZMod modulus) = 0 := by
  rw [hroot.pow_eq_one_iff_dvd,
    ZMod.natCast_eq_zero_iff]

/-- A complex quadratic polarization is symmetric. -/
private theorem groupCopyPolarization_comm
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (left right : L) :
    groupCopyPolarization L phase left right =
      groupCopyPolarization L phase right left := by
  simp [groupCopyPolarization, add_comm, mul_comm]

private theorem addChar_sum_eq_prod
    {A M I : Type*} [AddCommMonoid A] [CommMonoid M]
    (character : AddChar A M)
    (indices : Finset I) (summands : I → A) :
    character (∑ i ∈ indices, summands i) =
      ∏ i ∈ indices, character (summands i) := by
  induction indices using Finset.induction_on with
  | empty => simp
  | @insert index rest hnot ih =>
      simp [Finset.sum_insert hnot,
        Finset.prod_insert hnot,
        character.map_add_eq_mul, ih]

private theorem cyclicCoefficient_decompose
    (modulus width : ℕ) [NeZero modulus]
    (coefficients : Fin width → ZMod modulus) :
    coefficients =
      ∑ i : Fin width,
        (coefficients i).val •
          groupCopyCyclicUnit modulus width i := by
  calc
    coefficients = ∑ i : Fin width,
        (coefficients i) •
          groupCopyCyclicUnit modulus width i :=
      pi_eq_sum_univ coefficients
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← ZMod.natCast_zmod_val (coefficients i)]
      funext coordinate
      simp [groupCopyCyclicUnit, ZMod.cast_id]

/-- A surjective generator presentation lets the quadratic radical
be tested against only its cyclic unit generators. -/
theorem groupCopyQuadraticPhase_mem_radical_iff_generators
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus width : ℕ) [NeZero modulus]
    (generatorMap :
      (Fin width → ZMod modulus) →+ L)
    (hsurjective : Function.Surjective generatorMap)
    (x : L) :
    x ∈ hphase.radical ↔
      ∀ row : Fin width,
        groupCopyPolarization L phase
          (generatorMap (groupCopyCyclicUnit
            modulus width row)) x = 1 := by
  constructor
  · intro hx row
    rw [groupCopyPolarization_comm]
    exact (hphase.mem_radical_iff_polar x).mp hx
      (generatorMap (groupCopyCyclicUnit
        modulus width row))
  · intro hunit
    apply (hphase.mem_radical_iff_polar x).mpr
    intro y
    obtain ⟨coefficients, rfl⟩ := hsurjective y
    let character : AddChar (Fin width → ZMod modulus) ℂ :=
      (hphase.polarAddChar x).compAddMonoidHom generatorMap
    have hcharacterUnit (row : Fin width) :
        character (groupCopyCyclicUnit
          modulus width row) = 1 := by
      change groupCopyPolarization L phase x
        (generatorMap (groupCopyCyclicUnit
          modulus width row)) = 1
      rw [groupCopyPolarization_comm]
      exact hunit row
    change character coefficients = 1
    rw [cyclicCoefficient_decompose modulus width coefficients]
    rw [addChar_sum_eq_prod character Finset.univ]
    apply Finset.prod_eq_one
    intro row _
    change character ((coefficients row).val •
      groupCopyCyclicUnit modulus width row) = 1
    rw [AddChar.map_nsmul_eq_pow,
      hcharacterUnit]
    simp

/-- The left unit-vector specialization of the checked complete
Gram formula. The modulus-one case is handled separately because
the unit coefficient itself is zero there. -/
theorem groupCopyGeneratorGram_unitLeft_formula
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus width : ℕ) (hmodulus : 1 < modulus)
    (generatorMap :
      (Fin width → ZMod modulus) →+ L)
    (row : Fin width)
    (coefficients : Fin width → ZMod modulus) :
    groupCopyPolarization L phase
        (generatorMap (groupCopyCyclicUnit modulus width row))
        (generatorMap coefficients) =
      ∏ column : Fin width,
        groupCopyGeneratorGram L phase modulus width
          generatorMap row column ^ (coefficients column).val := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt (by omega : 0 < modulus)⟩
  letI : Fact (1 < modulus) := ⟨hmodulus⟩
  have h := groupCopyGeneratorGram_polar_formula
    L phase hphase modulus width generatorMap
    (groupCopyCyclicUnit modulus width row) coefficients
  rw [h]
  calc
    (∏ i : Fin width,
        ∏ j : Fin width,
          groupCopyGeneratorGram L phase modulus width
              generatorMap i j ^
            ((groupCopyCyclicUnit modulus width row i).val *
              (coefficients j).val)) =
      ∏ i : Fin width,
        if row = i then
          ∏ j : Fin width,
            groupCopyGeneratorGram L phase modulus width
              generatorMap row j ^ (coefficients j).val
        else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : row = i
      · subst i
        simp [groupCopyCyclicUnit, ZMod.val_one]
      · simp [groupCopyCyclicUnit, hi]
    _ = ∏ column : Fin width,
        groupCopyGeneratorGram L phase modulus width
          generatorMap row column ^
            (coefficients column).val := by simp

/-- One numeric row vanishes exactly when its semantic polarization
against the corresponding unit generator is one. -/
theorem gramTypedRowHom_zero_iff_unitLeft_polar_one
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus width : ℕ) (hmodulus : 1 < modulus)
    (root : ℂ) (hroot : IsPrimitiveRoot root modulus)
    (rows : List (List ℕ))
    (generatorMap :
      (Fin width → ZMod modulus) →+ L)
    (hentries : ∀ row column : Fin width,
      groupCopyGeneratorGram L phase modulus width
        generatorMap row column =
      root ^ ((rows[row.val]?.getD [])[column.val]?.getD 0))
    (coefficients : Fin width → ZMod modulus)
    (row : Fin width) :
    gramTypedRowHom modulus width rows coefficients row = 0 ↔
      groupCopyPolarization L phase
        (generatorMap (groupCopyCyclicUnit
          modulus width row))
        (generatorMap coefficients) = 1 := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt (by omega : 0 < modulus)⟩
  let exponent : ℕ := ∑ column : Fin width,
    ((rows[row.val]?.getD [])[column.val]?.getD 0) *
      (coefficients column).val
  have hcast : (exponent : ZMod modulus) =
      gramTypedRowHom modulus width rows coefficients row := by
    simp [exponent, gramTypedRowHom]
  have hpolar : groupCopyPolarization L phase
        (generatorMap (groupCopyCyclicUnit
          modulus width row))
        (generatorMap coefficients) =
      root ^ exponent := by
    rw [groupCopyGeneratorGram_unitLeft_formula
      L phase hphase modulus width hmodulus
      generatorMap row coefficients]
    calc
      (∏ column : Fin width,
          groupCopyGeneratorGram L phase modulus width
            generatorMap row column ^
              (coefficients column).val) =
        ∏ column : Fin width,
          root ^ (((rows[row.val]?.getD [])[column.val]?.getD 0) *
              (coefficients column).val) := by
        apply Finset.prod_congr rfl
        intro column _
        rw [hentries row column, pow_mul]
      _ = root ^ exponent := by
        exact Finset.prod_pow_eq_pow_sum
          Finset.univ
          (fun column : Fin width =>
            ((rows[row.val]?.getD [])[column.val]?.getD 0) *
              (coefficients column).val) root
  calc
    gramTypedRowHom modulus width rows coefficients row = 0 ↔
        (exponent : ZMod modulus) = 0 := by rw [hcast]
    _ ↔ root ^ exponent = 1 :=
      (root_pow_one_iff_zmod_zero modulus root
        hroot exponent).symm
    _ ↔ groupCopyPolarization L phase
        (generatorMap (groupCopyCyclicUnit
          modulus width row))
        (generatorMap coefficients) = 1 := by rw [hpolar]

/-- The complete accepted numeric Gram row kernel is exactly the
preimage of the semantic quadratic radical under a surjective Smith
generator lift. The modulus-one coefficient group is included. -/
theorem gramTypedRowHom_ker_iff_semantic_radical
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus width : ℕ) (hpositive : 0 < modulus)
    (root : ℂ) (hroot : IsPrimitiveRoot root modulus)
    (rows : List (List ℕ))
    (generatorMap :
      (Fin width → ZMod modulus) →+ L)
    (hsurjective : Function.Surjective generatorMap)
    (hentries : ∀ row column : Fin width,
      groupCopyGeneratorGram L phase modulus width
        generatorMap row column =
      root ^ ((rows[row.val]?.getD [])[column.val]?.getD 0))
    (coefficients : Fin width → ZMod modulus) :
    gramTypedRowHom modulus width rows coefficients = 0 ↔
      generatorMap coefficients ∈ hphase.radical := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  by_cases hone : modulus = 1
  · subst modulus
    have hcoeff : coefficients = 0 := Subsingleton.elim _ _
    rw [hcoeff]
    simp
  · have hmodulus : 1 < modulus := by omega
    rw [groupCopyQuadraticPhase_mem_radical_iff_generators
      L phase hphase modulus width generatorMap hsurjective]
    constructor
    · intro hzero row
      have hrow := congrFun hzero row
      exact (gramTypedRowHom_zero_iff_unitLeft_polar_one
        L phase hphase modulus width hmodulus
        root hroot rows generatorMap hentries
        coefficients row).mp (by simpa using hrow)
    · intro hrows
      funext row
      exact (gramTypedRowHom_zero_iff_unitLeft_polar_one
        L phase hphase modulus width hmodulus
        root hroot rows generatorMap hentries
        coefficients row).mpr (hrows row)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
