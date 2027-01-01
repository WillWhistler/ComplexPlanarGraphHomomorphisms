module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithGeneratorKernelPrimePowerCount
public import Mathlib.Data.Fintype.Card

/-!
# Fixed-factor CRT generator-relation counter

The factors and their coprimality certificates are fixed program
parameters. Each component machine reads the same physical printed
generator list and reduces numeric entries modulo its prime power.
Multiplication of the component counts is exact by typed CRT.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

abbrev N_finiteNetworkCyclicSmithGeneratorKernelFixedCRTCount := natBitEncoding

/-- One fixed prime-power component of the ambient cyclic modulus. -/
structure GeneratorKernelPrimePowerFactor where
  prime : ℕ
  exponent : ℕ
  prime_spec : prime.Prime
  exponent_pos : 0 < exponent

/-- The modulus `p^e` of a prime-power factor. -/
def GeneratorKernelPrimePowerFactor.modulus
    (factor : GeneratorKernelPrimePowerFactor) : ℕ :=
  factor.prime ^ factor.exponent

/-- The modulus of a prime-power factor is positive. -/
theorem GeneratorKernelPrimePowerFactor.modulus_pos
    (factor : GeneratorKernelPrimePowerFactor) :
    0 < factor.modulus :=
  pow_pos factor.prime_spec.pos factor.exponent

/-- Product of the fixed prime-power moduli, including the empty
product modulus one. -/
def generatorKernelFactorProduct :
    List GeneratorKernelPrimePowerFactor → ℕ
  | [] => 1
  | factor :: tail =>
      factor.modulus * generatorKernelFactorProduct tail

/-- The product of the generator kernel factors is positive. -/
theorem generatorKernelFactorProduct_pos
    (factors : List GeneratorKernelPrimePowerFactor) :
    0 < generatorKernelFactorProduct factors := by
  induction factors with
  | nil => decide
  | cons factor tail ih =>
      exact Nat.mul_pos factor.modulus_pos ih

/-- Each factor is coprime to the product of all later factors. This
is the exact certificate used by the recursive CRT proof. -/
def GeneratorKernelFactorCompatible :
    List GeneratorKernelPrimePowerFactor → Prop
  | [] => True
  | factor :: tail =>
      factor.modulus.Coprime
        (generatorKernelFactorProduct tail) ∧
          GeneratorKernelFactorCompatible tail

/-- Standard-TM2 fold over a fixed list of prime-power components.
The list is a fixed program parameter, so this is a fixed composition
of source-paid Smith counters and binary multiplications. -/
noncomputable def generatorKernelFixedFactorCountProgram :
    (factors : List GeneratorKernelPrimePowerFactor) →
      Program CosetWord ℕ cosetEncoding N_finiteNetworkCyclicSmithGeneratorKernelFixedCRTCount
  | [] => constant cosetEncoding N_finiteNetworkCyclicSmithGeneratorKernelFixedCRTCount 1
  | factor :: tail =>
      multiplication.comp
        ((primePowerCosetGeneratorKernelCountProgram
          factor.prime factor.exponent factor.modulus_pos).fanout
            (generatorKernelFixedFactorCountProgram tail))

/-- With no prime power factors the kernel count is one. -/
@[simp] theorem generatorKernelFixedFactorCountProgram_run_nil
    (coset : CosetWord) :
    (generatorKernelFixedFactorCountProgram []).run coset = 1 := by
  simp [generatorKernelFixedFactorCountProgram]

/-- The kernel count is multiplicative over the prime power factors. -/
@[simp] theorem generatorKernelFixedFactorCountProgram_run_cons
    (factor : GeneratorKernelPrimePowerFactor)
    (tail : List GeneratorKernelPrimePowerFactor)
    (coset : CosetWord) :
    (generatorKernelFixedFactorCountProgram
      (factor :: tail)).run coset =
      (primePowerCosetGeneratorKernelCountProgram
        factor.prime factor.exponent
        factor.modulus_pos).run coset *
          (generatorKernelFixedFactorCountProgram tail).run
            coset := by
  simp only [generatorKernelFixedFactorCountProgram,
    Program.comp_run, Program.fanout_run, multiplication_run]

/-- Exact kernel cardinality over the product modulus. The same
original physical word is passed to every prime-power machine. -/
theorem generatorKernelFixedFactorCountProgram_exact
    (factors : List GeneratorKernelPrimePowerFactor)
    (hcompatible : GeneratorKernelFactorCompatible factors)
    (coset : CosetWord)
    (hwidth : coset.2.1.length = coset.1) :
    (generatorKernelFixedFactorCountProgram factors).run coset =
      Nat.card
        (cosetTypedGeneratorHom
          (generatorKernelFactorProduct factors) coset).ker := by
  induction factors with
  | nil =>
      change (generatorKernelFixedFactorCountProgram []).run
        coset = Nat.card (cosetTypedGeneratorHom 1 coset).ker
      rw [generatorKernelFixedFactorCountProgram_run_nil]
      symm
      exact Nat.card_eq_one_iff_unique.mpr
        ⟨inferInstance, ⟨⟨0, by simp⟩⟩⟩
  | cons factor tail ih =>
      obtain ⟨hcoprime, htail⟩ := hcompatible
      let m := factor.modulus
      let n := generatorKernelFactorProduct tail
      have hm : 0 < m := factor.modulus_pos
      have hn : 0 < n := generatorKernelFactorProduct_pos tail
      letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
      letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
      letI : NeZero (factor.prime ^ factor.exponent) :=
        ⟨Nat.ne_of_gt
          (pow_pos factor.prime_spec.pos factor.exponent)⟩
      letI : NeZero (m * n) :=
        ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
      have hprime :=
        primePowerCosetGeneratorKernelCountProgram_exact
          factor.prime factor.exponent factor.prime_spec
          factor.exponent_pos coset hwidth
      have htailCount := ih htail
      have hcrt := cosetTypedGeneratorHom_crtKernelCard
        m n hcoprime hm hn coset
      have hprimeNat :
          (primePowerCosetGeneratorKernelCountProgram
            factor.prime factor.exponent
              factor.modulus_pos).run coset =
            Nat.card (cosetTypedGeneratorHom m coset).ker := by
        change _ = Nat.card
          (cosetTypedGeneratorHom
            (factor.prime ^ factor.exponent) coset).ker
        simpa only [Nat.card_eq_fintype_card] using hprime
      have hcrtNat :
          Nat.card (cosetTypedGeneratorHom (m * n) coset).ker =
            Nat.card (cosetTypedGeneratorHom m coset).ker *
              Nat.card (cosetTypedGeneratorHom n coset).ker := by
        simpa only [Nat.card_eq_fintype_card] using hcrt
      calc
        (generatorKernelFixedFactorCountProgram
            (factor :: tail)).run coset =
          (primePowerCosetGeneratorKernelCountProgram
              factor.prime factor.exponent
              factor.modulus_pos).run coset *
            (generatorKernelFixedFactorCountProgram tail).run
              coset :=
          generatorKernelFixedFactorCountProgram_run_cons
            factor tail coset
        _ = Nat.card
              (cosetTypedGeneratorHom m coset).ker *
            Nat.card
              (cosetTypedGeneratorHom n coset).ker := by
          rw [hprimeNat, htailCount]
        _ = Nat.card
              (cosetTypedGeneratorHom
                (generatorKernelFactorProduct
                  (factor :: tail)) coset).ker := by
          change Nat.card (cosetTypedGeneratorHom m coset).ker *
            Nat.card (cosetTypedGeneratorHom n coset).ker =
              Nat.card
                (cosetTypedGeneratorHom (m * n) coset).ker
          exact hcrtNat.symm

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
