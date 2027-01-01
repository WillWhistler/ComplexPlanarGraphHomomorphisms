module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithGeneratorKernelFixedCRTCount
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Canonical fixed prime-power factorization for the CRT counter

The modulus is a fixed palette parameter. Mathlib's finite prime
factorization supplies a constant list of certified prime powers,
whose product is the modulus and whose entries are pairwise coprime.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

abbrev N_finiteNetworkCyclicSmithGeneratorKernelCanonicalFactors := natBitEncoding

/-- The recursive product is the product of the printed factor
moduli. -/
theorem generatorKernelFactorProduct_eq_map_prod
    (factors : List GeneratorKernelPrimePowerFactor) :
    generatorKernelFactorProduct factors =
      (factors.map GeneratorKernelPrimePowerFactor.modulus).prod := by
  induction factors with
  | nil => rfl
  | cons factor tail ih =>
      simp [generatorKernelFactorProduct, ih]

/-- Pairwise coprime fixed prime-power moduli satisfy exactly the
fold-order compatibility certificate of the paid CRT counter. -/
theorem generatorKernelFactorCompatible_of_pairwise
    (factors : List GeneratorKernelPrimePowerFactor)
    (hpairwise : factors.Pairwise
      (fun left right => left.modulus.Coprime right.modulus)) :
    GeneratorKernelFactorCompatible factors := by
  induction factors with
  | nil => trivial
  | cons factor tail ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpairwise
      refine ⟨?_, ih htail⟩
      rw [generatorKernelFactorProduct_eq_map_prod,
        Nat.coprime_list_prod_right_iff]
      intro modulus hmodulus
      obtain ⟨other, hother, rfl⟩ := List.mem_map.mp hmodulus
      exact hhead other hother

/-- One prime in the support of the fixed modulus's factorization,
with its positive multiplicity and primality proofs. -/
def generatorKernelPrimeFactorSpec
    (modulus : ℕ) (hpositive : 0 < modulus)
    (prime : modulus.primeFactors) :
    GeneratorKernelPrimePowerFactor where
  prime := prime.val
  exponent := modulus.factorization prime.val
  prime_spec := Nat.prime_of_mem_primeFactors prime.property
  exponent_pos :=
    (Nat.prime_of_mem_primeFactors prime.property).factorization_pos_of_dvd
      (Nat.ne_of_gt hpositive)
      (Nat.dvd_of_mem_primeFactors prime.property)

/-- The finite list of prime powers is chosen once for this fixed
modulus. It is independent of all later instance inputs. -/
noncomputable def generatorKernelCanonicalFactors
    (modulus : ℕ) (hpositive : 0 < modulus) :
    List GeneratorKernelPrimePowerFactor :=
  (modulus.primeFactors.attach.toList).map
    (generatorKernelPrimeFactorSpec modulus hpositive)

/-- The canonical fixed factors multiply to the original modulus. -/
theorem generatorKernelCanonicalFactors_product
    (modulus : ℕ) (hpositive : 0 < modulus) :
    generatorKernelFactorProduct
      (generatorKernelCanonicalFactors modulus hpositive) =
        modulus := by
  classical
  rw [generatorKernelFactorProduct_eq_map_prod]
  simp only [generatorKernelCanonicalFactors,
    List.map_map]
  change ((modulus.primeFactors.attach.toList).map
      (fun prime : modulus.primeFactors =>
        prime.val ^ modulus.factorization prime.val)).prod =
          modulus
  rw [Finset.prod_map_toList]
  exact (Nat.prod_primeFactors_coe_pow_factorization
    (Nat.ne_of_gt hpositive)).symm

/-- Distinct fixed prime factors have coprime prime powers, giving
the exact compatibility certificate needed by the CRT fold. -/
theorem generatorKernelCanonicalFactors_compatible
    (modulus : ℕ) (hpositive : 0 < modulus) :
    GeneratorKernelFactorCompatible
      (generatorKernelCanonicalFactors modulus hpositive) := by
  classical
  let primes := modulus.primeFactors.attach.toList
  have hnodup : primes.Nodup := by
    exact Finset.nodup_toList _
  have hprimePair : primes.Pairwise
      (fun left right =>
        (left.val ^ modulus.factorization left.val).Coprime
          (right.val ^ modulus.factorization right.val)) := by
    apply hnodup.pairwise_of_forall_ne
    intro left hleft right hright hne
    exact Nat.pairwise_coprime_pow_primeFactors_factorization
      hne
  apply generatorKernelFactorCompatible_of_pairwise
  simpa only [generatorKernelCanonicalFactors,
    List.pairwise_map, generatorKernelPrimeFactorSpec,
    GeneratorKernelPrimePowerFactor.modulus] using hprimePair

/-- Exact standard-TM2 redundancy counter for any one fixed
positive cyclic modulus. Its prime-power list is compiled once from
that modulus, independently of the variable-size coset source. -/
noncomputable def generatorKernelCanonicalCountProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program CosetWord ℕ cosetEncoding N_finiteNetworkCyclicSmithGeneratorKernelCanonicalFactors :=
  generatorKernelFixedFactorCountProgram
    (generatorKernelCanonicalFactors modulus hpositive)

/-- The canonical kernel count program computes the size of the generator kernel. -/
theorem generatorKernelCanonicalCountProgram_exact
    (modulus : ℕ) (hpositive : 0 < modulus)
    (coset : CosetWord)
    (hwidth : coset.2.1.length = coset.1) :
    (generatorKernelCanonicalCountProgram modulus
      hpositive).run coset =
      Nat.card (cosetTypedGeneratorHom modulus coset).ker := by
  calc
    (generatorKernelCanonicalCountProgram modulus
        hpositive).run coset =
      Nat.card (cosetTypedGeneratorHom
        (generatorKernelFactorProduct
          (generatorKernelCanonicalFactors modulus hpositive))
          coset).ker :=
      generatorKernelFixedFactorCountProgram_exact
        (generatorKernelCanonicalFactors modulus hpositive)
        (generatorKernelCanonicalFactors_compatible
          modulus hpositive) coset hwidth
    _ = Nat.card
        (cosetTypedGeneratorHom modulus coset).ker := by
      rw [generatorKernelCanonicalFactors_product
        modulus hpositive]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
