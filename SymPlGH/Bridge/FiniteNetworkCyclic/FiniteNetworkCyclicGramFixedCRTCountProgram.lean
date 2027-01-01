module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramTypedSolutionCard
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramCRTKernelCard
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithGeneratorKernelCanonicalFactors
/-!
# Paid Gram preimage count over a fixed CRT modulus

Each fixed prime-power machine reduces the same framed numeric square,
then runs the checked paid Smith preimage counter. A fixed binary fold
multiplies the component counts. The result is exactly the kernel
cardinality of the original table over the product modulus.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

abbrev N_finiteNetworkCyclicGramFixedCRTCountProgram := natBitEncoding
abbrev FiniteNetworkCyclicGramFixedCRTCountProgram.NLL := listBitEncoding (listBitEncoding N_finiteNetworkCyclicGramFixedCRTCountProgram)
open FiniteNetworkCyclicGramFixedCRTCountProgram

/-- The fixed list is a program parameter, independent of the
variable-size printed Gram table. -/
noncomputable def gramFixedFactorPreimageCountProgram :
    (factors : List GeneratorKernelPrimePowerFactor) →
      Program (List (List ℕ)) ℕ NLL N_finiteNetworkCyclicGramFixedCRTCountProgram
  | [] => constant NLL N_finiteNetworkCyclicGramFixedCRTCountProgram 1
  | factor :: tail =>
      multiplication.comp
        (((primePowerGramSmithPreimageCountProgram
            factor.prime factor.exponent
            factor.modulus_pos).comp
              (gramComponentRowsProgram factor.modulus)).fanout
          (gramFixedFactorPreimageCountProgram tail))

/-- With no prime power factors the preimage count is one. -/
@[simp] theorem gramFixedFactorPreimageCountProgram_run_nil
    (rows : List (List ℕ)) :
    (gramFixedFactorPreimageCountProgram []).run rows = 1 := by
  simp [gramFixedFactorPreimageCountProgram]

/-- The preimage count is multiplicative over the prime power factors. -/
@[simp] theorem gramFixedFactorPreimageCountProgram_run_cons
    (factor : GeneratorKernelPrimePowerFactor)
    (tail : List GeneratorKernelPrimePowerFactor)
    (rows : List (List ℕ)) :
    (gramFixedFactorPreimageCountProgram
      (factor :: tail)).run rows =
      (primePowerGramSmithPreimageCountProgram
        factor.prime factor.exponent
        factor.modulus_pos).run
          (gramComponentRows factor.modulus rows) *
        (gramFixedFactorPreimageCountProgram tail).run rows := by
  simp only [gramFixedFactorPreimageCountProgram,
    Program.comp_run, Program.fanout_run,
    multiplication_run, gramComponentRowsProgram_run]

/-- Exact paid count over the fixed factor product. Only the square
shape is required; entries are reduced by each component machine. -/
theorem gramFixedFactorPreimageCountProgram_exact
    (factors : List GeneratorKernelPrimePowerFactor)
    (hcompatible : GeneratorKernelFactorCompatible factors)
    (rows : List (List ℕ))
    (hshape : ∀ row ∈ rows, row.length = rows.length) :
    (gramFixedFactorPreimageCountProgram factors).run rows =
      Nat.card (gramTypedRowHom
        (generatorKernelFactorProduct factors)
        rows.length rows).ker := by
  induction factors with
  | nil =>
      change (gramFixedFactorPreimageCountProgram []).run rows =
        Nat.card (gramTypedRowHom 1 rows.length rows).ker
      rw [gramFixedFactorPreimageCountProgram_run_nil]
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
      letI : NeZero (m * n) :=
        ⟨Nat.ne_of_gt (Nat.mul_pos hm hn)⟩
      let component := gramComponentRows m rows
      have hcomponentShape :
          PrimePowerSquareGramWord m rows.length component := by
        exact gramComponentRows_square m rows.length hm
          rows ⟨rfl, hshape⟩
      have hcomponentLength : component.length = rows.length := by
        simp [component, gramComponentRows]
      have hprime :
          (primePowerGramSmithPreimageCountProgram
            factor.prime factor.exponent
              factor.modulus_pos).run component =
            Nat.card (gramTypedRowHom m
              rows.length rows).ker := by
        have h :=
          primePowerGramSmithPreimageCountProgram_exact_gramKernel
            factor.prime factor.exponent rows.length
            factor.prime_spec factor.exponent_pos component
            hcomponentShape
        change _ = Nat.card
          (gramTypedRowHom m component.length component).ker at h
        rw [hcomponentLength] at h
        exact h.trans
          (gramTypedRowHom_component_kernelCard
            m hm rows.length rows)
      have hcrt := gramTypedRowHom_crtKernelCard
        m n hcoprime hm hn rows.length rows
      have hcrtNat :
          Nat.card (gramTypedRowHom (m * n)
            rows.length rows).ker =
            Nat.card (gramTypedRowHom m rows.length rows).ker *
              Nat.card (gramTypedRowHom n
                rows.length rows).ker := by
        simpa only [Nat.card_eq_fintype_card] using hcrt
      change (gramFixedFactorPreimageCountProgram
          (factor :: tail)).run rows =
        Nat.card (gramTypedRowHom (m * n)
          rows.length rows).ker
      rw [gramFixedFactorPreimageCountProgram_run_cons,
        ← show m = factor.modulus from rfl, hprime,
        ih htail]
      exact hcrtNat.symm

/-- Compile the canonical prime factorization of any one fixed
positive modulus into the paid counter. -/
noncomputable def gramCanonicalPreimageCountProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program (List (List ℕ)) ℕ NLL N_finiteNetworkCyclicGramFixedCRTCountProgram :=
  gramFixedFactorPreimageCountProgram
    (generatorKernelCanonicalFactors modulus hpositive)

/-- The canonical preimage count program computes the number of preimages under the Gram map. -/
theorem gramCanonicalPreimageCountProgram_exact
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (hshape : ∀ row ∈ rows,
      row.length = rows.length) :
    (gramCanonicalPreimageCountProgram modulus
      hpositive).run rows =
      Nat.card (gramTypedRowHom modulus
        rows.length rows).ker := by
  have h := gramFixedFactorPreimageCountProgram_exact
    (generatorKernelCanonicalFactors modulus hpositive)
    (generatorKernelCanonicalFactors_compatible
      modulus hpositive) rows hshape
  rw [generatorKernelCanonicalFactors_product
    modulus hpositive] at h
  exact h

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
