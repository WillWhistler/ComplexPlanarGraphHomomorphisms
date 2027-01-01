module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramSurjectiveComapCard
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithGeneratorKernelCanonicalFactors
public import SymPlGH.Bridge.Finite.FiniteGroupCopyRadicalSmithCountProgram

/-!
# Paid radical cardinality from physical Gram rows and Smith coset

The source holds the accepted numeric Gram square and the printed
Smith coset together. The first projection runs the fixed CRT Gram
preimage counter; the second runs the fixed CRT generator-redundancy
counter. Their quotient is the semantic radical cardinality when the
source's generator and Gram interpretation have been checked.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

abbrev N_finiteNetworkCyclicGramCanonicalRadicalProgram := natBitEncoding
abbrev FiniteNetworkCyclicGramCanonicalRadicalProgram.NLL := listBitEncoding (listBitEncoding N_finiteNetworkCyclicGramCanonicalRadicalProgram)
open FiniteNetworkCyclicGramCanonicalRadicalProgram
noncomputable abbrev FiniteNetworkCyclicGramCanonicalRadicalProgram.SourceEncoding :=
  prodBitEncoding NLL cosetEncoding

/-- Exact source-paid quotient of the Gram preimage count by the
printed generator-relation count. The common modulus is fixed before
the variable-size source is supplied. -/
noncomputable def gramCanonicalRadicalProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program (List (List ℕ) × CosetWord) ℕ
      SourceEncoding N_finiteNetworkCyclicGramCanonicalRadicalProgram :=
  radicalCardFromSmithCountsProgram SourceEncoding
    ((gramCanonicalPreimageCountProgram modulus
      hpositive).comp (projectFirst NLL cosetEncoding))
    ((generatorKernelCanonicalCountProgram modulus
      hpositive).comp (projectSecond NLL cosetEncoding))

/-- The radical program computes the radical size from the preimage count. -/
@[simp] theorem gramCanonicalRadicalProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ)) (coset : CosetWord) :
    (gramCanonicalRadicalProgram modulus hpositive).run
      (rows, coset) =
      (gramCanonicalPreimageCountProgram modulus
        hpositive).run rows /
      (generatorKernelCanonicalCountProgram modulus
        hpositive).run coset := by
  simp [gramCanonicalRadicalProgram]

/-- A successful source prints exactly the finite semantic radical
cardinality. The two mathematical source obligations are the Gram
preimage interpretation and equality of the semantic and printed
generator-relation kernels. -/
theorem gramCanonicalRadicalProgram_exact
    {B : Type*} [AddCommGroup B] [Finite B]
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ)) (coset : CosetWord)
    (hshape : ∀ row ∈ rows,
      row.length = rows.length)
    (hcosetWidth : coset.2.1.length = coset.1)
    (generatorMap :
      (Fin rows.length → ZMod modulus) →+ B)
    (hsurjective : Function.Surjective generatorMap)
    (radical : AddSubgroup B)
    (hpreimage : ∀ coefficients,
      gramTypedRowHom modulus rows.length rows
        coefficients = 0 ↔
      generatorMap coefficients ∈ radical)
    (hkernel : Nat.card generatorMap.ker =
      Nat.card (cosetTypedGeneratorHom modulus coset).ker) :
    (gramCanonicalRadicalProgram modulus hpositive).run
      (rows, coset) = Nat.card radical := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  have hcount :
      (gramCanonicalPreimageCountProgram modulus
        hpositive).run rows =
      Nat.card (radical.comap generatorMap) := by
    rw [gramCanonicalPreimageCountProgram_exact
      modulus hpositive rows hshape]
    exact Nat.card_congr (Equiv.subtypeEquiv
      (Equiv.refl (Fin rows.length → ZMod modulus))
      (fun coefficients => hpreimage coefficients))
  have hredundancy :
      (generatorKernelCanonicalCountProgram modulus
        hpositive).run coset =
      Nat.card generatorMap.ker := by
    rw [generatorKernelCanonicalCountProgram_exact
      modulus hpositive coset hcosetWidth]
    exact hkernel.symm
  rw [gramCanonicalRadicalProgram_run,
    hcount, hredundancy,
    card_addSubgroup_comap_eq_ker_mul
      generatorMap hsurjective radical]
  exact Nat.mul_div_cancel_left _ Nat.card_pos

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
