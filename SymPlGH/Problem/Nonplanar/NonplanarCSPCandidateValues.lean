module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateGrid
public import SymPlGH.Complexity.Structured.IndexedBoundedRepeats
public import SymPlGH.Bridge.CertifiedFiniteProduct

/-!
# Exact candidate values from input-paid count rows

The local factor alphabet and its purified values are fixed with the
finite CSP language. A count row selects those values from a fixed
table, expands each binary count using the input-paid unary constraint
bound, and feeds the resulting certified finite-vocabulary list to the
exact-field product machine. The input-dependent calculation
does not evaluate the noncomputable purification map.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge

variable {d : ℕ}

/-- A fixed finite vocabulary containing one purified value for each
local factor and the identity for malformed positional rows. -/
noncomputable def RawCSP.exactFactorWeightSet
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) : Finset P.K :=
  insert 1
    ((Finset.univ : Finset (FamilyFactor d L.arity)).image
      (fun factor => pure (familyFactorValue P L.arity
        (paddedLanguageFamily L) factor)))

/-- Fixed indexed table of certified exact-field factor values. -/
noncomputable def RawCSP.exactFactorWeightTable
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    List (FiniteWeight P (RawCSP.exactFactorWeightSet P L pure)) := by
  classical
  let A := FamilyFactor d L.arity
  let weight (factor : A) :=
    pure (familyFactorValue P L.arity
      (paddedLanguageFamily L) factor)
  exact List.ofFn (fun i : Fin (Fintype.card A) =>
    ⟨weight ((Fintype.equivFin A).symm i), by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr
        ⟨(Fintype.equivFin A).symm i, Finset.mem_univ _, rfl⟩⟩)

/-- Total lookup into the fixed factor table; an invalid index returns
the certified identity. -/
noncomputable def RawCSP.exactFactorLookupProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program ℕ
      (FiniteWeight P (RawCSP.exactFactorWeightSet P L pure))
      natBitEncoding
      (finiteWeightEncoding P
        (RawCSP.exactFactorWeightSet P L pure)) := by
  let S := RawCSP.exactFactorWeightSet P L pure
  let W := finiteWeightEncoding P S
  let table := RawCSP.exactFactorWeightTable P L pure
  let default : FiniteWeight P S :=
    ⟨1, Finset.mem_insert_self _ _⟩
  exact (selectFramedListGetD W default).comp
    ((Program.identity natBitEncoding).fanout
      (constant natBitEncoding (listBitEncoding W) table))

/-- Running `RawCSP.exactFactorLookupProgram` on `index` returns `(RawCSP.exactFactorWeightTable P
    L pure)[index]?.getD ⟨1, Finset.mem_insert_self _ _⟩`. -/
@[simp] theorem RawCSP.exactFactorLookupProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) (index : ℕ) :
    (RawCSP.exactFactorLookupProgram P L pure).run index =
      (RawCSP.exactFactorWeightTable P L pure)[index]?.getD
        ⟨1, Finset.mem_insert_self _ _⟩ := by
  simp [RawCSP.exactFactorLookupProgram]

/-- A valid table index returns exactly its purified factor value. -/
theorem RawCSP.exactFactorLookupProgram_valid
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (index : Fin (Fintype.card (FamilyFactor d L.arity))) :
    ((RawCSP.exactFactorLookupProgram P L pure).run
      index.val).val =
        pure (familyFactorValue P L.arity
          (paddedLanguageFamily L)
            ((Fintype.equivFin (FamilyFactor d L.arity)).symm index)) := by
  rw [RawCSP.exactFactorLookupProgram_run]
  have hindex : index.val <
      (RawCSP.exactFactorWeightTable P L pure).length := by
    simpa only [RawCSP.exactFactorWeightTable,
      List.length_ofFn] using index.isLt
  simp only [List.getElem?_eq_getElem hindex, Option.getD_some]
  simp [RawCSP.exactFactorWeightTable]

/-- A standard polynomial-time exact-field evaluator for one bounded
count row. It is total on malformed rows and caps oversized counts. -/
noncomputable def RawCSP.exactCandidateRowValueProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding)
      (valueBitEncoding P) :=
  (certifiedFiniteListProductProgram P
    (RawCSP.exactFactorWeightSet P L pure)).comp
      (indexedBoundedRepeats
        (finiteWeightEncoding P
          (RawCSP.exactFactorWeightSet P L pure))
        (RawCSP.exactFactorLookupProgram P L pure))

/-- The candidate row value program multiplies, for each local factor, the factor value repeated as
    often as its bounded count. -/
@[simp] theorem RawCSP.exactCandidateRowValueProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (counts : List ℕ) (bound : ℕ) :
    (RawCSP.exactCandidateRowValueProgram P L pure).run
        (counts, bound) =
      (((counts.mapIdx fun index count =>
        List.replicate (min count bound)
          ((RawCSP.exactFactorLookupProgram P L pure).run index)).flatten
        ).map Subtype.val).prod := by
  simp [RawCSP.exactCandidateRowValueProgram]

/-- On the certified positional row of a count vector, the machine
computes precisely its semantic exact-field candidate product. -/
theorem RawCSP.exactCandidateRowValueProgram_countVector
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (pure : P.K → P.K)
    (counts : FamilyFactor d L.arity →
      Fin (code.constraints.length + 1)) :
    (RawCSP.exactCandidateRowValueProgram P L pure).run
        (RawCSP.countVectorRow P L code counts,
          code.constraints.length) =
      RawCSP.exactPurifiedCandidateWeight
        P L code pure counts := by
  rw [RawCSP.exactCandidateRowValueProgram_run]
  simp only [RawCSP.countVectorRow, List.mapIdx_eq_ofFn,
    List.length_ofFn,
    List.map_flatten, List.prod_flatten,
    List.map_map,
    Function.comp_def]
  unfold RawCSP.exactPurifiedCandidateWeight
    Core.countVectorProduct
  simp only [List.map_ofFn, List.get_ofFn,
    List.map_replicate, List.prod_replicate,
    List.prod_ofFn, Function.comp_def]
  apply Fintype.prod_equiv
    (Fintype.equivFin (FamilyFactor d L.arity)).symm
  intro index
  have hcount : (counts
      ((Fintype.equivFin (FamilyFactor d L.arity)).symm index)).val ≤
      code.constraints.length :=
    Nat.le_of_lt_succ (counts
      ((Fintype.equivFin (FamilyFactor d L.arity)).symm index)).isLt
  simpa [Nat.min_eq_left hcount] using congrArg
    (fun value : P.K =>
      value ^ (counts
        ((Fintype.equivFin (FamilyFactor d L.arity)).symm index)).val)
    (RawCSP.exactFactorLookupProgram_valid P L pure index)

end SymPlGH.Problem
