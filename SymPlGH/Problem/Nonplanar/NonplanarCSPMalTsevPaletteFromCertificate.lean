module

public import SymPlGH.Problem.CSPMalTsevPublicSupportWitness
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowRecurrence
public import SymPlGH.Problem.Nonplanar.NonplanarFiniteTypeStructuralCertificate

/-!
# Fixed support tables from a finite-type certificate

For a fixed exact weighted language, each generator has a finite
support. Its complete table can be chosen once, outside the varying
CSP instance input. The structural certificate supplies one common
Mal'tsev operation preserving every generator support. This removes
the separate table resource from the base-level Cai–Chen interface.
The table enumeration here is a fixed mathematical choice, not an
algorithm for variable-palette recognition.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical
open CSP

variable {d : ℕ}

/-- Complete fixed support table of one weighted language symbol. -/
noncomputable def WeightedLanguage.fixedSupportTable
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (label : Fin L.signatureCount) :
    List (List (Fin d)) :=
  (((Finset.univ :
      Finset (Fin (L.arity label) → Fin d)).filter
        (fun tuple => L.signature label tuple ≠ 0)).toList).map
          List.ofFn

/-- A tuple lies in the fixed support table of a label exactly when the signature is nonzero there. -/
theorem WeightedLanguage.mem_fixedSupportTable_iff
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (label : Fin L.signatureCount)
    (tuple : Fin (L.arity label) → Fin d) :
    List.ofFn tuple ∈ L.fixedSupportTable P label ↔
      L.signature label tuple ≠ 0 := by
  simp only [WeightedLanguage.fixedSupportTable,
    List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨source, hsource, hsame⟩
    have heq : source = tuple :=
      List.ofFn_injective hsame
    simpa only [heq] using hsource
  · intro htuple
    exact ⟨tuple, htuple, rfl⟩

/-- The certificate's common operation preserves the exact fixed
table predicate for every original generator. -/
theorem WeightedLanguage.fixedSupportTable_preserved
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hpreserves :
      ∀ (n : ℕ) (relation : (Fin n → Fin d) → Prop),
        NonplanarPPRelation P L n relation →
          PreservesRelation operation relation)
    (label : Fin L.signatureCount) :
    PreservesRelation operation
      (fun tuple : Fin (L.arity label) → Fin d =>
        List.ofFn tuple ∈ L.fixedSupportTable P label) := by
  have hgenerator : PreservesRelation operation
      (fun tuple : Fin (L.arity label) → Fin d =>
        L.signature label tuple ≠ 0) :=
    hpreserves _ _
      (NonplanarPPRelation.support
        (NonplanarRealizable.generator label))
  intro first second third hfirst hsecond hthird
  apply (L.mem_fixedSupportTable_iff P label _).2
  exact hgenerator first second third
    ((L.mem_fixedSupportTable_iff P label first).1
      hfirst)
    ((L.mem_fixedSupportTable_iff P label second).1
      hsecond)
    ((L.mem_fixedSupportTable_iff P label third).1
      hthird)

end SymPlGH.Problem
