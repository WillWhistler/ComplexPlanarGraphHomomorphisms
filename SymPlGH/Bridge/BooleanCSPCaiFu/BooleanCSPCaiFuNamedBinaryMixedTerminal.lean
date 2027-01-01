module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneUnarySymmetricMixedTerminal

/-!
# Literal binary source rows at the symmetric mixed terminal

The arity-two base of the Cai–Fu non-product row analysis is
immediate from the actual one-vertex right corolla. Its costed
binary substitution and the checked Lemma 3.3 construction give the
same encoded mixed terminal as the one-unary high-arity induction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A literal non-product binary right symbol supplies an actual
non-product binary with its fixed-palette substitution query. -/
theorem caiFuBoundedCopy_namedBinary_actualQuery
    (P : Presentation 2)
    (index : Fin P.palette.right.length)
    (harity : (P.palette.right.get index).arity = 2)
    (hnot : ¬ FixedLanguageProductType
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      (caiFuOneTableLanguage
        (fun bits : Fin 2 → Fin 2 =>
          (P.palette.right.get index).table
            (bits ∘ Fin.cast harity)))) :
    CaiFuActualNonproductBinaryQuery
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4)) := by
  let Q := P.withPalette
    (caiFuBoundedCopyPalette P.palette.right 4)
  let binary : (Fin 2 → Fin 2) → Q.K := fun bits =>
    (P.palette.right.get index).table
      (bits ∘ Fin.cast harity)
  have hactual : binary ∈ actualBoundaryValues Q.palette 2
      (fun _ => false) :=
    caiFuNamedRightSource_actualBoundaryValues
      Q 2 ⟨index.val, index.isLt⟩ (by exact harity)
  refine ⟨binary, hactual, hnot, ?_⟩
  exact ⟨caiFuBinaryCoreStructuredFiniteQueryOfMem
    Q binary 1 (by norm_num)
      (by simpa only [one_mul] using hactual)⟩

end SymPlGH.Bridge
