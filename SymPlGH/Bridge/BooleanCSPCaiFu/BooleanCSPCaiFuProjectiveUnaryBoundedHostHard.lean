module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneUnaryBinaryEncodedHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuVirtualEqualityNonsingularPublicHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightUnarySubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalActualCopyHardness

/-!
# The bounded copy host before unary payment and reverse incidence

The checked symmetric mixed terminal and Gram construction first
produce structured hardness of the copy palette with one literal
projective right unary. This exposes that intermediate target so a
Hadamard-shore actual unary can pay the temporary symbol before the
separate reverse-incidence query returns to the original CSP roster.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The named nonfourth unary, symmetric mixed terminal and its
nonsingular Gram give hardness at the bounded copy host itself. -/
theorem caiFuBoundedCopy_projectiveUnary_host_structuredHard
    (P : Presentation 2) (w : P.K)
    (hw : w ≠ 0) (hfour : w ^ 4 ≠ 1)
    (terminal : CaiFuSymmetricMixedTerminal
      ((P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4)).extend []
          [caiFuProjectiveUnarySignature w]))
    (gram : CaiFuNonsingularGramResource
      ((P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4)).extend []
          [caiFuProjectiveUnarySignature w])) :
    CaiFuStructuredPlanarHard
      ((P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4)).extend []
          [caiFuProjectiveUnarySignature w]) := by
  let Q := P.withPalette
    (caiFuBoundedCopyPalette P.palette.right 4)
  let R := Q.extend [] [caiFuProjectiveUnarySignature w]
  let right := caiFuAdjoinedProjectiveRightUnary Q w
  obtain ⟨table, hsymmetric, hnotProduct, ⟨mixedQuery⟩⟩ := terminal
  have hsource : FixedLanguageRawPlanarIncidenceCSPTuringHard R
      (caiFuTableUnaryLanguage R table w) :=
    caiFuSymmetricTernaryUnary_encodedHardSeed R table w
      (caiFuSymmetricTable_perm R table hsymmetric)
      hnotProduct hw hfour
  let seedQuery :=
    caiFuSymmetricUnaryMixedStructuredFiniteQuery R table w right
  let resource := caiFuBoundedCopyExtendedLeftResource P
    [caiFuProjectiveUnarySignature w]
  let toPublic := fixedLanguageRawPlanarIncidenceFiniteQueryOfGramNonsingular
    R (languageOfList R.palette.right)
    resource.withAppendedEquality resource.copyTwo
    gram.right gram.binary gram.table gram.circle_free gram.determinant
      (fun arity =>
        SymPlGH.Diagram.OrderedGadget.canonicalSignatureEncoding
          (valueBitEncoding P) 2 arity)
  let adapters := presentation_value_encoding_adapters R
  let toPublicRecode := toPublic.recodeValues
    adapters.toCoordinatesProgram
    (Program.identity (valueBitEncoding R))
    (fun _ => rfl) (fun _ => rfl)
  let total := toPublicRecode.comp (mixedQuery.comp seedQuery)
  let totalRecode := total.recodeValues
    adapters.toStatementProgram
    (Program.identity (valueBitEncoding R))
    (fun _ => rfl) (fun _ => rfl)
  intro problem
  obtain ⟨outer⟩ := hsource problem
  exact ⟨outer.compOfOracleOutputSize totalRecode []
    (planarHolantTarget_polynomialOutputSize R)⟩

/-- Extending the fixed right roster and then choosing the bounded
copy palette agrees literally with extending the bounded host. -/
theorem caiFuBoundedCopy_extendProjective_eq
    (P : Presentation 2) (w : P.K) :
    (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4)).extend []
        [caiFuProjectiveUnarySignature w] =
      (P.extend [] [caiFuProjectiveUnarySignature w]).withPalette
        (caiFuBoundedCopyPalette
          (P.extend [] [caiFuProjectiveUnarySignature w]).palette.right 4) := by
  simp only [Presentation.extend, Presentation.withPalette,
    Palette.extend, caiFuBoundedCopyPalette]
  rfl

/-- A named original nonproduct right table of any arity at least
two supplies the bounded copy host hardness with one temporary
projective unary. The proof stops before paying that unary and before
reverse incidence. -/
theorem caiFuBoundedCopy_oneUnary_nonproduct_host_structuredHard
    (P : Presentation 2)
    (index : Fin P.palette.right.length)
    (harity : 2 ≤ (P.palette.right.get index).arity)
    (w : P.K) (hw : w ≠ 0) (hfour : w ^ 4 ≠ 1)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (P.palette.right.get index).table)) :
    CaiFuStructuredPlanarHard
      ((P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4)).extend []
          [caiFuProjectiveUnarySignature w]) := by
  let Q := P.withPalette
    (caiFuBoundedCopyPalette P.palette.right 4)
  let R := Q.extend [] [caiFuProjectiveUnarySignature w]
  let P' := P.extend [] [caiFuProjectiveUnarySignature w]
  let B := P'.withPalette
    (caiFuBoundedCopyPalette P'.palette.right 4)
  have hEq : R = B := caiFuBoundedCopy_extendProjective_eq P w
  let index' : Fin P'.palette.right.length :=
    ⟨index.val, by
      simp [P', Presentation.extend, Palette.extend]⟩
  have hget : P'.palette.right.get index' =
      P.palette.right.get index := by
    change (P.palette.right ++ [caiFuProjectiveUnarySignature w])[index.val] =
      P.palette.right[index.val]
    exact List.getElem_append_left index.isLt
  have hproduct : ¬ FixedLanguageProductType B
      (caiFuOneTableLanguage
        (P'.palette.right.get index').table) := by
    change ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (P'.palette.right.get index').table)
    rw [hget]
    exact hnot
  have hbinaryB : CaiFuActualNonproductBinaryQuery B := by
    by_cases htwo : (P'.palette.right.get index').arity = 2
    · have hnotTwo : ¬ FixedLanguageProductType B
          (caiFuOneTableLanguage
            (fun bits : Fin 2 → Fin 2 =>
              (P'.palette.right.get index').table
                (bits ∘ Fin.cast htwo))) := by
        change ¬ FixedLanguageProductType P'
          (caiFuOneTableLanguage
            (fun bits : Fin 2 → Fin 2 =>
              (P'.palette.right.get index').table
                (bits ∘ Fin.cast htwo)))
        rw [caiFuOneTableLanguage_cast_arity
          (P'.palette.right.get index').table htwo]
        exact hproduct
      exact caiFuBoundedCopy_namedBinary_actualQuery
        P' index' htwo hnotTwo
    · have hthree : 3 ≤ (P'.palette.right.get index').arity := by
        have hbound : 2 ≤ (P'.palette.right.get index').arity := by
          rw [hget]
          exact harity
        omega
      let k := (P'.palette.right.get index').arity - 3
      have htype : (P'.palette.right.get index').arity = 3 + k := by
        dsimp [k]
        exact (Nat.sub_add_cancel hthree).symm.trans
          (Nat.add_comm _ _)
      have hnotHigher : ¬ FixedLanguageProductType B
          (caiFuOneTableLanguage
            (fun bits : Fin (3 + k) → Fin 2 =>
              (P'.palette.right.get index').table
                (bits ∘ Fin.cast htype))) := by
        change ¬ FixedLanguageProductType P'
          (caiFuOneTableLanguage
            (fun bits : Fin (3 + k) → Fin 2 =>
              (P'.palette.right.get index').table
                (bits ∘ Fin.cast htype)))
        rw [caiFuOneTableLanguage_cast_arity
          (P'.palette.right.get index').table htype]
        exact hproduct
      have rightB : CaiFuNamedRightProjectiveUnary B w :=
        caiFuAdjoinedProjectiveRightUnary Q w
      exact caiFuBoundedCopy_namedOneUnary_highArityBinaryQuery
        P' k index' htype w rightB hw hfour hnotHigher
  have hbinaryR : CaiFuActualNonproductBinaryQuery R := by
    rw [hEq]
    exact hbinaryB
  have terminal : CaiFuSymmetricMixedTerminal R := by
    have ht : CaiFuSymmetricMixedTerminal B :=
      caiFuBoundedCopy_binaryQuery_to_symmetricMixedTerminal
        P' hbinaryB
    rw [hEq]
    exact ht
  obtain ⟨gram⟩ := hbinaryR.exists_nonsingularGramResource R
  exact caiFuBoundedCopy_projectiveUnary_host_structuredHard
    P w hw hfour terminal gram

end SymPlGH.Bridge
