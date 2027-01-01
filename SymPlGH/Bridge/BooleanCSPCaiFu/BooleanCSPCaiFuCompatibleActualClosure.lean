module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCompatibleActualBinary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreActualSource

/-!
# Compatible type closes over actual planar source boundaries

The compatible primitive-factor case needs only an actual ordered
right boundary, not a named right palette row. This lets the branch
consume rows produced earlier in the arity induction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- From compatible primitive contractions of an actual nonproduct
right source, obtain a physically realized nonproduct binary core.
The source may already be a planar gadget boundary. -/
theorem caiFuCompatibleTypes_actualNonproductBinary_of_mem
    (P : Presentation 2)
    {n : ℕ}
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (first second third : (Fin n → Fin 2) → P.K)
    (a b c : P.K)
    (hfirstContraction : ∀ bits,
      first bits = original 0 bits + a * original 1 bits)
    (hsecondContraction : ∀ bits,
      second bits = original 0 bits + b * original 1 bits)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hthirdNonzero : ∃ bits, third bits ≠ 0)
    (hfirstSecond : CaiFuCompatibleType first second)
    (hfirstThird : CaiFuCompatibleType first third)
    (hsecondThird : CaiFuCompatibleType second third)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrelation : ∀ bits : Fin n → Fin 2,
      (b - a) * third bits =
        (b - c) * first bits +
          (c - a) * second bits)
    (hnotProduct : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin (n + 1) → Fin 2 =>
          original (bits 0)
            (fun port => bits port.succ))))
    (hmenu : ∀ w : P.K,
      w = 1 ∨ w = a ∨ w = b ∨ w = c →
      ∃ (probe : Fin 2 → P.K) (scalar : P.K),
        unaryBoundaryValue probe ∈
          actualBoundaryValues P.palette 1 ![true] ∧
        scalar ≠ 0 ∧
        ∀ state : Fin 2,
          probe state = scalar *
            (if state = 0 then 1 else w))
    (hsource :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun tail => bits tail.succ)) ∈
        actualBoundaryValues P.palette (n + 1)
          (fun _ => false)) :
    ∃ (presentation : CaiFuCommonPartitionPresentation
        first second third)
      (retained : Quotient presentation.partition)
      (anchor : (block : Quotient presentation.partition) →
        caiFuPartitionPorts presentation.partition block)
      (initial final : Quotient presentation.partition → P.K)
      (scale : P.K),
      (∀ block,
        (initial block = a ∨ initial block = b ∨
          initial block = c) ∧
        initial block ≠ 0 ∧
        (final block = a ∨ final block = b ∨
          final block = c)) ∧
      scale ≠ 0 ∧
      (fun boundary : Fin 2 → Fin 2 =>
        scale * caiFuPhysicalBinaryCore
          presentation.partition original retained
          anchor initial final
            (boundary 0) (boundary 1)) ∈
        actualBoundaryValues P.palette 2
          (fun _ => false) ∧
      ¬ FixedLanguageProductType P
        (SymPlGH.Problem.GraphMatrix.matrixLanguage
          (fun x y =>
            scale * caiFuPhysicalBinaryCore
              presentation.partition original retained
              anchor initial final x y)) := by
  have hnotProduct' : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin (n + 1) → Fin 2 =>
          original
            (bits ((finSuccEquiv n).symm none))
            (fun port => bits
              ((finSuccEquiv n).symm (some port))))) := by
    rw [caiFuFinSucc_sourceTable]
    exact hnotProduct
  obtain ⟨presentation, retained, anchor,
    initial, final, hweights, hbinary⟩ :=
    caiFuCompatibleTypes_physicalBinaryNonproduct
      P original first second third a b c
      hfirstContraction hsecondContraction
      hfirstNonzero hsecondNonzero hthirdNonzero
      hfirstSecond hfirstThird hsecondThird
      hab hac hbc hrelation
      (finSuccEquiv n) hnotProduct'
  obtain ⟨scale, hscale, hactual⟩ :=
    caiFuPhysicalBinaryCore_actual_of_menu_of_mem
      P presentation.partition original retained anchor
      initial final a b c hweights hmenu hsource
  refine ⟨presentation, retained, anchor, initial,
    final, scale, hweights, hscale, hactual, ?_⟩
  intro hscaled
  exact hbinary ((caiFuBinaryProductType_scale_iff
    P _ scale hscale).mp hscaled)

end SymPlGH.Bridge
