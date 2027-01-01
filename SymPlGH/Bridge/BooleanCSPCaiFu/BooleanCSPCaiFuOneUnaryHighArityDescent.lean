module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHighArityActualMenuStep
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualArityDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerFixedCopies
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyTernaryResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricUnaryEncodedHardInterface
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedTernaryTerminal

/-!
# One named unary suffices for physical high-arity descent

The fixed copy palette produces positive-port probes at powers zero
through three of one named right unary. If its normalized weight is
nonzero and is not a fourth root of one, powers one through three are
distinct. The physical high-arity induction then reaches an actual
non-product ternary without naming three separate right rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- The menu-based one-step theorem iterates while retaining the same
actual probes and literal palette. -/
theorem caiFuActualNonproduct_ternaryOrBinary_of_menu
    (P : Presentation 2) (k : ℕ)
    (a b c : P.K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmenu : CaiFuActualFourWeightMenu P a b c)
    (table : (Fin (3 + k) → Fin 2) → P.K)
    (hsource : table ∈ actualBoundaryValues P.palette
      (3 + k) (fun _ => false))
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    (∃ ternary : (Fin 3 → Fin 2) → P.K,
      ternary ∈ actualBoundaryValues P.palette 3
        (fun _ => false) ∧
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage ternary)) ∨
    (∃ matrix : Fin 2 → Fin 2 → P.K,
      (fun bits : Fin 2 → Fin 2 => matrix (bits 0) (bits 1)) ∈
        actualBoundaryValues P.palette 2 (fun _ => false) ∧
      ¬ FixedLanguageProductType P
        (SymPlGH.Problem.GraphMatrix.matrixLanguage matrix)) := by
  induction k with
  | zero => exact Or.inl ⟨table, hsource, hnot⟩
  | succ k ih =>
      have hcard : 2 < 3 + k := by omega
      rcases caiFuHighArityActual_step_unconditional_of_menu
          P table a b c hab hac hbc hcard hmenu hsource hnot with
        ⟨reduced, hactual, hnonproduct⟩ |
          ⟨matrix, hactual, hnonproduct⟩
      · exact ih reduced hactual hnonproduct
      · exact Or.inr ⟨matrix, hactual, hnonproduct⟩

/-- A named left EQ₃ row converts the possible binary result into a
symmetric actual ternary, still outside official product type. -/
theorem caiFuActualNonproduct_to_ternary_of_menu
    (P : Presentation 2) (k : ℕ)
    (a b c : P.K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmenu : CaiFuActualFourWeightMenu P a b c)
    (copyThree : CaiFuTernaryCopyResource P.palette)
    (table : (Fin (3 + k) → Fin 2) → P.K)
    (hsource : table ∈ actualBoundaryValues P.palette
      (3 + k) (fun _ => false))
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    ∃ ternary : (Fin 3 → Fin 2) → P.K,
      ternary ∈ actualBoundaryValues P.palette 3
        (fun _ => false) ∧
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage ternary) := by
  rcases caiFuActualNonproduct_ternaryOrBinary_of_menu
      P k a b c hab hac hbc hmenu table hsource hnot with
    ⟨ternary, hactual, hnonproduct⟩ |
      ⟨matrix, hactual, hnonproduct⟩
  · exact ⟨ternary, hactual, hnonproduct⟩
  · obtain ⟨hternaryActual, hternaryNonproduct⟩ :=
      caiFuBinaryTernary_actual_nonproduct_of_binary_mem
        P matrix copyThree hactual hnonproduct
    refine ⟨(caiFuBinaryTernarySignature matrix).table,
      hternaryActual, ?_⟩
    intro hproduct
    exact hternaryNonproduct
      ((caiFuBinaryTernary_oneTable_productType_iff
        P matrix).mp hproduct)

/-- The four actual positive probes at weights
`1,ω,ω²,ω³` come from one original right `[s,sω]` row. The
projective scales are exactly the corresponding powers of `s`. -/
theorem caiFuBoundedCopy_oneUnary_fourWeightMenu
    (P : Presentation 2) (omega : P.K)
    (right : CaiFuNamedRightProjectiveUnary
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      omega) :
    CaiFuActualFourWeightMenu
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      omega (omega ^ 2) (omega ^ 3) := by
  have hpower (index : Fin 4) :
      ∃ (probe : Fin 2 → P.K) (scale : P.K),
        unaryBoundaryValue probe ∈
          actualBoundaryValues
            (caiFuBoundedCopyPalette P.palette.right 4) 1 ![true] ∧
        scale ≠ 0 ∧
        ∀ state : Fin 2,
          probe state = scale *
            (if state = 0 then 1 else omega ^ index.val) := by
    let five : Fin 5 := ⟨index.val, by omega⟩
    refine ⟨caiFuPowerUnary (right.scalar ^ index.val)
      omega five, right.scalar ^ index.val, ?_,
      pow_ne_zero _ right.scalar_ne_zero, ?_⟩
    · exact caiFuBoundedCopyFive_actualPowers
        P right.boundary right.scalar omega
        right.boundary_table five
    · intro state
      fin_cases state
      · change right.scalar ^ index.val =
          right.scalar ^ index.val * 1
        rw [mul_one]
      · simp [caiFuPowerUnary, five]
  have hpow (index : Fin 4) (weight : P.K)
      (hw : omega ^ index.val = weight) :
      ∃ (probe : Fin 2 → P.K) (scale : P.K),
        unaryBoundaryValue probe ∈
          actualBoundaryValues
            (P.withPalette
              (caiFuBoundedCopyPalette P.palette.right 4)).palette
            1 ![true] ∧
        scale ≠ 0 ∧
        ∀ state : Fin 2,
          probe state = scale *
            (if state = 0 then 1 else weight) := by
    obtain ⟨probe, scale, hmem, hnz, htable⟩ := hpower index
    refine ⟨probe, scale, ?_, hnz, ?_⟩
    · exact hmem
    · intro state
      simpa only [hw] using htable state
  intro weight hweight
  rcases hweight with hone | ha | hb | hc
  · subst weight
    exact hpow 0 1 (by simp)
  · subst weight
    exact hpow 1 omega (by simp)
  · subst weight
    exact hpow 2 (omega ^ 2) rfl
  · subst weight
    exact hpow 3 (omega ^ 3) rfl

/-- Cai–Fu's physical arity descent needs only one named right unary
outside the fourth-root orbit, plus the fixed left-copy rows. -/
theorem caiFuBoundedCopy_oneUnary_highArityTernary
    (P : Presentation 2) (k : ℕ)
    (omega : P.K)
    (right : CaiFuNamedRightProjectiveUnary
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      omega)
    (homega : omega ≠ 0) (hfour : omega ^ 4 ≠ 1)
    (table : (Fin (3 + k) → Fin 2) → P.K)
    (hsource : table ∈ actualBoundaryValues
      (caiFuBoundedCopyPalette P.palette.right 4)
      (3 + k) (fun _ => false))
    (hnot : ¬ FixedLanguageProductType
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
      (caiFuOneTableLanguage table)) :
    ∃ ternary : (Fin 3 → Fin 2) → P.K,
      ternary ∈ actualBoundaryValues
        (caiFuBoundedCopyPalette P.palette.right 4)
        3 (fun _ => false) ∧
      ¬ FixedLanguageProductType
        (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))
        (caiFuOneTableLanguage ternary) := by
  let Q := P.withPalette
    (caiFuBoundedCopyPalette P.palette.right 4)
  obtain ⟨hab, hac, hbc⟩ :=
    caiFuThreePoweredUnaryWeights_distinct omega homega hfour
  exact caiFuActualNonproduct_to_ternary_of_menu
    Q k omega (omega ^ 2) (omega ^ 3)
    hab hac hbc
    (caiFuBoundedCopy_oneUnary_fourWeightMenu P omega right)
    (caiFuBoundedCopyTernaryResource
      P.palette.right 4 (by decide))
    table hsource hnot

end SymPlGH.Bridge
