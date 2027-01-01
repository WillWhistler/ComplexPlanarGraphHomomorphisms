module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryPencilFactor
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneTableScaleProductType

/-!
# Unary--binary tensor factors and official product type

The matrix-pencil argument yields an ordered unary times binary
factorization. These lemmas connect that factorization to the
official fixed-language product-type predicate using its checked
pullback and pointwise-product closure.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- A product-type binary table on physical ports zero and one
remains product type after multiplying by any unary on port two. -/
theorem caiFuTernaryLastUnary_productType
    (P : Presentation 2)
    (unary : Fin 2 → P.K)
    (binary : Fin 2 → Fin 2 → P.K)
    (hbinary : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin 2 → Fin 2 =>
          binary (bits 0) (bits 1)))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin 3 → Fin 2 =>
          binary (bits 0) (bits 1) * unary (bits 2))) := by
  let old : (Fin 2 → Fin 2) → P.K :=
    fun bits => binary (bits 0) (bits 1)
  let lifted : (Fin 3 → Fin 2) → P.K :=
    fun bits => binary (bits 0) (bits 1)
  have hpull : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTablePullback Fin.castSucc old)) :=
    caiFuOneTableProductType_pullback
      P Fin.castSucc old hbinary
  have htable : caiFuTablePullback Fin.castSucc old =
      lifted := by
    funext bits
    simp [caiFuTablePullback, old, lifted]
  rw [htable] at hpull
  have hunary := caiFuUnaryAtPort_productType
    P (2 : Fin 3) unary
  have hproduct := caiFuOneTableProductType_mul
    P lifted (fun bits : Fin 3 → Fin 2 => unary (bits 2))
    hpull hunary
  have hproductTable : caiFuTableMul lifted
      (fun bits : Fin 3 → Fin 2 => unary (bits 2)) =
      (fun bits : Fin 3 → Fin 2 =>
        binary (bits 0) (bits 1) * unary (bits 2)) := by
    funext bits
    rfl
  rw [hproductTable] at hproduct
  exact hproduct

/-- A product-type binary table on physical ports zero and two
remains product type after multiplying by any unary on port one. -/
theorem caiFuTernaryMiddleUnary_productType
    (P : Presentation 2)
    (unary : Fin 2 → P.K)
    (binary : Fin 2 → Fin 2 → P.K)
    (hbinary : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin 2 → Fin 2 =>
          binary (bits 0) (bits 1)))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin 3 → Fin 2 =>
          unary (bits 1) * binary (bits 0) (bits 2))) := by
  let portMap : Fin 2 → Fin 3 := ![0, 2]
  let old : (Fin 2 → Fin 2) → P.K :=
    fun bits => binary (bits 0) (bits 1)
  let lifted : (Fin 3 → Fin 2) → P.K :=
    fun bits => binary (bits 0) (bits 2)
  have hpull : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTablePullback portMap old)) :=
    caiFuOneTableProductType_pullback
      P portMap old hbinary
  have htable : caiFuTablePullback portMap old =
      lifted := by
    funext bits
    simp [caiFuTablePullback, old, lifted, portMap]
  rw [htable] at hpull
  have hunary := caiFuUnaryAtPort_productType
    P (1 : Fin 3) unary
  have hproduct := caiFuOneTableProductType_mul
    P (fun bits : Fin 3 → Fin 2 => unary (bits 1))
    lifted hunary hpull
  have hproductTable : caiFuTableMul
      (fun bits : Fin 3 → Fin 2 => unary (bits 1))
      lifted =
      (fun bits : Fin 3 → Fin 2 =>
        unary (bits 1) * binary (bits 0) (bits 2)) := by
    funext bits
    rfl
  rw [hproductTable] at hproduct
  exact hproduct

/-- Contract the last physical port of a ternary table against the
normalized unary `[1, weight]`. -/
def caiFuTernaryLastContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : (Fin 2 → Fin 2) → P.K :=
  fun bits =>
    table ![bits 0, bits 1, 0] +
      weight * table ![bits 0, bits 1, 1]

/-- Contract the middle physical port, retaining first and last. -/
def caiFuTernaryMiddleContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : (Fin 2 → Fin 2) → P.K :=
  fun bits =>
    table ![bits 0, 0, bits 1] +
      weight * table ![bits 0, 1, bits 1]

/-- A last-port unary factor turns the last-port contraction into
one scalar multiple of the retained binary factor. -/
theorem caiFuTernaryLastContraction_factor
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (binary : Fin 2 → Fin 2 → P.K)
    (hfactor : ∀ bits : Fin 3 → Fin 2,
      table bits =
        binary (bits 0) (bits 1) * unary (bits 2))
    (weight : P.K) :
    caiFuTernaryLastContraction P table weight =
      (fun bits : Fin 2 → Fin 2 =>
        (unary 0 + weight * unary 1) *
          binary (bits 0) (bits 1)) := by
  funext bits
  unfold caiFuTernaryLastContraction
  rw [hfactor ![bits 0, bits 1, 0],
    hfactor ![bits 0, bits 1, 1]]
  simp
  ring

/-- A middle-port unary factor similarly makes the middle-port
contraction a scalar multiple of the retained binary factor. -/
theorem caiFuTernaryMiddleContraction_factor
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (binary : Fin 2 → Fin 2 → P.K)
    (hfactor : ∀ bits : Fin 3 → Fin 2,
      table bits =
        unary (bits 1) * binary (bits 0) (bits 2))
    (weight : P.K) :
    caiFuTernaryMiddleContraction P table weight =
      (fun bits : Fin 2 → Fin 2 =>
        (unary 0 + weight * unary 1) *
          binary (bits 0) (bits 1)) := by
  funext bits
  unfold caiFuTernaryMiddleContraction
  rw [hfactor ![bits 0, 0, bits 1],
    hfactor ![bits 0, 1, bits 1]]
  simp
  ring

/-- If a nonzero last-port contraction of a unary-times-binary
ternary table is product type, then the original ternary table is
product type. -/
theorem caiFuTernaryLastUnary_productType_of_contraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (binary : Fin 2 → Fin 2 → P.K)
    (hfactor : ∀ bits : Fin 3 → Fin 2,
      table bits =
        binary (bits 0) (bits 1) * unary (bits 2))
    (weight : P.K)
    (hscale : unary 0 + weight * unary 1 ≠ 0)
    (hcontract : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table weight))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  rw [caiFuTernaryLastContraction_factor
    P table unary binary hfactor weight] at hcontract
  have hbinary := (caiFuOneTableProductType_scale_iff
    P (fun bits : Fin 2 → Fin 2 =>
      binary (bits 0) (bits 1))
    (unary 0 + weight * unary 1) hscale).mp hcontract
  have hfull := caiFuTernaryLastUnary_productType
    P unary binary hbinary
  have htable : table =
      (fun bits : Fin 3 → Fin 2 =>
        binary (bits 0) (bits 1) * unary (bits 2)) := by
    funext bits
    exact hfactor bits
  rw [htable]
  exact hfull

/-- The middle-port version of the nonzero-contraction product
closure. -/
theorem caiFuTernaryMiddleUnary_productType_of_contraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (binary : Fin 2 → Fin 2 → P.K)
    (hfactor : ∀ bits : Fin 3 → Fin 2,
      table bits =
        unary (bits 1) * binary (bits 0) (bits 2))
    (weight : P.K)
    (hscale : unary 0 + weight * unary 1 ≠ 0)
    (hcontract : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table weight))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  rw [caiFuTernaryMiddleContraction_factor
    P table unary binary hfactor weight] at hcontract
  have hbinary := (caiFuOneTableProductType_scale_iff
    P (fun bits : Fin 2 → Fin 2 =>
      binary (bits 0) (bits 1))
    (unary 0 + weight * unary 1) hscale).mp hcontract
  have hfull := caiFuTernaryMiddleUnary_productType
    P unary binary hbinary
  have htable : table =
      (fun bits : Fin 3 → Fin 2 =>
        unary (bits 1) * binary (bits 0) (bits 2)) := by
    funext bits
    exact hfactor bits
  rw [htable]
  exact hfull

end SymPlGH.Bridge
