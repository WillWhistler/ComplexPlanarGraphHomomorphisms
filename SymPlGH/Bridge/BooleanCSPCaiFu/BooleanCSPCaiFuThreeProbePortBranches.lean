module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeBranches
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbePortTransport

/-!
# Three-probe local branches at every physical ternary port

The first-port finite classification is transported to the middle
and last ports by checked ordered port permutations. Binary
transpose preserves official product type, so the transport does
not assume symmetry of the source tensor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- Middle-port determinant in the retained first/last order. -/
def caiFuTernaryMiddleDet
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : P.K :=
  caiFuTernaryFirstDet
    (caiFuTernaryPermute caiFuTernarySwap01 table) weight

/-- The middle-port determinant is the determinant of the binary table obtained by contracting the
    middle port with the weight. -/
theorem caiFuTernaryMiddleDet_eq
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuTernaryMiddleDet P table weight =
      let contracted :=
        caiFuTernaryMiddleContraction P table weight
      contracted ![0, 0] * contracted ![1, 1] -
        contracted ![0, 1] * contracted ![1, 0] := by
  simp only [caiFuTernaryMiddleDet,
    caiFuTernaryFirstDet,
    caiFuTernarySwap01_firstContraction]

/-- Last-port determinant in the retained first/middle order. -/
def caiFuTernaryLastDet
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : P.K :=
  caiFuTernaryFirstDet
    (caiFuTernaryPermute caiFuTernaryLastFirst table) weight

/-- Let a ternary table not be of product type while each of its unary contractions at three
    distinct probe weights is. Then at the middle port either two distinct probes satisfy the D and
    E conditions and the third has zero middle determinant, or one probe satisfies D (or E) and the
    other two have zero middle determinant. -/
theorem caiFuTernary_threeFiniteProbes_middleBranches
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : Fin 3 → P.K)
    (hinjective : Function.Injective weight)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirst : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table (weight index))))
    (hmiddle : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction P table (weight index))))
    (hlast : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction P table (weight index)))) :
    (∃ d e : Fin 3,
      d ≠ e ∧
        CaiFuTernaryMiddleD P table (weight d) ∧
        CaiFuTernaryMiddleE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ d → r ≠ e →
          caiFuTernaryMiddleDet P table (weight r) = 0) ∨
    (∃ d : Fin 3,
      CaiFuTernaryMiddleD P table (weight d) ∧
        ∀ r : Fin 3, r ≠ d →
          caiFuTernaryMiddleDet P table (weight r) = 0) ∨
    (∃ e : Fin 3,
      CaiFuTernaryMiddleE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ e →
          caiFuTernaryMiddleDet P table (weight r) = 0) := by
  let permuted :=
    caiFuTernaryPermute caiFuTernarySwap01 table
  have hnot' : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage permuted) := by
    intro h
    exact hnot ((caiFuTernaryPermute_productType_iff
      P caiFuTernarySwap01 table).mp h)
  have hfirst' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction
            permuted (weight index))) := by
    rw [caiFuTernarySwap01_firstContraction]
    exact hmiddle index
  have hmiddle' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction
            P permuted (weight index))) := by
    rw [caiFuTernarySwap01_middleContraction]
    exact hfirst index
  have hlast' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction
            P permuted (weight index))) := by
    rw [caiFuTernarySwap01_lastContraction]
    exact caiFuBinaryTranspose_productType P _ (hlast index)
  rcases caiFuTernary_threeFiniteProbes_firstBranches
      P permuted weight hinjective hnot'
      hfirst' hmiddle' hlast' with
      ⟨d, e, hde, hd, he, hrest⟩ |
      ⟨d, hd, hrest⟩ |
      ⟨e, he, hrest⟩
  · refine Or.inl ⟨d, e, hde, ?_, ?_, ?_⟩
    · simpa only [CaiFuTernaryFirstD,
        CaiFuTernaryMiddleD,
        caiFuTernarySwap01_firstContraction, permuted] using hd
    · simpa only [CaiFuTernaryFirstE,
        CaiFuTernaryMiddleE,
        caiFuTernarySwap01_firstContraction, permuted] using he
    · intro r hrd hre
      exact hrest r hrd hre
  · refine Or.inr (Or.inl ⟨d, ?_, ?_⟩)
    · simpa only [CaiFuTernaryFirstD,
        CaiFuTernaryMiddleD,
        caiFuTernarySwap01_firstContraction, permuted] using hd
    · intro r hrd
      exact hrest r hrd
  · refine Or.inr (Or.inr ⟨e, ?_, ?_⟩)
    · simpa only [CaiFuTernaryFirstE,
        CaiFuTernaryMiddleE,
        caiFuTernarySwap01_firstContraction, permuted] using he
    · intro r hre
      exact hrest r hre

/-- Let a ternary table not be of product type while each of its unary contractions at three
    distinct probe weights is. Then at the last port either two distinct probes satisfy the D and E
    conditions and the third has zero last-port determinant, or one probe satisfies D (or E) and
    the other two have zero last-port determinant. -/
theorem caiFuTernary_threeFiniteProbes_lastBranches
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : Fin 3 → P.K)
    (hinjective : Function.Injective weight)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirst : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table (weight index))))
    (hmiddle : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction P table (weight index))))
    (hlast : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction P table (weight index)))) :
    (∃ d e : Fin 3,
      d ≠ e ∧
        CaiFuTernaryLastD P table (weight d) ∧
        CaiFuTernaryLastE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ d → r ≠ e →
          caiFuTernaryLastDet P table (weight r) = 0) ∨
    (∃ d : Fin 3,
      CaiFuTernaryLastD P table (weight d) ∧
        ∀ r : Fin 3, r ≠ d →
          caiFuTernaryLastDet P table (weight r) = 0) ∨
    (∃ e : Fin 3,
      CaiFuTernaryLastE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ e →
          caiFuTernaryLastDet P table (weight r) = 0) := by
  let permuted :=
    caiFuTernaryPermute caiFuTernaryLastFirst table
  have hnot' : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage permuted) := by
    intro h
    exact hnot ((caiFuTernaryPermute_productType_iff
      P caiFuTernaryLastFirst table).mp h)
  have hfirst' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction
            permuted (weight index))) := by
    rw [caiFuTernaryLastFirst_firstContraction]
    exact hlast index
  have hmiddle' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction
            P permuted (weight index))) := by
    rw [caiFuTernaryLastFirst_middleContraction]
    exact caiFuBinaryTranspose_productType P _ (hfirst index)
  have hlast' (index : Fin 3) :
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction
            P permuted (weight index))) := by
    rw [caiFuTernaryLastFirst_lastContraction]
    exact caiFuBinaryTranspose_productType P _ (hmiddle index)
  rcases caiFuTernary_threeFiniteProbes_firstBranches
      P permuted weight hinjective hnot'
      hfirst' hmiddle' hlast' with
      ⟨d, e, hde, hd, he, hrest⟩ |
      ⟨d, hd, hrest⟩ |
      ⟨e, he, hrest⟩
  · refine Or.inl ⟨d, e, hde, ?_, ?_, ?_⟩
    · simpa only [CaiFuTernaryFirstD,
        CaiFuTernaryLastD,
        caiFuTernaryLastFirst_firstContraction, permuted] using hd
    · simpa only [CaiFuTernaryFirstE,
        CaiFuTernaryLastE,
        caiFuTernaryLastFirst_firstContraction, permuted] using he
    · intro r hrd hre
      exact hrest r hrd hre
  · refine Or.inr (Or.inl ⟨d, ?_, ?_⟩)
    · simpa only [CaiFuTernaryFirstD,
        CaiFuTernaryLastD,
        caiFuTernaryLastFirst_firstContraction, permuted] using hd
    · intro r hrd
      exact hrest r hrd
  · refine Or.inr (Or.inr ⟨e, ?_, ?_⟩)
    · simpa only [CaiFuTernaryFirstE,
        CaiFuTernaryLastE,
        caiFuTernaryLastFirst_firstContraction, permuted] using he
    · intro r hre
      exact hrest r hre

end SymPlGH.Bridge
