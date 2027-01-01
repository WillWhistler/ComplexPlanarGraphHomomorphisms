module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryEqualLayer

/-!
# A projective infinite probe in Cai–Fu's D/E branches

The unary `[0,1]` reads the first-port one slice. A finite unary
`[1,a]` and `[0,1]` therefore separate the two slices at every
specified binary entry without dividing by `a`. After the D or E
entries vanish, the checked opposite/equal-layer theorem uses any
nonzero finite middle-port probe whose contraction is product type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- First-port `D` condition for the projective unary `[0,1]`. -/
def CaiFuTernaryFirstInfiniteD
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) : Prop :=
  caiFuTernaryFirstInfiniteContraction table ![0, 0] = 0 ∧
    caiFuTernaryFirstInfiniteContraction table ![1, 1] = 0

/-- First-port `E` condition for `[0,1]`. -/
def CaiFuTernaryFirstInfiniteE
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) : Prop :=
  caiFuTernaryFirstInfiniteContraction table ![0, 1] = 0 ∧
    caiFuTernaryFirstInfiniteContraction table ![1, 0] = 0

/-- One finite and one infinite `D` probe remove both first-port
slices at the equal-middle/last entries. -/
theorem caiFuTernaryFirstD_finiteInfinite_zeroLayers
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a : P.K)
    (hfinite : CaiFuTernaryFirstD P table a)
    (hinfinite : CaiFuTernaryFirstInfiniteD P table) :
    table ![0, 0, 0] = 0 ∧
      table ![1, 0, 0] = 0 ∧
      table ![0, 1, 1] = 0 ∧
      table ![1, 1, 1] = 0 := by
  have h100 : table ![1, 0, 0] = 0 := hinfinite.1
  have h111 : table ![1, 1, 1] = 0 := hinfinite.2
  have h000 : table ![0, 0, 0] = 0 := by
    have h := hfinite.1
    simpa [CaiFuTernaryFirstD,
      caiFuFirstUnaryContraction, h100] using h
  have h011 : table ![0, 1, 1] = 0 := by
    have h := hfinite.2
    simpa [CaiFuTernaryFirstD,
      caiFuFirstUnaryContraction, h111] using h
  exact ⟨h000, h100, h011, h111⟩

/-- The projective `D` branch needs one nonzero finite probe on
the middle physical port. -/
theorem caiFuTernaryFirstD_finiteInfinite_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a middleWeight : P.K) (hmiddleWeight : middleWeight ≠ 0)
    (hfinite : CaiFuTernaryFirstD P table a)
    (hinfinite : CaiFuTernaryFirstInfiniteD P table)
    (hmiddle : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table middleWeight))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  obtain ⟨h000, h100, h011, h111⟩ :=
    caiFuTernaryFirstD_finiteInfinite_zeroLayers
      P table a hfinite hinfinite
  exact caiFuTernaryOppositeLayers_productType_of_middleContraction
    P table middleWeight hmiddleWeight
    h000 h100 h011 h111 hmiddle

/-- One finite and one infinite `E` probe remove both first-port
slices at the opposite-middle/last entries. -/
theorem caiFuTernaryFirstE_finiteInfinite_zeroLayers
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a : P.K)
    (hfinite : CaiFuTernaryFirstE P table a)
    (hinfinite : CaiFuTernaryFirstInfiniteE P table) :
    table ![0, 0, 1] = 0 ∧
      table ![1, 0, 1] = 0 ∧
      table ![0, 1, 0] = 0 ∧
      table ![1, 1, 0] = 0 := by
  have h101 : table ![1, 0, 1] = 0 := hinfinite.1
  have h110 : table ![1, 1, 0] = 0 := hinfinite.2
  have h001 : table ![0, 0, 1] = 0 := by
    have h := hfinite.1
    simpa [CaiFuTernaryFirstE,
      caiFuFirstUnaryContraction, h101] using h
  have h010 : table ![0, 1, 0] = 0 := by
    have h := hfinite.2
    simpa [CaiFuTernaryFirstE,
      caiFuFirstUnaryContraction, h110] using h
  exact ⟨h001, h101, h010, h110⟩

/-- The projective `E` branch has the same exact middle-port
product-type conclusion. -/
theorem caiFuTernaryFirstE_finiteInfinite_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a middleWeight : P.K) (hmiddleWeight : middleWeight ≠ 0)
    (hfinite : CaiFuTernaryFirstE P table a)
    (hinfinite : CaiFuTernaryFirstInfiniteE P table)
    (hmiddle : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table middleWeight))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  obtain ⟨h001, h101, h010, h110⟩ :=
    caiFuTernaryFirstE_finiteInfinite_zeroLayers
      P table a hfinite hinfinite
  exact caiFuTernaryEqualLayers_productType_of_middleContraction
    P table middleWeight hmiddleWeight
    h001 h101 h010 h110 hmiddle

end SymPlGH.Bridge
