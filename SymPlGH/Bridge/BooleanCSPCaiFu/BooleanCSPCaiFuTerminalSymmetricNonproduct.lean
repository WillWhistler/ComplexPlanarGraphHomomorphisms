module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbeActualBranch
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedSourceQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPlanarLift
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710NamedTargetCoverage
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbeddingProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFirstContractionActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeTernaryBase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedZeroBranch
/-!
# Symmetric non-product terminal sources

The exceptional Cai–Fu four-probe ternary and both parity ternaries
are symmetric and outside official product type. A common Hankel minor
of a symmetric ternary product table vanishes; their three explicit
layer values violate that identity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open SymPlGH.GHStatement

/-- The two Hamming-weight conventions used by the Cai–Fu and
binary-product modules agree on Boolean assignments. -/
theorem caiFuHammingWeight_eq_binaryOneCount
    {n : ℕ} (bits : Fin n → Fin 2) :
    booleanHammingWeight bits = binaryOneCount bits := by
  simp only [booleanHammingWeight, binaryOneCount]
  have hbit (port : Fin n) :
      (bits port).val =
        if bits port = 1 then 1 else 0 := by
    by_cases h : bits port = 1
    · simp [h]
    · have hv : (bits port).val ≠ 1 := by
        simpa [Fin.ext_iff] using h
      simp [h]
      omega
  simp_rw [hbit]
  simp

end SymPlGH.Bridge
