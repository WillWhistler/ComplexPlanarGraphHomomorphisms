module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryTernaryResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
public import SymPlGH.Bridge.Palette.PaletteUnaryCollar
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTwoCopyPhysical

/-!
# Physical weighted two-copy Corollary 7.8 gadget

Two actual positive weighted-equality wires connect two actual
right ternary sources in the outer-plane crossed network.
Both negative first ports survive. The exact value is the
two-copy crossed contraction with the normalized internal unary
weight at both seams, including the squared wire scale.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- Cross two ordered ternary copies with the same normalized
weighted equality at both internal seams. -/
def caiFuThreeProbeWeightedCrossedGram
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K)
    (weight : K)
    (bits : Fin 2 → Fin 2) : K :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    table ![bits 0, a, b] *
      table ![bits 1, b, a] *
      (if a = 0 then 1 else weight) *
      (if b = 0 then 1 else weight)

/-- The physical two-copy network with two identical weighted
equality wires has exactly the weighted crossed Gram value. -/
theorem caiFuTwoCopyPhysical_weightedValue
    (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin 3 => false))
    (wire : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => true))
    (scalar weight : P.K)
    (hwire : ∀ a b : Fin 2,
      wire.sourceValue ![a, b] =
        if a = b then
          scalar * (if a = 0 then 1 else weight)
        else 0) :
    (caiFuTwoCopyPhysical P.palette source source wire wire).sourceValue =
      (fun bits => scalar ^ 2 *
        caiFuThreeProbeWeightedCrossedGram
          source.sourceValue weight bits) := by
  funext bits
  rw [caiFuTwoCopyPhysical_value]
  simp_rw [hwire]
  simp [caiFuThreeProbeWeightedCrossedGram,
    Fin.sum_univ_two];
    ring

end SymPlGH.Bridge
