module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeTrianglePatterns
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeFirstBitFlip

/-!
# Cube-root determinant data in the disconnected triangle cases

The K₄ pattern theorem identifies the surviving D/E edges. For
an E edge, the other two published cube-root probes have zero
determinant. This file keeps the exact physical port and root
weights needed by the exceptional-table theorems.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- Some physical port has both D and E support, possibly at
different cube-root probes. -/
def CaiFuThreeProbeHasFullPort
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) : Prop :=
  ((∃ w : P.K, CaiFuTernaryFirstD P table w) ∧
    (∃ w : P.K, CaiFuTernaryFirstE P table w)) ∨
  ((∃ w : P.K, CaiFuTernaryMiddleD P table w) ∧
    (∃ w : P.K, CaiFuTernaryMiddleE P table w)) ∨
  ((∃ w : P.K, CaiFuTernaryLastD P table w) ∧
    (∃ w : P.K, CaiFuTernaryLastE P table w))

/-- The two cube-root weights different from a selected menu
element are precisely its products by `omega` and `omega²`.
The conclusion is stated for an arbitrary determinant function. -/
theorem caiFuThreeCubeWeightAt_otherTwoZeros
    {K : Type} [Field K]
    (omega : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (det : K → K)
    (selected : Fin 3)
    (hrest : ∀ r : Fin 3, r ≠ selected →
      det (caiFuThreeCubeWeightAt omega r) = 0) :
    det (caiFuThreeCubeWeightAt omega selected * omega) = 0 ∧
      det (caiFuThreeCubeWeightAt omega selected * omega ^ 2) = 0 := by
  have hthree := caiFuCubeRoot_pow_three omega hpoly
  have hfour : omega ^ 4 = omega := by
    calc
      omega ^ 4 = omega ^ 3 * omega := by ring
      _ = omega := by rw [hthree]; ring
  have hmulOne : omega * omega ^ 2 = 1 := by
    calc
      omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := hthree
  have hmulTwo : omega ^ 2 * omega = 1 := by
    calc
      omega ^ 2 * omega = omega ^ 3 := by ring
      _ = 1 := hthree
  have hmulFour : omega ^ 2 * omega ^ 2 = omega := by
    calc
      omega ^ 2 * omega ^ 2 = omega ^ 4 := by ring
      _ = omega := hfour
  fin_cases selected
  · constructor
    · simpa [caiFuThreeCubeWeightAt] using
        hrest 1 (by decide)
    · simpa [caiFuThreeCubeWeightAt] using
        hrest 2 (by decide)
  · constructor
    · simpa [caiFuThreeCubeWeightAt, pow_two] using
        hrest 2 (by decide)
    · simpa [caiFuThreeCubeWeightAt, hmulOne] using
        hrest 0 (by decide)
  · constructor
    · simpa [caiFuThreeCubeWeightAt, hmulTwo] using
        hrest 0 (by decide)
    · simpa [caiFuThreeCubeWeightAt, hmulFour] using
        hrest 1 (by decide)

/-- In a triangle pattern, a first-port E edge has exactly the
two remaining cube-root determinant equations. -/
theorem caiFuThreeProbe_nonconnectedFirstE_twoDets
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hex : ∃ w : P.K, CaiFuTernaryFirstE P table w) :
    ∃ e : Fin 3,
      CaiFuTernaryFirstE P table
        (caiFuThreeCubeWeightAt omega e) ∧
      caiFuTernaryFirstDet table
        (caiFuThreeCubeWeightAt omega e * omega) = 0 ∧
      caiFuTernaryFirstDet table
        (caiFuThreeCubeWeightAt omega e * omega ^ 2) = 0 := by
  rcases caiFuTernary_threeFiniteProbes_firstBranches
      P table (caiFuThreeCubeWeightAt omega)
      H.injective H.nonproduct H.first H.middle H.last with
    ⟨d, e, _, hd, he, _⟩ |
    ⟨d, hd, _⟩ | ⟨e, he, hrest⟩
  · exact False.elim (hno (Or.inl
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩,
       ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩))
  · exact False.elim (hno (Or.inl
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩, hex⟩))
  · obtain ⟨hdetOne, hdetTwo⟩ :=
      caiFuThreeCubeWeightAt_otherTwoZeros
        omega H.cube (caiFuTernaryFirstDet table)
        e hrest
    exact ⟨e, he, hdetOne, hdetTwo⟩

/-- The middle-port counterpart, retaining the original physical
port rather than permuting it in the statement. -/
theorem caiFuThreeProbe_nonconnectedMiddleE_twoDets
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hex : ∃ w : P.K, CaiFuTernaryMiddleE P table w) :
    ∃ e : Fin 3,
      CaiFuTernaryMiddleE P table
        (caiFuThreeCubeWeightAt omega e) ∧
      caiFuTernaryMiddleDet P table
        (caiFuThreeCubeWeightAt omega e * omega) = 0 ∧
      caiFuTernaryMiddleDet P table
        (caiFuThreeCubeWeightAt omega e * omega ^ 2) = 0 := by
  rcases caiFuTernary_threeFiniteProbes_middleBranches
      P table (caiFuThreeCubeWeightAt omega)
      H.injective H.nonproduct H.first H.middle H.last with
    ⟨d, e, _, hd, he, _⟩ |
    ⟨d, hd, _⟩ | ⟨e, he, hrest⟩
  · exact False.elim (hno (Or.inr (Or.inl
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩,
       ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩)))
  · exact False.elim (hno (Or.inr (Or.inl
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩, hex⟩)))
  · obtain ⟨hdetOne, hdetTwo⟩ :=
      caiFuThreeCubeWeightAt_otherTwoZeros
        omega H.cube (caiFuTernaryMiddleDet P table)
        e hrest
    exact ⟨e, he, hdetOne, hdetTwo⟩

/-- The last-port counterpart. -/
theorem caiFuThreeProbe_nonconnectedLastE_twoDets
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hex : ∃ w : P.K, CaiFuTernaryLastE P table w) :
    ∃ e : Fin 3,
      CaiFuTernaryLastE P table
        (caiFuThreeCubeWeightAt omega e) ∧
      caiFuTernaryLastDet P table
        (caiFuThreeCubeWeightAt omega e * omega) = 0 ∧
      caiFuTernaryLastDet P table
        (caiFuThreeCubeWeightAt omega e * omega ^ 2) = 0 := by
  rcases caiFuTernary_threeFiniteProbes_lastBranches
      P table (caiFuThreeCubeWeightAt omega)
      H.injective H.nonproduct H.first H.middle H.last with
    ⟨d, e, _, hd, he, _⟩ |
    ⟨d, hd, _⟩ | ⟨e, he, hrest⟩
  · exact False.elim (hno (Or.inr (Or.inr
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩,
       ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩)))
  · exact False.elim (hno (Or.inr (Or.inr
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩, hex⟩)))
  · obtain ⟨hdetOne, hdetTwo⟩ :=
      caiFuThreeCubeWeightAt_otherTwoZeros
        omega H.cube (caiFuTernaryLastDet P table)
        e hrest
    exact ⟨e, he, hdetOne, hdetTwo⟩

/-- A D edge in a non-full middle-port pattern is supported by
one of the three nonzero published cube-root weights. -/
theorem caiFuThreeProbe_nonconnectedMiddleD_menu
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hdex : ∃ w : P.K, CaiFuTernaryMiddleD P table w) :
    ∃ d : Fin 3,
      CaiFuTernaryMiddleD P table
        (caiFuThreeCubeWeightAt omega d) := by
  rcases caiFuTernary_threeFiniteProbes_middleBranches
      P table (caiFuThreeCubeWeightAt omega)
      H.injective H.nonproduct H.first H.middle H.last with
    ⟨d, e, _, hd, he, _⟩ |
    ⟨d, hd, _⟩ | ⟨e, he, _⟩
  · exact False.elim (hno (Or.inr (Or.inl
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩,
       ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩)))
  · exact ⟨d, hd⟩
  · exact False.elim (hno (Or.inr (Or.inl
      ⟨hdex, ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩)))

/-- A D edge in a non-full last-port pattern uses a published
cube-root weight. -/
theorem caiFuThreeProbe_nonconnectedLastD_menu
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hdex : ∃ w : P.K, CaiFuTernaryLastD P table w) :
    ∃ d : Fin 3,
      CaiFuTernaryLastD P table
        (caiFuThreeCubeWeightAt omega d) := by
  rcases caiFuTernary_threeFiniteProbes_lastBranches
      P table (caiFuThreeCubeWeightAt omega)
      H.injective H.nonproduct H.first H.middle H.last with
    ⟨d, e, _, hd, he, _⟩ |
    ⟨d, hd, _⟩ | ⟨e, he, _⟩
  · exact False.elim (hno (Or.inr (Or.inr
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩,
       ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩)))
  · exact ⟨d, hd⟩
  · exact False.elim (hno (Or.inr (Or.inr
      ⟨hdex, ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩)))

/-- The all-E triangle is the symmetric `[-2,1,1,-2]` exceptional
tensor, with each unary factor from the published cube-root menu. -/
theorem caiFuThreeProbe_nonconnectedAllE_exceptional
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hfE : ∃ w : P.K, CaiFuTernaryFirstE P table w)
    (hmE : ∃ w : P.K, CaiFuTernaryMiddleE P table w)
    (hlE : ∃ w : P.K, CaiFuTernaryLastE P table w) :
    ∃ scalar x y z : P.K,
      scalar ≠ 0 ∧
        CaiFuCubeWeight omega x ∧
        CaiFuCubeWeight omega y ∧
        CaiFuCubeWeight omega z ∧
        table = caiFuThreeProbeTriangleNormalForm
          scalar x y z (-2) (-2) := by
  obtain ⟨f, hf, hdetOne, hdetTwo⟩ :=
    caiFuThreeProbe_nonconnectedFirstE_twoDets
      P table omega H hno hfE
  obtain ⟨m, hm, _, _⟩ :=
    caiFuThreeProbe_nonconnectedMiddleE_twoDets
      P table omega H hno hmE
  obtain ⟨l, hl, _, _⟩ :=
    caiFuThreeProbe_nonconnectedLastE_twoDets
      P table omega H hno hlE
  let x := caiFuThreeCubeWeightAt omega f
  let y := caiFuThreeCubeWeightAt omega m
  let z := caiFuThreeCubeWeightAt omega l
  have hx := caiFuThreeCubeWeightAt_menu omega f
  have hy := caiFuThreeCubeWeightAt_menu omega m
  have hz := caiFuThreeCubeWeightAt_menu omega l
  obtain ⟨scalar, hscalar, htable⟩ :=
    caiFuThreeProbe_threeE_twoDets_exceptional
      P table omega x y z H.cube
      (caiFuCubeWeight_ne_zero omega x H.cube hx)
      (caiFuCubeWeight_ne_zero omega y H.cube hy)
      (caiFuCubeWeight_ne_zero omega z H.cube hz)
      H.nonproduct hf hm hl hdetOne hdetTwo
  exact ⟨scalar, x, y, z, hscalar, hx, hy, hz, htable⟩

/-- The E/D/D triangle is the first-spin flip of the same
exceptional symmetric ternary, again with cube-menu unary factors. -/
theorem caiFuThreeProbe_nonconnectedFirstE_middleLastD_exceptional
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hfE : ∃ w : P.K, CaiFuTernaryFirstE P table w)
    (hmD : ∃ w : P.K, CaiFuTernaryMiddleD P table w)
    (hlD : ∃ w : P.K, CaiFuTernaryLastD P table w) :
    ∃ scalar x y z : P.K,
      scalar ≠ 0 ∧
        CaiFuCubeWeight omega x ∧
        CaiFuCubeWeight omega y ∧
        CaiFuCubeWeight omega z ∧
        table = caiFuTernaryFlipFirst
          (caiFuThreeProbeTriangleNormalForm
            scalar x⁻¹ y z (-2) (-2)) := by
  obtain ⟨f, hf, hdetOne, hdetTwo⟩ :=
    caiFuThreeProbe_nonconnectedFirstE_twoDets
      P table omega H hno hfE
  obtain ⟨m, hm⟩ :=
    caiFuThreeProbe_nonconnectedMiddleD_menu
      P table omega H hno hmD
  obtain ⟨l, hl⟩ :=
    caiFuThreeProbe_nonconnectedLastD_menu
      P table omega H hno hlD
  let x := caiFuThreeCubeWeightAt omega f
  let y := caiFuThreeCubeWeightAt omega m
  let z := caiFuThreeCubeWeightAt omega l
  have hx := caiFuThreeCubeWeightAt_menu omega f
  have hy := caiFuThreeCubeWeightAt_menu omega m
  have hz := caiFuThreeCubeWeightAt_menu omega l
  obtain ⟨scalar, hscalar, htable⟩ :=
    caiFuThreeProbe_firstE_middleLastD_exceptional
      P table omega x y z H.cube
      (caiFuCubeWeight_ne_zero omega x H.cube hx)
      (caiFuCubeWeight_ne_zero omega y H.cube hy)
      (caiFuCubeWeight_ne_zero omega z H.cube hz)
      H.nonproduct hf hm hl hdetOne hdetTwo
  exact ⟨scalar, x, y, z, hscalar, hx, hy, hz, htable⟩

end SymPlGH.Bridge
