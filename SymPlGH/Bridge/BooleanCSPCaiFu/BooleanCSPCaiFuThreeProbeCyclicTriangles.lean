module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeTriangleDetData

/-!
# Cyclicly oriented E/D/D triangles in Cai–Fu Lemma 7.7

The asymmetric exceptional tensor must retain the order of its
three ports. Two cyclic rotations put the remaining E/D/D triangle
patterns into the checked first-E normal form, without identifying
arbitrary transpositions as physical planar rotations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- A D edge at the first physical port of a non-full pattern has
a selected published cube-root weight. -/
theorem caiFuThreeProbe_nonconnectedFirstD_menu
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hdex : ∃ w : P.K, CaiFuTernaryFirstD P table w) :
    ∃ d : Fin 3,
      CaiFuTernaryFirstD P table
        (caiFuThreeCubeWeightAt omega d) := by
  rcases caiFuTernary_threeFiniteProbes_firstBranches
      P table (caiFuThreeCubeWeightAt omega)
      H.injective H.nonproduct H.first H.middle H.last with
    ⟨d, e, _, hd, he, _⟩ |
    ⟨d, hd, _⟩ | ⟨e, he, _⟩
  · exact False.elim (hno (Or.inl
      ⟨⟨caiFuThreeCubeWeightAt omega d, hd⟩,
       ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩))
  · exact ⟨d, hd⟩
  · exact False.elim (hno (Or.inl
      ⟨hdex, ⟨caiFuThreeCubeWeightAt omega e, he⟩⟩))

/-- The last-E triangle becomes a first-E/middle-D/last-D
triangle after one cyclic turn. The conclusion retains that
literal ordered rotation. -/
theorem caiFuThreeProbe_nonconnectedLastE_firstMiddleD_exceptional
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hfD : ∃ w : P.K, CaiFuTernaryFirstD P table w)
    (hmD : ∃ w : P.K, CaiFuTernaryMiddleD P table w)
    (hlE : ∃ w : P.K, CaiFuTernaryLastE P table w) :
    ∃ scalar x y z : P.K,
      scalar ≠ 0 ∧
        CaiFuCubeWeight omega x ∧
        CaiFuCubeWeight omega y ∧
        CaiFuCubeWeight omega z ∧
        caiFuTernaryPermute caiFuTernaryLastFirst table =
          caiFuTernaryFlipFirst
            (caiFuThreeProbeTriangleNormalForm
              scalar x⁻¹ y z (-2) (-2)) := by
  obtain ⟨f, hf⟩ :=
    caiFuThreeProbe_nonconnectedFirstD_menu
      P table omega H hno hfD
  obtain ⟨m, hm⟩ :=
    caiFuThreeProbe_nonconnectedMiddleD_menu
      P table omega H hno hmD
  obtain ⟨l, hl, hdetOne, hdetTwo⟩ :=
    caiFuThreeProbe_nonconnectedLastE_twoDets
      P table omega H hno hlE
  let rotated := caiFuTernaryPermute caiFuTernaryLastFirst table
  let x := caiFuThreeCubeWeightAt omega l
  let y := caiFuThreeCubeWeightAt omega f
  let z := caiFuThreeCubeWeightAt omega m
  have hx := caiFuThreeCubeWeightAt_menu omega l
  have hy := caiFuThreeCubeWeightAt_menu omega f
  have hz := caiFuThreeCubeWeightAt_menu omega m
  have hnonproduct :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage rotated) := by
    intro h
    exact H.nonproduct ((caiFuTernaryPermute_productType_iff
      P caiFuTernaryLastFirst table).mp h)
  have hfirstE : CaiFuTernaryFirstE P rotated x := by
    simpa only [CaiFuTernaryFirstE,
      CaiFuTernaryLastE,
      caiFuTernaryLastFirst_firstContraction,
      rotated] using hl
  have hmiddleD : CaiFuTernaryMiddleD P rotated y := by
    simpa [CaiFuTernaryMiddleD,
      CaiFuTernaryFirstD,
      caiFuTernaryLastFirst_middleContraction,
      caiFuBinaryTranspose, rotated] using hf
  have hlastD : CaiFuTernaryLastD P rotated z := by
    simpa [CaiFuTernaryLastD,
      CaiFuTernaryMiddleD,
      caiFuTernaryLastFirst_lastContraction,
      caiFuBinaryTranspose, rotated] using hm
  have hrotDetOne :
      caiFuTernaryFirstDet rotated (x * omega) = 0 := by
    exact hdetOne
  have hrotDetTwo :
      caiFuTernaryFirstDet rotated (x * omega ^ 2) = 0 := by
    exact hdetTwo
  obtain ⟨scalar, hscalar, htable⟩ :=
    caiFuThreeProbe_firstE_middleLastD_exceptional
      P rotated omega x y z H.cube
      (caiFuCubeWeight_ne_zero omega x H.cube hx)
      (caiFuCubeWeight_ne_zero omega y H.cube hy)
      (caiFuCubeWeight_ne_zero omega z H.cube hz)
      hnonproduct hfirstE hmiddleD hlastD
      hrotDetOne hrotDetTwo
  exact ⟨scalar, x, y, z, hscalar, hx, hy, hz, htable⟩

/-- Contracting the middle port after two cyclic turns transposes
the original middle-port binary contraction. Its determinant is
unchanged. -/
theorem caiFuThreeProbe_rotateTwice_firstDet
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuTernaryFirstDet
      (caiFuTernaryPermute caiFuTernaryLastFirst
        (caiFuTernaryPermute caiFuTernaryLastFirst table))
      weight =
    caiFuTernaryMiddleDet P table weight := by
  rw [caiFuTernaryMiddleDet_eq]
  simp only [caiFuTernaryFirstDet,
    caiFuTernaryLastFirst_firstContraction,
    caiFuTernaryLastFirst_lastContraction,
    caiFuBinaryTranspose]
  simp
  ring

/-- The middle-E triangle becomes first-E/middle-D/last-D after
two cyclic turns. In particular, no reflection of the asymmetric
exceptional ternary is used. -/
theorem caiFuThreeProbe_nonconnectedMiddleE_firstLastD_exceptional
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hno : ¬ CaiFuThreeProbeHasFullPort P table)
    (hfD : ∃ w : P.K, CaiFuTernaryFirstD P table w)
    (hmE : ∃ w : P.K, CaiFuTernaryMiddleE P table w)
    (hlD : ∃ w : P.K, CaiFuTernaryLastD P table w) :
    ∃ scalar x y z : P.K,
      scalar ≠ 0 ∧
        CaiFuCubeWeight omega x ∧
        CaiFuCubeWeight omega y ∧
        CaiFuCubeWeight omega z ∧
        caiFuTernaryPermute caiFuTernaryLastFirst
          (caiFuTernaryPermute caiFuTernaryLastFirst table) =
          caiFuTernaryFlipFirst
            (caiFuThreeProbeTriangleNormalForm
              scalar x⁻¹ y z (-2) (-2)) := by
  obtain ⟨f, hf⟩ :=
    caiFuThreeProbe_nonconnectedFirstD_menu
      P table omega H hno hfD
  obtain ⟨m, hm, hdetOne, hdetTwo⟩ :=
    caiFuThreeProbe_nonconnectedMiddleE_twoDets
      P table omega H hno hmE
  obtain ⟨l, hl⟩ :=
    caiFuThreeProbe_nonconnectedLastD_menu
      P table omega H hno hlD
  let rotatedOne :=
    caiFuTernaryPermute caiFuTernaryLastFirst table
  let rotatedTwo :=
    caiFuTernaryPermute caiFuTernaryLastFirst rotatedOne
  let x := caiFuThreeCubeWeightAt omega m
  let y := caiFuThreeCubeWeightAt omega l
  let z := caiFuThreeCubeWeightAt omega f
  have hx := caiFuThreeCubeWeightAt_menu omega m
  have hy := caiFuThreeCubeWeightAt_menu omega l
  have hz := caiFuThreeCubeWeightAt_menu omega f
  have hnonproductOne :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage rotatedOne) := by
    intro h
    exact H.nonproduct ((caiFuTernaryPermute_productType_iff
      P caiFuTernaryLastFirst table).mp h)
  have hnonproductTwo :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage rotatedTwo) := by
    intro h
    exact hnonproductOne ((caiFuTernaryPermute_productType_iff
      P caiFuTernaryLastFirst rotatedOne).mp h)
  have hfirstE : CaiFuTernaryFirstE P rotatedTwo x := by
    simpa [CaiFuTernaryFirstE,
      CaiFuTernaryMiddleE,
      caiFuTernaryLastFirst_firstContraction,
      caiFuTernaryLastFirst_lastContraction,
      caiFuBinaryTranspose, rotatedTwo, rotatedOne,
      and_comm] using hm
  have hmiddleD : CaiFuTernaryMiddleD P rotatedTwo y := by
    simpa [CaiFuTernaryMiddleD,
      CaiFuTernaryLastD,
      caiFuTernaryLastFirst_middleContraction,
      caiFuTernaryLastFirst_firstContraction,
      caiFuBinaryTranspose, rotatedTwo, rotatedOne] using hl
  have hlastD : CaiFuTernaryLastD P rotatedTwo z := by
    simpa [CaiFuTernaryLastD,
      CaiFuTernaryFirstD,
      caiFuTernaryLastFirst_lastContraction,
      caiFuTernaryLastFirst_middleContraction,
      caiFuBinaryTranspose, rotatedTwo, rotatedOne] using hf
  have hrotDetOne :
      caiFuTernaryFirstDet rotatedTwo (x * omega) = 0 := by
    rw [caiFuThreeProbe_rotateTwice_firstDet]
    exact hdetOne
  have hrotDetTwo :
      caiFuTernaryFirstDet rotatedTwo (x * omega ^ 2) = 0 := by
    rw [caiFuThreeProbe_rotateTwice_firstDet]
    exact hdetTwo
  obtain ⟨scalar, hscalar, htable⟩ :=
    caiFuThreeProbe_firstE_middleLastD_exceptional
      P rotatedTwo omega x y z H.cube
      (caiFuCubeWeight_ne_zero omega x H.cube hx)
      (caiFuCubeWeight_ne_zero omega y H.cube hy)
      (caiFuCubeWeight_ne_zero omega z H.cube hz)
      hnonproductTwo hfirstE hmiddleD hlastD
      hrotDetOne hrotDetTwo
  exact ⟨scalar, x, y, z, hscalar, hx, hy, hz, htable⟩

end SymPlGH.Bridge
