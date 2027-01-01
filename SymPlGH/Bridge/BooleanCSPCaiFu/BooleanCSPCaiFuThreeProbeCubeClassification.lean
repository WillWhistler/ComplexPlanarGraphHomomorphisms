module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeCyclicTriangles

/-!
# The algebraic nine-probe conclusion of Cai–Fu Lemma 7.7

Combining the K₄ D/E graph classification with the cube-root
determinant equations yields the connected root exceptional form
or one of the two triangle exceptional forms. An asymmetric
triangle is kept with its literal cyclic port turn.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- Zero, one, or two physical cyclic turns of an ordered ternary
table. The old last port is first after one turn. -/
def caiFuTernaryCyclicTurns
    {K : Type} [Field K]
    (turns : Fin 3)
    (table : (Fin 3 → Fin 2) → K) :
    (Fin 3 → Fin 2) → K :=
  if turns = 0 then table
  else if turns = 1 then
    caiFuTernaryPermute caiFuTernaryLastFirst table
  else
    caiFuTernaryPermute caiFuTernaryLastFirst
      (caiFuTernaryPermute caiFuTernaryLastFirst table)

/-- Cai–Fu Lemma 7.7 at the exact table level, under the
published three normalized cube-root probes at all three ports.
The connected form has `xi` in the root menu; the two triangle
forms retain their physical cyclic order. -/
theorem caiFuThreeProbe_cubeLemma77_classification
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega)) :
    (∃ xi rho scalar x y z : P.K,
      CaiFuCubeWeight omega xi ∧
      xi = rho ^ 2 ∧
      (rho = omega ∨ rho = omega ^ 2) ∧
      scalar ≠ 0 ∧
      CaiFuCubeWeight omega x ∧
      CaiFuCubeWeight omega y ∧
      CaiFuCubeWeight omega z ∧
      table = caiFuThreeProbeRootNormalForm
        scalar xi x y z) ∨
    (∃ scalar x y z : P.K,
      scalar ≠ 0 ∧
      CaiFuCubeWeight omega x ∧
      CaiFuCubeWeight omega y ∧
      CaiFuCubeWeight omega z ∧
      table = caiFuThreeProbeTriangleNormalForm
        scalar x y z (-2) (-2)) ∨
    (∃ turns : Fin 3,
      ∃ scalar x y z : P.K,
        scalar ≠ 0 ∧
        CaiFuCubeWeight omega x ∧
        CaiFuCubeWeight omega y ∧
        CaiFuCubeWeight omega z ∧
        caiFuTernaryCyclicTurns turns table =
          caiFuTernaryFlipFirst
            (caiFuThreeProbeTriangleNormalForm
              scalar x⁻¹ y z (-2) (-2))) := by
  by_cases hfull : CaiFuThreeProbeHasFullPort P table
  · obtain ⟨⟨dF, eF, hdeF, hFd, hFe, _⟩,
      ⟨dM, eM, _, hMd, hMe, _⟩,
      ⟨dL, eL, _, hLd, hLe, _⟩⟩ :=
      caiFuThreeProbe_connected_allFull
        P table omega (caiFuThreeCubeWeightAt omega)
        H hfull
    have hne :
        caiFuThreeCubeWeightAt omega dF ≠
          caiFuThreeCubeWeightAt omega eF := by
      intro h
      exact hdeF (H.injective h)
    obtain ⟨xi, rho, hxi, hxiRoot, hrho,
      hscalar, htable⟩ :=
      caiFuThreeProbe_cubeConnectedRootNormalForm
        P table omega
        (caiFuThreeCubeWeightAt omega dF)
        (caiFuThreeCubeWeightAt omega eF)
        (caiFuThreeCubeWeightAt omega dM)
        (caiFuThreeCubeWeightAt omega eM)
        (caiFuThreeCubeWeightAt omega dL)
        (caiFuThreeCubeWeightAt omega eL)
        H.cube
        (caiFuThreeCubeWeightAt_menu omega dF)
        (caiFuThreeCubeWeightAt_menu omega eF)
        hne H.nonproduct
        hFd hFe hMd hMe hLd hLe
    exact Or.inl
      ⟨xi, rho, _, _, _, _, hxi, hxiRoot,
        hrho, hscalar,
        caiFuThreeCubeWeightAt_menu omega dF,
        caiFuThreeCubeWeightAt_menu omega dM,
        caiFuThreeCubeWeightAt_menu omega dL,
        htable⟩
  · rcases caiFuThreeProbe_graphPatterns
        P table omega (caiFuThreeCubeWeightAt omega) H with
      hconnected | hallE | hfirstE | hmiddleE | hlastE
    · exact False.elim (hfull (Or.inl hconnected.1))
    · obtain ⟨hf, hm, hl⟩ := hallE
      obtain ⟨scalar, x, y, z, hscalar,
        hx, hy, hz, htable⟩ :=
        caiFuThreeProbe_nonconnectedAllE_exceptional
          P table omega H hfull hf hm hl
      exact Or.inr (Or.inl
        ⟨scalar, x, y, z,
          hscalar, hx, hy, hz, htable⟩)
    · obtain ⟨hf, hm, hl⟩ := hfirstE
      obtain ⟨scalar, x, y, z, hscalar,
        hx, hy, hz, htable⟩ :=
        caiFuThreeProbe_nonconnectedFirstE_middleLastD_exceptional
          P table omega H hfull hf hm hl
      exact Or.inr (Or.inr
        ⟨0, scalar, x, y, z,
          hscalar, hx, hy, hz,
          by simpa [caiFuTernaryCyclicTurns] using htable⟩)
    · obtain ⟨hf, hm, hl⟩ := hmiddleE
      obtain ⟨scalar, x, y, z, hscalar,
        hx, hy, hz, htable⟩ :=
        caiFuThreeProbe_nonconnectedMiddleE_firstLastD_exceptional
          P table omega H hfull hf hm hl
      exact Or.inr (Or.inr
        ⟨2, scalar, x, y, z,
          hscalar, hx, hy, hz,
          by simpa [caiFuTernaryCyclicTurns] using htable⟩)
    · obtain ⟨hf, hm, hl⟩ := hlastE
      obtain ⟨scalar, x, y, z, hscalar,
        hx, hy, hz, htable⟩ :=
        caiFuThreeProbe_nonconnectedLastE_firstMiddleD_exceptional
          P table omega H hfull hf hm hl
      exact Or.inr (Or.inr
        ⟨1, scalar, x, y, z,
          hscalar, hx, hy, hz,
          by simpa [caiFuTernaryCyclicTurns] using htable⟩)

end SymPlGH.Bridge
