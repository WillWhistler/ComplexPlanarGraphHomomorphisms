module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeConnectedBranches

/-!
# Exhaustive K₄ patterns for Cai–Fu's three cube probes

The local first/middle/last branch classifiers leave one or two
D/E edges per perfect matching. A complete matching forces the
connected branch, which is handled separately. When there is one edge per
matching, four of the eight patterns are connected stars and
contradict the two-determinant theorem. The survivors are the
all-E triangle and the three cyclic forms of an E/D/D triangle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

private theorem finThree_otherTwo :
    ∀ d : Fin 3,
      ∃ i j : Fin 3,
        i ≠ j ∧ i ≠ d ∧ j ≠ d := by
  decide

/-- The exact D/E graph possibilities after all nine cube-menu
contractions are product type and the source ternary is not. -/
theorem caiFuThreeProbe_graphPatterns
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (weight : Fin 3 → P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega weight) :
    (((∃ w : P.K, CaiFuTernaryFirstD P table w) ∧
      (∃ w : P.K, CaiFuTernaryFirstE P table w)) ∧
     ((∃ w : P.K, CaiFuTernaryMiddleD P table w) ∧
      (∃ w : P.K, CaiFuTernaryMiddleE P table w)) ∧
     ((∃ w : P.K, CaiFuTernaryLastD P table w) ∧
      (∃ w : P.K, CaiFuTernaryLastE P table w))) ∨
    ((∃ w : P.K, CaiFuTernaryFirstE P table w) ∧
      (∃ w : P.K, CaiFuTernaryMiddleE P table w) ∧
      (∃ w : P.K, CaiFuTernaryLastE P table w)) ∨
    ((∃ w : P.K, CaiFuTernaryFirstE P table w) ∧
      (∃ w : P.K, CaiFuTernaryMiddleD P table w) ∧
      (∃ w : P.K, CaiFuTernaryLastD P table w)) ∨
    ((∃ w : P.K, CaiFuTernaryFirstD P table w) ∧
      (∃ w : P.K, CaiFuTernaryMiddleE P table w) ∧
      (∃ w : P.K, CaiFuTernaryLastD P table w)) ∨
    ((∃ w : P.K, CaiFuTernaryFirstD P table w) ∧
      (∃ w : P.K, CaiFuTernaryMiddleD P table w) ∧
      (∃ w : P.K, CaiFuTernaryLastE P table w)) := by
  have hFirst := caiFuTernary_threeFiniteProbes_firstBranches
    P table weight H.injective H.nonproduct
    H.first H.middle H.last
  have hMiddle := caiFuTernary_threeFiniteProbes_middleBranches
    P table weight H.injective H.nonproduct
    H.first H.middle H.last
  have hLast := caiFuTernary_threeFiniteProbes_lastBranches
    P table weight H.injective H.nonproduct
    H.first H.middle H.last
  by_cases hboth :
      ((∃ w : P.K, CaiFuTernaryFirstD P table w) ∧
        (∃ w : P.K, CaiFuTernaryFirstE P table w)) ∨
      ((∃ w : P.K, CaiFuTernaryMiddleD P table w) ∧
        (∃ w : P.K, CaiFuTernaryMiddleE P table w)) ∨
      ((∃ w : P.K, CaiFuTernaryLastD P table w) ∧
        (∃ w : P.K, CaiFuTernaryLastE P table w))
  · obtain ⟨⟨dF, eF, _, hFd, hFe, _⟩,
      ⟨dM, eM, _, hMd, hMe, _⟩,
      ⟨dL, eL, _, hLd, hLe, _⟩⟩ :=
      caiFuThreeProbe_connected_allFull
        P table omega weight H hboth
    exact Or.inl
      ⟨⟨⟨weight dF, hFd⟩, ⟨weight eF, hFe⟩⟩,
       ⟨⟨weight dM, hMd⟩, ⟨weight eM, hMe⟩⟩,
       ⟨⟨weight dL, hLd⟩, ⟨weight eL, hLe⟩⟩⟩
  · have hFirstSingle :
        (∃ d : Fin 3,
          CaiFuTernaryFirstD P table (weight d) ∧
          ∀ r : Fin 3, r ≠ d →
            caiFuTernaryFirstDet table (weight r) = 0) ∨
        (∃ e : Fin 3,
          CaiFuTernaryFirstE P table (weight e) ∧
          ∀ r : Fin 3, r ≠ e →
            caiFuTernaryFirstDet table (weight r) = 0) := by
        rcases hFirst with ⟨d, e, _, hd, he, _⟩ | h | h
        · exact False.elim
            (hboth (Or.inl ⟨⟨weight d, hd⟩, ⟨weight e, he⟩⟩))
        · exact Or.inl h
        · exact Or.inr h
    have hMiddleSingle :
        (∃ d : Fin 3,
          CaiFuTernaryMiddleD P table (weight d) ∧
          ∀ r : Fin 3, r ≠ d →
            caiFuTernaryMiddleDet P table (weight r) = 0) ∨
        (∃ e : Fin 3,
          CaiFuTernaryMiddleE P table (weight e) ∧
          ∀ r : Fin 3, r ≠ e →
            caiFuTernaryMiddleDet P table (weight r) = 0) := by
        rcases hMiddle with ⟨d, e, _, hd, he, _⟩ | h | h
        · exact False.elim
            (hboth (Or.inr (Or.inl
              ⟨⟨weight d, hd⟩, ⟨weight e, he⟩⟩)))
        · exact Or.inl h
        · exact Or.inr h
    have hLastSingle :
        (∃ d : Fin 3,
          CaiFuTernaryLastD P table (weight d) ∧
          ∀ r : Fin 3, r ≠ d →
            caiFuTernaryLastDet P table (weight r) = 0) ∨
        (∃ e : Fin 3,
          CaiFuTernaryLastE P table (weight e) ∧
          ∀ r : Fin 3, r ≠ e →
            caiFuTernaryLastDet P table (weight r) = 0) := by
        rcases hLast with ⟨d, e, _, hd, he, _⟩ | h | h
        · exact False.elim
            (hboth (Or.inr (Or.inr
              ⟨⟨weight d, hd⟩, ⟨weight e, he⟩⟩)))
        · exact Or.inl h
        · exact Or.inr h
    have hStarAbsurd
        (hall :
          table ![0, 0, 0] * table ![1, 1, 1] =
              table ![0, 0, 1] * table ![1, 1, 0] ∧
            table ![0, 0, 0] * table ![1, 1, 1] =
              table ![0, 1, 0] * table ![1, 0, 1] ∧
            table ![0, 0, 0] * table ![1, 1, 1] =
              table ![0, 1, 1] * table ![1, 0, 0]) : False := by
      rcases hFirstSingle with ⟨d, _, hrest⟩ |
        ⟨e, _, hrest⟩
      · obtain ⟨i, j, hij, hid, hjd⟩ := finThree_otherTwo d
        exact caiFuThreeProbe_first_twoCubeDets_absurd
          P table omega weight H.cube H.menu
          H.injective H.nonproduct hall
          H.first H.middle H.last
          i j hij (hrest i hid) (hrest j hjd)
      · obtain ⟨i, j, hij, hie, hje⟩ := finThree_otherTwo e
        exact caiFuThreeProbe_first_twoCubeDets_absurd
          P table omega weight H.cube H.menu
          H.injective H.nonproduct hall
          H.first H.middle H.last
          i j hij (hrest i hie) (hrest j hje)
    rcases hFirstSingle with ⟨f, hfD, _⟩ | ⟨f, hfE, _⟩ <;>
      rcases hMiddleSingle with ⟨m, hmD, _⟩ | ⟨m, hmE, _⟩ <;>
      rcases hLastSingle with ⟨l, hlD, _⟩ | ⟨l, hlE, _⟩
    · have hAD := caiFuThreeProbe_firstD_pairAD
        P table (weight f) hfD
      have hAC := caiFuThreeProbe_middleD_pairAC
        P table (weight m) hmD
      have hAB := caiFuThreeProbe_lastD_pairAB
        P table (weight l) hlD
      exact False.elim (hStarAbsurd ⟨hAB, hAC, hAD⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨⟨weight f, hfD⟩, ⟨weight m, hmD⟩,
          ⟨weight l, hlE⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨weight f, hfD⟩, ⟨weight m, hmE⟩,
          ⟨weight l, hlD⟩⟩)))
    · have hAD := caiFuThreeProbe_firstD_pairAD
        P table (weight f) hfD
      have hBD := caiFuThreeProbe_middleE_pairBD
        P table (weight m) hmE
      have hCD := caiFuThreeProbe_lastE_pairCD
        P table (weight l) hlE
      have hAB := hAD.trans hBD.symm
      have hAC := hAD.trans hCD.symm
      exact False.elim (hStarAbsurd ⟨hAB, hAC, hAD⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨⟨weight f, hfE⟩, ⟨weight m, hmD⟩,
          ⟨weight l, hlD⟩⟩))
    · have hBC := caiFuThreeProbe_firstE_pairBC
        P table (weight f) hfE
      have hAC := caiFuThreeProbe_middleD_pairAC
        P table (weight m) hmD
      have hCD := caiFuThreeProbe_lastE_pairCD
        P table (weight l) hlE
      have hAB := hAC.trans hBC.symm
      have hAD := hAC.trans hCD
      exact False.elim (hStarAbsurd ⟨hAB, hAC, hAD⟩)
    · have hBC := caiFuThreeProbe_firstE_pairBC
        P table (weight f) hfE
      have hBD := caiFuThreeProbe_middleE_pairBD
        P table (weight m) hmE
      have hAB := caiFuThreeProbe_lastD_pairAB
        P table (weight l) hlD
      have hAC := hAB.trans hBC
      have hAD := hAB.trans hBD
      exact False.elim (hStarAbsurd ⟨hAB, hAC, hAD⟩)
    · exact Or.inr (Or.inl
        ⟨⟨weight f, hfE⟩, ⟨weight m, hmE⟩,
          ⟨weight l, hlE⟩⟩)

end SymPlGH.Bridge
