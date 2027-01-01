module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeConnectedDet

/-!
# Connected D/E branch of Cai–Fu Lemma 7.7

For the three cube-root probes, the local finite classifier gives
each port one or two D/E edges. If any port has both, the three
matchings connect all four antipodal pair products. The checked
two-determinant contradiction then forces both D and E at every
port. This is the graph step used before the common-ratio normal
form.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- Cai–Fu's three normalized cube-root unary weights, in their
published order. -/
def caiFuThreeCubeWeightAt
    {K : Type} [Field K] (omega : K) :
    Fin 3 → K :=
  ![1, omega, omega ^ 2]

/-- Each of the three probe weights `1, ω, ω²` is a cube-root weight. -/
theorem caiFuThreeCubeWeightAt_menu
    {K : Type} [Field K]
    (omega : K) (index : Fin 3) :
    CaiFuCubeWeight omega
      (caiFuThreeCubeWeightAt omega index) := by
  fin_cases index <;>
    simp [caiFuThreeCubeWeightAt, CaiFuCubeWeight]

/-- The three listed cube weights are distinct. -/
theorem caiFuThreeCubeWeightAt_injective
    (P : Presentation 2)
    (omega : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0) :
    Function.Injective (caiFuThreeCubeWeightAt omega) := by
  letI : CharZero P.K := algebraRat.charZero P.K
  have hωne1 : omega ≠ 1 := by
    intro h
    rw [h] at hpoly
    norm_num at hpoly
  have hωtwoNe1 : omega ^ 2 ≠ 1 := by
    intro h
    have hthree := caiFuCubeRoot_pow_three omega hpoly
    have hωeq1 : omega = 1 := by
      calc
        omega = omega * omega ^ 2 := by rw [h]; ring
        _ = omega ^ 3 := by ring
        _ = 1 := hthree
    exact hωne1 hωeq1
  have hωneTwo : omega ≠ omega ^ 2 := by
    intro h
    have hω := caiFuCubeRoot_ne_zero omega hpoly
    have hprod : omega * (1 - omega) = 0 := by
      linear_combination h
    have hone : 1 - omega = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hω
    exact hωne1 (sub_eq_zero.mp hone).symm
  have h1neω : (1 : P.K) ≠ omega := Ne.symm hωne1
  have h1neTwo : (1 : P.K) ≠ omega ^ 2 :=
    Ne.symm hωtwoNe1
  have hωtwoNeω : omega ^ 2 ≠ omega :=
    Ne.symm hωneTwo
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [caiFuThreeCubeWeightAt,
      hωne1, hωtwoNe1, hωneTwo,
      h1neω, h1neTwo, hωtwoNeω] at hij ⊢

/-- All ordered three-probe premises of Cai–Fu Lemma 7.7. -/
structure CaiFuThreeProbeCubeHypotheses
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (weight : Fin 3 → P.K) : Prop where
  cube : omega ^ 2 + omega + 1 = 0
  menu : ∀ i : Fin 3, CaiFuCubeWeight omega (weight i)
  injective : Function.Injective weight
  nonproduct : ¬ FixedLanguageProductType P
    (caiFuOneTableLanguage table)
  first : ∀ i : Fin 3,
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table (weight i)))
  middle : ∀ i : Fin 3,
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table (weight i)))
  last : ∀ i : Fin 3,
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table (weight i)))

/-- Package the exact three published weights and all nine local
product-type premises into the uniform three-probe interface. -/
theorem CaiFuThreeProbeCubeHypotheses.of_three_weights
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirst : ∀ i : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table
            (caiFuThreeCubeWeightAt omega i))))
    (hmiddle : ∀ i : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction P table
            (caiFuThreeCubeWeightAt omega i))))
    (hlast : ∀ i : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction P table
            (caiFuThreeCubeWeightAt omega i)))) :
    CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega) where
  cube := hpoly
  menu := caiFuThreeCubeWeightAt_menu omega
  injective := caiFuThreeCubeWeightAt_injective P omega hpoly
  nonproduct := hnot
  first := hfirst
  middle := hmiddle
  last := hlast

private theorem finThree_twoOthers :
    ∀ d : Fin 3,
      ∃ i j : Fin 3,
        i ≠ j ∧ i ≠ d ∧ j ≠ d := by
  decide

/-- A complete matching at any one port makes every port's local
pattern one D, one E, and one determinant. -/
theorem caiFuThreeProbe_connected_allFull
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (weight : Fin 3 → P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega weight)
    (hboth :
      ((∃ w : P.K, CaiFuTernaryFirstD P table w) ∧
        (∃ w : P.K, CaiFuTernaryFirstE P table w)) ∨
      ((∃ w : P.K, CaiFuTernaryMiddleD P table w) ∧
        (∃ w : P.K, CaiFuTernaryMiddleE P table w)) ∨
      ((∃ w : P.K, CaiFuTernaryLastD P table w) ∧
        (∃ w : P.K, CaiFuTernaryLastE P table w))) :
    (∃ d e : Fin 3,
      d ≠ e ∧
        CaiFuTernaryFirstD P table (weight d) ∧
        CaiFuTernaryFirstE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ d → r ≠ e →
          caiFuTernaryFirstDet table (weight r) = 0) ∧
    (∃ d e : Fin 3,
      d ≠ e ∧
        CaiFuTernaryMiddleD P table (weight d) ∧
        CaiFuTernaryMiddleE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ d → r ≠ e →
          caiFuTernaryMiddleDet P table (weight r) = 0) ∧
    (∃ d e : Fin 3,
      d ≠ e ∧
        CaiFuTernaryLastD P table (weight d) ∧
        CaiFuTernaryLastE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ d → r ≠ e →
          caiFuTernaryLastDet P table (weight r) = 0) := by
  have hFirst := caiFuTernary_threeFiniteProbes_firstBranches
    P table weight H.injective H.nonproduct
    H.first H.middle H.last
  have hMiddle := caiFuTernary_threeFiniteProbes_middleBranches
    P table weight H.injective H.nonproduct
    H.first H.middle H.last
  have hLast := caiFuTernary_threeFiniteProbes_lastBranches
    P table weight H.injective H.nonproduct
    H.first H.middle H.last
  have hF :
      (∃ w : P.K, CaiFuTernaryFirstD P table w) ∨
        (∃ w : P.K, CaiFuTernaryFirstE P table w) := by
    rcases hFirst with ⟨d, e, _, hd, _, _⟩ |
      ⟨d, hd, _⟩ | ⟨e, he, _⟩
    · exact Or.inl ⟨weight d, hd⟩
    · exact Or.inl ⟨weight d, hd⟩
    · exact Or.inr ⟨weight e, he⟩
  have hM :
      (∃ w : P.K, CaiFuTernaryMiddleD P table w) ∨
        (∃ w : P.K, CaiFuTernaryMiddleE P table w) := by
    rcases hMiddle with ⟨d, e, _, hd, _, _⟩ |
      ⟨d, hd, _⟩ | ⟨e, he, _⟩
    · exact Or.inl ⟨weight d, hd⟩
    · exact Or.inl ⟨weight d, hd⟩
    · exact Or.inr ⟨weight e, he⟩
  have hL :
      (∃ w : P.K, CaiFuTernaryLastD P table w) ∨
        (∃ w : P.K, CaiFuTernaryLastE P table w) := by
    rcases hLast with ⟨d, e, _, hd, _, _⟩ |
      ⟨d, hd, _⟩ | ⟨e, he, _⟩
    · exact Or.inl ⟨weight d, hd⟩
    · exact Or.inl ⟨weight d, hd⟩
    · exact Or.inr ⟨weight e, he⟩
  have hall := caiFuThreeProbe_allPairProducts_of_DE
    P table hF hM hL hboth
  have hFirstFull :
      ∃ d e : Fin 3,
        d ≠ e ∧
          CaiFuTernaryFirstD P table (weight d) ∧
          CaiFuTernaryFirstE P table (weight e) ∧
          ∀ r : Fin 3, r ≠ d → r ≠ e →
            caiFuTernaryFirstDet table (weight r) = 0 := by
    rcases hFirst with hfull | ⟨d, _, hrest⟩ |
      ⟨e, _, hrest⟩
    · exact hfull
    · obtain ⟨i, j, hij, hid, hjd⟩ := finThree_twoOthers d
      exact False.elim (caiFuThreeProbe_first_twoCubeDets_absurd
        P table omega weight H.cube H.menu
        H.injective H.nonproduct hall
        H.first H.middle H.last
        i j hij (hrest i hid) (hrest j hjd))
    · obtain ⟨i, j, hij, hie, hje⟩ := finThree_twoOthers e
      exact False.elim (caiFuThreeProbe_first_twoCubeDets_absurd
        P table omega weight H.cube H.menu
        H.injective H.nonproduct hall
        H.first H.middle H.last
        i j hij (hrest i hie) (hrest j hje))
  have hMiddleFull :
      ∃ d e : Fin 3,
        d ≠ e ∧
          CaiFuTernaryMiddleD P table (weight d) ∧
          CaiFuTernaryMiddleE P table (weight e) ∧
          ∀ r : Fin 3, r ≠ d → r ≠ e →
            caiFuTernaryMiddleDet P table (weight r) = 0 := by
    rcases hMiddle with hfull | ⟨d, _, hrest⟩ |
      ⟨e, _, hrest⟩
    · exact hfull
    · obtain ⟨i, j, hij, hid, hjd⟩ := finThree_twoOthers d
      exact False.elim (caiFuThreeProbe_middle_twoCubeDets_absurd
        P table omega weight H.cube H.menu
        H.injective H.nonproduct hall
        H.first H.middle H.last
        i j hij (hrest i hid) (hrest j hjd))
    · obtain ⟨i, j, hij, hie, hje⟩ := finThree_twoOthers e
      exact False.elim (caiFuThreeProbe_middle_twoCubeDets_absurd
        P table omega weight H.cube H.menu
        H.injective H.nonproduct hall
        H.first H.middle H.last
        i j hij (hrest i hie) (hrest j hje))
  have hLastFull :
      ∃ d e : Fin 3,
        d ≠ e ∧
          CaiFuTernaryLastD P table (weight d) ∧
          CaiFuTernaryLastE P table (weight e) ∧
          ∀ r : Fin 3, r ≠ d → r ≠ e →
            caiFuTernaryLastDet P table (weight r) = 0 := by
    rcases hLast with hfull | ⟨d, _, hrest⟩ |
      ⟨e, _, hrest⟩
    · exact hfull
    · obtain ⟨i, j, hij, hid, hjd⟩ := finThree_twoOthers d
      exact False.elim (caiFuThreeProbe_last_twoCubeDets_absurd
        P table omega weight H.cube H.menu
        H.injective H.nonproduct hall
        H.first H.middle H.last
        i j hij (hrest i hid) (hrest j hjd))
    · obtain ⟨i, j, hij, hie, hje⟩ := finThree_twoOthers e
      exact False.elim (caiFuThreeProbe_last_twoCubeDets_absurd
        P table omega weight H.cube H.menu
        H.injective H.nonproduct hall
        H.first H.middle H.last
        i j hij (hrest i hie) (hrest j hje))
  exact ⟨hFirstFull, hMiddleFull, hLastFull⟩

end SymPlGH.Bridge
