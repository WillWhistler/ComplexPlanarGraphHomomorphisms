module

public import SymPlGH.Paper.Census.CensusGeneric
public import SymPlGH.Paper.Census.Data.Index

/-!
# Connected multigraphs that are not plane, with nine to thirteen edges

Section 50.4.

* `census`: up to isomorphism there are `1, 6, 51, 462, 4325` connected multigraphs that are not
  plane with `9, 10, 11, 12, 13` edge occurrences (loops and parallel edges allowed).
* `values`: each of them has a value of `C₈` in `Ω`.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example
open SymPlGH.Paper.Census.GraphCode ParityCheck

theorem rep_ok_of_props (L : List GraphCode)
    (hp : ∀ i < L.length, (graphEndpointDecision (L.getD i dflt) && connCheck (L.getD i dflt) &&
      !graphPlanarDecision (L.getD i dflt)) = true) :
    ∀ R ∈ L, R.Valid ∧ Connected R ∧ ¬ PlaneCode R := by
  intro R hR
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem dflt hR
  have h := hp i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hv, hc⟩, hpl⟩ := h
  have hval := (graphEndpointDecision_iff_valid _).1 hv
  refine ⟨hval, connected_of_connCheck _ hval hc, fun hp' => ?_⟩
  have := (planeCode_iff_decision _).1 hp'
  rw [hpl, Bool.and_false] at this
  exact Bool.false_ne_true this

theorem levelOf_large (n : ℕ) (hn : 14 ≤ n) : levelOf n = [] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
  rfl

theorem levelOf_rep_ok (n : ℕ) (R : GraphCode) (hR : R ∈ levelOf n) :
    R.Valid ∧ Connected R ∧ ¬ PlaneCode R := by
  by_cases h8 : n ≤ 8
  · rw [levelOf_small n h8] at hR; simp at hR
  by_cases h14 : 14 ≤ n
  · rw [levelOf_large n h14] at hR; simp at hR
  rcases (show n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 by omega) with rfl | rfl | rfl | rfl | rfl
  exacts [rep_ok_of_props _ props9_all R hR, rep_ok_of_props _ props10_all R hR,
    rep_ok_of_props _ props11_all R hR, rep_ok_of_props _ props12_all R hR,
    rep_ok_of_props _ props13_all R hR]

theorem simpleOk_spec {V e : ℕ} (h₁ : 1 ≤ V) (h₂ : V ≤ 8) (h₃ : e ≤ 13) {R : GraphCode}
    (hR : R ∈ simpleLevel V e) : R.Valid ∧ (IsCore R → R ∈ planarCores ∨ R ∈ levelOf e) := by
  have h := (List.all_eq_true.mp (simpleOk_all V e h₁ h₂ h₃)) R hR
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true] at h
  obtain ⟨hv, hc⟩ := h
  refine ⟨(graphEndpointDecision_iff_valid _).1 hv, fun hcore => ?_⟩
  rcases hc with (hn | ⟨x, hx, he⟩) | ⟨x, hx, he⟩
  · exact absurd hcore hn
  · left; rw [eq_of_codeEq he]; exact hx
  · right; rw [eq_of_codeEq he]; exact hx

/-- The data of the census, with their checked properties. -/
def censusData : CensusData where
  levelOf := levelOf
  stepsOf := stepsOf
  simpleLevel := simpleLevel
  simpleStepsOf := simpleStepsOf
  levelOf_small := levelOf_small
  rep_ok := levelOf_rep_ok
  stepsOf_check := stepsOf_check
  stepsOf_cover := stepsOf_cover
  simpleStepsOf_check := simpleStepsOf_check
  simpleStepsOf_cover := simpleStepsOf_cover
  simpleLevel_zero := simpleLevel_zero
  simple_valid := fun _ _ _ h₁ h₂ h₃ hR => (simpleOk_spec h₁ h₂ h₃ hR).1
  simple_core := fun _ _ _ h₁ h₂ h₃ hR hc => (simpleOk_spec h₁ h₂ h₃ hR).2 hc

/-! ### The parities of the representatives -/

theorem level_valid (n : ℕ) : ∀ h ∈ levelOf n, h.Valid := fun h hh => (levelOf_rep_ok n h hh).1

theorem par9 : ∀ R ∈ levelOf 9, Par R := by
  intro R hR
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem ⟨0, []⟩ hR
  have : i = 0 := by
    have : (levelOf 9).length = 1 := by decide +kernel
    omega
  subst this
  exact par_of_check (level_valid 9 _ hR) (parity9_check 0 (by decide))

theorem par10 : ∀ R ∈ levelOf 10, Par R :=
  parities_of_level _ _ steps10 parityIdx10 parityVia10 (level_valid 10) steps10_check
    steps10_cover parity10_check parityVia10_ok parityVia10_cover par9

theorem par11 : ∀ R ∈ levelOf 11, Par R :=
  parities_of_level _ _ steps11 parityIdx11 parityVia11 (level_valid 11) steps11_check
    steps11_cover parity11_check parityVia11_ok parityVia11_cover par10

theorem par12 : ∀ R ∈ levelOf 12, Par R :=
  parities_of_level _ _ steps12 parityIdx12 parityVia12 (level_valid 12) steps12_check
    steps12_cover parity12_check parityVia12_ok parityVia12_cover par11

theorem par13 : ∀ R ∈ levelOf 13, Par R :=
  parities_of_level' _ _ steps13 parityIdx13 (level_valid 13) steps13_check
    steps13_cover parity13_check cov13_all par12

theorem par_all (n : ℕ) (h₁ : 9 ≤ n) (h₂ : n ≤ 13) : ∀ R ∈ levelOf n, Par R := by
  rcases (show n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 by omega) with rfl | rfl | rfl | rfl | rfl
  exacts [par9, par10, par11, par12, par13]

/-! ### The two claims -/

/-- A connected multigraph that is not plane, as a code. -/
theorem exists_code {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E)
    (hc : MultiGraph.Connected G) (hnp : ¬ G.IsPlane) (hE : 0 < Fintype.card E) :
    ∃ (g : GraphCode) (hg : g.Valid), g.edges.length = Fintype.card E ∧
      MultiGraph.Iso G (g.toGraph hg) ∧ Connected g ∧ ¬ PlaneCode g := by
  obtain ⟨g, hg, hlen, hiso, -⟩ := reduction G hc hE
  refine ⟨g, hg, hlen, hiso, ⟨hg, hiso.connected hc⟩, fun ⟨h', hp⟩ => hnp (hiso.symm.is_plane hp)⟩

theorem exists_rep {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E)
    (hc : MultiGraph.Connected G) (hnp : ¬ G.IsPlane) (h₁ : 1 ≤ Fintype.card E)
    (h₂ : Fintype.card E ≤ 13) :
    ∃ R ∈ levelOf (Fintype.card E), ∃ hR : R.Valid, MultiGraph.Iso G (R.toGraph hR) := by
  obtain ⟨g, hg, hlen, hiso, hcg, hnpg⟩ := exists_code G hc hnp (by omega)
  obtain ⟨R, hR, hgR⟩ := complete censusData (Fintype.card E) h₂ g hg hcg hnpg hlen
  obtain ⟨hg', hR', hi⟩ := hgR
  exact ⟨R, hR, hR', hiso.trans hi⟩

/-- **Values** (Section 50.4): every connected multigraph with nine to thirteen edge
occurrences that is not plane has a value of `C₈` in `Ω`. -/
theorem values : ValueStatement := by
  intro V E _ _ _ G hc hnp h₁ h₂
  obtain ⟨R, hR, hRv, hiso⟩ := exists_rep G hc hnp (by omega) h₂
  obtain ⟨hR', h4, h3⟩ := par_all _ h₁ h₂ R hR
  rw [isoValue G (R.toGraph hR') hiso]
  exact valueOfParities _ h4 h3

theorem levelOf_length (n : ℕ) (h₁ : 9 ≤ n) (h₂ : n ≤ 13) : (levelOf n).length = census n := by
  rcases (show n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 by omega) with rfl | rfl | rfl | rfl | rfl
  exacts [level9_length, level10_length, level11_length, level12_length, level13_length]

theorem levelOf_edges (n : ℕ) (h₁ : 9 ≤ n) (h₂ : n ≤ 13) :
    (levelOf n).all (fun g => g.edges.length == n) = true := by
  rcases (show n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 by omega) with rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem levelOf_adjacent (n : ℕ) (h₁ : 9 ≤ n) (h₂ : n ≤ 13) : ∀ i, i + 1 < (levelOf n).length →
    lexLt ((levelOf n).getD i dflt) ((levelOf n).getD (i + 1) dflt) = true := by
  rcases (show n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 by omega) with rfl | rfl | rfl | rfl | rfl
  exacts [level9_adjacent, level10_adjacent, level11_adjacent, level12_adjacent, level13_adjacent]

/-- **The census** (Section 50.4): up to isomorphism there are `1, 6, 51, 462, 4325` connected
multigraphs that are not plane with `9, 10, 11, 12, 13` edge occurrences. -/
theorem censusTheorem : CensusStatement := by
  intro n h₁ h₂
  refine ⟨levelOf n, levelOf_length n h₁ h₂, fun g hg => ?_, ?_, ?_⟩
  · have he := (List.all_eq_true.mp (levelOf_edges n h₁ h₂)) g hg
    rw [beq_iff_eq] at he
    exact ⟨he, (levelOf_rep_ok n g hg).2.1, (levelOf_rep_ok n g hg).2.2⟩
  · intro i hi j hj hij hvi hvj hiso
    exact not_isoCode_of_adjacent _ (levelOf_adjacent n h₁ h₂) hi hj hij ⟨hvi, hvj, hiso⟩
  · intro V E _ _ G hc hnp hE
    obtain ⟨R, hR, hRv, hiso⟩ := exists_rep G hc hnp (by omega) (by omega)
    rw [hE] at hR
    exact ⟨R, hR, hRv, hiso⟩

end SymPlGH.Paper.Census
