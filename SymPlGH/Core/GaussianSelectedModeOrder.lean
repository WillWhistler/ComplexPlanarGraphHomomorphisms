module

public import SymPlGH.Core.GaussianModeWireBlockPhase

/-!
# Passing from occupied-mode ordinals to actual mode indices

The compressed word numbers occupied modes consecutively within each
wire. A Fock mask selects a strictly increasing subsequence of the
full chart modes. The physical inversion phase depends only on that
relative order, so replacing each ordinal by its selected actual
mode index leaves the phase unchanged. The construction of a selected
mode map from a particular Fock mask is kept separate.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement.OddInversions

/-- Two rankings that order a list's letters identically give the same odd inversion phase. -/
theorem listOddPhase_constTrue_rank_congr
    {α : Type} (first_rank secondRank : α → ℕ)
    (letters : List α)
    (hcmp : ∀ a ∈ letters, ∀ b ∈ letters,
      (first_rank a > first_rank b ↔
        secondRank a > secondRank b)) :
    listOddPhase (fun _ : α => true) first_rank letters =
      listOddPhase (fun _ : α => true) secondRank letters := by
  unfold listOddPhase
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := hcmp (letters.get i) (List.get_mem letters i)
    (letters.get j) (List.get_mem letters j)
  simp only [List.get_eq_getElem] at *
  by_cases hij : i < j
  · by_cases hr : first_rank letters[i.val] >
        first_rank letters[j.val]
    · simp [hij, hr, h.mp hr]
    · have hr' : ¬secondRank letters[i.val] >
          secondRank letters[j.val] :=
        fun x => hr (h.mpr x)
      simp [hij, hr, hr']
  · simp [hij]

/-- Every mode in the wire mode words is below the total width. -/
theorem mem_wireModeWords_mode_bound
    {e : ℕ} (width : Fin e → ℕ)
    (leftEdges rightEdges : List (Fin e))
    (letter : EdgeModeLetter e)
    (hmem : letter ∈
      leftWireModeWord width leftEdges ++
        rightWireModeWord width rightEdges) :
    letter.2.1 < width letter.1 := by
  rcases List.mem_append.mp hmem with hl | hr
  · change letter ∈
      leftEdges.flatMap (fun edge => wireModeBlock width edge false) at hl
    obtain ⟨edge, _, hblock⟩ := List.mem_flatMap.mp hl
    obtain ⟨hedge, _, hmode⟩ :=
      mem_wireModeBlock width edge false letter hblock
    rw [hedge]
    exact hmode
  · change letter ∈
      rightEdges.flatMap (fun edge => wireModeBlock width edge true) at hr
    obtain ⟨edge, _, hblock⟩ := List.mem_flatMap.mp hr
    obtain ⟨hedge, _, hmode⟩ :=
      mem_wireModeBlock width edge true letter hblock
    rw [hedge]
    exact hmode

end SymPlGH.Core.Gaussian
