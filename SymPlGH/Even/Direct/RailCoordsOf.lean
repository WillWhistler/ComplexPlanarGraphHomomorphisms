module

public import SymPlGH.Even.Direct.IslandRanges

/-!
# The coordinates of a replay table with its strands

Theorem 14.1 (the physical strands `A_L`, `A_R` of `q` colours, placed on one port
of their shore with the current `0`), Theorem 14.1. The coordinates of the table with the strands (`RailCoords`) hold
when every old letter is actual and each shore has a straight wire: the range projection of a strand letter is its
straight wire (`strand_letterProjection`), its colour coordinates are orthonormal (`strand_isometry`), and an actual
old letter keeps its projection, coordinates and current word (`ActualLetter.rail_projection`,
`ActualLetter.rail_isometry`); the crossings are placed by `ActualLetter.crossingRange` (`railCoords_of_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'} {T : ReplayTable K'} {fine : ℕ → List Bool}
  {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'} {current : ℕ → List R.PortCurrent}

omit [StarRing K'] in
/-- The colours of a shore are the strand colours of that shore. -/
theorem sum_strandColour_pair (s : Bool) (y z : Fin q ⊕ Fin q) :
    (∑ a : Fin q, (if y = strandColour s a then (1 : K') else 0) * (if z = strandColour s a then 1 else 0)) =
      if y = z ∧ shoreSide z = s then 1 else 0 := by
  by_cases hs : shoreSide z = s
  · obtain ⟨b, rfl⟩ : ∃ b : Fin q, z = strandColour s b := by
      rcases z with a | a <;> cases s <;> simp [shoreSide] at hs <;> exact ⟨a, rfl⟩
    rw [Finset.sum_eq_single b (fun a _ hab => by
      have : ¬ strandColour s b = strandColour s a := fun h => hab (by
        cases s <;> simpa [strandColour] using h.symm)
      simp [this]) (by simp)]
    by_cases hy : y = strandColour s b <;> simp [hy, hs]
  · have hz : ∀ a : Fin q, ¬ z = strandColour s a := fun a h => hs (by
      subst h; cases s <;> rfl)
    simp [hz, hs]

/-- The rail embedding of a strand letter at a single colour, in closed form. -/
theorem tableRailEmbed_strand_singleton (hLR : T.L.strandL ≠ T.L.strandR) (s : Bool) (a : ℕ) (c : Fin q ⊕ Fin q) :
    tableRailEmbed T.L embed (T.L.strand s) a [c] =
      if h : a < q then (if c = strandColour s ⟨a, h⟩ then 1 else 0) else 0 := by
  rw [tableRailEmbed_strand T.L embed hLR]
  by_cases h : a < q <;> simp [h]

/-- **The range projection of a strand letter is its straight wire** (Theorem 14.1): a placed
identity of one port of the
shore, a nonzero scalar on equal colours of the shore. -/
theorem strand_letterProjection (hLR : T.L.strandL ≠ T.L.strandR) (hq : T.q = q) (s : Bool)
    (wire : ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) 0 0) (c : P.field.K), c ≠ 0 ∧
      ∀ y x : Fin 1 → Fin q ⊕ Fin q, G.table y x = if y 0 = x 0 ∧ shoreSide (x 0) = s then c else 0) :
    LetterProjection ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim (T.L.strand s) := by
  obtain ⟨G, c, hc, hG⟩ := wire
  have hF : tableRailFine T.L fine (T.L.strand s) = [s] := tableRailFine_strand T.L fine hLR s
  have hC : tableRailCurrent R T.L current (T.L.strand s) = [0] := tableRailCurrent_strand T.L current s
  have hd : T.alphabet.dim (T.L.strand s) = q := by rw [← hq]; exact T.dim_strand s
  refine ⟨ι c, (map_ne_zero ι).mpr hc, ?_⟩
  rw [hF, hC]
  refine ⟨recastOperator G rfl rfl (funext fun i => by fin_cases i; rfl) (funext fun i => by fin_cases i; rfl)
    (funext fun i => by fin_cases i; rfl) (funext fun i => by fin_cases i; rfl), fun y z => ?_⟩
  rw [recastOperator_table, hG]
  have hs : ∑ a : Fin (T.alphabet.dim (T.L.strand s)), tableRailEmbed T.L embed (T.L.strand s) a.val
      (List.ofFn y) * star (tableRailEmbed T.L embed (T.L.strand s) a.val (List.ofFn z)) =
      ∑ a : Fin q, tableRailEmbed T.L embed (T.L.strand s) a.val
        (List.ofFn y) * star (tableRailEmbed T.L embed (T.L.strand s) a.val (List.ofFn z)) :=
    Fintype.sum_equiv (finCongr hd) _ _ (fun _ => rfl)
  rw [hs]
  have ey : List.ofFn y = [y 0] := by simp
  have ez : List.ofFn z = [z 0] := by simp
  simp only [ey, ez, tableRailEmbed_strand_singleton hLR, Fin.is_lt, dite_true, Fin.eta]
  simp only [apply_ite star, star_one, star_zero]
  rw [sum_strandColour_pair]
  split_ifs <;> simp_all

/-- **The colour coordinates of a strand letter are orthonormal** (Theorem 14.1). -/
theorem strand_isometry (hLR : T.L.strandL ≠ T.L.strandR) (hq : T.q = q) (s : Bool) (a b : ℕ)
    (ha : a < T.alphabet.dim (T.L.strand s)) (hb : b < T.alphabet.dim (T.L.strand s)) :
    ∑ c : Fin (tableRailFine T.L fine (T.L.strand s)).length → (Fin q ⊕ Fin q),
      star (tableRailEmbed T.L embed (T.L.strand s) a (List.ofFn c)) *
        tableRailEmbed T.L embed (T.L.strand s) b (List.ofFn c) = if a = b then 1 else 0 := by
  have hF : (tableRailFine T.L fine (T.L.strand s)).length = 1 := by rw [tableRailFine_strand T.L fine hLR s]; rfl
  have hd : T.alphabet.dim (T.L.strand s) = q := by rw [← hq]; exact T.dim_strand s
  rw [hd] at ha hb
  rw [sum_ofFn_length hF (fun L => star (tableRailEmbed T.L embed (T.L.strand s) a L) *
    tableRailEmbed T.L embed (T.L.strand s) b L), sum_fin_one_ofFn (fun L => star (tableRailEmbed T.L embed
      (T.L.strand s) a L) * tableRailEmbed T.L embed (T.L.strand s) b L)]
  simp only [tableRailEmbed_strand_singleton hLR, ha, hb, dite_true, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (strandColour s ⟨a, ha⟩) (fun c _ hc => by simp [hc]) (by simp)]
  by_cases e : a = b
  · subst e; simp
  · have : ¬ strandColour s ⟨a, ha⟩ = strandColour s ⟨b, hb⟩ := fun h => e (by
      cases s <;> simpa [strandColour] using h)
    simp [this, e]

/-- An actual letter gives a letter projection for the rail coordinates. -/
theorem ActualLetter.rail_projection {x : ℕ} (hx : ActualLetter R ι T fine embed current x) (old : x ∈ T.oldLetters) :
    LetterProjection ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
      T.alphabet.dim x := by
  have xL : x ≠ T.L.strandL := fun h => T.physicalLetters.1 (h ▸ old)
  have xR : x ≠ T.L.strandR := fun h => T.physicalLetters.2.1 (h ▸ old)
  unfold LetterProjection
  rw [tableRailFine_of_ne T.L fine xL xR, tableRailCurrent_of_ne T.L current xL xR,
    tableRailEmbed_of_ne T.L embed xL xR, T.dim_old old]
  exact hx.projection

/-- An actual letter gives orthonormal rail coordinates. -/
theorem ActualLetter.rail_isometry {x : ℕ} (hx : ActualLetter R ι T fine embed current x) (old : x ∈ T.oldLetters)
    (a b : ℕ) (ha : a < T.alphabet.dim x) (hb : b < T.alphabet.dim x) :
    ∑ c : Fin (tableRailFine T.L fine x).length → (Fin q ⊕ Fin q),
      star (tableRailEmbed T.L embed x a (List.ofFn c)) * tableRailEmbed T.L embed x b (List.ofFn c) =
        if a = b then 1 else 0 := by
  have xL : x ≠ T.L.strandL := fun h => T.physicalLetters.1 (h ▸ old)
  have xR : x ≠ T.L.strandR := fun h => T.physicalLetters.2.1 (h ▸ old)
  rw [T.dim_old old] at ha hb
  rw [tableRailFine_of_ne T.L fine xL xR, tableRailEmbed_of_ne T.L embed xL xR]
  exact hx.isometry a b ha hb

/-- **The coordinates of the table with its strands** (Theorem 14.1): from actual old letters and a straight
wire on each shore. -/
theorem railCoords_of_actual (hLR : T.L.strandL ≠ T.L.strandR) (hq : T.q = q)
    (act : ∀ x ∈ T.oldLetters, ActualLetter R ι T fine embed current x)
    (wire : ∀ s : Bool, ∃ (G : MarkedRectangularOperator R (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) 0 0)
      (c : P.field.K), c ≠ 0 ∧
      ∀ y x : Fin 1 → Fin q ⊕ Fin q, G.table y x = if y 0 = x 0 ∧ shoreSide (x 0) = s then c else 0) :
    RailCoords R ι T fine embed current (T.oldLetters ++ [T.L.strandL, T.L.strandR]) := by
  have strandMem : ∀ s, T.L.strand s ∈ T.oldLetters ++ [T.L.strandL, T.L.strandR] := by
    intro s; cases s <;> simp [PhysicalLabels.strand]
  have cases' : ∀ n ∈ T.oldLetters ++ [T.L.strandL, T.L.strandR], n ∈ T.oldLetters ∨ ∃ s, n = T.L.strand s := by
    intro n hn
    rcases List.mem_append.mp hn with h | h
    · exact Or.inl h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      exacts [Or.inr ⟨false, rfl⟩, Or.inr ⟨true, rfl⟩]
  have currentLength : ∀ n ∈ T.oldLetters ++ [T.L.strandL, T.L.strandR],
      (tableRailCurrent R T.L current n).length = (tableRailFine T.L fine n).length := by
    intro n hn
    rcases cases' n hn with h | ⟨s, rfl⟩
    · have xL : n ≠ T.L.strandL := fun e => T.physicalLetters.1 (e ▸ h)
      have xR : n ≠ T.L.strandR := fun e => T.physicalLetters.2.1 (e ▸ h)
      rw [tableRailCurrent_of_ne T.L current xL xR, tableRailFine_of_ne T.L fine xL xR]
      exact (act n h).currentLength
    · rw [tableRailCurrent_strand, tableRailFine_strand T.L fine hLR]; rfl
  have projection : ∀ n ∈ T.oldLetters ++ [T.L.strandL, T.L.strandR],
      LetterProjection ι (tableRailFine T.L fine) (tableRailEmbed T.L embed) (tableRailCurrent R T.L current)
        T.alphabet.dim n := by
    intro n hn
    rcases cases' n hn with h | ⟨s, rfl⟩
    · exact (act n h).rail_projection h
    · exact strand_letterProjection hLR hq s (wire s)
  have iso : ∀ n ∈ T.oldLetters ++ [T.L.strandL, T.L.strandR], ∀ a b, a < T.alphabet.dim n → b < T.alphabet.dim n →
      ∑ c : Fin (tableRailFine T.L fine n).length → (Fin q ⊕ Fin q),
        star (tableRailEmbed T.L embed n a (List.ofFn c)) * tableRailEmbed T.L embed n b (List.ofFn c) =
          if a = b then 1 else 0 := by
    intro n hn a b ha hb
    rcases cases' n hn with h | ⟨s, rfl⟩
    · exact (act n h).rail_isometry h a b ha hb
    · exact strand_isometry hLR hq s a b ha hb
  have empty := exists_emptyOperator R
  refine ⟨empty, currentLength, projection, iso, strandMem, hLR, fun s a ha hold => ?_⟩
  obtain ⟨x, o⟩ := a
  have lU : ∀ b ∈ [(T.L.strand s, false), (x, o)], b.1 ∈ T.oldLetters ++ [T.L.strandL, T.L.strandR] := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [strandMem s, ha]
  have lV : ∀ b ∈ [(x, o), (T.L.strand s, false)], b.1 ∈ T.oldLetters ++ [T.L.strandL, T.L.strandR] := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [ha, strandMem s]
  exact (act x hold).crossingRange hold hLR hq s o (RangeMap.projector empty currentLength projection _ lU)
    (RangeMap.projector empty currentLength projection _ lV)

end SymPlGH.Record.Direct
