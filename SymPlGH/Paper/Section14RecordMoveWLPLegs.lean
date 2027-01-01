module

public import SymPlGH.Paper.Section14RecordMoveWLPItemLegs

/-!
# The legs and the corners after the move at an unshaded doubled leaf (Lemma 14.11)

Before the move the legs of the state are those of the trees of the record: the two sides of the crossing by `U`
and the further legs of the hub, the legs of the hanging trees of the leaf (the interval) and the others. After the
move the sides of `U` and the interval leave the state and the new names `y'` of the interval and the legs `n` of
the decoder enter (`OState.lpData`); in the record the interval is renamed to `y'` and the readout leaf of (B2) reads
`n` (`wlp_legs_perm`). The corners lose the names of `P_z` and of the leaf, which leave the trees and the roots
(`wlp_corners_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem filter_not_mem_of_disjoint {l D : List ℕ} (h : ∀ x ∈ l, x ∉ D) :
    l.filter (fun m => decide (m ∉ D)) = l :=
  List.filter_eq_self.mpr fun x hx => by simpa using h x hx

theorem filter_not_mem_of_sub {l D : List ℕ} (h : ∀ x ∈ l, x ∈ D) :
    l.filter (fun m => decide (m ∉ D)) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx => by simpa using h x hx

/-- **The legs after the move**: from the old legs `first ++ second ++ thL ++ I ++ O` (all distinct), the move keeps
`thL ++ O` and adds `y' ++ n`; the record reads `n ++ (thL ++ I ++ O)` renamed by `σ`, which fixes `thL` and `O`
and carries `I` to `y'`. -/
theorem wlp_legs_perm (legs₀ first second thL I O y' n : List ℕ) (σ : ℕ → ℕ)
    (h₀ : legs₀.Perm (first ++ second ++ thL ++ I ++ O)) (hnd : (first ++ second ++ thL ++ I ++ O).Nodup)
    (hσI : I.map σ = y') (hσ : ∀ x, x ∉ I → σ x = x) :
    (legs₀.filter (fun m => decide (m ∉ first ++ second ++ I)) ++ (y' ++ n)).Perm
      (n ++ thL.map σ ++ (I ++ O).map σ) := by
  set D := first ++ second ++ I
  have hnd' := hnd
  simp only [List.nodup_append, List.mem_append] at hnd'
  obtain ⟨⟨⟨⟨-, -, h12⟩, -, h123⟩, -, h1234⟩, -, h12345⟩ := hnd'
  have hthD : ∀ x ∈ thL, x ∉ D := fun x hx hD => by
    simp only [D, List.mem_append] at hD
    rcases hD with (h | h) | h
    · exact h123 x (.inl h) x hx rfl
    · exact h123 x (.inr h) x hx rfl
    · exact h1234 x (.inr hx) x h rfl
  have hOD : ∀ x ∈ O, x ∉ D := fun x hx hD => by
    simp only [D, List.mem_append] at hD
    rcases hD with (h | h) | h
    · exact h12345 x (.inl (.inl (.inl h))) x hx rfl
    · exact h12345 x (.inl (.inl (.inr h))) x hx rfl
    · exact h12345 x (.inr h) x hx rfl
  have hthI : ∀ x ∈ thL, x ∉ I := fun x hx h => h1234 x (.inr hx) x h rfl
  have hOI : ∀ x ∈ O, x ∉ I := fun x hx h => h12345 x (.inr h) x hx rfl
  have hf := h₀.filter (fun m => decide (m ∉ D))
  simp only [List.filter_append] at hf
  rw [filter_not_mem_of_sub (l := first) (fun x hx => by simp [D, hx]),
    filter_not_mem_of_sub (l := second) (fun x hx => by simp [D, hx]),
    filter_not_mem_of_sub (l := I) (fun x hx => by simp [D, hx]),
    filter_not_mem_of_disjoint hthD, filter_not_mem_of_disjoint hOD] at hf
  simp only [List.nil_append, List.append_nil] at hf
  rw [List.map_append, hσI, List.map_congr_left (fun x hx => hσ x (hthI x hx)),
    List.map_congr_left (fun x hx => hσ x (hOI x hx)), List.map_id', List.map_id']
  refine (hf.append_right _).trans ?_
  rw [show thL ++ O ++ (y' ++ n) = thL ++ (O ++ y') ++ n by simp]
  refine ((List.perm_append_comm.append_left _).append_right _).trans ?_
  rw [show n ++ thL ++ (y' ++ O) = n ++ (thL ++ (y' ++ O)) by simp]
  exact List.perm_append_comm

/-- **The corners after the move**: from the old corners `cz :: thK ++ K ++ [nr, nd] ++ roots`, the move erases the
names `cz` of `P_z` and `nd` of the leaf. -/
theorem wlp_corners_perm (corners₀ thK K roots : List ℕ) (cz nr nd : ℕ)
    (h₀ : corners₀.Perm (cz :: thK ++ K ++ nr :: nd :: roots)) :
    ((corners₀.erase cz).erase nd).Perm (thK ++ K ++ nr :: roots) := by
  have e₁ := (h₀.erase cz)
  rw [List.cons_append, List.cons_append, List.erase_cons_head] at e₁
  have e₂ := e₁.erase nd
  refine e₂.trans ?_
  have : (thK ++ K ++ nr :: nd :: roots).Perm (nd :: (thK ++ K ++ nr :: roots)) := by
    have := (List.perm_middle (a := nd) (l₁ := thK ++ K ++ [nr]) (l₂ := roots))
    simpa [List.append_assoc] using this
  have := this.erase nd
  rwa [List.erase_cons_head] at this

end SymPlGH.Paper.Section14Record
