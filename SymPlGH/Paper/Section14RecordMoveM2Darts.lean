module

public import SymPlGH.Paper.Section14RecordMoveWBDarts
public import SymPlGH.Decision.Even.Open.CutM2

/-!
# The dart code after the contraction (Lemma 14.8)

The contraction at a vertex `z = {d, L d}` of degree two removes its two darts and their mates `b = R d` and
`rc = R (L d)`. At the two neighbours the gap of a removed mate is bridged to the successor of the other: a dart
whose successor was `b` now has the successor of `rc`, and the other way round (`M2At.cut_left`). The corner of the
dart `ra` before `b` takes the name of the corner of `rc`, the corners of the two neighbours being merged there
(`m2Code`). If the darts of a state are enumerated by a dart code, the state after the contraction is enumerated by
`m2Code` (`m2Code_cut`), with four darts fewer (`m2Code_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Decision.Even.Open

namespace DartCode

variable (c : DartCode)

/-- **The dart before `i` in the rotation**, found among the darts (`i` itself if there is none). -/
def Lpre (i : ℕ) : ℕ := ((List.range c.count).find? fun j => decide (c.L j = i)).getD i

/-- The darts that survive the contraction at `z`: all but `z`, `L z` and their mates. -/
def m2Keep (z i : ℕ) : Bool :=
  !(decide (i = z) || decide (i = c.L z) || decide (i = c.R z) || decide (i = c.R (c.L z)))

/-- **The rotation after the contraction at `z`**: the gap of either removed mate is bridged to the successor of the
other. -/
def m2Left (z i : ℕ) : ℕ :=
  if c.L i = c.R z then c.L (c.R (c.L z)) else if c.L i = c.R (c.L z) then c.L (c.R z) else c.L i

/-- The dart `ra` before the mate `R z` at the first neighbour. -/
def m2ra (z : ℕ) : ℕ := c.Lpre (c.R z)

/-- **The dart code after the contraction at `z`**: the surviving darts with the bridged rotation, the corner of
`ra` named as the corner of `R (L z)`. -/
def m2Code (z : ℕ) : DartCode :=
  ⟨(c.restrict (c.m2Keep z) (c.m2Left z) c.R).count, (c.restrict (c.m2Keep z) (c.m2Left z) c.R).left,
    (c.restrict (c.m2Keep z) (c.m2Left z) c.R).right, (c.restrict (c.m2Keep z) (c.m2Left z) c.R).shore,
    (c.restrict (c.m2Keep z) (c.m2Left z) c.R).shaded,
    (c.restrict (c.m2Keep z) (c.m2Left z) c.R).cornerNames.set (rankBelow (c.m2Keep z) (c.m2ra z))
      (c.cornerNames.getD (c.R (c.L z)) 0)⟩

theorem m2Keep_iff (z i : ℕ) :
    c.m2Keep z i = true ↔ i ≠ z ∧ i ≠ c.L z ∧ i ≠ c.R z ∧ i ≠ c.R (c.L z) := by
  simp [m2Keep, and_assoc]

theorem Lpre_eq {i j : ℕ} (hj : j < c.count) (hij : c.L j = i) (huniq : ∀ k < c.count, c.L k = i → k = j) :
    c.Lpre i = j := by
  unfold Lpre
  have hf : (List.range c.count).find? (fun k => decide (c.L k = i)) = some j := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simpa using hij, ?_⟩
    refine ⟨List.range j, List.range' (j + 1) (c.count - j - 1), ?_, ?_⟩
    · rw [List.range_eq_range', List.range_eq_range',
        show c.count = j + (c.count - j - 1 + 1) by omega, ← List.range'_append_1, List.range'_succ]
      simp
    · intro k hk
      have hk' : k < j := by simpa using hk
      have hne : c.L k ≠ i := fun h => by have := huniq k (by omega) h; omega
      simpa using hne
  rw [hf]
  rfl

end DartCode

section Cut

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt} {marked : Dt → Prop}
  (C : S.CheckerboardColouring) {x₀ : Dt} (move : M2At S marked x₀) (c : DartCode) (e : Dt ≃ Fin c.count)
  (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)
  (hS : ∀ x, C.shore x = c.shore.getD (e x) false) (hC : ∀ x, C.faceColour x = c.shaded.getD (e x) false)

include hL in
theorem enum_left (x : Dt) : (e (S.left x)).val = c.L (e x) := hL x

include hR in
theorem enum_right (x : Dt) : (e (S.right x)).val = c.R (e x) := hR x

omit [Fintype Dt] in
theorem enum_eq_iff {m : ℕ} (e : Dt ≃ Fin m) (a b : Dt) : a = b ↔ (e a).val = (e b).val :=
  ⟨fun h => by rw [h], fun h => e.injective (Fin.ext h)⟩

include hL hR in
/-- **The darts of an enumerated state survive the contraction exactly when the code keeps them.** -/
theorem m2Keep_flag (x : Dt) :
    (∃ y, (move.cut C).flag y = x) ↔ c.m2Keep (e x₀) (e x) = true := by
  rw [move.cut_flag_iff C x, c.m2Keep_iff]
  simp only [ne_eq, enum_eq_iff e x, enum_left c e hL, enum_right c e hR]

include hL hR in
/-- The dart before a dart, in an enumerated state. -/
theorem Lpre_enum (x : Dt) : c.Lpre (e x) = e (S.left⁻¹ x) := by
  refine c.Lpre_eq (e (S.left⁻¹ x)).isLt ?_ fun k hk h => ?_
  · rw [← enum_left c e hL]; simp
  · have : (e (S.left (e.symm ⟨k, hk⟩))).val = (e x).val := by rw [enum_left c e hL]; simpa using h
    have h' := (enum_eq_iff e _ _).2 this
    have h'' : e.symm ⟨k, hk⟩ = S.left⁻¹ x := by rw [← h']; simp
    rw [show k = (e (e.symm ⟨k, hk⟩)).val by simp, h'']

include hL hR in
/-- The dart `ra` of the code is the dart before the mate of the centre. -/
theorem m2ra_enum : c.m2ra (e x₀) = e (S.left⁻¹ (S.right x₀)) := by
  rw [DartCode.m2ra, ← enum_right c e hR, Lpre_enum c e hL hR]

include hL hR hS hC in
/-- **The state after the contraction is enumerated by `m2Code`**: the rank of every surviving dart, with the
rotation, pairing, shores and colours of the cut read on the code. -/
theorem m2Code_cut :
    ∃ e' : (move.cut C).Dart ≃ Fin (c.m2Code (e x₀)).count,
      (∀ y, (e' y).val = rankBelow (c.m2Keep (e x₀)) (e ((move.cut C).flag y))) ∧
      (∀ y, (e' ((move.cut C).map.left y)).val = (c.m2Code (e x₀)).left.getD (e' y) 0) ∧
      (∀ y, (e' ((move.cut C).map.right y)).val = (c.m2Code (e x₀)).right.getD (e' y) 0) ∧
      (∀ y, (move.cut C).colouring.shore y = (c.m2Code (e x₀)).shore.getD (e' y) false) ∧
      (∀ y, (move.cut C).colouring.faceColour y = (c.m2Code (e x₀)).shaded.getD (e' y) false) := by
  have hflag := m2Keep_flag C move c e hL hR
  obtain ⟨e', he'⟩ := c.restrict_enum e (move.cut C).flag (c.m2Keep (e x₀)) (c.m2Left (e x₀)) c.R hflag
  have hk : ∀ y, c.m2Keep (e x₀) (e ((move.cut C).flag y)) = true := fun y => (hflag _).1 ⟨y, rfl⟩
  have hcode := fun y => c.restrict_getD (c.m2Keep (e x₀)) (c.m2Left (e x₀)) c.R (e ((move.cut C).flag y)).isLt (hk y)
  refine ⟨e', he', fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · show (e' _).val = (c.restrict (c.m2Keep (e x₀)) (c.m2Left (e x₀)) c.R).left.getD (e' y) 0
    rw [he', he', (hcode y).1, move.cut_left C y]
    congr 1
    simp only [DartCode.m2Left, enum_eq_iff e (S.left _), enum_left c e hL, enum_right c e hR]
    split_ifs <;> simp_all [enum_left c e hL, enum_right c e hR]
  · show (e' _).val = (c.restrict (c.m2Keep (e x₀)) (c.m2Left (e x₀)) c.R).right.getD (e' y) 0
    rw [he', he', (move.cut C).mate, (hcode y).2.1, enum_right c e hR]
  · show _ = (c.restrict (c.m2Keep (e x₀)) (c.m2Left (e x₀)) c.R).shore.getD (e' y) false
    rw [(move.cut C).shore, hS, he', (hcode y).2.2.1]
  · show _ = (c.restrict (c.m2Keep (e x₀)) (c.m2Left (e x₀)) c.R).shaded.getD (e' y) false
    rw [(move.cut C).faceColour, hC, he', (hcode y).2.2.2]

include C move hL hR in
/-- **The contraction removes four darts.** -/
theorem m2Code_count : (c.m2Code (e x₀)).count + 4 = c.count := by
  obtain ⟨e', -⟩ := c.restrict_enum e (move.cut C).flag (c.m2Keep (e x₀)) (c.m2Left (e x₀)) c.R
    (m2Keep_flag C move c e hL hR)
  have h₁ := Fintype.card_congr e'
  have h₂ := Fintype.card_congr e
  have h₃ := (move.cut C).card
  simp only [Fintype.card_fin] at h₁ h₂
  show (c.restrict (c.m2Keep (e x₀)) (c.m2Left (e x₀)) c.R).count + 4 = _
  omega

end Cut

end SymPlGH.Paper.Section14Record
