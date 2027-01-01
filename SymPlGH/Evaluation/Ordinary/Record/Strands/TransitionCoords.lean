module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTables

/-!
# Transition coordinates

See Lemma 17.27.
Every real strand coordinate is a pair `(g, i)`: `g` the transition of its wire (an element of the label
group `G`) and `i` the matrix index; the other coordinates are ghosts (`crd`, `dec`). A letter on a
strand is **transition-graded**: its entry from `(g, i)` to `(g', i')` is `F g' g i' i` for a family of
matrices `F`, and it is zero on ghosts (`gradedL`). The same form gives the kernels of cups and caps,
with the first slot read as `x` and the second as `y`. A coordinate tuple of a letter carries a
transition when all its strands are real with the same transition (`letterTr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {G : Type} [DecidableEq G] {n sd : ℕ} (crd : G × Fin n ↪ Fin sd)

open Classical in
/-- The transition and the matrix index of a real coordinate; `none` on a ghost. -/
def dec (c : Fin sd) : Option (G × Fin n) := if h : ∃ p, crd p = c then some h.choose else none

/-- Decoding a coordinate recovers its pair. -/
theorem dec_crd (p : G × Fin n) : dec crd (crd p) = some p := by
  have h : ∃ q, crd q = crd p := ⟨p, rfl⟩
  rw [dec, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg some (crd.injective h.choose_spec)

/-- A coordinate decodes to `p` iff it is the coordinate of `p`. -/
theorem dec_eq_some {c : Fin sd} {p : G × Fin n} : dec crd c = some p ↔ crd p = c := by
  constructor
  · intro h
    by_cases hc : ∃ q, crd q = c
    · rw [dec, dite_eq_left_of_eq_true (eq_true hc)] at h
      rw [← Option.some.inj h]; exact hc.choose_spec
    · rw [dec, dite_eq_right_of_eq_false (eq_false hc)] at h; cases h
  · rintro rfl; exact dec_crd crd p

/-- The transition of a coordinate (`none` on a ghost). -/
def trOf (c : Fin sd) : Option G := (dec crd c).map Prod.fst

variable {K : Type} [CommRing K]

/-- **A transition-graded letter**: the entry `F g' g i' i` from `(g, i)` to `(g', i')`, zero on ghosts. -/
def gradedL (F : G → G → Matrix (Fin n) (Fin n) K) : Matrix (Fin sd) (Fin sd) K :=
  Matrix.of fun y x => match dec crd y, dec crd x with
    | some (g', i'), some (g, i) => F g' g i' i
    | _, _ => 0

/-- The entries of a graded letter at coordinates. -/
theorem gradedL_crd (F : G → G → Matrix (Fin n) (Fin n) K) (g' g : G) (i' i : Fin n) :
    gradedL crd F (crd (g', i')) (crd (g, i)) = F g' g i' i := by
  simp [gradedL, dec_crd]

/-- **The support of a graded letter**: a nonzero entry joins two real coordinates with a nonzero entry
of `F`. -/
theorem gradedL_ne_zero {F : G → G → Matrix (Fin n) (Fin n) K} {y x : Fin sd} (h : gradedL crd F y x ≠ 0) :
    ∃ g' i' g i, y = crd (g', i') ∧ x = crd (g, i) ∧ F g' g i' i ≠ 0 := by
  rcases hy : dec crd y with _ | ⟨g', i'⟩
  · simp [gradedL, hy] at h
  rcases hx : dec crd x with _ | ⟨g, i⟩
  · simp [gradedL, hy, hx] at h
  refine ⟨g', i', g, i, ((dec_eq_some crd).mp hy).symm, ((dec_eq_some crd).mp hx).symm, ?_⟩
  simpa [gradedL, hy, hx] using h

/-- A letter moving the transition `g` to `g'` and keeping the matrix index, times the matrix `M`. -/
def moveL (g' g : G) (M : Matrix (Fin n) (Fin n) K) : G → G → Matrix (Fin n) (Fin n) K :=
  fun h' h => if h' = g' ∧ h = g then M else 0

/-- A block-diagonal letter: the transition `g` goes to `π g`, with the matrix `W g`. -/
def blockL (π : G → G) (W : G → Matrix (Fin n) (Fin n) K) : G → G → Matrix (Fin n) (Fin n) K :=
  fun h' h => if h' = π h then W h else 0

/-- A nonzero entry of a move letter connects the given transitions. -/
theorem moveL_ne_zero {g' g h' h : G} {M : Matrix (Fin n) (Fin n) K} {i' i : Fin n}
    (hne : moveL g' g M h' h i' i ≠ 0) : h' = g' ∧ h = g := by
  unfold moveL at hne
  split_ifs at hne with hh
  · exact hh
  · simp at hne

/-- A nonzero entry of a block letter connects transitions related by `π`. -/
theorem blockL_ne_zero {π : G → G} {W : G → Matrix (Fin n) (Fin n) K} {h' h : G} {i' i : Fin n}
    (hne : blockL π W h' h i' i ≠ 0) : h' = π h := by
  unfold blockL at hne
  split_ifs at hne with hh
  · exact hh
  · simp at hne

/-! ## The transition of a letter -/

/-- The transition carried by the strands of a letter: all real with one transition. -/
def letterTr (l : List (Fin sd)) : Option G :=
  match l with
  | [] => none
  | c :: rest => (trOf crd c).bind fun h => if rest.all (fun c' => trOf crd c' = some h) then some h else none

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
