module

public import SymPlGH.Even.Record.ResolvedReaders
public import SymPlGH.Evaluation.Frames.MergedFrameReadImages

/-!
# Line readers from read images

See Lemmas 13.19 and 15.17.

For an action read on the lines of a merged frame at a sort (`MergedFrame.ReadImg`: each coordinate carried by a line
whose merge into a place of the sort is the right multiplication by its image), the line readers `readLineReaders`
carry the action of each coordinate on its line. At a place of the sort, the line reader `Σ_c z_{c,j} ⊗ ρ_c` is the
action reader at the slot of the place (`sum_z_readLineReaders`); at a place of another sort it vanishes
(`sum_z_readLineReaders_ne`). Line readers of actions at several distinct sorts are their sums (`wordLineReaders`, for
the sorts of a word without repetitions): at a place of the sort of a position of the word, the action reader of that
position (`sum_z_wordLineReaders`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.MergedFrame

open Matrix SymPlGH.Even.Record
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)
  {s : σ} {Λ : Type} [Fintype Λ] {img : Fin (slots s) → Λ → Fin k → ℂ} (rd : MF.ReadImg s img) {Y : Type}
  [Fintype Y] [DecidableEq Y] (act : Λ → Matrix Y Y ℂ)

/-- **The line readers of an action read at a sort**: the action of each coordinate on the line carrying it. -/
def readLineReaders (c : MF.P) : Matrix Y Y ℂ :=
  ∑ h, if c = rd.line h then act h else 0

/-- Summing the line readers against `z` is summing the action against `z` at the read lines. -/
theorem sum_z_mul_readLineReaders (j : MF.Q) (a b : Fin k) (y' y : Y) :
    ∑ c, MF.z c j a b * MF.readLineReaders rd act c y' y = ∑ h, MF.z (rd.line h) j a b * act h y' y := by
  simp only [readLineReaders, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single (rd.line h) (fun c _ hc => by simp [hc]) (fun e => absurd (Finset.mem_univ _) e)]
  simp

/-- **The line reader at a place of the sort is the action reader** at the slot of the place. -/
theorem sum_z_readLineReaders (i : Fin (slots s)) (a b : Fin k) (y' y : Y) :
    ∑ c, MF.z c (MF.place s i) a b * MF.readLineReaders rd act c y' y =
      actionReader MF.Fr.mul (img i) act (a, y') (b, y) := by
  rw [sum_z_mul_readLineReaders, actionReader_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [rd.join i h]
  rfl

/-- **The line reader at a place of another sort vanishes.** -/
theorem sum_z_readLineReaders_ne {s' : σ} (hs : s ≠ s') (i : Fin (slots s')) (a b : Fin k) (y' y : Y) :
    ∑ c, MF.z c (MF.place s' i) a b * MF.readLineReaders rd act c y' y = 0 := by
  rw [sum_z_mul_readLineReaders]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [MF.z_zero _ _ (by rw [rd.line_sort, MF.sortQ_place]; exact hs), Matrix.zero_apply, zero_mul]

section Word

variable {w : List σ} {Λ : Fin w.length → Type} [∀ t, Fintype (Λ t)]
  {img : ∀ t, Fin (slots (w.get t)) → Λ t → Fin k → ℂ} (rd : ∀ t, MF.ReadImg (w.get t) (img t))
  (act : ∀ t, Λ t → Matrix Y Y ℂ)

/-- **The line readers of actions read at the sorts of a word**: the sum over the positions of the word of the line
readers of the action at the sort of the position. -/
def wordLineReaders (c : MF.P) : Matrix Y Y ℂ :=
  ∑ t, MF.readLineReaders (rd t) (act t) c

/-- **The line reader of a word of distinct sorts at a place of the sort of a position** is the action reader of that
position at the slot of the place. -/
theorem sum_z_wordLineReaders (hw : w.Nodup) (t : Fin w.length) (i : Fin (slots (w.get t))) (a b : Fin k)
    (y' y : Y) :
    ∑ c, MF.z c (MF.place (w.get t) i) a b * MF.wordLineReaders rd act c y' y =
      actionReader MF.Fr.mul (img t i) (act t) (a, y') (b, y) := by
  simp only [wordLineReaders, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single t]
  · exact MF.sum_z_readLineReaders (rd t) (act t) i a b y' y
  · intro t' _ ht
    exact MF.sum_z_readLineReaders_ne (rd t') (act t')
      (fun e => ht (List.nodup_iff_injective_get.mp hw e)) i a b y' y
  · intro h
    exact absurd (Finset.mem_univ t) h

end Word

end SymPlGH.Evaluation.Frames.MergedFrame
