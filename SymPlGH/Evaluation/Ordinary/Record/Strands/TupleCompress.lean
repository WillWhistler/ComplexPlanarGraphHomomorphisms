module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TupleFrames

/-!
# The compression of a strand matrix by frames on index tuples

See Theorem 17.23 (the map `B` from a part of the fibre to the padded strand space). With the
matrix-unit coordinates of every coordinate the
indicator of its index tuple (`tupleB`), the frame of a letter sends a coordinate of its total fibre to the strand
coordinate of its grade and tuple when it sits at the labels of the frame (`grFrame_tupleB`), and the frame of a word
along a path sends a tuple of coordinates fitting the path to the tuple of their strand coordinates
(`wordFrame_tupleB`). So a strand matrix compressed between the frames of two paths is, on tuples of coordinates
fitting the paths, its entry at their strand coordinates, and zero elsewhere (`compress_tupleB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp
open Matrix
open scoped Matrix BigOperators

namespace Ribbon

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The strand coordinate of a coordinate of the total fibre of a letter**: every strand at the grade of the
coordinate, with the indices of its tuple. -/
def tupCoord (x : Fin n) (t : Fin (pdim Φ σ x)) : Fin (strandDim (d := sd) s x) :=
  trCoord crd (gr x _ _ ((totEquiv Φ σ x).symm t).2) (tup x _ _ ((totEquiv Φ σ x).symm t).2)

/-- The strand coordinates of a tuple of coordinates of the total fibres of the letters of a word. -/
def tupCoords : ∀ w : List (Fin n), WordIdx (pdim Φ σ) w → WordIdx (strandDim (d := sd) s) w
  | [], _ => ()
  | x :: w, i => (tupCoord Φ σ crd s gr tup x i.1, tupCoords w i.2)

omit [DecidableEq G] [NeZero sd] in
/-- The tuple coordinate of the total coordinate of a fibre index. -/
theorem tupCoord_totEquiv (x : Fin n) (a b : J₀) (j : Φ.Idx (.letter (σ x)) a b) :
    tupCoord Φ σ crd s gr tup x (totEquiv Φ σ x ⟨(a, b), j⟩) = trCoord crd (gr x a b j) (tup x a b j) := by
  unfold tupCoord
  rw [Equiv.symm_apply_apply]

/-- **The frame of a letter on index tuples**: a coordinate of the total fibre at the labels of the frame goes to its
strand coordinate, every other one to zero. -/
theorem grFrame_tupleB (x : Fin n) (l l' : J₀) (c : Fin (strandDim (d := sd) s x))
    (t : Fin (pdim Φ σ x)) :
    grFrame Φ σ crd s gr (tupleB Φ σ s tup) x l l' c t =
      if coordLabels Φ σ x t = (l, l') ∧ c = tupCoord Φ σ crd s gr tup x t then 1 else 0 := by
  classical
  obtain ⟨⟨⟨a, b⟩, j⟩, rfl⟩ := (totEquiv Φ σ x).surjective t
  rw [coordLabels_totEquiv, tupCoord_totEquiv]
  simp only [grFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, letterCol]
  by_cases hab : (a, b) = (l, l')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, star_one, mul_one, true_and]
      by_cases hc : c = trCoord crd (gr x a b j) (tup x a b j)
      · subst hc
        rw [grFrameIdx_trCoord]
        simp [tupleB]
      · by_cases hex : ∃ ι, trCoord crd (gr x a b j) ι = c
        · obtain ⟨ι, rfl⟩ := hex
          rw [grFrameIdx_trCoord]
          have hne : ι ≠ tup x a b j := fun e => hc (by rw [e])
          simp [tupleB, hne, hc]
        · simp [grFrameIdx, hex, hc]
    · intro i _ hij
      have hne : (totEquiv Φ σ x) ⟨(a, b), j⟩ ≠ (totEquiv Φ σ x) ⟨(a, b), i⟩ := fun e =>
        hij (eq_of_heq (Sigma.mk.inj ((totEquiv Φ σ x).injective e)).2).symm
      simp [hne]
    · simp
  · have hz : ∀ i : Φ.Idx (.letter (σ x)) l l', (totEquiv Φ σ x) ⟨(a, b), j⟩ ≠ (totEquiv Φ σ x) ⟨(l, l'), i⟩ :=
      fun i e => hab (Sigma.mk.inj ((totEquiv Φ σ x).injective e)).1
    simp [hz, hab]

open Classical in
/-- **The frame of a word on index tuples**: a tuple of coordinates fitting the path goes to the tuple of its strand
coordinates, every other one to zero. -/
theorem wordFrame_tupleB :
    ∀ (w : List (Fin n)) (p : Path J₀ w) (y : WordIdx (strandDim (d := sd) s) w) (i : WordIdx (pdim Φ σ) w),
      wordFrame (grFrame Φ σ crd s gr (tupleB Φ σ s tup)) w p y i =
        if LabelsFit Φ σ w p i ∧ y = tupCoords Φ σ crd s gr tup w i then 1 else 0
  | [], _, _, _ => by simp [wordFrame, LabelsFit, tupCoords]
  | x :: w, p, y, i => by
    classical
    simp only [wordFrame, grFrame_tupleB Φ σ crd s gr tup,
      wordFrame_tupleB w (fun t => p t.succ) y.2 i.2, LabelsFit, tupCoords]
    by_cases h1 : coordLabels Φ σ x i.1 = (p 0, p (Fin.succ 0)) <;>
      by_cases h2 : y.1 = tupCoord Φ σ crd s gr tup x i.1 <;>
      by_cases h3 : LabelsFit Φ σ w (fun t => p t.succ) i.2 <;>
      by_cases h4 : y.2 = tupCoords Φ σ crd s gr tup w i.2 <;>
      simp [h1, h2, h3, h4, Prod.ext_iff]

open Classical in
/-- **A strand matrix compressed by frames on index tuples** is, on tuples of coordinates fitting the two paths, its
entry at their strand coordinates, and zero elsewhere. -/
theorem compress_tupleB {u w : List (Fin n)} (p : Path J₀ u) (q : Path J₀ w)
    (M : Matrix (WordIdx (strandDim (d := sd) s) w) (WordIdx (strandDim (d := sd) s) u) ℂ)
    (o : WordIdx (pdim Φ σ) w) (i : WordIdx (pdim Φ σ) u) :
    ((wordFrame (grFrame Φ σ crd s gr (tupleB Φ σ s tup)) w q)ᴴ * M *
        wordFrame (grFrame Φ σ crd s gr (tupleB Φ σ s tup)) u p) o i =
      if LabelsFit Φ σ w q o ∧ LabelsFit Φ σ u p i then
        M (tupCoords Φ σ crd s gr tup w o) (tupCoords Φ σ crd s gr tup u i) else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wordFrame_tupleB Φ σ crd s gr tup]
  by_cases hq : LabelsFit Φ σ w q o <;> by_cases hp : LabelsFit Φ σ u p i
  · simp only [hq, hp, true_and, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (tupCoords Φ σ crd s gr tup u i)]
    · rw [Finset.sum_eq_single (tupCoords Φ σ crd s gr tup w o)]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    · intro x _ hx
      simp [hx]
    · simp
  all_goals simp [hq, hp]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
