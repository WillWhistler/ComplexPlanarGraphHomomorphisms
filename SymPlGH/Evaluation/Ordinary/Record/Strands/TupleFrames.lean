module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledReading

/-!
# Graded frames on index tuples

See Theorem 17.23: at labels $(l,r)$ and transition $g$, with $S$ the allowed tuples of matrix, line and
multiplicity indices, an orthonormal block basis gives a map $B$ from this part of the fibre to the padded strand
space with $B^*B=1$ on the part and $BB^*=\operatorname{diag}[i\in S]$; for a line the supported coordinate is
unique given its right label. When every coordinate of a letter at a pair of labels is sent
to an index tuple, injectively on each grade there, the coordinates are graded frames on supports (`tupleFramesOn`):
the support of a grade at `(l, l')` is the set of tuples of its coordinates there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary
open Matrix
open scoped Matrix BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {G : Type} [DecidableEq G] {k : ℕ} (s : Fin n → ℕ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Tuples

variable (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)

/-- **The matrix-unit coordinates of coordinates on index tuples**: every coordinate on its tuple. -/
def tupleB (x : Fin n) (l l' : J₀) : Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ :=
  fun ι i => if ι = tup x l l' i then 1 else 0

/-- **The support of a grade on index tuples**: the tuples of its coordinates. -/
def TupleSp (x : Fin n) (l l' : J₀) (g : G) (ι : Fin (s x) → Fin k) : Prop :=
  ∃ i, gr x l l' i = g ∧ tup x l l' i = ι

/-- **Graded frames on index tuples**: if the tuple of a coordinate determines it among the coordinates of its grade
at its pair of labels (`hinj`) and a grade at a left label determines the right label (`hdet`), every coordinate goes
to its tuple. -/
def tupleFramesOn
    (hinj : ∀ x (l l' : J₀) (i j : Φ.Idx (.letter (σ x)) l l'), gr x l l' i = gr x l l' j →
      tup x l l' i = tup x l l' j → i = j)
    (hdet : ∀ x (l l₁ l₂ : J₀) (i : Φ.Idx (.letter (σ x)) l l₁) (j : Φ.Idx (.letter (σ x)) l l₂),
      gr x l l₁ i = gr x l l₂ j → l₁ = l₂)
    (hs : ∀ x, 0 < s x) : GradedFramesOn Φ σ G k s where
  gr := gr
  B := tupleB Φ σ s tup
  sp := TupleSp Φ σ s gr tup
  pos := hs
  det := hdet
  orth x l l' i j hij := by
    have e : ∀ ι : Fin (s x) → Fin k, star (tupleB Φ σ s tup x l l' ι i) * tupleB Φ σ s tup x l l' ι j =
        if ι = tup x l l' i then (if ι = tup x l l' j then 1 else 0) else 0 := by
      intro ι
      unfold tupleB
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun ι _ => e ι, Finset.sum_ite_eq' Finset.univ (tup x l l' i)]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h : i = j
    · subst h
      simp
    · have hne : tup x l l' i ≠ tup x l l' j := fun e => h (hinj x l l' i j hij e)
      simp [h, hne]
  span x l l' g ι ι' := by
    classical
    have e : ∀ i, (if gr x l l' i = g then tupleB Φ σ s tup x l l' ι i * star (tupleB Φ σ s tup x l l' ι' i)
        else 0) = if gr x l l' i = g ∧ ι = tup x l l' i ∧ ι' = tup x l l' i then 1 else 0 := by
      intro i
      unfold tupleB
      by_cases h1 : gr x l l' i = g <;> by_cases h2 : ι = tup x l l' i <;> by_cases h3 : ι' = tup x l l' i <;>
        simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun i _ => e i]
    by_cases hg : ∃ i, gr x l l' i = g ∧ tup x l l' i = ι
    · obtain ⟨i₀, hi₀, ht₀⟩ := hg
      rw [Finset.sum_eq_single i₀]
      · by_cases h2 : ι' = ι
        · rw [h2]
          have hsp : TupleSp Φ σ s gr tup x l l' g ι := ⟨i₀, hi₀, ht₀⟩
          simp [hi₀, ht₀, hsp]
        · have h3 : ¬ ι' = tup x l l' i₀ := fun e => h2 (e.trans ht₀)
          simp [h3, Ne.symm h2]
      · intro j _ hj
        have hz : ¬ (gr x l l' j = g ∧ ι = tup x l l' j ∧ ι' = tup x l l' j) := fun ⟨hgj, hιj, _⟩ =>
          hj (hinj x l l' j i₀ (hgj.trans hi₀.symm) (hιj.symm.trans ht₀.symm))
        exact ite_eq_right_of_eq_false _ _ (eq_false hz)
      · simp
    · have hsp : ¬ TupleSp Φ σ s gr tup x l l' g ι := fun ⟨i, e, e'⟩ => hg ⟨i, e, e'⟩
      have hz : ∀ i, ¬ (gr x l l' i = g ∧ ι = tup x l l' i ∧ ι' = tup x l l' i) :=
        fun i ⟨e, e', _⟩ => hg ⟨i, e, e'.symm⟩
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right_of_eq_false _ _ (eq_false (hz i))]
      simp [hsp]

end Tuples

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
