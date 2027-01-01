module

public import SymPlGH.Evaluation.Odd.Record.Completion

/-!
# Words of letters and their passages

See Lemma 13.19.

A word of letters has the coordinates `WordIdx dim w` (one basis index per letter). The
passage of the regular summand through a word is the successive passage through its letters
(`wordC`, `wordCinv`, `wordPassage`). The coordinates of a concatenation split
(`appendEquiv`), and the passage through a concatenation is the successive passage through the
two parts (`wordC_append`, `wordCinv_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} (dim : Fin n → ℕ)

/-- The coordinates of a word of letters: one basis index per letter. -/
@[reducible] def WordIdx : List (Fin n) → Type
  | [] => Unit
  | a :: w => Fin (dim a) × WordIdx w

/-- The coordinates of a word are finite. -/
@[instance_reducible]
def wordIdxFintype : ∀ w, Fintype (WordIdx dim w)
  | [] => inferInstanceAs (Fintype Unit)
  | _a :: w => @instFintypeProd _ _ _ (wordIdxFintype w)

/-- The coordinates of a word have decidable equality. -/
@[instance_reducible]
def wordIdxDecEq : ∀ w, DecidableEq (WordIdx dim w)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _a :: w => @instDecidableEqProd _ _ _ (wordIdxDecEq w)

instance (w : List (Fin n)) : Fintype (WordIdx dim w) := wordIdxFintype dim w

instance (w : List (Fin n)) : DecidableEq (WordIdx dim w) := wordIdxDecEq dim w

/-- The coordinates of a concatenation split into those of the two parts. -/
def appendEquiv : ∀ u u' : List (Fin n), WordIdx dim (u ++ u') ≃ WordIdx dim u × WordIdx dim u'
  | [], u' => (Equiv.punitProd (WordIdx dim u')).symm
  | a :: u, u' => (Equiv.prodCongr (Equiv.refl (Fin (dim a))) (appendEquiv u u')).trans
      (Equiv.prodAssoc _ _ _).symm

/-- Splitting at the empty prefix gives the unique empty index. -/
theorem appendEquiv_nil_apply (u' : List (Fin n)) (i : WordIdx dim ([] ++ u')) :
    appendEquiv dim [] u' i = ((), i) := rfl

/-- Splitting an index of `a :: u ++ u'` keeps the head on the left. -/
theorem appendEquiv_cons_apply (a : Fin n) (u u' : List (Fin n)) (ia : Fin (dim a))
    (i : WordIdx dim (u ++ u')) :
    appendEquiv dim (a :: u) u' (ia, i) = ((ia, (appendEquiv dim u u' i).1), (appendEquiv dim u u' i).2) :=
  rfl

variable {dim}
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]

/-- The passage `R ⊗ Y_w → Y_w ⊗ R` through a word, from those of its letters, at
`((y', v), (u, y))`. -/
def wordC (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) 𝕜) :
    ∀ w, Matrix (WordIdx dim w × Λ) (Λ × WordIdx dim w) 𝕜
  | [] => Matrix.of fun p q => if p.2 = q.1 then 1 else 0
  | a :: w => Matrix.of fun p q => ∑ t, c a (p.1.1, t) (q.1, q.2.1) * wordC c w (p.1.2, p.2) (t, q.2.2)

/-- The inverse passage through a word, at `((u, y), (y', v))`. -/
def wordCinv (c : ∀ a, Matrix (Λ × Fin (dim a)) (Fin (dim a) × Λ) 𝕜) :
    ∀ w, Matrix (Λ × WordIdx dim w) (WordIdx dim w × Λ) 𝕜
  | [] => Matrix.of fun p q => if p.1 = q.2 then 1 else 0
  | a :: w => Matrix.of fun p q =>
      ∑ t, c a (p.1, p.2.1) (q.1.1, t) * wordCinv c w (t, p.2.2) (q.1.2, q.2)

/-- **The passage through a word** (Lemma 13.19): successive passages through its letters. -/
def wordPassage (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) : ∀ w, RefPassage Λ (WordIdx dim w) 𝕜
  | [] => RefPassage.trivial Λ 𝕜
  | a :: w => (P a).cable (wordPassage P w)

/-- The matrix of a word passage is the word of the letter passage matrices. -/
theorem wordPassage_c (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) :
    ∀ w, (wordPassage P w).c = wordC (fun a => (P a).c) w
  | [] => rfl
  | a :: w => by
    ext ⟨⟨ya, yw⟩, v⟩ ⟨u, ⟨za, zw⟩⟩
    change ((P a).cable (wordPassage P w)).c ((ya, yw), v) (u, (za, zw)) = _
    rw [RefPassage.cable_c_apply, wordPassage_c P w]
    rfl

/-- The inverse of a word passage is the word of the inverse letter passages. -/
theorem wordPassage_cinv (P : ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) :
    ∀ w, (wordPassage P w).cinv = wordCinv (fun a => (P a).cinv) w
  | [] => rfl
  | a :: w => by
    ext ⟨u, ⟨za, zw⟩⟩ ⟨⟨ya, yw⟩, v⟩
    change ((P a).cable (wordPassage P w)).cinv (u, (za, zw)) ((ya, yw), v) = _
    rw [RefPassage.cable_cinv_apply, wordPassage_cinv P w]
    rfl

/-- **The passage through a concatenation** is the successive passage through the two parts. -/
theorem wordC_append (c : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) 𝕜) :
    ∀ (u u' : List (Fin n)) (y : WordIdx dim (u ++ u')) (v x : Λ) (z : WordIdx dim (u ++ u')),
      wordC c (u ++ u') (y, v) (x, z) =
        ∑ t, wordC c u ((appendEquiv dim u u' y).1, t) (x, (appendEquiv dim u u' z).1) *
          wordC c u' ((appendEquiv dim u u' y).2, v) (t, (appendEquiv dim u u' z).2)
  | [], u', y, v, x, z => by
    simp only [wordC, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, one_mul]
      rfl
    · intro b _ hb; simp [hb]
    · simp
  | a :: u, u', ⟨ya, y⟩, v, x, ⟨za, z⟩ => by
    change wordC c (a :: (u ++ u')) ((ya, y), v) (x, (za, z)) = _
    simp only [wordC, Matrix.of_apply, wordC_append c u u', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc]
    rfl

/-- **The inverse passage through a concatenation.** -/
theorem wordCinv_append (c : ∀ a, Matrix (Λ × Fin (dim a)) (Fin (dim a) × Λ) 𝕜) :
    ∀ (u u' : List (Fin n)) (x : Λ) (z : WordIdx dim (u ++ u')) (y : WordIdx dim (u ++ u')) (v : Λ),
      wordCinv c (u ++ u') (x, z) (y, v) =
        ∑ t, wordCinv c u (x, (appendEquiv dim u u' z).1) ((appendEquiv dim u u' y).1, t) *
          wordCinv c u' (t, (appendEquiv dim u u' z).2) ((appendEquiv dim u u' y).2, v)
  | [], u', x, z, y, v => by
    simp only [wordCinv, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · simp only [ite_true, one_mul]
      rfl
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  | a :: u, u', x, ⟨za, z⟩, ⟨ya, y⟩, v => by
    change wordCinv c (a :: (u ++ u')) (x, (za, z)) ((ya, y), v) = _
    simp only [wordCinv, Matrix.of_apply, wordCinv_append c u u', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc]
    rfl

end SymPlGH.Evaluation.Odd.Record
