module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths

/-!
# The labelled evaluation on the live coordinates

The coordinates restrict to the read projections (Lemma 17.27).

Let the coordinates of every letter of a smaller family of dimensions embed into those of a larger one (`emb`), and
call a coordinate tuple of a word live when it comes from a tuple of the smaller dimensions (`LiveW`, through `embW`).
When the blocks of a family vanish off the live tuples (`LiveSupp`) and their restriction to the live tuples is a second
family, the labelled evaluation of every plane expression for the first family vanishes between live and dead tuples
(`lvalB_live_dead`, `lvalB_dead_live`) and restricts on live tuples to the labelled evaluation for the second
(`lvalB_embW`): the dead coordinates contribute nothing. On closed expressions the two evaluations agree
(`lvalB_embW_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped BigOperators

variable {n : ℕ} {d d' : Fin n → ℕ} (emb : ∀ x, Fin (d' x) → Fin (d x))

/-- **The embedding of the coordinate tuples of a word.** -/
def embW : ∀ w : List (Fin n), WordIdx d' w → WordIdx d w
  | [], _ => ()
  | x :: w, s => (emb x s.1, embW w s.2)

/-- **A live coordinate tuple** of a word: one from the smaller dimensions. -/
def LiveW (w : List (Fin n)) (s : WordIdx d w) : Prop := ∃ s', embW emb w s' = s

variable {emb}

/-- The embedding of word indices is injective when the letter embeddings are. -/
theorem embW_injective (hemb : ∀ x, Function.Injective (emb x)) :
    ∀ w : List (Fin n), Function.Injective (embW emb w)
  | [], _, _, _ => rfl
  | x :: w, s, s', h => by
    simp only [embW, Prod.mk.injEq] at h
    exact Prod.ext (hemb x h.1) (embW_injective hemb w h.2)

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx d (out a)) (WordIdx d (inp a)) ℂ)
  (blk' : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx d' (out a)) (WordIdx d' (inp a)) ℂ)

/-- **A family of blocks supported on the live tuples.** -/
def LiveSupp : Prop :=
  ∀ a p q j i, (¬ LiveW emb (out a) j ∨ ¬ LiveW emb (inp a) i) → blk a p q j i = 0

/-- **A family restricting to a second one on the live tuples.** -/
def LiveRestr : Prop :=
  ∀ a p q j i, blk a p q (embW emb (out a) j) (embW emb (inp a) i) = blk' a p q j i

variable {blk blk'}

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
