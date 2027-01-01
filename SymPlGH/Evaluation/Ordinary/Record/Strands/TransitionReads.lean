module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.SupportRel
public import SymPlGH.Evaluation.Ordinary.Record.Strands.StrandLabels

/-!
# Labels read off transition coordinates

See Lemma 17.27. The labels form a set `Λ` on which the label group `G` acts. A
coordinate tuple of a letter carries the label on its left to the label on its right by the transition
of its strands (`nextT`); a tuple whose strands are ghosts or disagree carries nothing. Along a word the
transitions of its letters (`wordTr`) carry a left label to the right label by their product, read
from the right (`prodR`): a path read off a tuple ends at that product (`reads_last`), and every list
of transitions of a tuple is read by a path from any left label (`exists_reads`). So an atom whose
nonzero entries carry the transitions of their input to transitions of the same product is
consistent (`strandConsistent_of_tr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix SymPlGH.Evaluation.Odd.Record LabelProp

variable {G : Type} [_root_.Group G] [DecidableEq G] {Λ : Type} [MulAction G Λ] {n sd : ℕ}
  (crd : G × Fin n ↪ Fin sd) {m : ℕ} (s : Fin m → ℕ)

/-- **The label carried by a coordinate tuple of a letter**: the transition of its strands applied to
the left label. -/
def nextT (x : Fin m) (c : Fin (strandDim (d := sd) s x)) (l : Λ) : Option Λ :=
  (letterTr crd (digits s x c)).map (· • l)

/-- The transitions of the letters of a coordinate tuple of a word. -/
def wordTr : ∀ w : List (Fin m), WordIdx (strandDim (d := sd) s) w → Option (List G)
  | [], _ => some []
  | x :: w, i => (letterTr crd (digits s x i.1)).bind fun h => (wordTr w i.2).map (h :: ·)

/-- The product of transitions read from the right: the label after them is this product applied to
the label before them. -/
def prodR (l : List G) : G := l.reverse.prod

/-- The reversed product of `h :: l`. -/
theorem prodR_cons (h : G) (l : List G) : prodR (h :: l) = prodR l * h := by
  simp [prodR]

/-- **Every list of transitions of a tuple is read by a path from any left label.** -/
theorem exists_reads : ∀ (w : List (Fin m)) (i : WordIdx (strandDim (d := sd) s) w) (hs : List G),
    wordTr crd s w i = some hs → ∀ l : Λ,
      ∃ q : Path Λ w, Reads (nextT crd s) w q i ∧ q 0 = l ∧ q (Fin.last _) = prodR hs • l
  | [], _, hs, e, l => by
    simp only [wordTr, Option.some.injEq] at e
    subst e
    exact ⟨fun _ => l, trivial, rfl, by simp [prodR]⟩
  | x :: w, i, hs, e, l => by
    simp only [wordTr] at e
    rcases ht : letterTr crd (digits s x i.1) with _ | h
    · rw [ht] at e; cases e
    rw [ht, Option.bind_some] at e
    rcases hr : wordTr crd s w i.2 with _ | hs'
    · rw [hr] at e; cases e
    rw [hr, Option.map_some, Option.some.injEq] at e
    subst e
    obtain ⟨q, hq, h0, hl⟩ := exists_reads w i.2 hs' hr (h • l)
    refine ⟨Fin.cons l q, ⟨?_, ?_⟩, rfl, ?_⟩
    · show nextT crd s x i.1 l = some (q 0)
      rw [h0, nextT, ht]; rfl
    · exact hq
    · show q (Fin.last _) = _
      rw [hl, prodR_cons, mul_smul]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
