module

public import SymPlGH.Paper.Section14RecordWiringSeriesKinds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapSameFace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlip
public import SymPlGH.Paper.Section14RecordPlusRunsUncupChains

/-!
# The old occurrences through rotations, cups and exchanges of sides (Lemma 14.39 (d))

A content rotated in its face (`Record.RotContent`), a cup and a crossing written into a face
(`Record.cupWrapIn`, by its hypotheses `Record.CupWrapInHyps`) an exchange of the sides of some crossings
(`Record.FlipItems`), and a chain of cups with a block of crossings taken away (`Record.UncupHyps`): along each, the old nodes occur only where they occurred (`Record.OldOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {N : ℕ}

/-- **A content rotated in its face**: the old occurrences go back. -/
theorem Record.RotContent.oldOccs {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}
    (h : Record.RotContent Cat K s V fi Y C) (hN : N ≤ s.program.length) : Record.OldOccs Cat K N s V :=
  fun q hq p x hx => by
    obtain ⟨y, hy, -⟩ := h.leafOcc q (by omega) p x hx
    exact ⟨y, hy⟩

/-- **An exchange of the sides of crossings**: the old occurrences go back. -/
theorem Record.FlipItems.oldOccs {S : List ℕ} {r r' : Record} (h : Record.FlipItems S r r') :
    Record.OldOccs Cat K N r r' :=
  (runIso_flip (Cat := Cat) (K := K) h).oldOccs fun _ _ => trivial

/-- **A cup and a crossing written into a face**: the old occurrences go back, for the nodes below `N` not
delayed. -/
theorem Record.cupWrapIn_oldOccs {r : Record} {fa : ℕ} {lo : Bool} {Pre Mid Mv Post : List RItem} {c' K₀ Y : ℕ}
    {s : List Item × List Item} {pn : List ℕ} {delay : ℕ → ℕ}
    (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupWrapInHyps Cat K r fa lo Pre Mid Mv Post c' K₀ Y s pn delay)
    (hd : ∀ q < N, q + delay q < r.program.length) :
    Record.OldOccs Cat K N r (r.cupWrapIn fa (cupInNew lo Pre Mid Mv Post K₀ Y) c' K₀ Y) :=
  fun q hq p x hx => by
    obtain ⟨H, C⟩ := Record.cupWrapIn_data F hK hWL hOW Hy
    have O := C.cupOcc H
    have hq' := hd q hq
    obtain ⟨y, hy, -⟩ := O.leafOcc H q (by omega) hq' p x hx
    exact ⟨y, hy⟩

/-- **A chain of cups and a block of crossings taken away**: the old occurrences go back. -/
theorem Record.UncupHyps.oldOccs {r r' : Record} {fa fW : ℕ} {lo : Bool} {Pre Mv Rest Pw Qw : List RItem}
    {Ks : List (ℕ × ℕ × Bool)} {s : List Item × List Item} {pn : List ℕ}
    (H : Record.UncupHyps Cat K r r' fa fW lo Pre Mv Rest Pw Qw Ks s pn) : Record.OldOccs Cat K N r r' :=
  fun _ _ _ x hx => ⟨x, H.occ_up hx⟩

end SymPlGH.Paper.Section14Record
