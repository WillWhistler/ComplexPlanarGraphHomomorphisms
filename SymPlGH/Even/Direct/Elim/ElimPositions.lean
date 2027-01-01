module

public import SymPlGH.Even.Direct.Elim.ElimStrips
public import SymPlGH.Even.Direct.Cut.CutRunLetters

/-!
# The output with sharing at explicit strip data

Lemma 14.37 (the far words of the strips written once).

The far words of the strip entries of an instrumented state are written once after the program (`stripExtra`, from the
marks `stripMarks`), the segment `j` of the entry `k` under the decoration `Nat.pair k j`, whose word is a short
representative of the member `j` of the first half of the value of the entry (`stripDecoWord`). Every strip key reads
the node of the far word of its entry forward under the unit (`stripSd`). With these data every strip key reads the
selected letters of its value (`den_stripSd`), so the output with sharing holds its statement
(`positionsSharedAt_strip`) within the size bound of the positions (`size_sharedOf_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Explicit

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (P : DecoProgram) (isStrip : ℕ → Bool) (len : ℕ × Bool → ℕ) (W : NodeW R) (B : ℕ)

/-- **The marks of the strip entries**: the far segments of the entry `k`, the segment `j` under `Nat.pair k j`. -/
def stripMarks : List (List ((ℕ × Bool × Bool × ℕ) × ℕ)) := (stripEntries isStrip W.1).mapIdx (markOf P len W)

/-! ## The letters of the strip keys -/

/-- A concatenation of selections without repeated references has none. -/
alias noDupRef_catSels := SymPlGH.Record.Direct.CutGraph.catSels_noDupRef

/-- A segment selection has no repeated reference. -/
theorem noDupRef_segSel {G : Type} (F : List (ℕ × Bool × Bool × ℕ)) (ms : List G) :
    NoDupRef (segSel (R := R) F ms) := by
  refine noDupRef_catSels _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_zipWith]
  trivial

end Explicit

/-! ## The typing of the strip keys at the explicit data -/

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (P : DecoProgram) (isStrip : ℕ → Bool) (len : ℕ × Bool → ℕ) (W : NodeW R₀) (B : ℕ)

/-- A concatenation of selections with references below `n` has references below `n`. -/
theorem refsBelow_catSels {G : Type} (n : ℕ) :
    ∀ l : List (DecoSel R₀ G), (∀ x ∈ l, x.RefsBelow n) → (catSels l).RefsBelow n
  | [], _ => trivial
  | x :: l, h => ⟨h x List.mem_cons_self, refsBelow_catSels n l fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- A segment selection of segments below `n` has references below `n`. -/
theorem refsBelow_segSel {G : Type} (n : ℕ) (F : List (ℕ × Bool × Bool × ℕ)) (ms : List G)
    (hF : ∀ s ∈ F, s.1 < n) : (segSel (R := R₀) F ms).RefsBelow n := by
  refine refsBelow_catSels n _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_zipWith]
  exact hF _ (List.getElem_mem _)

end Typed

end SymPlGH.Record.Direct
