module

public import SymPlGH.Even.Direct.Replay.ReplayOracleElim

/-!
# Oracle values reading letters with labels in a set

Section 14 (every strand of the expansion has a chosen start, at an end or at a cut of a circle, with a variable
`x_τ`).

A term reads letters with labels in a set `Cov` (`RefsLabelled`) when every letter of the port of every reference it
makes, plain or repeated, has its label in `Cov`; the members do not matter (`refsLabelled_map`), and a concatenation
of such terms is one (`refsLabelled_catSels`). The segments of a port carry such letters (`PortLabelled`) when every
letter of every segment node does, in both orientations; then the runs of the port read such letters
(`refsLabelled_runSel`). An instrumented state reads such letters (`TurnsLabelled`) when every oracle value does, and a
row of ports carries them (`RowLabelled`) when the segments of each port do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The letters read by the references of a term have labels in a set** `Cov` (Section 12): every letter of the
port of every reference of the term, plain or repeated, in its orientation. -/
def RefsLabelled {G : Type} (P : DecoProgram) (Cov : ℕ × ℕ → Prop) : DecoSel R G → Prop
  | .lit _ => True
  | .ref j _ b => ∀ u ∈ decoWordAt P j b, Cov u.2.1
  | .cat x y => RefsLabelled P Cov x ∧ RefsLabelled P Cov y
  | .dupRef _ j _ b => ∀ u ∈ decoWordAt P j b, Cov u.2.1

/-- **The segments of a port carry letters with labels in a set** `Cov`: every letter of every segment node of the
port, in both orientations. -/
def PortLabelled (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (Cov : ℕ × ℕ → Prop) (q : ℕ × Bool) : Prop :=
  ∀ s ∈ segs q.1, ∀ (b : Bool), ∀ u ∈ decoWordAt P s.1 b, Cov u.2.1

/-- **The oracle values of an instrumented state read letters with labels in a set** `Cov`. -/
def TurnsLabelled (P : DecoProgram) (Cov : ℕ × ℕ → Prop) (x : NodeW R) : Prop :=
  ∀ t ∈ x.2.2.1, RefsLabelled P Cov t.2

/-- **The segments of the ports of a row carry letters with labels in a set** `Cov`. -/
def RowLabelled (P : DecoProgram) (Cov : ℕ × ℕ → Prop) (segs : ℕ → List (ℕ × Bool)) (row : List (ℕ × Bool)) :
    Prop :=
  ∀ q ∈ row, PortLabelled P segs Cov q

/-- The members of a term do not change the letters of its references. -/
theorem refsLabelled_map {G G' : Type} (P : DecoProgram) (Cov : ℕ × ℕ → Prop) (f : G → G') :
    ∀ σ : DecoSel R G, RefsLabelled P Cov (σ.map f) ↔ RefsLabelled P Cov σ
  | .lit _ => Iff.rfl
  | .ref _ _ _ => Iff.rfl
  | .cat x y => by
      simp only [DecoSel.map, RefsLabelled]
      exact and_congr (refsLabelled_map P Cov f x) (refsLabelled_map P Cov f y)
  | .dupRef _ _ _ _ => Iff.rfl

/-- A concatenation of terms reading letters with labels in a set reads such letters. -/
theorem refsLabelled_catSels {G : Type} (P : DecoProgram) (Cov : ℕ × ℕ → Prop) :
    ∀ l : List (DecoSel R G), (∀ x ∈ l, RefsLabelled P Cov x) → RefsLabelled P Cov (catSels l)
  | [], _ => trivial
  | x :: l, h => ⟨h x List.mem_cons_self, refsLabelled_catSels P Cov l fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **The runs of a port read letters with labels in a set** when its segments carry such letters. -/
theorem refsLabelled_runSel {G : Type} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {Cov : ℕ × ℕ → Prop}
    {q : ℕ × Bool} (h : PortLabelled P segs Cov q) (ms : List G) : RefsLabelled (R := R) P Cov (runSel segs q ms) := by
  refine refsLabelled_catSels P Cov _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_zipWith]
  have hs : (portSegsW segs q)[i]'(by simp at hi; omega) ∈ portSegsW segs q := List.getElem_mem _
  obtain ⟨s', hs', he⟩ : ∃ s' ∈ segs q.1, s'.1 = ((portSegsW segs q)[i]'(by simp at hi; omega)).1 := by
    unfold portSegsW at hs ⊢
    split_ifs at hs ⊢ with hq
    · obtain ⟨s', hs', he⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      exact ⟨s', hs', by rw [← he]⟩
    · exact ⟨_, hs, rfl⟩
  intro u hu
  rw [← he] at hu
  exact h s' hs' _ u hu

end SymPlGH.Record.Direct
