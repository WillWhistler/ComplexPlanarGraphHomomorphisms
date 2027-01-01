module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTargets
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeContent

/-!
# The runs of the two old contents joined at the closed pairs

`RunRep` of a content written from the contents of the faces `fB` and `fD` relates its runs to the classes of the
joins of the two contents (`RunRep.base` at `fB` and at `fD`, joined by `RunRep.tensor`) and of the closed pairs.
These are the runs of the two contents joined at the closed pairs, `Record.CutLinked` (`cutLinked_iff`). A
relation may be replaced by an equivalent one (`RunRep.congrRel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **An equivalent relation** carries the same runs. -/
theorem RunRep.congrRel {c : CExpr P.R.signature} {R R' : WPos → WPos → Prop} {Dom L : WPos → Prop}
    {β : ℕ × ℕ → WPos} (h : RunRep Cat ws c R Dom L β) (hR : ∀ a b, R' a b ↔ R a b) : RunRep Cat ws c R' Dom L β where
  fwd a b hab := eqvGen_mono' (fun a b r => (hR a b).mpr r) (h.fwd a b hab)
  back := by
    obtain ⟨δ, h1, h2⟩ := h.back
    exact ⟨δ, fun p q r => h1 p q ((hR p q).mp r), h2⟩
  dom p q r := h.dom p q ((hR p q).mp r)
  letter := h.letter
  sub := h.sub

variable (Cat) (K : RecordKit)

/-- The joins of the content of the face `f` of `r`, between letters of the face. -/
def Record.FaceJoins (r : Record) (f : ℕ) (a b : WPos) : Prop :=
  ∃ s t φ, a = .content f s ∧ b = .content f t ∧
    RunJoins (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 s t φ

/-- **The runs of the two contents joined at the closed pairs** are the classes of the joins of the two contents and
of the closed pairs. -/
theorem cutLinked_iff (r : Record) (fB fD : ℕ) (cut : List (WPos × WPos)) (p q : WPos) :
    Record.CutLinked Cat K r fB fD cut p q ↔
      Relation.EqvGen (fun a b => (Record.FaceJoins Cat K r fB a b ∨ Record.FaceJoins Cat K r fD a b) ∨ (a, b) ∈ cut)
        p q := by
  have e : ∀ a b, ((∃ fx x y φ, (fx = fB ∨ fx = fD) ∧ a = WPos.content fx x ∧ b = .content fx y ∧
      RunJoins (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0 x y φ) ∨
      (a, b) ∈ cut) ↔
      ((Record.FaceJoins Cat K r fB a b ∨ Record.FaceJoins Cat K r fD a b) ∨ (a, b) ∈ cut) := by
    intro a b
    constructor
    · rintro (⟨fx, x, y, φ, rfl | rfl, rfl, rfl, h⟩ | h)
      · exact .inl (.inl ⟨x, y, φ, rfl, rfl, h⟩)
      · exact .inl (.inr ⟨x, y, φ, rfl, rfl, h⟩)
      · exact .inr h
    · rintro ((⟨x, y, φ, rfl, rfl, h⟩ | ⟨x, y, φ, rfl, rfl, h⟩) | h)
      · exact .inl ⟨fB, x, y, φ, .inl rfl, rfl, rfl, h⟩
      · exact .inl ⟨fD, x, y, φ, .inr rfl, rfl, rfl, h⟩
      · exact .inr h
  unfold Record.CutLinked
  exact ⟨eqvGen_mono' fun a b h => (e a b).mp h, eqvGen_mono' fun a b h => (e a b).mpr h⟩

/-- **The content of a face, at that face**, with the joins `Record.FaceJoins`. -/
theorem runRep_face (r : Record) (f : ℕ) :
    RunRep Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r f)) (Record.FaceJoins Cat K r f)
      (fun p => ∃ z, p = .content f z)
      (fun p => ∃ z, p = .content f z ∧
        LetterAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 z)
      (WPos.content f) :=
  RunRep.base _ f

/-- The supports of two different faces are disjoint. -/
theorem face_support_disjoint {fB fD : ℕ} (hne : fB ≠ fD) (p : WPos) (h₁ : ∃ z, p = .content fB z) :
    ¬ ∃ z, p = .content fD z := by
  rintro ⟨z, rfl⟩
  obtain ⟨z', h⟩ := h₁
  cases h
  exact hne rfl

end SymPlGH.Paper.Section14Record
