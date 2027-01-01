module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledAbsorb

/-!
# The law of the configurations: the propagation of labels restricted to the transitions of the tags

Lemma 17.27 (for a complete assignment fix one exterior fibre label and propagate labels through the planar
dual graph; on crossing a strand from right to left use its prescribed permutation, the line permutation on a
field line; a field line is left untagged, the line permutation specifies the other incident label from either
one, and its homogeneous coordinate is unique at that pair of labels), with Lemma 17.19.

The labels `J₀` carry an action of the label group `Gl`. A field line `ℓ` steps the label by its
step `lineR ℓ`; a sort letter read by a tag `v` steps it by `tagTr v`. The **constraints** of a
role at a configuration `τ` prescribe the step of each letter of its input and output words: lines by
their steps, the sort letters of a guarded role, in order, by the transitions of the three tags
of `τ`, the sort letters of a plain role and of the root not at all (`roleCs`). A reader of a sort
letter prescribes the transition of its tag (`readerCs`). An atom relates two label paths with common
end labels and the prescribed steps (`Adm`); the **law** of the atom is this relation
(`fibreLaw`, `fibreLaw_eq_some`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} (lineR : LineLetter N → Gl)

/-- The step prescribed on a letter by itself: the step of a line. -/
def letC : CompiledLetter N → Option Gl
  | .line r d => some (lineR (r, d))
  | _ => none

/-- **The constraints of a word** whose sort letters take the transitions `ts` in order, with the
transitions left over. -/
def wordCs : List Gl → List (CompiledLetter N) → List (Option Gl) × List Gl
  | ts, [] => ([], ts)
  | ts, .line r d :: w => (some (lineR (r, d)) :: (wordCs ts w).1, (wordCs ts w).2)
  | ts, .even :: w => (ts.head? :: (wordCs ts.tail w).1, (wordCs ts.tail w).2)
  | ts, .odd _ :: w => (ts.head? :: (wordCs ts.tail w).1, (wordCs ts.tail w).2)

/-- With no tags, the configuration steps of a word are its letter steps. -/
theorem wordCs_nil_fst : ∀ w : List (CompiledLetter N), (wordCs lineR [] w).1 = w.map (letC lineR)
  | [] => rfl
  | .line r d :: w => by simp [wordCs, letC, wordCs_nil_fst w]
  | .even :: w => by simp [wordCs, letC, wordCs_nil_fst w]
  | .odd o :: w => by simp [wordCs, letC, wordCs_nil_fst w]

/-- The configuration steps of a word have one entry per letter. -/
theorem wordCs_length : ∀ (ts : List Gl) (w : List (CompiledLetter N)), (wordCs lineR ts w).1.length = w.length
  | _, [] => rfl
  | ts, .line r d :: w => by simp [wordCs, wordCs_length ts w]
  | ts, .even :: w => by simp [wordCs, wordCs_length ts.tail w]
  | ts, .odd o :: w => by simp [wordCs, wordCs_length ts.tail w]

/-- The roles whose configurations are read: all but the root and the plain roles. -/
def isGuardedRole : CompiledRole N W → Bool
  | .root | .swap _ _ | .block _ => false
  | _ => true

variable {D : ℕ} [NeZero D] (tagTr : Fin D → Gl) (words : W → List (LineLetter N))

/-- The transitions of the tags of a configuration, for a role. -/
def roleTags (k : CompiledRole N W) (τ : Config D) : List Gl :=
  if isGuardedRole k then [tagTr τ.1, tagTr τ.2.1, tagTr τ.2.2] else []

/-- **The constraints of a role** at a configuration, on its input and output words. -/
def roleCs (k : CompiledRole N W) (τ : Config D) : List (Option Gl) × List (Option Gl) :=
  ((wordCs lineR (roleTags tagTr k τ) k.input).1,
    (wordCs lineR (wordCs lineR (roleTags tagTr k τ) k.input).2 (k.output words)).1)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)

/-- A letter of the tables that is not a line. -/
def IsSortT (x : Fin T.letters) : Prop := ∀ ℓ : LineLetter N, ρ.letter (CompiledLetter.ofLine ℓ) ≠ x

/-- The strand letter is a sort letter. -/
theorem isSortT_even : IsSortT ρ (ρ.letter .even) := fun _ h => by
  have := ρ.letter_injective h; simp [CompiledLetter.ofLine] at this

/-- Each odd letter is a sort letter. -/
theorem isSortT_odd (o : Bool) : IsSortT ρ (ρ.letter (.odd o)) := fun _ h => by
  have := ρ.letter_injective h; simp [CompiledLetter.ofLine] at this

open Classical in
/-- **The constraints of a reader**: the transition of its tag, on a sort letter. -/
def readerCs (x : Fin T.letters) (τ : Config D) : List (Option Gl) × List (Option Gl) :=
  if IsSortT ρ x then ([some (tagTr τ.1)], [some (tagTr τ.1)]) else ([none], [none])

variable (roleOf : Fin T.signature.coupons → CompiledRole N W) (zz : List (Fin D) × List (Fin D))

/-- **The constraints of an atom** at two tuples of tags. -/
def atomCs (a : RefAtom (withReaders T.signature)) : List (Option Gl) × List (Option Gl) :=
  Fin.addCases (motive := fun _ => List (Option Gl) × List (Option Gl))
    (fun c => roleCs lineR tagTr ρ.words (roleOf c) (refConfig zz a.2))
    (fun x => readerCs tagTr ρ x (refConfig zz a.2)) a.1

/-- The configuration steps of a coupon atom are those of its role. -/
theorem atomCs_coupon (c : Fin T.signature.coupons) (r : TagRefs) :
    atomCs lineR tagTr ρ roleOf zz (Fin.castAdd T.letters c, r) =
      roleCs lineR tagTr ρ.words (roleOf c) (refConfig zz r) := by
  simp [atomCs]

/-- The configuration steps of a reader atom are those of its letter. -/
theorem atomCs_reader (x : Fin T.letters) (r : TagRefs) :
    atomCs lineR tagTr ρ roleOf zz (Fin.natAdd T.signature.coupons x, r) = readerCs tagTr ρ x (refConfig zz r) := by
  simp [atomCs]

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀]

/-- **The admissible pairs of label paths of an atom**: common end labels and the prescribed steps. -/
def Adm (a : RefAtom (withReaders T.signature)) (p : Path J₀ ((withReaders T.signature).input a.1))
    (q : Path J₀ ((withReaders T.signature).output a.1)) : Prop :=
  q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) ∧ StepsOK (atomCs lineR tagTr ρ roleOf zz a).1 (lab p) ∧
    StepsOK (atomCs lineR tagTr ρ roleOf zz a).2 (lab q)

open Classical in
/-- **The law of the configurations**: an input path goes to its admissible output path. -/
def fibreLaw (a : RefAtom (withReaders T.signature)) (p : Path J₀ ((withReaders T.signature).input a.1)) :
    Option (Path J₀ ((withReaders T.signature).output a.1)) :=
  if h : ∃ q, Adm lineR tagTr ρ roleOf zz a p q then some h.choose else none

/-- An atom whose output constraints leave at most one letter free has at most one admissible output. -/
theorem adm_unique (a : RefAtom (withReaders T.signature))
    (hu : ((atomCs lineR tagTr ρ roleOf zz a).2.filter Option.isNone).length ≤ 1)
    (hl : (atomCs lineR tagTr ρ roleOf zz a).2.length = ((withReaders T.signature).output a.1).length)
    {p : Path J₀ ((withReaders T.signature).input a.1)} {q q' : Path J₀ ((withReaders T.signature).output a.1)}
    (h : Adm lineR tagTr ρ roleOf zz a p q) (h' : Adm lineR tagTr ρ roleOf zz a p q') : q = q' := by
  refine path_eq_of_lab_le fun i hi => ?_
  refine steps_unique _ (lab q) (lab q') hu h.2.2.2 h'.2.2.2 ?_ ?_ i (hl ▸ hi)
  · rw [lab_zero, lab_zero, h.1, h'.1]
  · rw [hl, lab_last, lab_last, h.2.1, h'.2.1]

/-- **The law is the admissible relation** at an atom with at most one free output letter. -/
theorem fibreLaw_eq_some (a : RefAtom (withReaders T.signature))
    (hu : ((atomCs lineR tagTr ρ roleOf zz a).2.filter Option.isNone).length ≤ 1)
    (hl : (atomCs lineR tagTr ρ roleOf zz a).2.length = ((withReaders T.signature).output a.1).length)
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1)) :
    fibreLaw lineR tagTr ρ roleOf zz a p = some q ↔ Adm lineR tagTr ρ roleOf zz a p q := by
  classical
  unfold fibreLaw
  constructor
  · intro h
    split_ifs at h with he
    · cases h; exact he.choose_spec
  · intro h
    have he : ∃ q, Adm lineR tagTr ρ roleOf zz a p q := ⟨q, h⟩
    simp only [he, ↓reduceDIte]
    exact congrArg some (adm_unique lineR tagTr ρ roleOf zz a hu hl he.choose_spec h)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
