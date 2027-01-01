module

public import SymPlGH.Paper.Section14CompositeValue
public import SymPlGH.Paper.Section14RecordPlusValuePieces

/-!
# Composites of the parts of the expansion (Section 14.10, Lemma 14.43)

The parts of the expansion `D⁺` (`Piece`): a local tensor, a crossing, a bend or a pairing, each a
compressed expression over the program of the expansion between two strings of letters of the datum.
They are the maps of the composites of Lemma 14.43 (`plusKinds`): the wires are the letters, the dual of
a letter flips it, the colour wires are the four colour letters, the cup of a string is its genuine cup.
A composite of parts is written out as a compressed expression (`flatten`): an identity of a string is
the identity of the leaves of its letters. When its parts denote their values, its identities and cups
are on listed letters, and it is typed, it denotes its value (`cden_flatten`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

/-- The kinds of the parts of the expansion. -/
inductive PieceKind where
  | local | crossing | bend | pairing
  deriving DecidableEq

/-- **A part of the expansion**: its kind, its compressed expression and its two strings. -/
structure Piece (P : PlusData) where
  kind : PieceKind
  expr : CExpr P.R.signature
  src : Word
  tgt : Word

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The leaves of the letters of a string. -/
def leafPorts (w : Word) : List (ℕ × Bool) := w.map fun a => (Cat.leafAddr ws a, false)

/-- **The kinds of the parts of the expansion.** -/
def plusKinds : Kinds Letter (Piece P) where
  src := Piece.src
  tgt := Piece.tgt
  dual a := (a.1, !a.2)
  colour a := ∃ s c, a = Cat.colourLetter s c
  isLocal p := p.kind = .local
  isCrossing p := p.kind = .crossing
  isPairing p := p.kind = .pairing
  cup X := ⟨.bend, Cat.cupPorts ws (leafPorts Cat ws X), [], X ++ WordNode.dualWord X⟩
  src_cup _ := rfl
  tgt_cup X := by simp [WordNode.dualWord, List.map_reverse]

theorem dualStr_eq (X : Word) : dualStr (plusKinds Cat ws) X = WordNode.dualWord X := by
  simp [dualStr, plusKinds, WordNode.dualWord, List.map_reverse]

/-- **A composite of parts written out** as a compressed expression. -/
def flatten : Term Letter (Piece P) → CExpr P.R.signature
  | .atom a => a.expr
  | .ident w => Cat.idPorts ws (leafPorts Cat ws w)
  | .comp f g => .comp (flatten f) (flatten g)
  | .tensor f g => .tensor (flatten f) (flatten g)

/-- The parts of a composite. -/
def Term.parts {W A : Type} : Term W A → List A
  | .atom a => [a]
  | .ident _ => []
  | .comp f g => f.parts ++ g.parts
  | .tensor f g => f.parts ++ g.parts

/-- The strings of the identities of a composite. -/
def Term.idents {W A : Type} : Term W A → List (List W)
  | .atom _ => []
  | .ident w => [w]
  | .comp f g => f.idents ++ g.idents
  | .tensor f g => f.idents ++ g.idents

variable {Cat ws}

theorem pws_leafPorts : ∀ w : Word, Cat.Listed w → Cat.pws ws (leafPorts Cat ws w) = w
  | [], _ => rfl
  | a :: w, h => by
      have ha : a ∈ Cat.letters := h a (by simp)
      have hw : Cat.Listed w := fun x hx => h x (by simp [hx])
      simp only [leafPorts, List.map_cons, PlusCatalogue.pws, List.flatMap_cons] at *
      rw [show portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] by
        simp [portWordAt, Cat.word_leafAddr ws a ha]]
      have := pws_leafPorts w hw
      simp only [leafPorts, PlusCatalogue.pws] at this
      rw [this]; rfl

theorem tgt_listed (t : Term Letter (Piece P)) (hp : ∀ a ∈ t.parts, Cat.Listed a.src ∧ Cat.Listed a.tgt)
    (hi : ∀ w ∈ t.idents, Cat.Listed w) : Cat.Listed (t.tgt (plusKinds Cat ws)) := by
  induction t with
  | atom a => exact (hp a (by simp [Term.parts])).2
  | ident w => exact hi w (by simp [Term.idents])
  | comp f g _ ihg =>
      exact ihg (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw]))
  | tensor f g ihf ihg =>
      simp only [Term.tgt, PlusCatalogue.listed_append]
      exact ⟨ihf (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw])),
        ihg (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw]))⟩

variable {dimE : ℕ → ℕ}

/-- **A typed composite of parts denotes its value**: when every part denotes its value and the identities and the
parts are on listed letters. -/
theorem cden_flatten (h : PieceHyps Cat ws dimE) (vl : Piece P → NVal) (hv : KindsVal (plusKinds Cat ws) vl)
    (t : Term Letter (Piece P)) (ht : t.Typed (plusKinds Cat ws))
    (hp : ∀ a ∈ t.parts, CDen (Cat.plusProgram ws) a.expr (vl a) ∧ Cat.Listed a.src ∧ Cat.Listed a.tgt)
    (hi : ∀ w ∈ t.idents, Cat.Listed w) :
    CDen (Cat.plusProgram ws) (flatten Cat ws t) (t.val dimE vl) := by
  induction t with
  | atom a => exact (hp a (by simp [Term.parts])).1
  | ident w =>
      have := cden_idPorts h (leafPorts Cat ws w)
      rw [pws_leafPorts w (hi w (by simp [Term.idents]))] at this
      exact this
  | comp f g ihf ihg =>
      obtain ⟨tf, tg, e⟩ := ht
      have hf := ihf tf (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw]))
      have hg := ihg tg (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw]))
      have lf := tgt_listed (ws := ws) f (fun a ha => (hp a (by simp [Term.parts, ha])).2)
        (fun w hw => hi w (by simp [Term.idents, hw]))
      exact cden_comp hf hg (by rw [Term.val_tgt hv, Term.val_src hv, e])
        (h.dfits (by rw [Term.val_tgt hv]; exact lf))
  | tensor f g ihf ihg =>
      exact cden_tensor
        (ihf ht.1 (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw])))
        (ihg ht.2 (fun a ha => hp a (by simp [Term.parts, ha])) (fun w hw => hi w (by simp [Term.idents, hw])))

end SymPlGH.Paper.Section14Composite
