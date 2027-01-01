module

public import SymPlGH.Paper.Section14DiscLinkedBalance

/-!
# The shapes of the parts of the discs (Section 14.10, Lemma 14.55)

The legs of a local tensor of the expansion along the discs have their starts (`LegStarts`): a reader at a source
letter off the colour wires read as its dual, a reader or a selection at a target letter off the colour wires read
forwards. A **block** is a local tensor with such legs, each a reader, a selection of one letter or an identity
(`LegForm`), on listed letters (`BlockLegsOK`). An expression of identities, cups, caps, crossings of colour letters
with ports of the program and blocks (`StartBlocks`) is the written-out form of a part of the expansion along the
discs (`TermBlocks`).

The **shapes of the parts** of a composite (`AtomShapes`): a local tensor is an expression of blocks whose sides read
as many letters as its strings have, of one of the shapes of the local tensors of the discs (`LocalShape`), every other part is an expression of identities, cups, caps and crossings, and the
identities and the strings of the parts are on listed letters. The parts of a node have their blocks and their shapes (`NodeFacts`).

For every kind of node the parts have their facts when those of the earlier nodes do:
`Cat.WordsListed ws → (∀ j, NodeFacts Cat ws (env j)) → NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i e)`,
and so do the parts of the nodes of a record along its expressions (`partsFrom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The outgoing legs of a block off the colour wires are exactly those read or selected.**
At a source letter read its dual, at a target letter read or select it forwards. -/
structure LegStarts (lg : ℕ → Letter → CExpr P.R.signature) (u v : Word) : Prop where
  src : ∀ p a, u[p]? = some a → a.2 = true → Cat.isColour a = false → lg p a = .read (P.X.letterOf a)
  tgt : ∀ p a, v[p]? = some a → a.2 = false → Cat.isColour a = false →
    lg (u.length + p) a = .read (P.X.letterOf a) ∨ lg (u.length + p) a = .select [P.X.letterOf a]
  incomingSrc : ∀ p a, u[p]? = some a → a.2 = false → Cat.isColour a = false →
    ∃ w, lg p a = .identity w
  incomingTgt : ∀ p a, v[p]? = some a → a.2 = true → Cat.isColour a = false →
    ∃ w, lg (u.length + p) a = .identity w

/-- **The legs of a block are readers, selections of one letter or identities of their letters.** -/
def LegForm (lg : ℕ → Letter → CExpr P.R.signature) : Prop :=
  ∀ o a, lg o a = .read (P.X.letterOf a) ∨ lg o a = .select [P.X.letterOf a] ∨
    lg o a = .identity (Cat.leafAddr ws a, false)

/-- **The legs of a block have their starts**, are readers, selections or identities, on listed letters. -/
def BlockLegsOK (lg : ℕ → Letter → CExpr P.R.signature) (u v : Word) : Prop :=
  LegStarts Cat lg u v ∧ LegForm Cat ws lg ∧ (∀ a ∈ u, a ∈ Cat.letters) ∧ ∀ a ∈ v, a ∈ Cat.letters

/-- **An expression of identities, cups, caps, crossings of colour letters with ports of the program and blocks whose
outgoing legs off the colour wires are read or selected.** -/
inductive StartBlocks : CExpr P.R.signature → Prop
  | identity (p : ℕ × Bool) : StartBlocks (.identity p)
  | cup (p : ℕ × Bool) : StartBlocks (.cup p)
  | cap (p : ℕ × Bool) : StartBlocks (.cap p)
  | cross (s c : Bool) (p : ℕ × Bool) : p.1 < Cat.n1 ws → StartBlocks (Cat.crossProgram ws s c p)
  | block (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u v : Word) :
      BlockLegsOK Cat ws lg u v → StartBlocks (Cat.wrapOcc ws lg k u v)
  | comp {f g : CExpr P.R.signature} : StartBlocks f → StartBlocks g → StartBlocks (.comp f g)
  | tensor {f g : CExpr P.R.signature} : StartBlocks f → StartBlocks g → StartBlocks (.tensor f g)

/-- **A composite of parts whose written-out expressions are built from blocks with their starts.** -/
def TermBlocks (t : Term Letter (Piece P)) : Prop := StartBlocks Cat ws (flatten Cat ws t)

/-- **The parts of a node are built from blocks with their starts**: its disc, its construction (C1) and the local
tensor in its port. -/
def NodeBlocks (np : NodeParts P) : Prop :=
  (∀ Δ, np.disc = some Δ → TermBlocks Cat ws (Disc.term (plusKinds Cat ws) Δ)) ∧
    (∀ b, np.body = some b → TermBlocks Cat ws (Body.term (plusKinds Cat ws) b)) ∧
    ∀ t, np.port = some t → TermBlocks Cat ws t

/-- **The local tensors of the discs**: a block; the last local tensor of a detached tree, from the inclusion of the
wire and the two equality tensors (`topPiece`); a listed readout with the loop passing its string, then the cap of the
dual colour with the loop (`readCapPiece`); and an
equality tensor with the cup of the colour between its two further legs (`dupCupPiece`). -/
inductive LocalShape : Piece P → Prop
  | block (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u v : Word) :
      BlockLegsOK Cat ws lg u v → LocalShape ⟨.local, Cat.wrapOcc ws lg k u v, u, v⟩
  | top (s : Bool) (U : Word) (lg₀ lg₁ lg₂ : ℕ → Letter → CExpr P.R.signature) (k₀ k₁ k₂ : Fin P.R.signature.coupons) :
      BlockLegsOK Cat ws lg₀ U [Cat.colourLetter s true, Cat.colourLetter s false] →
      BlockLegsOK Cat ws lg₁ [] [Cat.colourLetter s false] →
      BlockLegsOK Cat ws lg₂ [Cat.colourLetter s true, Cat.colourLetter s false] [] →
      LocalShape (topPiece Cat ws s U (Cat.wrapOcc ws lg₀ k₀ U [Cat.colourLetter s true, Cat.colourLetter s false])
        (Cat.wrapOcc ws lg₁ k₁ [] [Cat.colourLetter s false])
        (Cat.wrapOcc ws lg₂ k₂ [Cat.colourLetter s true, Cat.colourLetter s false] []))
  | readCap (s : Bool) (k p : ℕ) (lg : ℕ → Letter → CExpr P.R.signature) (kk : Fin P.R.signature.coupons) :
      BlockLegsOK Cat ws lg [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)) → p < ws.length →
      (Cat.wl (Cat.readoutWire s k)).length = (Cat.flatW (ws.word p)).length →
      LocalShape (readCapPiece Cat ws s k p
        (Cat.wrapOcc ws lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))))
  | dupCup (s : Bool) (lg : ℕ → Letter → CExpr P.R.signature) (kk : Fin P.R.signature.coupons) :
      BlockLegsOK Cat ws lg [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false] →
      LocalShape (dupCupPiece Cat ws s
        (Cat.wrapOcc ws lg kk [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]))

/-- **The shape of a part**: a local tensor is an expression of blocks whose sides read as many letters as its strings
have; any other part is an expression of identities, cups, caps and crossings; its strings are on listed letters. -/
def PieceShape (a : Piece P) : Prop :=
  (a.kind = .local → StartBlocks Cat ws a.expr ∧ (runSrc (Cat.plusProgram ws) a.expr 0).length = a.src.length ∧
      (runTgt (Cat.plusProgram ws) a.expr 0).length = a.tgt.length ∧ LocalShape Cat ws a) ∧
    (a.kind ≠ .local → BlocksOf (fun _ => False) a.expr) ∧ Cat.Listed a.src ∧ Cat.Listed a.tgt

/-- **The shapes of the parts of a composite**, its identities on listed letters. -/
def AtomShapes (t : Term Letter (Piece P)) : Prop :=
  (∀ p ∈ atomsAt Cat ws t 0,
      (p.1.kind = .local → StartBlocks Cat ws p.1.expr ∧
        (runSrc (Cat.plusProgram ws) p.1.expr 0).length = p.1.src.length ∧
        (runTgt (Cat.plusProgram ws) p.1.expr 0).length = p.1.tgt.length ∧ LocalShape Cat ws p.1) ∧
      (p.1.kind ≠ .local → BlocksOf (fun _ => False) p.1.expr) ∧ Cat.Listed p.1.src ∧ Cat.Listed p.1.tgt) ∧
    ∀ w ∈ t.idents, Cat.Listed w

/-- **The shapes of the parts of a node**: of its disc, its construction (C1) and the local tensor in its port. -/
def NodeShapes (np : NodeParts P) : Prop :=
  (∀ Δ, np.disc = some Δ → AtomShapes Cat ws (Disc.term (plusKinds Cat ws) Δ)) ∧
    (∀ b, np.body = some b → AtomShapes Cat ws (Body.term (plusKinds Cat ws) b)) ∧
    ∀ t, np.port = some t → AtomShapes Cat ws t

/-- **The parts of a node have their blocks and their shapes.** -/
def NodeFacts (np : NodeParts P) : Prop := NodeBlocks Cat ws np ∧ NodeShapes Cat ws np

/-! ## The shapes along composites -/

theorem mem_atomsAt_iff : ∀ (t : Term Letter (Piece P)) (o : ℕ) (a : Piece P),
    (∃ o', (a, o') ∈ atomsAt Cat ws t o) ↔ a ∈ t.parts
  | .atom b, o, a => by simp [atomsAt, Term.parts]
  | .ident w, o, a => by simp [atomsAt, Term.parts]
  | .comp f g, o, a => by
      simp only [atomsAt, List.mem_append, Term.parts, exists_or]
      rw [mem_atomsAt_iff f, mem_atomsAt_iff g]
  | .tensor f g, o, a => by
      simp only [atomsAt, List.mem_append, Term.parts, exists_or]
      rw [mem_atomsAt_iff f, mem_atomsAt_iff g]

/-- **The shapes of the parts of a composite**, read on its parts. -/
theorem atomShapes_iff (t : Term Letter (Piece P)) :
    AtomShapes Cat ws t ↔ (∀ a ∈ t.parts, PieceShape Cat ws a) ∧ ∀ w ∈ t.idents, Cat.Listed w := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha => ?_, h2⟩
    obtain ⟨o', ho⟩ := (mem_atomsAt_iff Cat ws t 0 a).mpr ha
    exact h1 _ ho
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp => h1 p.1 ((mem_atomsAt_iff Cat ws t 0 p.1).mp ⟨p.2, hp⟩), h2⟩

theorem atomShapes_comp {f g : Term Letter (Piece P)} (hf : AtomShapes Cat ws f) (hg : AtomShapes Cat ws g) :
    AtomShapes Cat ws (.comp f g) := by
  rw [atomShapes_iff] at hf hg ⊢
  exact ⟨fun a ha => (List.mem_append.mp ha).elim (hf.1 a) (hg.1 a),
    fun w hw => (List.mem_append.mp hw).elim (hf.2 w) (hg.2 w)⟩

theorem atomShapes_tensor {f g : Term Letter (Piece P)} (hf : AtomShapes Cat ws f) (hg : AtomShapes Cat ws g) :
    AtomShapes Cat ws (.tensor f g) := by
  rw [atomShapes_iff] at hf hg ⊢
  exact ⟨fun a ha => (List.mem_append.mp ha).elim (hf.1 a) (hg.1 a),
    fun w hw => (List.mem_append.mp hw).elim (hf.2 w) (hg.2 w)⟩

theorem atomShapes_ident {w : Word} (h : Cat.Listed w) : AtomShapes Cat ws (.ident w) := by
  rw [atomShapes_iff]
  exact ⟨fun a ha => by simp [Term.parts] at ha, fun w' hw => by simp [Term.idents] at hw; subst hw; exact h⟩

theorem atomShapes_atom {a : Piece P} (h : PieceShape Cat ws a) : AtomShapes Cat ws (.atom a) := by
  rw [atomShapes_iff]
  exact ⟨fun a' ha => by simp [Term.parts] at ha; subst ha; exact h, fun w hw => by simp [Term.idents] at hw⟩

theorem atomShapes_comp_iff {f g : Term Letter (Piece P)} :
    AtomShapes Cat ws (.comp f g) ↔ AtomShapes Cat ws f ∧ AtomShapes Cat ws g := by
  simp only [atomShapes_iff, Term.parts, Term.idents, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun a ha => h1 a (Or.inl ha), fun w hw => h2 w (Or.inl hw)⟩,
      ⟨fun a ha => h1 a (Or.inr ha), fun w hw => h2 w (Or.inr hw)⟩⟩
  · rintro ⟨⟨f1, f2⟩, ⟨g1, g2⟩⟩
    exact ⟨fun a ha => ha.elim (f1 a) (g1 a), fun w hw => hw.elim (f2 w) (g2 w)⟩

theorem atomShapes_tensor_iff {f g : Term Letter (Piece P)} :
    AtomShapes Cat ws (.tensor f g) ↔ AtomShapes Cat ws f ∧ AtomShapes Cat ws g := by
  simp only [atomShapes_iff, Term.parts, Term.idents, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun a ha => h1 a (Or.inl ha), fun w hw => h2 w (Or.inl hw)⟩,
      ⟨fun a ha => h1 a (Or.inr ha), fun w hw => h2 w (Or.inr hw)⟩⟩
  · rintro ⟨⟨f1, f2⟩, ⟨g1, g2⟩⟩
    exact ⟨fun a ha => ha.elim (f1 a) (g1 a), fun w hw => hw.elim (f2 w) (g2 w)⟩

/-! ## The cups -/

theorem blocksOf_cupPorts : ∀ ps : List (ℕ × Bool), BlocksOf (fun _ => False) (Cat.cupPorts ws ps)
  | [] => .identity _
  | [_] => .cup _
  | _ :: _ :: ps => .comp (.cup _) (.tensor (.identity _) (.tensor (blocksOf_cupPorts (_ :: ps)) (.identity _)))

/-- **The cup of a string is no local tensor**, an expression of identities and cups. -/
theorem pieceShape_cup {X : Word} (hX : Cat.Listed X) : PieceShape Cat ws ((plusKinds Cat ws).cup X) :=
  ⟨fun h => by simp [plusKinds] at h, fun _ => blocksOf_cupPorts Cat ws _, Cat.listed_nil,
    Cat.listed_append.mpr ⟨hX, fun a ha => by
      simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact Cat.letters_dual b (hX b hb)⟩⟩

/-! ## The facts of the parts of nodes -/

theorem nodeFacts_none : NodeFacts Cat ws (⟨none, none, none⟩ : NodeParts P) := by
  unfold NodeFacts NodeBlocks NodeShapes
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h

end SymPlGH.Paper.Section14Composite
