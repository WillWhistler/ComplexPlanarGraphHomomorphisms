module

public import SymPlGH.Paper.Section14PlusTextDiscKeysCount

/-!
# The variables of the expansion and of the disc of its root read the legs of their keys (Lemma 14.36)

The **variable leaves** of a compressed expression (`plusVarLeaves`) are its local tensors, its readers, and one
selection of one letter for every letter of a selection, in the order of the coordinates of the variables
(`CExpr.expandVars`). A variable leaf is **keyed** by a key (`KeyLeaf`) when it comes from it: a leaf keyed by the leg
`o` of the local tensor `j` of the node `i` is a variable leaf of the piece on that leg at the letter of the leg; a leaf
keyed by a local tensor is a local tensor; a leaf keyed by a transport is a reader of a letter of a wire. A compressed
expression is keyed by a list of keys (`Keyed`) when its variable leaves are as many as the keys and each is keyed by
its key.

* `TextLeavesKeyed`: the expansion of a record is keyed by its keys (`Record.textKeys`), where the maps of rotated forms
  are (`RotTextLeavesOK`);
* `DiscLeavesKeyed`: the term of the disc of the node `root` is keyed by its keys (`Record.discKeys`), where the maps of
  rotated forms are (`RotDiscLeavesOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

/-- **The variable leaves of a compressed expression**, in the order of the coordinates of its variables. -/
def plusVarLeaves {n : ℕ} {S : CouponSignature n} : CExpr S → List (CExpr S)
  | .occ k => [.occ k]
  | .read a => [.read a]
  | .select ls => ls.map fun a => .select [a]
  | .table _ _ _ => []
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .comp f g => plusVarLeaves f ++ plusVarLeaves g
  | .tensor f g => plusVarLeaves f ++ plusVarLeaves g

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A variable leaf keyed by a key**: at the leg `o` of the local tensor `j` of the node `i`, a variable leaf of the
piece on the leg at its letter (the letter `o` of the source and target of the local tensor, `Record.legWords`); at a
local tensor, a local tensor; at a transport, a reader of a letter of a wire; at a leg of a local tensor of a map of a
rotated form, a variable leaf of the piece on the leg at a letter of a wire; at a local tensor of a map of a rotated
form, a local tensor. -/
def KeyLeaf : PlusVarKey → CExpr P.R.signature → Prop
  | .leg i j o _, x => ∃ (u v : Word) (a : Letter), Record.legWords Cat K r i j = some (u, v) ∧ (u ++ v)[o]? = some a ∧
      x ∈ plusVarLeaves (leg i j o a)
  | .occ _ _, x => ∃ k, x = .occ k
  | .trans _ _ _, x => ∃ b, x = .read (P.X.letterOf b) ∧ ∃ a', b ∈ Cat.wl a'
  | .transport _, x => ∃ b, x = .read (P.X.letterOf b) ∧ ∃ a', b ∈ Cat.wl a'
  | .rot i j (some (o, _)), x => ∃ a, x ∈ plusVarLeaves (leg i j o a) ∧ ∃ b, a ∈ Cat.wl b
  | .rot _ _ none, x => ∃ k, x = .occ k

/-- **A compressed expression keyed by a list of keys**: as many variable leaves as keys, each keyed by its key. -/
def Keyed (c : CExpr P.R.signature) (ks : List PlusVarKey) : Prop :=
  (plusVarLeaves c).length = ks.length ∧
    ∀ (m : ℕ) (key : PlusVarKey) (x : CExpr P.R.signature), ks[m]? = some key → (plusVarLeaves c)[m]? = some x →
      KeyLeaf Cat K r leg key x

/-! ## The expansion -/

/-- **The maps of rotated forms in the expansion are keyed by `rotT`**: at every map of a rotated form, whenever the
expansions of the earlier nodes are keyed by their keys, its expansion is keyed by `rotT`. -/
def RotTextLeavesOK (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) : Prop :=
  ∀ (env : ℕ → Option (CExpr P.R.signature)) (envK : ℕ → List PlusVarKey),
    (∀ j x, env j = some x → Keyed Cat K r leg x (envK j)) →
      ∀ i tR tL j k x, r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
        Cat.nodePlus r.program leg K (r.exprLegs K) env i (.rotMap tR tL j k) = some x →
        Keyed Cat K r leg x (rotT i tR tL j k envK)

/-- **The expansion of a record is keyed by its keys** (at a record whose root node has an expansion), with the legs
`Record.runStarts`. -/
def TextLeavesKeyed (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) : Prop :=
  RotTextLeavesOK Cat K r (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) rotT →
    ∀ x, (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some x →
      Keyed Cat K r (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) x
        (Record.textKeys Cat K rotT r)

/-! ## The disc of the root -/

/-- **The maps of rotated forms in the family of discs are keyed by `rotD`**: at every map of a rotated form, whenever
the term of the disc of the map of the form is keyed by a list of keys, the term of the disc of the map of the rotated
form is keyed by `rotD` of it. -/
def RotDiscLeavesOK (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) : Prop :=
  ∀ (i tR tL j k : ℕ) (Δj Δ : Disc Letter (Section14Composite.Piece P)) (ksJ : List PlusVarKey),
    r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
    Keyed Cat K r leg (flatten Cat r.program (Δj.term (plusKinds Cat r.program))) ksJ →
      rotMapDisc Cat r.program leg K (r.exprLegs K) (some Δj) i tR tL j k = some Δ →
        Keyed Cat K r leg (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (rotD i tR tL j k ksJ)

/-- **The term of the disc of the node `root` is keyed by its keys**, with the legs of the discs. -/
def DiscLeavesKeyed (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (root : ℕ) : Prop :=
  RotDiscLeavesOK Cat K r (Record.discLeg Cat K r) rotD →
    ∀ Δ, Record.discAt Cat (Record.discLeg Cat K r) K r root = some Δ →
      Keyed Cat K r (Record.discLeg Cat K r) (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))
        (Record.discKeys Cat K rotD r root)

end SymPlGH.Paper.Section14Record
