module

public import SymPlGH.Even.Direct.LiveMap
public import SymPlGH.Even.Direct.LabelStarts
public import SymPlGH.Even.Direct.MoveCreated
public import SymPlGH.Even.Direct.Regions
public import SymPlGH.Even.Direct.GatherShape

/-!
# The labels of the owner recipes and the components of the labels

Lemma 14.34 (the strands are the maximal paths of one letter through the
continuations, the gates, host passages, travelling arguments of transports, genuine cups and caps and junctions; no
event copies a strand) and Lemma 14.34 (every owner recipe is typed by its segments, from the
empty word to its ports).

Two statements about a replay state that do not read the decorated replay:

* `OwnerLabels`: every owner recipe is typed by the labels of the letters of its ports (`OwnerTyped`,
  `LabelTypedOcc`): one labelled segment per letter of every word occurrence, equal along the identities, the genuine
  cups and caps and the continued segments of the tables (`tsrc`), the target the labels of the ports (`portLabels`),
  the source empty. A strand of a recipe that meets no port carries no label. The labels are given per occurrence: two
  occurrences of one word in a recipe may carry different strands. A labelling of the addresses (`LabelTyped`) gives a
  labelling of the occurrences (`labelTypedOcc_addr`, `ownerTyped_of_addr`).
* `LabelComponents`: the old letters of one label form one passage component of the drawing (`Passes`: two old
  letters joined by a strand of an owner recipe between two of its ports, `Expr.Conn`, or by a strip or a host passage
  between its two `Y` ribbons), and the old letters at which nodes start strands carry distinct labels
  (`nodeStartPlaces`).

The moves of the replay keep both (Lemma 14.23: every event of the record moves labelled letters; no event copies a
strand). The propositions of the last section state this for a move written as a new drawing and new events
(`MacroState.afterMove`): the labels of the ports of the ribbons that its events do not write, or that a whole-word
continuation or turn writes (`PortLabelsKeptStmt`, `PortLabelsContinuationStmt`, `PortLabelsTurnStmt`), the owner labels
(`OwnerLabelsAfterMoveStmt`), and the label components when the labelled letters of the new drawing come from letters
of the drawing with their labels, the letters whose origins are joined are joined (`MoveOrigin`, `OriginsInDrawing`,
`OriginJoins`) and the node starts carry distinct labels (`NewNodeStarts`, `LabelComponentsAfterMoveStmt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Labelled segments -/

/-- **A labelled segment**: the label of its strand (none for a strand of a recipe meeting no port), the orientation of
its letter (`true`: read forward) and its direction (`true`: leaving the node). -/
abbrev LabelSeg := Option StrandStart × Bool × Bool

/-- The segment of the genuine dual: the other orientation and the other direction. -/
def LabelSeg.dual (x : LabelSeg) : LabelSeg := (x.1, !x.2.1, !x.2.2)

/-- The labelled segments of the genuine dual of a word: reversed, each dual. -/
def dualLabels (l : List LabelSeg) : List LabelSeg := (l.map LabelSeg.dual).reverse

/-- **The labelled segments of a port** (for Lemma 14.13): the letters of its ribbon in the replay
of the record from the
starts, each with its label; a letter of even turn parity is read forward and leaves the node at the `false` end; at the
`true` end the genuine dual. -/
def portLabels (p : MacroState) (q : ℕ × Bool) : List LabelSeg :=
  if q.2 then
    dualLabels ((replayRecord (startsLabelled p.strands) p.wiring q.1).map fun t => (some t.2, !t.1.2, !t.1.2))
  else (replayRecord (startsLabelled p.strands) p.wiring q.1).map fun t => (some t.2, !t.1.2, !t.1.2)

/-! ## Recipes typed by labels -/

namespace Expr

variable (lab : ℕ → List LabelSeg)

/-- The labelled segments of the source of a recipe. -/
def lblSrc : SymPlGH.Record.Direct.Expr → List LabelSeg
  | .coupon _ s _ => lab s
  | .identity w => lab w
  | .cup _ => []
  | .cap w => dualLabels (lab w) ++ lab w
  | .comp f _ => lblSrc f
  | .tensor f g => lblSrc f ++ lblSrc g

/-- The labelled segments of the target of a recipe. -/
def lblTgt : SymPlGH.Record.Direct.Expr → List LabelSeg
  | .coupon _ _ t => lab t
  | .identity w => lab w
  | .cup w => lab w ++ dualLabels (lab w)
  | .cap _ => []
  | .comp _ g => lblTgt g
  | .tensor f g => lblTgt f ++ lblTgt g

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A recipe typed by labels** (for Lemma 9.14): one labelled segment per letter of every word; at a table of
list `1` every continued output segment carries the label of its source, an input segment or, across a bend, the dual of
an output segment (`tsrc l n m j`: the source of the output `j` with `n` input and `m` output segments); at a
composite the target of the first arm is the source of the second. An occurrence joins no strand. -/
def LabelTyped : SymPlGH.Record.Direct.Expr → Prop
  | .coupon l s t => (lab s).length = (ws.word s).length ∧ (lab t).length = (ws.word t).length ∧
      (listOne l = true → ∀ j < (lab t).length, ∀ i, tsrc l (lab s).length (lab t).length j = some i →
        (lab t)[j]? = if i < (lab s).length then (lab s)[i]? else ((lab t)[i - (lab s).length]?).map LabelSeg.dual)
  | .identity w => (lab w).length = (ws.word w).length
  | .cup w => (lab w).length = (ws.word w).length
  | .cap w => (lab w).length = (ws.word w).length
  | .comp f g => LabelTyped f ∧ LabelTyped g ∧ lblTgt lab f = lblSrc lab g
  | .tensor f g => LabelTyped f ∧ LabelTyped g

/-- The number of letters of the source of a recipe. -/
def srcLen : SymPlGH.Record.Direct.Expr → ℕ
  | .coupon _ s _ => (ws.word s).length
  | .identity w => (ws.word w).length
  | .cup _ => 0
  | .cap w => 2 * (ws.word w).length
  | .comp f _ => srcLen f
  | .tensor f g => srcLen f + srcLen g

/-- The number of letters of the target of a recipe. -/
def tgtLen : SymPlGH.Record.Direct.Expr → ℕ
  | .coupon _ _ t => (ws.word t).length
  | .identity w => (ws.word w).length
  | .cup w => 2 * (ws.word w).length
  | .cap _ => 0
  | .comp _ g => tgtLen g
  | .tensor f g => tgtLen f + tgtLen g

/-- A place of the source (`false`) or the target (`true`) of the second arm of a tensor product, among the places of
the product. -/
def shiftPlace (ns nt : ℕ) (c : Bool × ℕ) : Bool × ℕ := (c.1, c.2 + if c.1 then nt else ns)

/-- The places of a composite with its middle word: the source of the first arm (`0`), the middle (`1`), the target of
the second arm (`2`). -/
def compOuter (a : Bool × ℕ) : ℕ × ℕ := (if a.1 then 2 else 0, a.2)

/-- A place of the first arm of a composite. -/
def compFirst (a : Bool × ℕ) : ℕ × ℕ := (if a.1 then 1 else 0, a.2)

/-- A place of the second arm of a composite. -/
def compSecond (a : Bool × ℕ) : ℕ × ℕ := (if a.1 then 2 else 1, a.2)

/-- The output `j` of a table with `n` input and `m` output segments continues the place `b`: an input, or an output
across a bend. -/
def TableJoin (l n m : ℕ) (a b : Bool × ℕ) : Prop :=
  a.1 = true ∧ a.2 < m ∧ ∃ i, i < n + m ∧ tsrc l n m a.2 = some i ∧ b = if i < n then (false, i) else (true, i - n)

/-- **The strands of a recipe** (for Theorem 11.1): two places of its source `(false, i)` or its
target `(true, j)` on one
strand, through the identities, the genuine cups and caps and the continued segments of the tables of list `1`; an
occurrence joins none; a composite joins through its middle word. -/
def Conn : SymPlGH.Record.Direct.Expr → Bool × ℕ → Bool × ℕ → Prop
  | .coupon l s t, a, b => listOne l = true ∧
      (TableJoin tsrc l (ws.word s).length (ws.word t).length a b ∨
        TableJoin tsrc l (ws.word s).length (ws.word t).length b a)
  | .identity w, a, b => a.2 = b.2 ∧ a.2 < (ws.word w).length
  | .cup w, a, b => a.1 = true ∧ b.1 = true ∧ a.2 + b.2 + 1 = 2 * (ws.word w).length
  | .cap w, a, b => a.1 = false ∧ b.1 = false ∧ a.2 + b.2 + 1 = 2 * (ws.word w).length
  | .comp f g, a, b => Relation.EqvGen (fun x y => (∃ c d, Conn f c d ∧ x = compFirst c ∧ y = compFirst d) ∨
      (∃ c d, Conn g c d ∧ x = compSecond c ∧ y = compSecond d)) (compOuter a) (compOuter b)
  | .tensor f g, a, b => Conn f a b ∨
      ∃ c d, Conn g c d ∧ a = shiftPlace (srcLen ws f) (tgtLen ws f) c ∧ b = shiftPlace (srcLen ws f) (tgtLen ws f) d

/-! ### Labels per occurrence -/

/-- **The address of a word occurrence of a recipe**, at its path: the source (`false`) or the target (`true`) of a
coupon, the word of an identity, a cup or a cap, and a path in the first (`false`) or the second (`true`) arm of a
composite or a tensor product. -/
def addrAt : SymPlGH.Record.Direct.Expr → List Bool → ℕ
  | .coupon _ s t, b :: _ => if b then t else s
  | .coupon _ s _, [] => s
  | .identity w, _ => w
  | .cup w, _ => w
  | .cap w, _ => w
  | .comp f _, false :: π => addrAt f π
  | .comp _ g, true :: π => addrAt g π
  | .comp _ _, [] => 0
  | .tensor f _, false :: π => addrAt f π
  | .tensor _ g, true :: π => addrAt g π
  | .tensor _ _, [] => 0

/-- The labelled segments of the source of a recipe labelled at its word occurrences (`lab π`: the occurrence at the
path `π`). -/
def lblSrcOcc : (List Bool → List LabelSeg) → SymPlGH.Record.Direct.Expr → List LabelSeg
  | lab, .coupon _ _ _ => lab [false]
  | lab, .identity _ => lab []
  | _, .cup _ => []
  | lab, .cap _ => dualLabels (lab []) ++ lab []
  | lab, .comp f _ => lblSrcOcc (fun π => lab (false :: π)) f
  | lab, .tensor f g => lblSrcOcc (fun π => lab (false :: π)) f ++ lblSrcOcc (fun π => lab (true :: π)) g

/-- The labelled segments of the target of a recipe labelled at its word occurrences. -/
def lblTgtOcc : (List Bool → List LabelSeg) → SymPlGH.Record.Direct.Expr → List LabelSeg
  | lab, .coupon _ _ _ => lab [true]
  | lab, .identity _ => lab []
  | lab, .cup _ => lab [] ++ dualLabels (lab [])
  | _, .cap _ => []
  | lab, .comp _ g => lblTgtOcc (fun π => lab (true :: π)) g
  | lab, .tensor f g => lblTgtOcc (fun π => lab (false :: π)) f ++ lblTgtOcc (fun π => lab (true :: π)) g

/-- **A recipe typed by labels at its word occurrences** (for Lemma 14.13): `LabelTyped` with one labelling per
occurrence, so that two occurrences of one word may carry different strands. -/
def LabelTypedOcc : (List Bool → List LabelSeg) → WordProgram → (ℕ → Bool) → (ℕ → ℕ → ℕ → ℕ → Option ℕ) →
    SymPlGH.Record.Direct.Expr → Prop
  | lab, ws, listOne, tsrc, .coupon l s t => (lab [false]).length = (ws.word s).length ∧
      (lab [true]).length = (ws.word t).length ∧
      (listOne l = true → ∀ j < (lab [true]).length, ∀ i, tsrc l (lab [false]).length (lab [true]).length j = some i →
        (lab [true])[j]? = if i < (lab [false]).length then (lab [false])[i]? else
          ((lab [true])[i - (lab [false]).length]?).map LabelSeg.dual)
  | lab, ws, _, _, .identity w => (lab []).length = (ws.word w).length
  | lab, ws, _, _, .cup w => (lab []).length = (ws.word w).length
  | lab, ws, _, _, .cap w => (lab []).length = (ws.word w).length
  | lab, ws, listOne, tsrc, .comp f g => LabelTypedOcc (fun π => lab (false :: π)) ws listOne tsrc f ∧
      LabelTypedOcc (fun π => lab (true :: π)) ws listOne tsrc g ∧
      lblTgtOcc (fun π => lab (false :: π)) f = lblSrcOcc (fun π => lab (true :: π)) g
  | lab, ws, listOne, tsrc, .tensor f g => LabelTypedOcc (fun π => lab (false :: π)) ws listOne tsrc f ∧
      LabelTypedOcc (fun π => lab (true :: π)) ws listOne tsrc g

/-- A labelling of the addresses labels the source of every occurrence by its address. -/
theorem lblSrcOcc_addr : ∀ r : SymPlGH.Record.Direct.Expr, r.lblSrcOcc (fun π => lab (r.addrAt π)) = r.lblSrc lab
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f _ => lblSrcOcc_addr f
  | .tensor f g => by
      simp only [lblSrcOcc, lblSrc]
      rw [← lblSrcOcc_addr f, ← lblSrcOcc_addr g]
      rfl

/-- A labelling of the addresses labels the target of every occurrence by its address. -/
theorem lblTgtOcc_addr : ∀ r : SymPlGH.Record.Direct.Expr, r.lblTgtOcc (fun π => lab (r.addrAt π)) = r.lblTgt lab
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp _ g => lblTgtOcc_addr g
  | .tensor f g => by
      simp only [lblTgtOcc, lblTgt]
      rw [← lblTgtOcc_addr f, ← lblTgtOcc_addr g]
      rfl

/-- **A typing by labels of the addresses is a typing at the occurrences**, every occurrence labelled by its
address. -/
theorem labelTypedOcc_addr : ∀ r : SymPlGH.Record.Direct.Expr,
    r.LabelTypedOcc (fun π => lab (r.addrAt π)) ws listOne tsrc ↔ r.LabelTyped lab ws listOne tsrc
  | .coupon _ _ _ => Iff.rfl
  | .identity _ => Iff.rfl
  | .cup _ => Iff.rfl
  | .cap _ => Iff.rfl
  | .comp f g => by
      simp only [LabelTypedOcc, LabelTyped]
      rw [← labelTypedOcc_addr f, ← labelTypedOcc_addr g, ← lblTgtOcc_addr lab f, ← lblSrcOcc_addr lab g]
      rfl
  | .tensor f g => by
      simp only [LabelTypedOcc, LabelTyped]
      rw [← labelTypedOcc_addr f, ← labelTypedOcc_addr g]
      rfl

end Expr

/-- **A recipe typed by the labels `P` of its ports** (for Lemma 14.13): a labelling of its word occurrences, typed
(`LabelTypedOcc`), with an empty source and target `P`. -/
def OwnerTyped (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (recipe : SymPlGH.Record.Direct.Expr) (P : List LabelSeg) : Prop :=
  ∃ lab : List Bool → List LabelSeg, recipe.LabelTypedOcc lab ws listOne tsrc ∧ recipe.lblSrcOcc lab = [] ∧
    recipe.lblTgtOcc lab = P

/-- **A typing by labels of the addresses types the recipe.** -/
theorem ownerTyped_of_addr {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {recipe : SymPlGH.Record.Direct.Expr} {P : List LabelSeg} {lab : ℕ → List LabelSeg}
    (hT : recipe.LabelTyped lab ws listOne tsrc) (hs : recipe.lblSrc lab = []) (ht : recipe.lblTgt lab = P) :
    OwnerTyped ws listOne tsrc recipe P :=
  ⟨fun π => lab (recipe.addrAt π), (Expr.labelTypedOcc_addr lab ws listOne tsrc recipe).mpr hT,
    (Expr.lblSrcOcc_addr lab recipe).trans hs, (Expr.lblTgtOcc_addr lab recipe).trans ht⟩

section Invariants

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The owner recipes are typed by the labels of their ports** (Lemma 14.34: every owner recipe is typed by its
segments, from the empty word to its ports): each owner recipe has a labelling of its word occurrences by labelled
segments, typed, with an empty source and the labels of the ports as target (`OwnerTyped`). -/
def OwnerLabels (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → OwnerTyped p.1.1 listOne tsrc recipe (v.2.flatMap (portLabels p))

/-- The places of the letters of a port in the drawing, in the order the node reads them. -/
def portPlaces (p : MacroState) (q : ℕ × Bool) : List (ℕ × ℕ) :=
  if q.2 then ((List.range (macroWord p.1 q.1).length).map fun j => (q.1, j)).reverse
  else (List.range (macroWord p.1 q.1).length).map fun j => (q.1, j)

/-- **The passages through a node** (Lemma 14.34: the strands run through the gates, the host passages, the genuine cups
and caps and the owners): two letters at two ports of an owner joined by a strand of its recipe, or the two `Y` letters
of one place of a strip or a host passage. -/
def PassesAt (p : MacroState) (v : MacroVertex) (x y : ℕ × ℕ) : Prop :=
  (∃ recipe, v.1 = .inr recipe ∧ ∃ j j', (v.2.flatMap (portPlaces p))[j]? = some x ∧
      (v.2.flatMap (portPlaces p))[j']? = some y ∧ recipe.Conn p.1.1 listOne tsrc (true, j) (true, j')) ∨
  ∃ yIn yOut k, ((∃ s legIn legOut, v = stripNode (T.strip s) legIn yIn yOut legOut) ∨
      ∃ g : HostPassage, g.yIn = yIn ∧ g.yOut = yOut ∧ v = hostPassNode T.hostPass g) ∧
    x = (yIn, k) ∧ y = (yOut, k) ∧ k < (macroWord p.1 yIn).length

/-- A letter of the drawing is old. -/
def OldPlace (p : MacroState) (x : ℕ × ℕ) : Prop :=
  ∃ a, (macroWord p.1 x.1)[x.2]? = some a ∧ a.1 ∈ T.oldLetters

/-- **The passages of old letters** (Lemma 14.34: a strand carries one letter): two old letters of the drawing joined
through one of its nodes. -/
def Passes (p : MacroState) (x y : ℕ × ℕ) : Prop :=
  OldPlace T p x ∧ OldPlace T p y ∧ ∃ v ∈ p.1.2.2, PassesAt T listOne tsrc p v x y

open Classical in
/-- **The places at which nodes start strands** (Lemma 14.34: a strand ends at a leg of a bounded coupon that is not a
continuation): the leaving letters of a coupon node that is no strip and no host passage, and the leaving letters of an
owner whose strand meets no other port of its recipe. -/
def nodeStartPlaces (p : MacroState) : List (ℕ × ℕ) :=
  p.1.2.2.flatMap fun v => match v.1 with
    | .inl l =>
        if l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true then [] else
          v.2.flatMap fun q => ((portPlaces p q).zip (portLabels p q)).filterMap fun z =>
            if z.2.2.2 then some z.1 else none
    | .inr recipe =>
        ((List.range (v.2.flatMap (portPlaces p)).length).filter fun j =>
          ((v.2.flatMap (portLabels p))[j]?.map fun z => z.2.2) = some true ∧
            ∀ j' < (v.2.flatMap (portPlaces p)).length, j' ≠ j →
              ¬ recipe.Conn p.1.1 listOne tsrc (true, j) (true, j')).filterMap fun j =>
          (v.2.flatMap (portPlaces p))[j]?

open Classical in
/-- **The labels are passage components** (Lemma 14.34: every strand has one start, no event copies a strand):
two old letters of the drawing with one label are joined by passages, and the old letters at which nodes start strands
carry distinct labels. -/
def LabelComponents (p : MacroState) : Prop :=
  (∀ x ∈ drawingPositions p.1, ∀ y ∈ drawingPositions p.1, OldPlace T p x → OldPlace T p y → ∀ l,
      positionLabel p x = some l → positionLabel p y = some l → Relation.EqvGen (Passes T listOne tsrc p) x y) ∧
    ∀ x ∈ nodeStartPlaces T listOne tsrc p, ∀ y ∈ nodeStartPlaces T listOne tsrc p, OldPlace T p x → OldPlace T p y →
      positionLabel p x = positionLabel p y → x = y

end Invariants

/-! ## Moves -/

section Statements

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A move keeps the labels of the ports of the ribbons that its events do not write** (Section 14). -/
def PortLabelsKeptStmt : Prop :=
  ∀ (s : MacroState) (d' : Macro) (E : List WiringEvent) (q : ℕ × Bool),
    (∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ q.1) → portLabels (s.afterMove d' E) q = portLabels s q

/-- **A continuation of a whole word onto a fresh ribbon carries its labels** (Lemma 14.23: a continuation writes the
letters of its input on its output, in order), when no later event writes the output. -/
def PortLabelsContinuationStmt : Prop :=
  ∀ (s : MacroState) (d' : Macro) (E₁ E₂ : List WiringEvent) (e e' : ℕ) (b : Bool),
    (replayRecord (startsLabelled s.strands) (s.wiring ++ E₁) e').length = 0 →
    (∀ ev ∈ E₂, ∀ iv ∈ ev.outputs, iv.1 ≠ e') →
    portLabels (s.afterMove d' (E₁ ++ (WiringEvent.continuation,
        [(e, 0, (replayRecord (startsLabelled s.strands) (s.wiring ++ E₁) e).length),
          (e', 0, (replayRecord (startsLabelled s.strands) (s.wiring ++ E₁) e).length)]) :: E₂)) (e', b) =
      portLabels (s.afterMove d' E₁) (e, b)

/-- **The origin of a letter after a move** (Lemma 14.23: an event writes the `i`-th letter of its inputs on the `i`-th
letter of its outputs): the letter of the state that the steps of the events carry to it, the letter itself on a ribbon
that no event writes. -/
def MoveOrigin (E : List WiringEvent) (x z : ℕ × ℕ) : Prop :=
  ((∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ x.1) ∧ z = x) ∨
    (Relation.TransGen (StrandStep E) z x ∧ ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ z.1)

open Classical in
/-- **The events write every letter once**, the continuations of an interval onto itself apart (Lemma 14.23: the letter
positions of the record carry one content each). -/
def WritesOnce (E : List WiringEvent) : Prop :=
  ((E.filter fun ev => decide ¬ ev.IsIdentity).flatMap WiringEvent.outPositions).Nodup

/-- **The labelled old letters of a new state come from old letters of the state**: each has an origin that is an old
letter of the drawing of the state, with its label. -/
def OriginsInDrawing (s s' : MacroState) (E : List WiringEvent) : Prop :=
  ∀ x ∈ drawingPositions s'.1, OldPlace T s' x → positionLabel s' x ≠ none →
    ∃ z, MoveOrigin E x z ∧ z ∈ drawingPositions s.1 ∧ OldPlace T s z ∧ positionLabel s' x = positionLabel s z

/-- **A move joins the letters whose origins are joined** (Lemma 14.34: the strands continue through the nodes the move
writes): two old letters of the new drawing whose origins are joined by passages of the state are joined by passages of
the new state. -/
def OriginJoins (s s' : MacroState) (E : List WiringEvent) : Prop :=
  ∀ x ∈ drawingPositions s'.1, ∀ y ∈ drawingPositions s'.1, OldPlace T s' x → OldPlace T s' y →
    ∀ zx zy, MoveOrigin E x zx → MoveOrigin E y zy → Relation.EqvGen (Passes T listOne tsrc s) zx zy →
      Relation.EqvGen (Passes T listOne tsrc s') x y

open Classical in
/-- The old letters at which the nodes of a state start strands. -/
def oldStarts (p : MacroState) : List (ℕ × ℕ) :=
  (nodeStartPlaces T listOne tsrc p).filter fun x => decide (OldPlace T p x)

/-- **The node starts of a move** (Lemma 14.34: a strand has one start): every node start of the new state continues a
node start of the state with its label (distinct starts continuing distinct ones), or carries a label of no other node
start of the new state. -/
def NewNodeStarts (s s' : MacroState) : Prop :=
  ∃ f : ℕ × ℕ → Option (ℕ × ℕ),
    (∀ x ∈ oldStarts T listOne tsrc s', ∀ y, f x = some y →
      y ∈ oldStarts T listOne tsrc s ∧ positionLabel s' x = positionLabel s y) ∧
    (∀ x ∈ oldStarts T listOne tsrc s', ∀ x' ∈ oldStarts T listOne tsrc s', ∀ y,
      f x = some y → f x' = some y → x = x') ∧
    ∀ x ∈ oldStarts T listOne tsrc s', f x = none →
      ∀ x' ∈ oldStarts T listOne tsrc s', x' ≠ x → positionLabel s' x' ≠ positionLabel s' x

/-- **The letters of a region of a new drawing**: the old letters of the drawing on its fresh ribbons and on the
ribbons with a port at one of its nodes. -/
def RegionLetter (s' : MacroState) (R' : List MacroVertex) (fresh : List (ℕ × ℕ)) (x : ℕ × ℕ) : Prop :=
  x ∈ drawingPositions s'.1 ∧ OldPlace T s' x ∧ (x.1 ∈ fresh.map Prod.fst ∨ ∃ v ∈ R', ∃ q ∈ v.2, q.1 = x.1)

/-- **The new region joins what the old region joined** (for Lemma 14.13): two letters of the new
region whose origins are
joined by passages of old letters through the nodes of the old region are joined by passages of old letters through the
nodes of the new region. -/
def LocalJoins (s s' : MacroState) (E : List WiringEvent) (R R' : List MacroVertex) (fresh : List (ℕ × ℕ)) : Prop :=
  ∀ x y, RegionLetter T s' R' fresh x → RegionLetter T s' R' fresh y → ∀ zx zy, MoveOrigin E x zx →
    MoveOrigin E y zy →
    Relation.EqvGen (fun a b => OldPlace T s a ∧ OldPlace T s b ∧ ∃ v ∈ R, PassesAt T listOne tsrc s v a b) zx zy →
    Relation.EqvGen (fun a b => OldPlace T s' a ∧ OldPlace T s' b ∧ ∃ v ∈ R', PassesAt T listOne tsrc s' v a b) x y

/-- **A move keeps the label components** (Section 14): when the labelled old letters of the new drawing come from
old letters of the drawing with their labels, the letters whose origins are joined are joined, and the node starts
carry distinct labels. -/
def LabelComponentsAfterMoveStmt : Prop :=
  ∀ (s s' : MacroState) (E : List WiringEvent), LabelComponents T listOne tsrc s →
    OriginsInDrawing T s s' E → OriginJoins T listOne tsrc s s' E → NewNodeStarts T listOne tsrc s s' →
    LabelComponents T listOne tsrc s'

end Statements

end SymPlGH.Record.Direct
