module

public import SymPlGH.Paper.Section14RecordContentGStateInit

/-!
# The invariants of the expressions of the run from those through the contents (proof of Lemma 14.23, `Boxes`)

A record that keeps the invariants of the expressions and forms through the contents (`Record.GState`), for the bank
wires and the generated maps of the kit, keeps the invariants of the run on its program and its expressions
(`Record.ExprInv`, `Record.GState.exprInv`), and its forms are sound (`Record.GState.formsSound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The invariants of the run on the program and the expressions of a record**: the fields of `RunInv` that do not
speak of the trees, the stretches, the darts of the faces or the readings, with the letters of the program. -/
structure Record.ExprInv (K : RecordKit) (letters : List ℕ) (r : Record) : Prop where
  backward : Backward r.program
  typed : r.WellTyped K
  exprsBelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  exprLinear : r.ExprsLinear
  exprBackward : r.ExprsBackward
  contentsFree : r.ContentsFree
  wordsNonempty : ∀ p < r.program.length, r.program.word p ≠ []
  formItems : ∀ fm ∈ r.forms, ∃ src tgt, r.exprLegs K fm.node = some ([], tgt) ∧
    r.exprLegs K fm.map = some (src, tgt)
  mapsFree : ∀ fm ∈ r.forms, fm.map ∉ r.exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ r.exprs.flatMap ENode.mapRefs → ∃ b, r.exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ r.faces, fm.map ≠ f.2.2
  formsNodup : (r.forms.map BVForm.node).Nodup ∧ (r.forms.map BVForm.map).Nodup
  formsInBanks : ∀ fm ∈ r.forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
    ∀ N, fm.left = some N → K.bank false (K.wire N)
  formsGen : ∀ fm ∈ r.forms,
    K.gen (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f
  exprTyped : r.ExprTyped K
  fixedArity : ∀ e ∈ r.exprs, match e with
    | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | _ => True
  belowSep : r.BelowSep
  onWords : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)

namespace Record.GState

variable {r : Record}

/-- **The forms of a record keeping the invariants through the contents are sound.** -/
theorem formsSound {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (hg : r.GState K Kt letters bank Gen) :
    r.FormsSound K Kt :=
  ⟨fun fm hfm => hg.sound fm hfm, hg.hasForm⟩

/-- **A record keeping the invariants through the contents keeps the invariants of the run on its program and its
expressions**, for the bank wires and the generated maps of the kit. -/
theorem exprInv (hg : r.GState K Kt letters (kbank K) (kgen K)) : r.ExprInv K letters where
  backward := hg.old.backward
  typed := hg.old.typed
  exprsBelow := hg.old.below
  exprLinear := hg.linear
  exprBackward := hg.exprBackward
  contentsFree := hg.contentsFree
  wordsNonempty := hg.ne
  formItems := hg.formItems
  mapsFree := hg.mapsFree
  formsNodup := hg.formsNodup
  formsInBanks := fun fm hfm =>
    ⟨fun N hN => (hg.banks fm hfm).1 N (by rw [hN]; rfl), fun N hN => (hg.banks fm hfm).2 N (by rw [hN]; rfl)⟩
  formsGen := hg.gen
  exprTyped := hg.exprTyped
  fixedArity := hg.fixedArity
  belowSep := hg.belowSep
  onWords := hg.on

end Record.GState

end SymPlGH.Paper.Section14Record
