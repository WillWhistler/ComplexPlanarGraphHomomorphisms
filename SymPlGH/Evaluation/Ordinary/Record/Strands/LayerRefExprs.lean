module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledRefExpr
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterBends

/-!
# The expressions of the first layers and of the bent layers

Lemma 17.26 (the squared norm closes a prefix against its mirror), Lemma 17.24 (the evaluation of a
tree), Lemma 12.8. The
template layers of the compiled expression come from its operations: each layer is an operation (a reader or the
coupon of a role) with its references and the word before it (`layerOpsS`, `compiledOpsS`). Each operation is an
atom with references (`opAtom`, `compiledAtomsS`).

* **The first layers** (`prefixRefE`): the root followed by the first layers, an expression with references from
  the empty word to the word after them (`layersRefE`).
* **The bent layer** (`bentE`) over the atoms with references and the cups of the letters: the nested cups of the
  input word of an operation (`cupsE`, from the empty word to the dual word followed by the word), then the
  operation on the second half.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

/-- **An expression over atoms as an expression over the atoms and further atoms.** -/
def PExpr.embedL {n : ℕ} {A B : Type} {inp out : A → List (Fin n)} {inp' out' : B → List (Fin n)} :
    ∀ {u v : List (Fin n)}, PExpr A inp out u v → PExpr (A ⊕ B) (Sum.elim inp inp') (Sum.elim out out') u v
  | _, _, .atom a => .atom (Sum.inl a)
  | _, _, .id w => .id w
  | _, _, .comp f g => .comp (PExpr.embedL f) (PExpr.embedL g)
  | _, _, .tensor f g => .tensor (PExpr.embedL f) (PExpr.embedL g)

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-! ## Operations and their atoms -/

/-- **The expression of an operation with references**: a role with the references `refs`, a reader reading
the tag `t`. -/
abbrev opRefE (op : LayerOp N W) (refs : TagRefs) (t : ℕ) :
    RefExpr (withReaders T.signature) (op.input.map ρ.letter) ((op.output ρ.words).map ρ.letter) :=
  decorate (fun _ => refs) (opExpr ρ op) 0 t

/-- **The atom of an operation**: the coupon of a role with its references, or the reader of a letter reading the
tag `t`. -/
def opAtom : LayerOp N W → TagRefs → ℕ → RefAtom (withReaders T.signature)
  | .read a, _, t => (Fin.natAdd T.signature.coupons (ρ.letter a), readerRefs t)
  | .role k, refs, _ => (Fin.castAdd T.letters (ρ.coupon k), refs)

/-- **The operations of a list of layers** from the word `w` with the references `rs` of its positions, the
readers counted from `t`: each with the word before its position, its references and its reader count. -/
def layerOpsS : List (Layer N W) → List (CompiledLetter N) → List TagRef → ℕ →
    List (List (CompiledLetter N) × LayerOp N W × TagRefs × ℕ)
  | [], _, _, _ => []
  | ⟨pos, .read a⟩ :: rest, w, rs, t =>
      (w.take pos, .read a, readerRefs t, t) :: layerOpsS rest w (rs.set pos (false, t)) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, t =>
      (w.take pos, .role k, cfg.refs k (inRefs pos k.input.length rs) t, t) ::
        layerOpsS rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
          (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length)) t

/-- **The operations of the compiled expression**: the root, then the operations of its layers. -/
def compiledOpsS (groups : List (Group N W)) : List (List (CompiledLetter N) × LayerOp N W × TagRefs × ℕ) :=
  ([], .role .root, cfg.root, 0) ::
    layerOpsS ρ cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)] 0

/-- **The atoms of the operations of the compiled expression.** -/
def compiledAtomsS (groups : List (Group N W)) : List (RefAtom (withReaders T.signature)) :=
  (compiledOpsS ρ cfg groups).map fun r => opAtom ρ r.2.1 r.2.2.1 r.2.2.2

variable {m R : ℕ} (s : Fin T.letters → ℕ) (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-! ## The expressions of the first layers -/

/-! ## The bent layers -/

/-- **The dual word**: the dual letters in reverse order. -/
def dualWordL (u : List (CompiledLetter N)) : List (CompiledLetter N) := (u.map CompiledLetter.dualL).reverse

/-- The atoms of the bent layers: the atoms with references and the cups of the letters. -/
abbrev BentAtom (T : TypedRecordTables L) (N : ℕ) : Type := RefAtom (withReaders T.signature) ⊕ CompiledLetter N

/-- The input words of the atoms of the bent layers: a cup has the empty input. -/
abbrev inpB : BentAtom T N → List (Fin T.letters) :=
  Sum.elim (fun a => (withReaders T.signature).input a.1) fun _ => []

/-- The output words of the atoms of the bent layers: the cup of `x` has the output `x* x`. -/
abbrev outB : BentAtom T N → List (Fin T.letters) :=
  Sum.elim (fun a => (withReaders T.signature).output a.1) fun x => [ρ.letter (CompiledLetter.dualL x), ρ.letter x]

/-- **The nested cups of a word**: from the empty word to the dual word followed by the word, the cup of the first
letter innermost. -/
def cupsE : ∀ u : List (CompiledLetter N), PExpr (BentAtom T N) inpB (outB ρ) [] ((dualWordL u ++ u).map ρ.letter)
  | [] => .id []
  | x :: u => .comp (cupsE u) (castP
      (u := (dualWordL u).map ρ.letter ++ (inpB (Sum.inr x) ++ u.map ρ.letter))
      (v := (dualWordL u).map ρ.letter ++ (outB ρ (Sum.inr x) ++ u.map ρ.letter))
      (by rw [List.map_append]; rfl)
      (by rw [show dualWordL (x :: u) = dualWordL u ++ [CompiledLetter.dualL x] by simp [dualWordL],
            List.append_assoc, List.map_append, List.map_append]; rfl)
      (.tensor (.id ((dualWordL u).map ρ.letter))
        (.tensor (.atom (inp := inpB) (out := outB ρ) (Sum.inr x)) (.id (u.map ρ.letter)))))

/-- **The bent layer of an operation**: the nested cups of its input word, then the operation on the second
half. -/
def bentE (op : LayerOp N W) (refs : TagRefs) (t : ℕ) :
    PExpr (BentAtom T N) inpB (outB ρ) [] ((dualWordL op.input ++ op.output ρ.words).map ρ.letter) :=
  .comp (cupsE ρ op.input) (castP (by simp) (by simp)
    (.tensor (.id ((dualWordL op.input).map ρ.letter)) (PExpr.embedL (opRefE ρ op refs t))))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
