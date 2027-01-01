module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessSteps

/-!
# The layers of the compiled expression on strands

Lemma 17.27 (labels propagated through the dual graph), Section 17 (the local arrays at the propagated
labels), Lemma 17.27.

The compiled expression is the root coupon followed by layers, each a reader or the coupon of a
role at a position of the current word of letters. On strands, a letter `a` occupies `s a` slots,
so a layer at the position `pos` of the word `w` acts on the slots after the strands of
`w.take pos` (`letterStrands`). A reader is the program of its letter on those strands, read at
its own tag. Label consistency (Lemma 17.27) is
carried by the label strands of the letters: readers project them onto their transitions and the
identity caps pair them. A role coupon is the program of its coupon, read at its configuration:
the tags of the readers of its incident wires. The configuration is computed from the last reader of every
position of the current word by one rule (`ConfigRule`): the references of a role from the
references of its input positions and the number of readers so far, and the references of its
output positions after it.

`compiledLayersS`: the template layers (slot position, number of input slots, entries), the
root first. `compiledTemplateS`: the layers shifted to their slots. When the layers run from
`[A]` to the empty word and the coupon and reader programs have the widths of their words at
every configuration, the layers read at any tuples are valid (`validLayers_compiledS`), their
layered program is the instantiated template (`layersProg_compiledS`), and the witness state
after all caps is the state of the template (`stateOf_witness_compiledS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)

/-- **The rule of configurations**: the references of the root, the references of a role from the
references of its input positions and the number of readers before it, and the references of its
output positions. -/
structure ConfigRule (N : ℕ) (W : Type) where
  root : TagRefs
  refs : CompiledRole N W → List TagRef → ℕ → TagRefs
  out : CompiledRole N W → List TagRef → ℕ → List TagRef

/-- The first three references of a list, padded with the first. -/
def takeRefs (l : List TagRef) : TagRefs :=
  (l.getD 0 (false, 0), l.getD 1 (l.getD 0 (false, 0)), l.getD 2 (l.getD 0 (false, 0)))

/-- The positions of the sort ports of the input word of a role. -/
def sortIdx (k : CompiledRole N W) : List ℕ := (sortPorts k.input).map Prod.fst

/-- The roles of plain groups: line swaps and collected blocks. -/
def isPlain : CompiledRole N W → Bool
  | .swap _ _ => true
  | .block _ => true
  | _ => false

/-- The number of sort ports of the input of a role. -/
def nIn (k : CompiledRole N W) : ℕ := (sortPorts k.input).length

/-- The input positions whose last readers a plain role reads. -/
def plainIdx (k : CompiledRole N W) : List ℕ := if isPlain k then sortIdx k else []

/-- The readers just before a guarded role (its input readers), counted back from it. -/
def backIdx (k : CompiledRole N W) : List ℕ := if isPlain k then [] else List.range (nIn k)

/-- The readers just after a guarded role (its output readers). -/
def fwdIdx (words : W → List (LineLetter N)) (k : CompiledRole N W) : List ℕ :=
  if isPlain k then [] else List.range (sortPorts (k.output words)).length

/-- Where the output positions of a role take their reference: from an input position
(`some i`) or a fixed value (`none`). -/
def outSpec (words : W → List (LineLetter N)) : CompiledRole N W → List (Option ℕ)
  | .swap _ _ => [some 1, some 0]
  | .block w => (words w).map (fun _ => none) ++ [some 0]
  | k => (k.output words).map fun _ => none

/-- **The rule of configurations of the compiled layers** (Lemma 17.27, readers on both sides of a
gate): a guarded role reads the readers of its own group, those of its input sort ports (just before
it) and of its output sort ports (just after it); a line swap and a collected block read the last
readers of their input positions and pass them to the positions of the same wires; the output
positions of a guarded role get a fixed reference, replaced by the readers that follow it. -/
def stdConfig (words : W → List (LineLetter N)) : ConfigRule N W where
  root := ((false, 0), (false, 0), (false, 0))
  refs k inR t := takeRefs ((plainIdx k).map (fun i => inR.getD i (false, 0)) ++
    (backIdx k).map (fun j => (false, t - nIn k + j)) ++ (fwdIdx words k).map (fun j => (false, t + j)))
  out k inR _ := (outSpec words k).map fun o => o.elim (false, 0) fun i => inR.getD i (false, 0)

variable {m R D : ℕ} [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R)) (cfg : ConfigRule N W)

/-- The number of strands of a word of letters. -/
def letterStrands (w : List (CompiledLetter N)) : ℕ := strandLen s (w.map ρ.letter)

/-- The references of a reader reading the `t`-th tag. -/
def readerRefs (t : ℕ) : TagRefs := ((false, t), (false, t), (false, t))

/-- The input references of a role at the position `pos`. -/
def inRefs (pos n : ℕ) (rs : List TagRef) : List TagRef := (rs.drop pos).take n

/-- **The template layers of a list of layers**, from the word `w` with the references `rs` of its
positions, the readers counted from `t`. -/
def layersS : List (Layer N W) → List (CompiledLetter N) → List TagRef → ℕ → List (LayerT m R)
  | [], _, _, _ => []
  | ⟨pos, .read a⟩ :: rest, w, rs, t =>
      (letterStrands ρ s (w.take pos), s (ρ.letter a), (readerL (ρ.letter a)).map (placeEntry (readerRefs t)), none) ::
        layersS rest w (rs.set pos (false, t)) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, t =>
      (letterStrands ρ s (w.take pos), letterStrands ρ s k.input,
        (couponL (ρ.coupon k)).map (placeEntry (cfg.refs k (inRefs pos k.input.length rs) t)), none) ::
        layersS rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
          (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length)) t

/-- **The template layers of the compiled expression.** -/
def compiledLayersS (groups : List (Group N W)) : List (LayerT m R) :=
  (0, 0, (couponL (ρ.coupon .root)).map (placeEntry cfg.root), none) ::
    layersS ρ s couponL readerL cfg (groups.flatMap (Group.layers ρ.words)) [.even] [(false, 0)] 0

/-- **The template of the compiled expression on strands**: its layers at their slots. -/
def compiledTemplateS (groups : List (Group N W)) : List (RefEntry m R) :=
  (compiledLayersS ρ s couponL readerL cfg groups).flatMap fun ℓ => ℓ.2.2.1.map (shiftE ℓ.1)

/-! ## Reading at tuples -/

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

/-- The coupon programs have the strand widths of their words at every configuration. -/
def CouponShape : Prop :=
  ∀ c τ, InRange ((couponL c).map fun e => (localMove Tab tab τ e).1) (strandLen s (T.signature.input c)) ∧
    widthOut ((couponL c).map fun e => (localMove Tab tab τ e).1) (strandLen s (T.signature.input c)) =
      strandLen s (T.signature.output c)

/-- The reader programs act on the strands of their letter at every configuration. -/
def ReaderShape : Prop :=
  ∀ a τ, InRange ((readerL a).map fun e => (localMove Tab tab τ e).1) (s a) ∧
    widthOut ((readerL a).map fun e => (localMove Tab tab τ e).1) (s a) = s a

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
