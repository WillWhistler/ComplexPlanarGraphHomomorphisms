module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesStart
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputs

/-!
# The labels and the values of the input references of the transports of `D⁺` (Section 14.10, proof of Lemma 14.37)

The fresh letter of the current at a transport read at the leaf `o` of `D⁺` is labelled by the variable of the start of
the run through the source letter `k = |Y|` of that leaf: the normalised start of the search at the letter `(o, k)`
(`Record.srcSeed`, as `Record.extraSeed` for the leaves of their own), with its chain (`Record.srcSteps`), and the label
of the start (`Record.srcLab`). The decoration of the current takes the value of that chain (`Record.srcValM`), and the
decoration of the travelling word the member value from the reference of its flattened node to its direct occurrence at
the source of the leaf (`Record.srcValY`, the product used at the cups).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The normalised start of the run through a letter of a leaf**, with its chain. -/
def Record.srcWalk (o k : ℕ) : Option ((ℕ × ℕ) × List StartStep) :=
  (Record.letterWalk Cat K r (o, k)).bind (Record.normStart Cat K r)

/-- **The start of the run through a letter of a leaf.** -/
def Record.srcSeed (o k : ℕ) : Option (ℕ × ℕ) := (Record.srcWalk Cat K r o k).map Prod.fst

/-- **The chain from the start of the run through a letter of a leaf to that letter.** -/
def Record.srcSteps (o k : ℕ) : List StartStep := ((Record.srcWalk Cat K r o k).map Prod.snd).getD []

/-- **The label of the fresh letter of a source letter of a leaf**: the variable of the start of its run. -/
def Record.srcLab (o k : ℕ) : ℕ × ℕ := (Record.startLabel Cat K r ((Record.srcSeed Cat K r o k).getD (0, 0)), 0)

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **The value of the decoration of the current of a transport**: the value of the chain from the start of the run
through the source letter `k` of the leaf `o` to that letter. -/
def Record.srcValM (y : List (Fin d)) (o k : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  Record.startVal Cat K TL hτ code r y (Record.srcSteps Cat K r o k)

/-- **The value of the decoration of the travelling word of a transport**: the member value from the reference of
the flattened node `q` to its direct occurrence at the source of the leaf `o`, in the orientation `b`. -/
def Record.srcValY (y : List (Fin d)) (q : ℕ) (b : Bool) (o : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  Record.memberValD Cat K TL hτ code r y q ⟨o, 0, 0, b⟩

end SymPlGH.Paper.Section14Record
