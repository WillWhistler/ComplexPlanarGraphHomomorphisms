module

public import SymPlGH.Paper.Section14PlusLightNodeSim

/-!
# The simulation at a node with the facts of the earlier discs (Lemma 14.36, with Lemma 14.43)

A cup placed in a front (`Disc.insertCups`) stands at its place only in a valid disc at a position where a cup can be
placed (`Disc.term_insertCup`), and the offset of the cup in the words of the expansion is its offset in the front only
where the parts of the disc carry their strings on listed letters. The step of the induction at such a node therefore
reads the facts of the earlier discs (`DiscInv`):

* `PiecesTyped`: every part of a composite expands between its two strings read as letters of the datum, its strings
  and the strings of its identities are listed;
* `DiscInv`: a disc of the family is valid, its term has typed parts, its front is the string of the target items of
  its node, and a cup can be placed at every gap of them (`GapsOK`);
* `NodeSimStepCI'`: the step of the induction at a node of the family with seams (`NodeSimStepC'`) when the discs and
  the local tensors in the ports of the earlier nodes have these facts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram) {d : ℕ}

/-- **The parts of a composite are typed in an expansion**: every part expands between its two strings read as letters
of the datum, its strings are listed, and the strings of its identities are listed. -/
def PiecesTyped (X : CompressedExpansion P.R.signature) (t : Term Letter (Section14Composite.Piece P)) : Prop :=
  (∀ a ∈ t.parts, Cat.Listed a.src ∧ Cat.Listed a.tgt ∧
    ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) a.expr = some (⟨u, v, e⟩, ps) →
        u = a.src.map X.letterOf ∧ v = a.tgt.map X.letterOf) ∧
  ∀ w ∈ t.idents, Cat.Listed w

/-- **The facts of a disc of the family at the node `j`**: it is valid, its term has typed parts, its front is the
string of the target items of the node, and a cup can be placed at every gap of those items. -/
def DiscInv (X : CompressedExpansion P.R.signature) (legs : ℕ → Option (List Item × List Item)) (j : ℕ)
    (Δ : Disc Letter (Section14Composite.Piece P)) : Prop :=
  Δ.Valid (plusKinds Cat ws) ∧ PiecesTyped Cat ws X (Δ.term (plusKinds Cat ws)) ∧
    ∀ T, (legs j).map Prod.snd = some T → Δ.front (plusKinds Cat ws) = discLetters Cat ws T ∧ GapsOK Cat ws Δ T

/-- **The step with the counts and the facts of the earlier discs at a node of the family with seams**: as
`NodeSimStepC'`, where moreover the discs of the earlier nodes have the facts `DiscInv` and the local tensors in their
ports have typed parts. -/
def NodeSimStepCI' (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ) (e : ENode) : Prop :=
  ((∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, legT i j o a = legD i j o a) →
  ∀ (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P) (envK : ℕ → List PlusVarKey)
    (envKP : ℕ → KeyParts),
    (∀ j Δ, (penv j).disc = some Δ → DiscInv Cat ws X legs j Δ) →
    (∀ j t, (penv j).port = some t → PiecesTyped Cat ws X t) →
    (∀ j, PartsCount Cat ws X (env j) (envK j) (penv j) (envKP j)) →
    (∀ j, PartsSim Cat ws Dt X A (env j) (envK j) (penv j) (envKP j)) →
      PartsSim Cat ws Dt X A (Cat.nodePlus ws legT K legs env i e) (nodeTextKeys Cat ws legT K rotT envK i e)
        (nodePartsWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) penv i e)
        (nodeDiscKeys Cat ws legD K legs rotD penv envKP i e)

/-- **The step without the facts gives the step with them.** -/
theorem NodeSimStepC'.toCI {Dt : PTData P.R.signature d} {X : CompressedExpansion P.R.signature}
    {A : Set (PlusVarKey → Option (Fin d))} {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {legs : ℕ → Option (List Item × List Item)} {G : List ℕ} {cands : Bool → List Letter}
    {rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey}
    {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey} {i : ℕ} {e : ENode}
    (h : NodeSimStepC' Cat K ws Dt X A legT legD legs G cands rotT rotD i e) :
    NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i e :=
  fun hl env penv envK envKP _ _ hc hs => h hl env penv envK envKP hc hs

end SymPlGH.Paper.Section14Record
