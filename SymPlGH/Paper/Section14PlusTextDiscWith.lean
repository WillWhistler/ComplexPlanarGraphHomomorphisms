module

public import SymPlGH.Paper.Section14PlusTextDiscLifts
public import SymPlGH.Paper.Section14PlusTextDiscLeaves

/-!
# The simulation and the keys at a family of discs with a given rule for the maps of rotated forms (Lemma 14.36)

The family of discs may be built with another disc at the maps of rotated forms (a disc with readers at the seams of
its wraps). The statements of the simulation and of the keyed leaves are given here for a family of parts given by a
function of the parts of the earlier nodes (`parts`), the parts of all nodes (`penv`), and the rule `rmd` for the maps
of rotated forms:

* `Record.discKeysWith`: the keys of the disc of a node, with the parts `penv` for the choice of `regroupParts`;
* `RotDiscLeavesOKWith`, `DiscLeavesKeyedWith`: the keyed leaves of the disc of the node `root` of a family;
* `NodeSimStepWith`: the step of the induction of the simulation at a node of a family given by `parts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The keys of the disc of the node `root`** of a family whose parts are `penv`, with the legs `leg` and the keys
`rotD` of the maps of rotated forms. -/
def Record.discKeysWith (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (penv : ℕ → NodeParts P) (root : ℕ) :
    List PlusVarKey :=
  ((discKeysFrom Cat r.program leg K (r.exprLegs K) rotD penv 0 [] r.exprs).getD root ⟨[], [], []⟩).disc

/-- **The maps of rotated forms of a family are keyed by `rotD`**: at every map of a rotated form, whenever the term of
the disc of the map of the form is keyed by a list of keys, the term of its disc by the rule `rmd` is keyed by `rotD`
of it. -/
def RotDiscLeavesOKWith (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
      Option (Disc Letter (Section14Composite.Piece P)))
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) : Prop :=
  ∀ (i tR tL j k : ℕ) (Δj Δ : Disc Letter (Section14Composite.Piece P)) (ksJ : List PlusVarKey),
    r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
    Keyed Cat K r leg (flatten Cat r.program (Δj.term (plusKinds Cat r.program))) ksJ →
      rmd (some Δj) i tR tL j k = some Δ →
        Keyed Cat K r leg (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (rotD i tR tL j k ksJ)

/-- **The term of the disc of the node `root` of a family is keyed by its keys**: for the disc `discAtF root` of the
family with the parts `penv`, the legs `leg` and the rule `rmd` at the maps of rotated forms. -/
def DiscLeavesKeyedWith (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
      Option (Disc Letter (Section14Composite.Piece P)))
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (penv : ℕ → NodeParts P)
    (discAtF : ℕ → Option (Disc Letter (Section14Composite.Piece P))) (root : ℕ) : Prop :=
  RotDiscLeavesOKWith Cat K r leg rmd rotD →
    ∀ Δ, discAtF root = some Δ →
      Keyed Cat K r leg (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))
        (Record.discKeysWith Cat K r leg rotD penv root)

variable {d : ℕ} (ws : WordProgram)

/-- **The step of the induction at a node `e` at the address `i` of a family given by `parts`**: with the legs `legT`
of the expansion and `legD` of the discs, which agree at the node unless it is the map of a rotated form, whenever the
parts of every node simulate their expansions in the environments, the parts of the node simulate its expansion. -/
def NodeSimStepWith (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item))
    (parts : (ℕ → NodeParts P) → ℕ → ENode → NodeParts P)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ) (e : ENode) : Prop :=
  ((∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, legT i j o a = legD i j o a) →
  ∀ (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P) (envK : ℕ → List PlusVarKey)
    (envKP : ℕ → KeyParts),
    (∀ j, PartsSim Cat ws Dt X A (env j) (envK j) (penv j) (envKP j)) →
      PartsSim Cat ws Dt X A (Cat.nodePlus ws legT K legs env i e) (nodeTextKeys Cat ws legT K rotT envK i e)
        (parts penv i e) (nodeDiscKeys Cat ws legD K legs rotD penv envKP i e)

end SymPlGH.Paper.Section14Record
