module

public import SymPlGH.Paper.Section14PlusPartialSimBody
public import SymPlGH.Paper.Section14PlusRotDenRegroupLaws
public import SymPlGH.Paper.Section14PlusDetachedExpand

/-!
# The simulation at the nodes without maps of rotated forms: the statements (Lemma 14.36, with Lemma 14.43)

The step of the induction of the simulation (`NodeSimStepWith`) composes the simulations of the earlier nodes. To
split the keys of a composite at its arms, the keys of every part count its variables; to join the valuations that
the arms give, the set `A` of valuations is joined (`JoinClosed`); and where the expansion and a part of the family of
discs differ only in how the identities and the cups of ports are written, the two agree as maps without variables
(`FreeOK`).

* `KeyBox`: the valuations whose value at every key lies in a given set (a condition key by key);
* `JoinClosed`: a valuation agreeing with `α` on `K₁` and one agreeing with `α` on `K₂` give one agreeing on both;
* `KeysFree`: every valuation agrees on the keys `ks` with a valuation of `A`;
* `PlusVarKey.IsRotTrans`: the keys of the maps of rotated forms and of their transports;
* `FreeOK`: two compressed expressions without variables have, where both expand, the same words and equal values;
* `ValueOne`: a compressed expression without variables whose expansions are maps of value one on a word;
* `PartsCount`: the keys of a node and of its parts count their variables, and a part in its port with no part
  expands;
* `NodeSimStepC`: the step of the induction when the earlier nodes satisfy `PartsCount`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

section Valuations

variable {d : ℕ}

/-- **The valuations lying in a box**: at every key `k` the value lies in `B k`. -/
def KeyBox (B : PlusVarKey → Set (Option (Fin d))) : Set (PlusVarKey → Option (Fin d)) :=
  {α | ∀ k, α k ∈ B k}

/-- **A set of valuations is joined**: whenever valuations of it agree with `α` on `K₁` and on `K₂`, one valuation of
it agrees with `α` on both. -/
def JoinClosed (A : Set (PlusVarKey → Option (Fin d))) : Prop :=
  ∀ (α : PlusVarKey → Option (Fin d)) (K₁ K₂ : List PlusVarKey),
    (∃ α₁ ∈ A, ∀ k ∈ K₁, α₁ k = α k) → (∃ α₂ ∈ A, ∀ k ∈ K₂, α₂ k = α k) → ∃ α' ∈ A, ∀ k ∈ K₁ ++ K₂, α' k = α k

/-- **The keys `ks` are free in `A`**: every valuation agrees on them with a valuation of `A`. -/
def KeysFree (A : Set (PlusVarKey → Option (Fin d))) (ks : List PlusVarKey) : Prop :=
  ∀ α : PlusVarKey → Option (Fin d), ∃ α' ∈ A, ∀ k ∈ ks, α' k = α k

end Valuations

/-- **The keys of the maps of rotated forms and of their transports.** -/
def PlusVarKey.IsRotTrans : PlusVarKey → Prop
  | .rot _ _ _ => True
  | .trans _ _ _ => True
  | _ => False

section Free

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **Two compressed expressions without variables agree as maps**: where both expand, their words agree and their
values agree. -/
def FreeOK (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram) (c c' : CExpr S) : Prop :=
  plusVarCount c = 0 ∧ plusVarCount c' = 0 ∧
    ∀ (u v u' v' : List (Fin n)) (e : Expr S u v) (e' : Expr S u' v') (ps ps' : List ℕ),
      CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → CExpr.expandVars X ws c' = some (⟨u', v', e'⟩, ps') →
        u = u' ∧ v = v' ∧ HEq (Expr.value Dt.dim Dt.mat e) (Expr.value Dt.dim Dt.mat e')

/-- **A compressed expression without variables whose expansions have value one** on a word. -/
def ValueOne (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram) (c : CExpr S) : Prop :=
  plusVarCount c = 0 ∧
    ∀ (u v : List (Fin n)) (e : Expr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) →
      u = v ∧ HEq (Expr.value Dt.dim Dt.mat e) (1 : Matrix (WordIdx Dt.dim u) (WordIdx Dt.dim u) Dt.L.K)

end Free

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram) {d : ℕ}

/-- **The keys of a node and of its parts count their variables**: the keys `kT` of the expansion `c`, and the keys of
the disc, of the construction (C1) and of the local tensor in the port; and a local tensor in the port with no part
expands (over the program of the expansion). -/
def PartsCount (X : CompressedExpansion P.R.signature) (c : Option (CExpr P.R.signature)) (kT : List PlusVarKey)
    (np : NodeParts P) (kp : KeyParts) : Prop :=
  (∀ x, c = some x → plusVarCount x = kT.length) ∧
  (∀ Δ, np.disc = some Δ → plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) = kp.disc.length) ∧
  (∀ b, np.body = some b → plusVarCount (flatten Cat ws (Body.term (plusKinds Cat ws) b)) = kp.body.length) ∧
  (∀ t, np.port = some t → plusVarCount (flatten Cat ws t) = kp.port.length) ∧
  (∀ t, np.port = some t → t.atoms = 0 → (CExpr.expandVars X (Cat.plusProgram ws) (flatten Cat ws t)).isSome)

/-- **The step of the induction at a node `e` at the address `i` of a family given by `parts`, with the counts of the
earlier nodes**: as `NodeSimStepWith`, where the keys of every earlier node and of its parts count their variables
(`PartsCount`). -/
def NodeSimStepC (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item))
    (parts : (ℕ → NodeParts P) → ℕ → ENode → NodeParts P)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ) (e : ENode) : Prop :=
  ((∀ tR tL j k, e ≠ .rotMap tR tL j k) → ∀ j o a, legT i j o a = legD i j o a) →
  ∀ (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P) (envK : ℕ → List PlusVarKey)
    (envKP : ℕ → KeyParts),
    (∀ j, PartsCount Cat ws X (env j) (envK j) (penv j) (envKP j)) →
    (∀ j, PartsSim Cat ws Dt X A (env j) (envK j) (penv j) (envKP j)) →
      PartsSim Cat ws Dt X A (Cat.nodePlus ws legT K legs env i e) (nodeTextKeys Cat ws legT K rotT envK i e)
        (parts penv i e) (nodeDiscKeys Cat ws legD K legs rotD penv envKP i e)

/-- **The step with the counts at a node of the family with seams** (`NodeSimStep'` with the counts). -/
def NodeSimStepC' (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ) (e : ENode) : Prop :=
  NodeSimStepC Cat K ws Dt X A legT legD legs
    (fun penv i e => nodePartsWith Cat ws legD K legs G (rotMapDisc' Cat ws legD cands K legs) penv i e) rotT rotD i e

end SymPlGH.Paper.Section14Record
