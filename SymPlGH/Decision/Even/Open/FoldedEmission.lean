module

public import SymPlGH.Decision.Even.Open.Kit
public import SymPlGH.Decision.Even.Open.OldNF
public import SymPlGH.Decision.Even.PlaneMaps

/-!
# The folded emission of the white leaf

Lemma 14.11 (the unshaded leaf with repeated host: the diagonal reader test emits the genuine cup with one
leg entering `L` and the other feeding the tested decoder at the hub) and Theorem 42.1 (in a folded emission the old
body is natural and allowed, with the other leg feeding the physical decoder): the law of a kit, its banks, their
vacua and
its listed decoders that the white leaf move reads (`FoldedEmission`), and the plane maps that contain the emitted old
bodies (`EmissionPlane`): a term `J(ω_B ⊗ ω_A)` of the normal form, with its `R` vacuum applied and its `L` input bent
onto a last leg of the dual letter, times a constant (`emittedState`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The folded emission** (Lemma 14.11, the unshaded leaf with repeated host; Theorem 42.1: in a
folded emission the old
body is natural and allowed, with the other leg feeding the physical decoder): for every current `N` of the bank of a
shore there is a listed decoder of that shore on the dual letter of `N`, and at every colour `x` the diagonal block
`h^N_{xx}` of the passage of the shore applied to the vacuum `ω_N` is a nonzero constant times the column of the
decoder at `x`. -/
def FoldedEmission (Kt : OpenKit) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ) (decs : Bool → List ℕ) :
    Prop :=
  ∀ (s : Bool) (N : Letter), bank s N → ∃ d ∈ decs s, Kt.decWord s d = [(N.1, !N.2)] ∧ ∃ c : ℂ, c ≠ 0 ∧
    ∀ x < Kt.q, ∀ a < Kt.dim N.1,
      ∑ a' : Fin (Kt.dim N.1), Kt.pass s N x x a a'.val * vac N a'.val = c * Kt.decEntry s d x [a]

/-- **The emitted state of a term of the normal form** (Lemma 14.11, the unshaded leaf; Theorem 42.1, the old body
`√d_Q (J ⊗ 1_{N^∨})(1_B ⊗ coev_N) ω_B`): on the word `Y` followed by the dual of the `L` current, the value at `y ++
n`
is `c · Σ_b J(y, b ++ n) ω_B(b)`; without an `L` current there is no last leg. -/
def emittedState (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (Y : Word) (τ : NFTerm) (c : ℂ) (l : List ℕ) : ℂ :=
  c * sumOver dim τ.B.toList fun b => τ.J (l.take Y.length) (b ++ l.drop Y.length) * vacProd vac τ.B.toList b

/-- **The emitted states are plane maps**: for every term `J(ω_B ⊗ ω_A)` of the normal form on a word `Y`, with `J`
generated and the vacua of the banks, and every constant `c`, the emitted state on `Y` followed by the dual of the `L`
current is a member. -/
def EmissionPlane (dim : ℕ → ℕ) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ)
    (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) (PM : PlaneMaps dim ℂ) : Prop :=
  ∀ (Y : Word) (τ : NFTerm), GenMap τ.word Y τ.J → (∀ M ∈ τ.B, bank true M) → (∀ N ∈ τ.A, bank false N) →
    ∀ c : ℂ, PM.mem (Y ++ τ.A.toList.map fun N => (N.1, !N.2)) (emittedState dim vac Y τ c)

end SymPlGH.Decision.Even.Open
