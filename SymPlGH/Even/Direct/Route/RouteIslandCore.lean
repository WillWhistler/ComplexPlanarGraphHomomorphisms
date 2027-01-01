module

public import SymPlGH.Even.Direct.Typed.TypedReadFold
public import SymPlGH.Even.Direct.Route.RouteTextFields
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkModel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm

/-!
# The data of the island cores of the route at the lifts

Lemma 14.37, at the lifts of the letters.

The island evaluation of the route reads its cores with the probe evaluator at the typed datum. Its data at the untyped
datum, in the form the probe evaluator takes (`RouteIslandC`):
* the tests of the four label classes of the island coupons (closure, local, strip and leaf), apart from each other;
* a gate family of the untyped datum, its laws at the lifts (`TypedGateLaws` for the line test `lineTest` of the lines
  of the typed datum) and its coupons natural at the typed datum at every lift;
* every strip entry of the table the read gate of a word of good letters at a leg port;
* every entry of the table forced at the typed datum up to its read layers;
* the entries of the table determined by the datum words of their words, and the entries on the empty words the
  identity, so that the typed table at the typed datum reads one typed image at every typed word;
* the finitely many closure and local entries, the finitely many leaf entries on the words `Zs`, and the bound `K` of
  the ports: the legs, the leaves on the words `Zs` with their two rails, and the outputs of the closure and local
  coupons;
* at every state of the route, the leaf coupons of every island core of the compressed expression on the words `Zs`
  (`LeafNodesAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The line test and the leaf words -/

section Tests

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The line test of a datum letter**: the letter and its dual are lines. -/
def lineTest (M : MoritaLines R laws) (a : Fin R.letters) : Bool :=
  @decide (M.isLine a ∧ M.isLine (R.dual a)) (Classical.propDecidable _)

/-- The line test holds exactly when a letter and its dual are lines. -/
theorem lineTest_eq_true {M : MoritaLines R laws} {a : Fin R.letters} :
    lineTest M a = true ↔ M.isLine a ∧ M.isLine (R.dual a) := by
  unfold lineTest
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

variable {n : ℕ} {S : CouponSignature n}

/-- **The leaf coupons of an expression on given words**: every table node of a leaf label has its output word among
the words `Zs`. -/
def LeafNodesAt (leafL : ℕ → Bool) (Zs : List Word) (ws : WordProgram) : CExpr S → Prop
  | .table l _ t => leafL l = true → portWordAt ws t ∈ Zs
  | .comp f g => LeafNodesAt leafL Zs ws f ∧ LeafNodesAt leafL Zs ws g
  | .tensor f g => LeafNodesAt leafL Zs ws f ∧ LeafNodesAt leafL Zs ws g
  | _ => True

end Tests

/-! ## The data of the island cores -/

section Data

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]

variable (C : EvenDatumCore K' e names dimOf) (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (TD.datum f conj).Laws)
  (B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K)

/-- **A coupon of the route natural at the typed datum at every lift**: its matrix read between the passages of the
typed datum through its two words at their left lifts is twisted by the twist of its node alone. -/
def RouteLiftNat (k : Fin (C.datum f conj).signature.coupons) : Prop :=
  ∀ ρ, (TD.datum f conj).LiftNatural laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
    ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B ρ k

variable (M : MoritaLines (TD.datum f conj) laws) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (T : ReplayTable L.K) (NT : NodeTables (C.datum f conj).signature) (states : Set MacroState)

/-- **The data of the island cores of the route** (Lemma 14.37 at the lifts): the label tests,
the gate family of the strips with its laws at the lifts, the strip entries as read gates, the entries forced at the
typed datum and determined by their datum words, the closure, local and leaf entries, the bound of the ports, and the
words of the leaves of every island core of the compressed expression at the states. -/
structure RouteIslandC where
  /-- The tests of the closure, local, strip and leaf coupons. -/
  closeL : ℕ → Bool
  localL : ℕ → Bool
  stripL : ℕ → Bool
  leafL : ℕ → Bool
  strip_disj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false
  leaf_disj : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false
  /-- The gate family of the strips, at the leg ports and the good letters. -/
  far : Fin (C.datum f conj).letters → Fin (C.datum f conj).letters
  dualL : Fin (C.datum f conj).letters → Fin (C.datum f conj).letters
  nextPort : Fin (C.datum f conj).letters → List (Fin (C.datum f conj).letters) → List (Fin (C.datum f conj).letters)
  gate : ∀ (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)),
    OExpr (C.datum f conj).signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))
  leg : List (Fin (C.datum f conj).letters) → Prop
  good : Fin (C.datum f conj).letters → Prop
  ℓ₀ : Fin (TD.datum f conj).letters
  line_ℓ₀ : lineTest M ℓ₀ = true
  gateLaws : TypedGateLaws (R₀ := C.datum f conj) (routeLifted TD f conj s) leg good (lineTest M) far dualL nextPort
    gate
  gateForced : ∀ a Q, ForcedBy (RouteLiftNat C TD f conj s laws B) (gate a Q)
  /-- The strip entries: read gates of words of good letters at leg ports. -/
  stripOf : ℕ → Word → Word → Option (List (Fin (C.datum f conj).letters))
  strip : ∀ l us vs e', stripL l = true → table l us vs = some e' → ∃ W, (∀ a ∈ W, good a) ∧
    stripOf l us vs = some W ∧ leg (us.map C.lo) ∧
    ∃ hv : W.map far ++ (innerPort nextPort W (us.map C.lo) ++ (W.map dualL).reverse) = vs.map C.lo,
      e' = castTarget hv (readFold far dualL nextPort gate W (us.map C.lo))
  /-- The entries of the table are forced at the typed datum up to their read layers. -/
  forced : ∀ l us vs e', table l us vs = some e' → ForcedRBy (RouteLiftNat C TD f conj s laws B) e'
  /-- The entries of the table at words of equal datum words agree, with their words. -/
  datumWords : ∀ l us vs us₂ vs₂ e₁ e₂, table l us vs = some e₁ → table l us₂ vs₂ = some e₂ →
    us.map C.lo = us₂.map C.lo → vs.map C.lo = vs₂.map C.lo →
      (⟨_, _, e₁⟩ : Σ u v, OExpr (C.datum f conj).signature u v) = ⟨_, _, e₂⟩
  /-- An entry on the empty words is the identity. -/
  closed : ∀ l e', table l [] [] = some e' → e' = SymPlGH.Evaluation.Odd.Record.Expr.id []
  /-- The finitely many closure and local entries. -/
  locals : List (ℕ × Word × Word)
  locals_mem : ∀ l us vs e', (closeL l || localL l) = true → table l us vs = some e' → (l, us, vs) ∈ locals
  /-- The words of the leaves, and the finitely many leaf entries on them. -/
  Zs : List Word
  leafEntries : List (ℕ × Word × Word)
  leafEntries_mem : ∀ l us vs e', leafL l = true → table l us vs = some e' → vs ∈ Zs → (l, us, vs) ∈ leafEntries
  /-- The bound of the ports. -/
  K : ℕ
  one_le_K : 1 ≤ K
  K_leg : ∀ P, leg P → P.length ≤ K
  K_leaf : ∀ Z ∈ Zs, Z.length + 2 ≤ K
  hout : ∀ l us vs e', (closeL l || localL l) = true → table l us vs = some e' → vs.length ≤ K
  /-- At every state the leaves of every island core of the compressed expression are on the words `Zs`. -/
  leafWords : ∀ p ∈ states, ∀ (J : CExpr (C.datum f conj).signature) (q v : ℕ),
    SubAt (C.routeC f conj T rail table NT p) 0 0 J q v → isIslandC closeL J = true →
      LeafNodesAt leafL Zs (compressWords drawingProg drawingAddr p) J

end Data

end SymPlGH.Record.Direct
