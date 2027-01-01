module

public import SymPlGH.Even.Direct.StateTransportTyped
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Evaluation.Odd.Record.StateTransportHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTableCompat
/-!
# The transport read nodes of the route at the typed datum

Lemmas 14.24 and 14.37.

An entry function read at the values of the reader slots of an expression represents it (`SlotRep`) when it represents
its full row at every consistent labelling with these values; an output function gives its output selected word there
(`SlotOut`). Both pass along an equality of expressions across equal words (`SlotRep.heq`, `SlotOut.heq`), and the
transport read handle of the state transport has them at the transport read (`slotRep_trRS`, `slotOut_trROutS`).

At the typed datum the identity handles of the state transport are the handles `idH` and `idD` of the typed word program
at the typed port of the left lift (`stateIdS`, `stateIdDS`): a state is read through its current and its lift, the
word before a state is the typed word of the word at its left lift (`foldWord_stateAny`), and the typed word program
carries the typed word of every port (`idRep_stateIdS`, `idRep_stateIdDS`). The currents of the states have the reader
counts of the untyped currents (`currentCounts_state`).

So at a transport read node of the route, whose source port word is a word `X` followed by a current `N`, the transport
read handle at the state `typedName V N ρ` represents the typed image at the right lift `ρ` of the transport read
(`typedTransportRead_rep`; `typedTransportRead_rep_out` asks the leaves only at their output words on line letters),
and its output selected word is the output selection there (`typedTransportRead_out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (WordProgram Letter Word transportReadS)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Entries read at the values of the reader slots -/

section Slots

variable (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (A : SelAlg R)
  (T : EvenTables M hsize Λ val) {d : ℕ}

/-- **An entry function represents an expression read at the values of its reader slots**: at every consistent
labelling whose reader slots have these values, every twist, input selected word and column, when the expression is a
line expression. -/
def SlotRep (x : List (Fin d) → R.Perms → A.Sel → Fin M.blocks → T.Entry) (W : WordLines M)
    {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  LineExpr M e → ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (τ : List (Fin d)) (h : R.Perms),
    R.ConsistentNode laws e ℓ → readVals e ℓ = τ.map Fin.val → ∀ (σ : A.Sel) (su : SelWord R), A.den σ = su →
    ∀ (eu : su.letters = u) (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks),
      sv = outSel couponOut e ℓ (SelWord.move h su) → T.Represents (x τ h σ c) (W.fullRowOf hsize e ℓ h su sv eu ev c)

variable (laws) in
/-- **An output function gives the output selected word of an expression read at the values of its reader slots**: at
every consistent labelling whose reader slots have these values. -/
def SlotOut (y : List (Fin d) → A.Sel → A.Sel) {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (τ : List (Fin d)), R.ConsistentNode laws e ℓ →
    readVals e ℓ = τ.map Fin.val → ∀ (σ : A.Sel) (su : SelWord R), A.den σ = su → su.letters = u →
      A.den (y τ σ) = outSel couponOut e ℓ su

variable {couponOut A T}

/-- Representation at the values of the reader slots passes along an equality of expressions across equal words. -/
theorem SlotRep.heq {x : List (Fin d) → R.Perms → A.Sel → Fin M.blocks → T.Entry} {W : WordLines M}
    {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {e : Expr R.signature u v}
    {e' : Expr R.signature u' v'} (he : HEq e e') (h : SlotRep couponOut A T x W e') : SlotRep couponOut A T x W e := by
  subst hu hv
  cases he
  exact h

/-- The output selected word at the values of the reader slots passes along an equality of expressions across equal
words. -/
theorem SlotOut.heq {y : List (Fin d) → A.Sel → A.Sel} {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : Expr R.signature u v} {e' : Expr R.signature u' v'} (he : HEq e e') (h : SlotOut laws couponOut A y e') :
    SlotOut laws couponOut A y e := by
  subst hu hv
  cases he
  exact h

end Slots

section Read

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {ws : WordProgram} {A : SelAlg R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {idS idDS : ℕ → Bool → ℕ → R.Perms → A.Sel → Fin M.blocks → T.Entry} {d : ℕ}

end Read

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Typed words without their last letter -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (lo : Letter → Fin n) (tl : Letter → H → Letter)

end Words

/-! ## States read through their current and their lift -/

section Keys

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  (s : Letter → Equiv.Perm V) {cur : ℕ → Prop} {m₀ : ℕ}

variable {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (f : ℂ → L.K) (conj : L.K →+* L.K)
  (hct : ∀ x m, cur m → cur (routeTr κ x m))

end Keys

/-! ## The identity handles at the typed datum -/

section Program

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  (C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (s : Letter → Equiv.Perm V) (f : ℂ → L.K)
  (conj : L.K →+* L.K) (ws : WordProgram)

/-- **The typed port of a port read relative to a state**: the typed copy of the port at the left lift of its word,
from the lift of the state. -/
def statePort (i : ℕ) (b : Bool) (M : ℕ) : ℕ × Bool :=
  typedPort (routeLifted TD f conj s) C₀.lo ws (i, b)
    (leftLift (routeLifted TD f conj s).σ ((pw ws i b).map C₀.lo) (stateLift V M))

variable (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

variable {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws} {hsize : ∀ b, 0 < Mo.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (A : SelAlg (TD.datum f conj)) (ET : EvenTables Mo hsize Λ val)
  (leaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v),
    Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e → (TD.datum f conj).Perms →
      SelWord (TD.datum f conj) → Fin Mo.blocks → ET.Entry)

variable {cur : ℕ → Prop} {m₀ : ℕ} (hct : ∀ x m, cur m → cur (routeTr κ x m))
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)}
  {carries : Fin (TD.datum f conj).signature.coupons → Bool}

end Program

/-! ## The reader counts of the currents of the states -/

section Counts

end Counts

/-! ## The transport read nodes at the typed datum -/

section Node

end Node

end SymPlGH.Record.Direct
