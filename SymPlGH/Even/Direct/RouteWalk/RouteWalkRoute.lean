module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkAt
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.ConsistentCompletion
public import SymPlGH.Even.Direct.TD.TDWalkPairs
public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.Route.RouteRetypeRefs
public import SymPlGH.Even.Direct.TD.TDWalkRelifts

/-!
# The walk of a text of the route at the compressed program

See Lemmas 14.34, 14.36 and 14.37, read in the labelled frame of
Lemmas 13.25, 13.27, 14.36 and 14.37.

The walk of the supports at a text of the route (`RouteWalkAt`) runs on the compressed decorated program `P` and the
compressed expression `c` of the text, at the typed datum. Its objects at a tuple `Y` of codes of the variables are
those of the entry of the route at `Y`:

* the typed reading `rwDT Y` of the typed program, at the start reading `D₀ Y`, with the decorations at the values of
  the shared group words `Ws` at the leaves of `Y` and the twists of the typing table of the start marks `mk`;
* the typed oracle `rwOr Y`: the values `Tm` of the turn slots, their members at the values of the extended group words
  `Wo` at the leaves of `Y`, typed at the lifts of the turn coordinates;
* the selection algebra `rwAL Y` of the typed terms over the typed program at that reading.

`RouteWalkLeafFacts` collects the facts of the walk at the leaves at every tuple of codes in the domain of the entry
(`RouteDom`): the conditions `Qt`, `Qo` at the nodes with the laws of the walk at the typed datum (`TDWalkLaws`) and
at the root, the outputs of the leaves on their inputs (Lemma 14.37), the natural and untwisted coupons of
the leaves, and the selected parts kept with line port words at the leaves reached by the walk (`RouteWalkNode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The oracle read through its selected words -/

section Explicit

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {n : ℕ}
  {S : CouponSignature n} (A : SelAlg R) (O : ℕ → A.Sel)

/-- **The turn tuple of an oracle is that of its selected words**, read in the explicit representation. -/
theorem oracleTurns_explicit : ∀ (c : CExpr S) (off : ℕ),
    oracleTurns hr (SelAlg.explicit R) (fun o => A.den (O o)) c off = oracleTurns hr A O c off
  | .comp f g, off => by
      simp only [oracleTurns, oracleTurns_explicit f, oracleTurns_explicit g]
  | .tensor f g, off => by
      simp only [oracleTurns, oracleTurns_explicit f, oracleTurns_explicit g]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl

/-- **An oracle fits a node exactly when its selected words do**, read in the explicit representation, for a condition
on the selected words. -/
theorem oracleFits_explicit (wp : CExpr S → List ℕ) (Qw : CExpr S → SelWord R → Prop) :
    ∀ (c : CExpr S) (off : ℕ), OracleFits wp (SelAlg.explicit R) (fun o => A.den (O o)) Qw c off ↔
      OracleFits wp A O (fun g σ => Qw g (A.den σ)) c off
  | .comp f g, off => by
      simp only [OracleFits, oracleFits_explicit wp Qw f, oracleFits_explicit wp Qw g]
  | .tensor f g, off => by
      simp only [OracleFits, oracleFits_explicit wp Qw f, oracleFits_explicit wp Qw g]
  | .occ _, _ => Iff.rfl
  | .read _, _ => Iff.rfl
  | .select _, _ => Iff.rfl
  | .table _ _ _, _ => Iff.rfl
  | .identity _, _ => Iff.rfl
  | .cup _, _ => Iff.rfl
  | .cap _, _ => Iff.rfl

end Explicit

/-! ## The conditions at the nodes from the root -/

section Fits

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H) (isIslandC : CExpr S → Bool)

/-- **A condition `Q'` holds at every node when `Q` holds outside the island cores and `Q'` inside them**, when `Q`
implies `Q'`. -/
theorem NodesFitB.nodes_fit {Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop}
    (hQ : ∀ s y off ρ, Q s y off ρ → Q' s y off ρ) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFitB outP isIslandC Q Q' s y off ρ →
      NodesFit outP Q' s y off ρ
  | .comp f g, y, off, ρ, h => by
      by_cases hi : isIslandC (.comp f g) = true
      · exact h.2.1 hi
      · have hf := h.2.2 (by simpa using hi)
        exact ⟨hQ _ _ _ _ h.1, NodesFitB.nodes_fit hQ f _ _ _ hf.1, NodesFitB.nodes_fit hQ g _ _ _ hf.2⟩
  | .tensor f g, _, _, _, h =>
      ⟨hQ _ _ _ _ h.1, NodesFitB.nodes_fit hQ f _ _ _ h.2.1, NodesFitB.nodes_fit hQ g _ _ _ h.2.2⟩
  | .occ _, _, _, _, h => hQ _ _ _ _ h
  | .read _, _, _, _, h => hQ _ _ _ _ h
  | .select _, _, _, _, h => hQ _ _ _ _ h
  | .table _ _ _, _, _, _, h => hQ _ _ _ _ h
  | .identity _, _, _, _, h => hQ _ _ _ _ h
  | .cup _, _, _, _, h => hQ _ _ _ _ h
  | .cap _, _, _, _, h => hQ _ _ _ _ h

end Fits

/-! ## The nodes reached by the walk -/

section Nodes

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The nodes reached by the walk from a root**: the root, the arms of a composite that is neither an island core
nor read at the output of an occurrence, and the arms of a tensor product. -/
inductive RouteWalkNode (c : CExpr S) : CExpr S → Prop
  | root : RouteWalkNode c c
  | compL {f g : CExpr S} : RouteWalkNode c (.comp f g) → (island (.comp f g) || occReadNode carries f g) = false →
      RouteWalkNode c f
  | compR {f g : CExpr S} : RouteWalkNode c (.comp f g) → (island (.comp f g) || occReadNode carries f g) = false →
      RouteWalkNode c g
  | tensorL {f g : CExpr S} : RouteWalkNode c (.tensor f g) → RouteWalkNode c f
  | tensorR {f g : CExpr S} : RouteWalkNode c (.tensor f g) → RouteWalkNode c g

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H) (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)

/-- **Every node visited by the walk is reached by the walk** from the node of the root. -/
theorem routeWalkNode_of_rowVisits {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (h : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) :
    RouteWalkNode carries island v₀.node v.node := by
  induction h with
  | root => exact RouteWalkNode.root
  | compL _ hn hi ih => exact RouteWalkNode.compL (hn ▸ ih) hi
  | compR _ hn hi ih => exact RouteWalkNode.compR (hn ▸ ih) hi
  | tensorL _ hn ih => exact RouteWalkNode.tensorL (hn ▸ ih)
  | tensorR _ hn ih => exact RouteWalkNode.tensorR (hn ▸ ih)

end Nodes

/-! ## The objects of the walk at a tuple of codes and the facts at the leaves -/

section Leaves

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (hrL : ∀ a, readers a ≤ d) (M : MoritaLines (C.datum f conj) laws)
  (X : CompressedExpansion (C₀.datum f conj).signature)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks)
  (Tm : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (Ws Wo : List GroupWordNode)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (D₀ : List (Fin d) → DecoReading (C₀.datum f conj))

/-- **The typed reading of the walk at a tuple of codes** (Lemmas 13.25 and 14.37): the start reading at the
tuple read at the typed letters, the decorations at the values of the shared group words `Ws` at the leaves of the
tuple, the twists of the decorations from the typing table of the start marks. -/
def rwDT (Y : List (Fin d)) : DecoReading (C.datum f conj) :=
  tdReading (D₀ Y) loT un hcount
    (fun h => (pairValue hτ.act hτ.mul Ws (liftLeaf (routeLiftedU C f conj s C₀) code
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) h).left) P act
    (routeKappaL (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk Ws P)

/-- **The typed oracle of the walk at a tuple of codes** (Lemma 14.37): the values of the turn slots
with their members at the values of the group words at the leaves of the tuple, typed at the lifts of the turn
coordinates. -/
def rwOr (Y : List (Fin d)) (off : ℕ) : DecoSel (C.datum f conj) (C.datum f conj).Perms :=
  tdOracleL (routeLiftedU C f conj s C₀) X.letterOf hreaders₀ P
    (tableOracle Tm fun m => (pairValue hτ.act hτ.mul Wo (liftLeaf (routeLiftedU C f conj s C₀) code
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) m).left)
    (slotLiftsC (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) 1 c) off

variable
  (hlo : ∀ x l, loT (tl x l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x))
  (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU C f conj s C₀).σ (X.letterOf x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, (routeLiftedU C f conj s C₀).σ (X.letterOf (dualLetter x)) =
    ((routeLiftedU C f conj s C₀).σ (X.letterOf x))⁻¹)

/-- **The selection algebra of the walk at a tuple of codes**: the typed terms over the typed program at the typed
reading of the tuple, retyped at every move (`liftSelReliftTD`; Lemma 13.25). -/
abbrev rwAL (Y : List (Fin d)) :
    LiftSelAlg (C₀.datum f conj).letters readers (C.datum f conj).Perms (Equiv.Perm V)
      ((routeLiftedU C f conj s C₀).moveSel readers hreaders) :=
  liftSelReliftTD X.letterOf tl loT hτ P (D₀ Y) un hcount
    (fun h => (pairValue hτ.act hτ.mul Ws (liftLeaf (routeLiftedU C f conj s C₀) code
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) h).left)
    (routeKappaL (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk Ws P) hun hunlo hlo hdual hmate hS

/-- **The output handle of the walk at a tuple of codes retyping its outputs** at the left lifts of their letters
(`rtOut`; Lemma 13.25). -/
abbrev rwHO (Y : List (Fin d))
    (Hout : CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (rwAL C f conj s C₀ A act readers
      hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate Y).Sel → (rwAL C f conj s C₀ A act
      readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate Y).Sel) :
    CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → (rwAL C f conj s C₀ A act readers hreaders
      code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate Y).Sel → (rwAL C f conj s C₀ A act readers
      hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate Y).Sel :=
  rtOut X.letterOf tl loT hτ P (D₀ Y) un hcount
    (fun h => (pairValue hτ.act hτ.mul Ws (liftLeaf (routeLiftedU C f conj s C₀) code
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) h).left)
    (routeKappaL (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk Ws P) hun hunlo hlo hdual hmate hS Hout

include hunlo hlo hdual hmate in
/-- Every reference of the typed program at the typed reading of a tuple has the typed word of its untyped word from
its start lift. -/
theorem rw_hc (Y : List (Fin d)) (a : ℕ) (m : (C.datum f conj).Perms) (b : Bool) :
    SelWord.letters (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P) (rwDT C f conj s C₀ A
      act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) (.ref a m b)) =
      (routeLiftedU C f conj s C₀).word ((SelWord.letters (DecoSel.den
        (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P) (rwDT C f conj s C₀ A act readers hreaders
          code X loT un hcount hτ P c mk Ws D₀ Y) (.ref a m b))).map un)
        (refLift (routeLiftedU C f conj s C₀) un (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P) (rwDT
          C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y)
          a b) :=
  refCons_typed (routeLiftedU C f conj s C₀) un X.letterOf tl P (rwDT C f conj s C₀ A act readers hreaders code X loT
    un hcount hτ P c mk Ws D₀ Y) hmate hdual hlo hunlo a m b

include hτ hunlo hlo hdual in
/-- Retyping keeps the untyped selected words at the typed reading of a tuple. -/
theorem rw_hr (Y : List (Fin d)) (l : Equiv.Perm V) (σ : DecoSel (C.datum f conj) (C.datum f conj).Perms)
    (h : EvenProg.NoDupRef σ) :
    untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P) (rwDT C f
      conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y)
        (retypeRef (routeLiftedU C f conj s C₀) readers hreaders un hun act
          (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P) (rwDT C f conj s C₀ A act readers hreaders
            code X loT un hcount hτ P c mk Ws D₀ Y) X.letterOf P l σ)) =
      untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P) (rwDT C f
        conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) σ) :=
  untypeSel_den_retypeRef X.letterOf tl loT hτ P (D₀ Y) un hcount
    (fun h => (pairValue hτ.act hτ.mul Ws (liftLeaf (routeLiftedU C f conj s C₀) code
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) h).left)
    (routeKappaL (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk Ws P) hun hunlo hlo hdual l σ h

/-- **The facts of the walk at the leaves at every tuple of codes of the domain**
(Lemmas 13.25, 13.27, 14.36 and 14.37):
conditions `Qt`, `Qo` at the nodes, at every tuple `Y` of the domain of the entry the laws of the walk at the typed
datum under `Qt` and `Qo`, the condition `Qt` at the nodes outside the island cores and `Qo` at the nodes of the cores
from the root, `Qt` implying `Qo`; at every leaf where the condition of the walk holds (`TDWalkC'`), at a consistent
labelling agreeing with the variables and with the turns of the oracle fitting the leaf, the output selected word is the
lifted output of the input; every leaf other than an occurrence has natural and untwisted coupons; and every leaf of the
evaluator reached by the walk keeps the selected parts, with port words of line letters. -/
structure RouteWalkLeafFacts
    (HoutL : (Y : List (Fin d)) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate
        Y).Sel →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate
        Y).Sel)
    (Qw : CExpr (C₀.datum f conj).signature → SelWord (C.datum f conj) → Prop) where
  Qt : List (Fin d) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → Prop
  Qo : List (Fin d) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V → Prop
  walkLaws : ∀ Y, RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y →
    TDWalkLaws (routeLiftedU C f conj s C₀) readers hreaders un hun act
      (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
      (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) hunlo hS
      (rw_hc C f conj s C₀ A act readers hreaders code X tl loT un hunlo hcount hτ P c mk Ws D₀ hlo hdual hmate Y)
      X.letterOf P
      (rw_hr C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hcount hτ P c mk Ws D₀ hlo hdual Y) X
      (eraseDecorated P) (EvenProg.inPC (routeLiftedU C f conj s C₀) X (eraseDecorated P))
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) (HoutL Y) (Qt Y) (Qo Y)
  root : ∀ Y, RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y →
    NodesFitB (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) island (Qt Y) (Qo Y) c Y 0 1
  qtQo : ∀ Y s y off ρ, Qt Y s y off ρ → Qo Y s y off ρ
  hout : ∀ Y, RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
      (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
      (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y →
    ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X (eraseDecorated P) g = some (E, ps') →
    ∀ (ρ : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E.2.2)
      (y : List (Fin d)) (off : ℕ),
      (C.datum f conj).LiftConsistentNode laws (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ
        ((routeLiftedU C f conj s C₀).passage laws) (routeMat C₀ f conj) A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps' y →
      OracleFits wp (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
          (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
        (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y)
        (fun g' σ => Qw g' (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
          (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) σ)) g off →
      Agrees code hrL E.2.2 ℓ (wordCoords (eraseDecorated P) X wp g)
        (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
            (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
          (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) g off) →
      ∀ σ : (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual
        hmate
        Y).Sel,
      ((rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate
        Y).den σ).map Sigma.fst = E.1 →
      TDWalkC' (routeLiftedU C f conj s C₀) readers hreaders un hun act
        (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) hunlo hS
      (rw_hc C f conj s C₀ A act readers hreaders code X tl loT un hunlo hcount hτ P c mk Ws D₀ hlo hdual hmate Y)
      X.letterOf P
      (rw_hr C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hcount hτ P c mk Ws D₀ hlo hdual Y) X
        (eraseDecorated P) (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) (Qo Y) g y off ρ σ →
      (rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate
        Y).den
          (HoutL Y g y off ρ σ) =
        (routeLiftedU C f conj s C₀).outSelL readers hreaders couponOutL ρ E.2.2 ℓ
          ((rwAL C f conj s C₀ A act readers hreaders code X tl loT un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual
            hmate
            Y).den σ)
  hnat : ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X (eraseDecorated P) g = some (E, ps') →
      CouponsAll (NaturalAll (routeLiftedU C f conj s C₀) A laws (routeMat C₀ f conj)) E.2.2
  hunt : ∀ g : CExpr (C₀.datum f conj).signature, IsLeafC g → (∀ k, g ≠ .occ k) →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps' : List ℕ},
    CExpr.expandVars X (eraseDecorated P) g = some (E, ps') →
      SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLiftedU C f conj s C₀).σ E.2.2
  hleaf : ∀ g : CExpr (C₀.datum f conj).signature, RouteWalkNode carries island c g → IsEvalLeaf carries island g →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
    CExpr.expandVars X (eraseDecorated P) g = some (E, qs) →
      (routeLiftedU C f conj s C₀).KeepsSelL readers hreaders couponOutL laws (routeMat C₀ f conj) A act E.2.2 ∧
        (∀ a ∈ E.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)) ∧
        ∀ a ∈ E.2.1, ∀ l, M.isLine ((routeLiftedU C f conj s C₀).lo l a)

end Leaves

end SymPlGH.Record.Direct
