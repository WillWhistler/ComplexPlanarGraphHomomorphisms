module

public import SymPlGH.Even.Direct.Route.RouteSupportWalk
public import SymPlGH.Even.Direct.Route.RouteVisitPositions
public import SymPlGH.Even.Direct.Route.RouteKeyFibres
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Evaluation.Odd.Record.Core.CoreTwistLists

/-!
# The walks of the island cores of the route and their twists

Lemma 14.36 (at an island core, and for the value `h(z)` in `G` of a group
word, read coordinatewise), Lemma 14.37, Section 14, with Lemma 12.4.

At a context the walk of an island core of the route is read on the tuples of the record
(`routeRecordCoreWalk`): the codes of the labels and the action of the lifts of the route, the permutations of the
input and output words and the word program of the walk of the text, and its selection algebras and output handles at
the cast tuples. Every node reached
by the walk of the text carries, from a base, the stored lists of its occurrences at the leaves read from the codes of
the cast tuple (`routeVisit_leavesAt`), so at every visit of the walk of a core reached from the second arm of its
composite the stored list of the twist is the value of a fixed free word at these lists (`routeCore_twistLists`). The
codes of the images of the slots under such values combine (`slotCode_combine`), so the twist of every such visit is a
label congruence on the domain (`routeCore_twist_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section CoreWalks

attribute [local instance] Classical.propDecidable


variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

/-- **The walk of the island cores of the route at a context** (Lemmas 14.36 and 14.37), on the tuples of the
record: the codes and the action of the route, the permutations of the input and output words and the word program of
the walk of the text, and its selection algebras and output handles at the cast tuples. -/
def routeRecordCoreWalk (x : Context) : CoreWalk (C.datum f conj) (C₀.datum f conj).signature (Equiv.Perm V) d
    ((routeLiftedU C f conj s C₀).moveSel readers hreaders) (Fin (arity x) → Fin q) :=
  ⟨code, act, (RW x).inProgram, (RW x).outP, (RW x).ws, 𝔸 x, ℍ x⟩

set_option hygiene false in
/-- The walk of the island cores at a context. -/
local notation "𝕎𝕂" x => routeRecordCoreWalk C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ
  words op hop couponOutL carries island arity RW harity x

set_option hygiene false in
/-- The leaves read from the codes of the cast tuples of a context. -/
local notation "𝕃𝕍" x => fun a => liftLeaf (routeLiftedU C f conj s C₀) code (RW x).outP (RW x).c
  (List.ofFn ((RW x).cz ((𝕔 x) a)))

/-- **The nodes reached by the walk of the text carry the stored lists of their occurrences** (the stored permutation
of a list): from a base, at the leaves read from the codes of the cast tuples (`leavesAt_liftLeaf` at the root,
`RowVisits.leavesAt`). -/
theorem routeVisit_leavesAt (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t) :
    ∃ vb, LeavesAt (routeLiftedU C f conj s C₀) code (RW x).outP (𝕃𝕍 x) (𝔻 x) v.node v.ρ v.y vb :=
  RowVisits.leavesAt hv.row_visits
    (leavesAt_liftLeaf (routeLiftedU C f conj s C₀) (RW x).outP code (D := 𝔻 x)
      (fun a => List.ofFn ((RW x).cz ((𝕔 x) a))))

/-- **The nodes reached by the walk of the text expand** (`expands_of_rowVisits`). -/
theorem routeVisit_expands (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t) :
    ∃ (E : Σ u v, OExpr (C₀.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars X (RW x).ws v.node = some (E, ps) :=
  expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island X (ℝ x)
    ⟨_, _, (RW x).hE⟩ v hv.row_visits

variable (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)

include hτ in
/-- **The twists of the visits of the walk of a core are values of free words at the stored lists** (Lemma 14.36):
at every visit reached from the second arm of a composite whose row is a node reached by the walk of the text
(`CoreTwistLists.reached` from `CoreTwistLists.armCR_of`). -/
theorem routeCore_twistLists (x : Context) {v : CoreVisit.Of (𝕎𝕂 x)} {t : ℕ}
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v.row t)
    {cl U : CExpr (C₀.datum f conj).signature} (hn : v.row.node = .comp cl U) {leafL : ℕ → Bool}
    {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of (𝕎𝕂 x)}
    (hw : WalkVisits carriesC (isLeafC leafL) (fun v : CoreVisit.Of (𝕎𝕂 x) => v.row.node)
      (CoreVisit.armCL (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x)) (CoreVisit.armTL (𝕎𝕂 x)) (CoreVisit.armTR (𝕎𝕂 x))
      (CoreVisit.armCR (𝕎𝕂 x) v cl U) w) :
    CoreTwistLists (𝕎𝕂 x) (routeLiftedU C f conj s C₀) τ (𝕃𝕍 x) (𝔻 x) X w :=
  CoreTwistLists.reached hτ.mul hτ.act (RW x).hinP (RW x).houtP
    (fun c' hc hk E' _ hE' => wordPerm_eq_of_untwisted E'.2.2 ((RW x).hunt c' hc hk hE'))
    (CoreTwistLists.armCR_of hτ.mul (routeVisit_expands C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X
      Asel Φ words op hop couponOutL carries island arity RW harity x hv)
      (routeVisit_leavesAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
        couponOutL carries island arity RW harity x hv) hn) hw

variable (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ) (hΦslot : ∀ y : Σ s, Fin ((C.datum f conj).slots s), y.1 ∈ Φ)

include hτ hτΦ hΦslot in
/-- **The twist of every visit of the walk of a core is a label congruence on the domain** (Lemma 14.36: the value
of a group word read coordinatewise; Lemmas 12.4 and 14.36): its stored list at the twist of the visit is the value
of a fixed free word at the stored lists (`routeCore_twistLists`), and the code of the image of every slot under
that value carries the combination of three cast tuples to the combination of their codes (`slotCode_combine`),
every slot being of a sort of the frame. -/
theorem routeCore_twist_congruent (x : Context) {v : CoreVisit.Of (𝕎𝕂 x)} {t : ℕ}
    (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v.row t)
    {cl U : CExpr (C₀.datum f conj).signature} (hn : v.row.node = .comp cl U) {leafL : ℕ → Bool}
    {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of (𝕎𝕂 x)}
    (hw : WalkVisits carriesC (isLeafC leafL) (fun v : CoreVisit.Of (𝕎𝕂 x) => v.row.node)
      (CoreVisit.armCL (𝕎𝕂 x)) (CoreVisit.armCR (𝕎𝕂 x)) (CoreVisit.armTL (𝕎𝕂 x)) (CoreVisit.armTR (𝕎𝕂 x))
      (CoreVisit.armCR (𝕎𝕂 x) v cl U) w) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) w.tw := by
  obtain ⟨-, W, -, -, hW⟩ := routeCore_twistLists C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel
    Φ words op hop couponOutL carries island arity RW harity hτ x hv hn hw
  have hDx : PreservesRelation op (𝔻 x) := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD
  have hleaf := fun z (hz : (RW x).D z) => textLeaves_liftLeaf (routeLiftedU C f conj s C₀) X (RW x).ws (RW x).outP
    (RW x).houtP (RW x).hE code M hq Φ τ hτΦ (RW x).π (RW x).hτπ (RW x).hπ (RW x).G (RW x).hΦ words ((RW x).hdec z hz)
    ((RW x).hDt z hz)
  refine labelCongruence_of_twSlotList τ hDx w.tw w.s (fun a => listValue τ (𝕃𝕍 x) a W) hW
    (fun y => Fin.castLE hq ((C.datum f conj).globalSlot y))
    (fun _ _ e => (C.datum f conj).globalSlot_injective (Fin.castLE_injective hq e)) ?_
  intro y a₁ a₂ a₃ h₁ h₂ h₃
  exact (routeLiftedU C f conj s C₀).slotCode_combine laws hq (RW x).e₀ (CExpr.selectOf X (RW x).ws (RW x).hE) Φ τ
    (occTwist (routeLiftedU C f conj s C₀) X (RW x).ws (RW x).outP (RW x).hE M) (RW x).π (RW x).hτπ (RW x).hπ (RW x).G
    (RW x).hΦ words hτ.one hop (RW x).closed (RW x).dflt (RW x).D (RW x).hD
    (fun z => liftLeaf (routeLiftedU C f conj s C₀) code (RW x).outP (RW x).c (List.ofFn ((RW x).cz z))) hleaf
    (W, Sum.inr y) (fun _ _ => hΦslot _) ((𝕔 x) a₁) ((𝕔 x) a₂) ((𝕔 x) a₃) h₁ h₂ h₃

end CoreWalks

end SymPlGH.Record.Direct
