module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreCover

/-!
# The labels of the island cores of the route are label congruences

Lemmas 12.4 and 14.36.

At the facts of the read descriptors of the island cores at every context (`RouteCoreHData`), the label of every read
descriptor is a label congruence on the domain of the walk at the context (`routeCoreHData_labels_congruent`), the
labels of the descriptor segment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section CoreCover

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

set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The walk of the island cores at a context. -/
local notation "𝕎𝕂" x => routeRecordCoreWalk C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ
  words op hop couponOutL carries island arity RW harity x

set_option hygiene false in
/-- The turn tuples of the oracle of the walk of the text at the cast tuples of a context. -/
local notation "𝕋" x => fun (c : CExpr (C₀.datum f conj).signature) (off : ℕ) (_ : Equiv.Perm V)
  (a : Fin (arity x) → Fin q) => oracleTurns hrd Asel ((𝕆 x) a) c off

variable {Kmax Omax : ℕ} {eΞ : BitEncoding (CoreShape Kmax Omax)} {bits : BitEncoding Context} {r : ℕ} {Θ : Type}
  {eΘ : BitEncoding Θ} (Kd : DescLabels bits q r arity (stripDescBits eΞ) eΘ)
  {lawsE : (C.datum f conj).Laws} (ME : MoritaLines (C.datum f conj) lawsE) (hsizeE : ∀ b, 0 < ME.size b)
  (Λ : Type) [CommGroup Λ] (val : Λ →* L.Kˣ)

variable (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (hΦslot : ∀ y : Σ s, Fin ((C.datum f conj).slots s), y.1 ∈ Φ) (hpos : ∀ a, 0 < readers a)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k) (hact1 : ∀ t, act t 1 = 1)

include hcount hτ hΦall hτΦ hΦslot hpos couponLetters hact1 in
/-- **The labels of the read descriptors of the island cores of the route are label congruences**
(Lemmas 12.4 and 14.36; the labels of the field `hK` of the support witness) at the facts of its read descriptors at
every context (`routeCoreHData_cover`, `routeCoreLabelCover_congruent`; a turn of the root by
`routeCoreStart_turns_congruent`). -/
theorem routeCoreHData_labels_congruent
    (Hd : ∀ x, RouteCoreHData C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity Kd ME hsizeE Λ val x) :
    ∀ x, ∀ dsc ∈ Kd.readP.run x, SymPlGH.Core.LabelCongruence op (𝔻 x) (Kd.labR x dsc) := by
  intro x dsc hdsc
  rcases routeCoreHData_cover C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity Kd ME hsizeE Λ val x (Hd x) dsc hdsc with h | ⟨j, φ, hφ, hlab⟩
  · exact routeCoreLabelCover_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words
      op hop couponOutL carries island arity RW harity hcount hτ hΦall hτΦ hΦslot hpos couponLetters hact1 x h
  · refine labelCongruence_congr (preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD) hlab
      (labelCongruence_comp_inj hφ ?_)
    exact routeCoreStart_turns_congruent C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words
      op hop couponOutL carries island arity RW harity hcount hτ hΦall hτΦ x RowVisits.root j

end CoreCover

end SymPlGH.Record.Direct
