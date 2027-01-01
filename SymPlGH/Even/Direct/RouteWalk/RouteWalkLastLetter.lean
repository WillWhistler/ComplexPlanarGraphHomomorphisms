module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTables

/-!
# The last letter of the input of a transport of the walk

See Lemma 14.36 (at a transport the input ends with the old current).

At a table node visited by the walk whose source port word ends with the current `N₀`, the input selection on the
domain ends with a leg of the letter of `N₀` (`RouteWalkAt.table_lastLetter`): the last input letter of a transport
is its end letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Walk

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


variable {C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL carries
  island}

variable (W : RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island)
  (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1)

include hpos hcount hτ hΦall hτΦ couponLetters hact1 in
/-- **The input of a table node visited by the walk ends with a leg of the letter of the last current** of its source
port word, on the domain. -/
theorem RouteWalkAt.table_lastLetter
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (RouteTuples C f conj s laws C₀ hq X W.ws W.hE)
      (fun z => (W.AL z).Sel) d) {t : ℕ}
    (hv : RowVisitsAt code act W.inProgram W.outP W.ws W.AL W.HoutL carries island W.root v t) {l : ℕ} {p p' : ℕ × Bool}
    (hn : v.node = .table l p p') {Y₀ : Word} {N₀ : ℕ} (hp : portWordAt W.ws p = Y₀ ++ [(N₀, false)])
    (z : RouteTuples C f conj s laws C₀ hq X W.ws W.hE) (hz : W.D z) :
    ((W.AL z).den (v.σ z)).getLast?.map Sigma.fst = some (X.letterOf (N₀, false)) := by
  obtain ⟨_, -, -, -, hlet, -⟩ := W.table hpos hcount hτ hΦall hτΦ couponLetters hact1 v hv hn
  have h : ((W.AL z).den (v.σ z)).map Sigma.fst = (Y₀ ++ [(N₀, false)]).map X.letterOf := by
    rw [← hp]
    exact hlet z hz
  rw [← List.getLast?_map, h]
  simp

end Walk

end SymPlGH.Record.Direct
