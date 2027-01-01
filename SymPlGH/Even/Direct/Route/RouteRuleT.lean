module

public import SymPlGH.Even.Direct.Route.RouteLastFibres
public import SymPlGH.Even.Direct.Route.RouteOkvLast

/-!
# The rule of the transports of the walk of the route in the form of the table leaves

See Lemma 14.36 (at a fixed local node over the bent strip, read off at the old current) and
Lemma 14.37, read at the lifts of the letters (Lemma 13.25).

The letter of the last current of the source port word of a table node (`tableEndLetter`). At a transport node of the
walk whose support at a column is the set of the tuples at which the input has the old current at a slot `sN`, the
direction of the bent strip at the column is a representative `r`, and the read table passes at the typed old current
at `sN` and at `r`, the support is the set of the tuples at which the last leg of the input is the code of a slot of
the letter of the last current, the direction is a representative, and the read table at that slot of the last letter
passes (`routeRuleT_of_rows`): the rule of the transports of the table leaves (`routeLeaves_final`) with the number of
slots the number of readers of the last letter, the slot read off the last leg of the input (`lastValue`), and the test
of the read table at the slots of the last letter (`OkvLast`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section EndLetter

variable {n : ℕ} {S : CouponSignature n}

/-- **The letter of the last current of the source port word of a table node** (the letter of the old current of a
transport); the letter of the current `0` at the other nodes. -/
def tableEndLetter (lo : Letter → Fin n) (ws : WordProgram) : CExpr S → Fin n
  | .table _ p _ => lo (lastCur (portWordAt ws p), false)
  | _ => lo (0, false)

/-- At a table node whose source port word is `Y₀` followed by the current `N₀`, the letter of the last current is the
letter of `N₀`. -/
theorem tableEndLetter_table (lo : Letter → Fin n) (ws : WordProgram) (l : ℕ) {p p' : ℕ × Bool} {Y₀ : Word}
    {N₀ : ℕ} (hp : portWordAt ws p = Y₀ ++ [(N₀, false)]) :
    tableEndLetter (S := S) lo ws (.table l p p') = lo (N₀, false) := by
  simp only [tableEndLetter, hp, lastCur_snoc]

end EndLetter

section Rule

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
  {Context : Type}
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (WL : WordLines M) (hsize : ∀ b, 0 < M.size b) (trLabel : ℕ) {nP : ℕ}

set_option hygiene false in
/-- The visited nodes of the walk at the tuples of the route. -/
local notation "𝕌" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
  (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel) d

/-- **The rule of the transports of the walk in the form of the table leaves** (Section 13 and Lemmas 14.36 and 14.37;
the hypothesis `hRuleT` of `routeLeaves_final`): when at every transport node of the walk with source port word `Y₀`
followed by the current `N₀` the support at a column is the set of the tuples of the domain at which the column is
reached at the lift, the input has the old current at a slot `sN`, the direction `dirv` is a representative `r`, and
`okT` passes at the typed old current at `sN` and `r`; when the source port words of the transport nodes end with a
current and the inputs on the domain have the letters of the source port words: the support is the set of the tuples
of the domain at which the column is reached, the last leg of the input is the code of a slot of the letter of the
last current (`tableEndLetter`), the direction is a representative, and the test of the read table at the slots of the
last letter (`OkvLast`) passes at the slot and the representative. -/
theorem routeRuleT_of_rows
    (dirv : ∀ x, (𝕌 x) → Fin M.blocks → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Fin (nP + 1))
    (okT : (Σ a : Fin (C.datum f conj).letters, Fin ((C.datum f conj).readerCount a)) → Fin M.blocks → Fin nP → Prop)
    {r : ℕ} (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r) (dl : Fin r)
    (hrows : ∀ x (v₁ : 𝕌 x) t, RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ (Y₀ : Word) (N₀ : ℕ),
        portWordAt (RW x).ws p = Y₀ ++ [(N₀, false)] → ∀ col z,
          v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              code hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
              ∃ (sN : Fin (readers (X.letterOf (N₀, false)))) (r' : Fin nP),
                (((RW x).AL z).den (v₁.σ z))[Y₀.length]? = some ⟨X.letterOf (N₀, false), sN⟩ ∧
                dirv x v₁ col z = r'.castSucc ∧
                okT ⟨(routeLiftedU C f conj s C₀).lo (wordPerm (routeLiftedU C f conj s C₀).σ (Y₀.map X.letterOf) *
                    leftLift (routeLiftedU C f conj s C₀).σ ((portWordAt (RW x).ws p).map X.letterOf) v₁.ρ)
                    (X.letterOf (N₀, false)), finCongr (hreaders _ _).symm sN⟩ col r')
    (hend : ∀ x (v₁ : 𝕌 x) t, RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' →
        ∃ (Y₀ : Word) (N₀ : ℕ), portWordAt (RW x).ws p = Y₀ ++ [(N₀, false)])
    (hlet : ∀ x (v₁ : 𝕌 x) t, RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ z, (RW x).D z →
        TSel.letters (((RW x).AL z).den (v₁.σ z)) = (portWordAt (RW x).ws p).map X.letterOf) :
    ∀ x (v₁ : 𝕌 x) t, RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col z,
        v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
            code hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
          (RW x).D z ∧ (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
            ∃ (a : Fin (readers (tableEndLetter X.letterOf (RW x).ws v₁.node))) (b : Fin nP),
              lastValue hs dl (((RW x).AL z).den (v₁.σ z)) =
                slotLegCode hs ⟨tableEndLetter X.letterOf (RW x).ws v₁.node, a⟩ ∧
              dirv x v₁ col z = b.castSucc ∧
              OkvLast (routeLiftedU C f conj s C₀) readers hreaders M.blocks nP okT
                (tableEndLetter X.letterOf (RW x).ws v₁.node) v₁.ρ col a b := by
  intro x v₁ t hv p p' hn col z
  obtain ⟨Y₀, N₀, hp⟩ := hend x v₁ t hv hn
  have hx : tableEndLetter X.letterOf (RW x).ws v₁.node = X.letterOf (N₀, false) := by
    rw [hn]
    exact tableEndLetter_table X.letterOf (RW x).ws trLabel hp
  have hlen : (RW x).D z → (((RW x).AL z).den (v₁.σ z)).length = Y₀.length + 1 := by
    intro hz
    have h := congrArg List.length (hlet x v₁ t hv hn z hz)
    rw [hp] at h
    simpa [TSel.letters] using h
  rw [hrows x v₁ t hv hn Y₀ N₀ hp col z, hx]
  constructor
  · rintro ⟨hz, hR, sN, r', hA, hB, hC⟩
    refine ⟨hz, hR, sN, r', (lastValue_eq_slotLegCode_iff hs dl (hlen hz) _).mpr hA, hB, ?_⟩
    rw [okvLast_word (routeLiftedU C f conj s C₀) readers hreaders M.blocks nP okT X.letterOf hp]
    exact ⟨sN.2, hC⟩
  · rintro ⟨hz, hR, a, b, hA, hB, hC⟩
    refine ⟨hz, hR, a, b, (lastValue_eq_slotLegCode_iff hs dl (hlen hz) _).mp hA, hB, ?_⟩
    rw [okvLast_word (routeLiftedU C f conj s C₀) readers hreaders M.blocks nP okT X.letterOf hp] at hC
    obtain ⟨_, hC'⟩ := hC
    exact hC'

end Rule

end SymPlGH.Record.Direct
