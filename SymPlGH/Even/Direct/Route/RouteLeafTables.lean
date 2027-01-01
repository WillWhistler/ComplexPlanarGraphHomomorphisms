module

public import SymPlGH.Even.Direct.Route.RouteLeafKinds
public import SymPlGH.Evaluation.Odd.Record.Row.RowTransportBlocks
public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords

/-!
# The blocks of the table entries of the walk at the route

Lemma 14.36 (a transport is a node of kind F whose child is the bent strip),
Section 14 (the list-`1` table of the route: the transports, COPY of the rail words, the strips and the island cores),
with the quotient lemma (Lemma 12.4).

A property of the nodes of a text passed to the arms of its composites off the island cores and to the arms of its
tensor products holds at every node reached from a root where it holds (`RowVisits.node_of_root`). At a table entry of
the walk whose label is the transport label, the block of the transport (`tableLeafBlk`) denotes the support and the
output classes of the entry when its support at a reached column is the union over the slots of the old current and the
directions of the bent strip passing the read table, the fibres of the slots and of the directions are definitions
before the block, and the output classes are the entries of the word table of its output (`routeLeaves_transport`);
it has the width of a row and is a union (`length_tableLeafBlk`, `tableLeafBlk_unions`).
When the table entries of the walk are no island core and no COPY, and every entry of the expansion at such a label is
a transport, every table entry of the walk is a transport (`routeLeaves_table`, the hypothesis `hLT` of
`routeLeaves_dispatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open PlanarCounting.Statement (ExactFieldPresentation)

section Invariant

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **A property passed to the arms of the composites off the island cores and of the tensor products holds at every
node reached from a root where it holds.** -/
theorem RowVisits.node_of_root (P : CExpr S → Prop)
    (hcomp : ∀ f g, island (.comp f g) = false → P (.comp f g) → P f ∧ P g)
    (htensor : ∀ f g, P (.tensor f g) → P f ∧ P g) {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (h : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) (h₀ : P v₀.node) : P v.node := by
  induction h with
  | root => exact h₀
  | compL _ hn hi ih =>
      rw [hn] at ih
      exact (hcomp _ _ (Bool.or_eq_false_iff.mp hi).1 ih).1
  | compR _ hn hi ih =>
      rw [hn] at ih
      exact (hcomp _ _ (Bool.or_eq_false_iff.mp hi).1 ih).2
  | tensorL _ hn ih =>
      rw [hn] at ih
      exact (htensor _ _ ih).1
  | tensorR _ hn ih =>
      rw [hn] at ih
      exact (htensor _ _ ih).2

end Invariant

section Blocks

variable {r₀ : ℕ} (nb nC : ℕ)

/-- **The block of a table entry of the walk**: the block of the transport at the right lift `ρ` of the entry, with
the test `okT`, the fibres `fA` of the slots of the old current and `fB` of the directions at its node and its root
token, and the entries `oIdx` of the word table of its output. -/
def tableLeafBlk {Context H CE : Type} (reach : H → Fin nb → Prop) (mT : Context → CE → ℕ) {nP : ℕ}
    (okT : ∀ x c, Fin nb → Fin (mT x c) → Fin nP → Prop) (fA : ∀ x c, ℕ → Fin (mT x c) → ℕ)
    (fB : Context → ℕ → Fin nb → Fin nP → ℕ) (oIdx : Context → ℕ → Fin nb → Fin nC → ℕ) (x : Context) (c : CE)
    (tok _off : ℕ) (ρ _σ : H) : SymPlGH.Evaluation.Summation.FoldDefs r₀ :=
  transportBlock nb nC (reach ρ) (okT x c) (fA x c tok) (fB x tok) (oIdx x tok)

end Blocks

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Words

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
  (hq : (C.datum f conj).slotWidth ≤ q) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ textLabelCount (C.datum f conj))
  (hrL : ∀ a, readers a ≤ textLabelCount (C.datum f conj)) (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  (wsOf : MacroState → WordProgram) (cOf : MacroState → CExpr (C₀.datum f conj).signature)
  {Context : Type} (st : Context → MacroState)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL M τ
    X Asel Φ words op hop couponOutL carries island)
  (harity : ∀ x, textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf (st x) =
    ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
      (CExpr.selectOf X (RW x).ws (RW x).hE) j)
  (WL : WordLines M) (hsize : ∀ b, 0 < M.size b)
  (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
  (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
  {r₀ : ℕ}


set_option hygiene false in
/-- The arity of the record of the text at a context. -/
local notation "𝔞" => fun x => textBlockArity C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) X wsOf cOf
  (st x)
set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd hrL
  M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq (textLabelCode (C.datum f conj)) hrd
  hrL M τ X Asel Φ words op hop couponOutL carries island 𝔞 RW harity x
set_option hygiene false in
/-- The visible classes of the reached pairs of the route. -/
local notation "𝒱" => (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleReached readers hreaders M hA hT hL

variable (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1) (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
  (lab : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin r₀) (pre : Context → FoldDefs r₀)
  (idxIn idxOut : Context → ℕ → Fin M.blocks → Fin (𝒱).classes → ℕ)

section Rules

set_option hygiene false in
/-- The visited nodes of the walk at the cast tuples. -/
local notation "𝕍" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (𝔞 x) → Fin q)
  (fun z => ((𝔸 x) z).Sel) (textLabelCount (C.datum f conj))

variable
  (hIn : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (RW x).ws v.node = some (E, qs) → ∀ col K z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (idxIn x (EvenProg.rootAt t v.node) col K) z ↔
          (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ (𝔻 x) z ∧
            (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((𝔸 x) z).den (v.σ z))
              (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) col).bind
                ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ)) = some K))
  (hOut : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsWordNode v.node →
    ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
      CExpr.expandVars X (RW x).ws v.node = some (E, qs) → ∀ col K z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (idxOut x (EvenProg.rootAt t v.node) col K) z ↔
          (routeLiftedU C f conj s C₀).Reached M v.ρ col ∧ (𝔻 x) z ∧
            (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
              (v.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) z)
              (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) col).bind
                ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ)) = some K))
  (hInLt : ∀ x t col K, idxIn x t col K < (pre x).length) (hOutLt : ∀ x t col K, idxOut x t col K < (pre x).length)


set_option hygiene false in
/-- The visited nodes of the walk at the tuples of the route. -/
local notation "𝕌" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
  (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
  (textLabelCount (C.datum f conj))

set_option hygiene false in
/-- The block of the table entries of the walk at the tests, the fibres and the word tables of the outputs. -/
local notation "𝔗" => tableLeafBlk (r₀ := r₀) M.blocks (𝒱).classes
  (fun ρ col => (routeLiftedU C f conj s C₀).Reached M ρ col) mT okT fA fB idxOut

variable {nP : ℕ} (trLabel : ℕ) (mT : Context → CExpr (C₀.datum f conj).signature → ℕ)
  (okT : ∀ x c, Fin M.blocks → Fin (mT x c) → Fin nP → Prop)
  (fA : ∀ x c, ℕ → Fin (mT x c) → ℕ) (fB : Context → ℕ → Fin M.blocks → Fin nP → ℕ)
  (Pv : ∀ x (v₁ : 𝕌 x), Fin (mT x v₁.node) → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Prop)
  (dirv : ∀ x, (𝕌 x) → Fin M.blocks → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Fin (nP + 1))
  (hRuleT : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col z,
        v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
            (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
          (RW x).D z ∧ (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
            ∃ a b, Pv x v₁ a z ∧ dirv x v₁ col z = b.castSucc ∧ okT x v₁.node col a b)
  (hFA : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ a z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (fA x v₁.node (EvenProg.rootAt t v₁.node) a) z ↔
          Pv x v₁ a ((𝕔 x) z)))
  (hFD : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col b z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (fB x (EvenProg.rootAt t v₁.node) col b) z ↔
          dirv x v₁ col ((𝕔 x) z) = b.castSucc))
  (hFALt : ∀ x c t a, fA x c t a < (pre x).length) (hFBLt : ∀ x t col b, fB x t col b < (pre x).length)

end Rules

end Words

end SymPlGH.Record.Direct
