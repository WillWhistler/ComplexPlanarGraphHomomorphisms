module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreTwists
public import SymPlGH.Evaluation.Odd.Record.Core.CoreVisitTopLists

/-!
# The top labels and the twists of the visits of the cores of the route are label congruences

Lemma 14.36 (the direction fibres at a column are the fibres of `z -> (r, tau, h)`, congruences by the label rules
and the fixed coordinates of Lemma 14.37; the same holds for the value `h(z)` in `G` of a group word, read
coordinatewise), Section 14, with Lemma 12.4.

At a context, a walk of the island cores on the tuples of the record with the codes, the action, the permutations and
the word program of the walk of the text (whatever its selection algebras) starts at a node of the text that expands
and carries the stored lists of its occurrences at the leaves read from the codes of the cast tuples. At the second arm
of its composite the stored lists are those of the visit (`CoreTwistLists.armCR_of`); the codes of the images of the
slots under the values of free words at these lists combine (`slotCode_combine`), so the twist and the top label of
every visit reached are label congruences on the domain (`routeCore_twTop_congruent`, from
`coreVisit_twTop_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Leaves

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) {d m : ℕ} {code : R'.Perms ↪ Fin d} {act : H → R'.Perms → R'.Perms}
  {inProgram outP : CExpr R.signature → H} {ws : WordProgram} {readers : Fin R.letters → ℕ}
  {mv : R'.Perms → H → List (Σ a : Fin R.letters, Fin (readers a)) → List (Σ a : Fin R.letters, Fin (readers a))}
  {AL : (Fin m → Fin d) → LiftSelAlg R.letters readers R'.Perms H mv}
  {HoutL : (z : Fin m → Fin d) → CExpr R.signature → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin R.signature.coupons → Bool} {island : CExpr R.signature → Bool}

/-- **The nodes reached from a root on the tuples of codes carry the stored lists of their occurrences**, read on
any tuples through a map to the codes (the stored permutation of a list): from the base of the root at the leaves
read from the codes (`leavesAt_liftLeaf`, `RowVisits.leavesAt`). -/
theorem rowVisits_leavesAt_comap {c : CExpr R.signature} {off : ℕ} {σ₀ : ∀ z, (AL z).Sel}
    {v : RowVisit R.signature H (Fin m → Fin d) (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island ⟨c, off, 1, fun z => List.ofFn z, σ₀⟩ v)
    {Z' : Type} (φ : Z' → Fin m → Fin d) (D' : Z' → Prop) :
    ∃ vb, LeavesAt T code outP (fun a => liftLeaf T code outP c (List.ofFn (φ a))) D' v.node v.ρ
      (fun a => v.y (φ a)) vb := by
  obtain ⟨vb, h⟩ := RowVisits.leavesAt hv (leavesAt_liftLeaf T outP code (fun _ : Fin m → Fin d => True)
    (fun z => List.ofFn z))
  exact ⟨vb, fun a _ => h (φ a) trivial⟩

end Leaves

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

set_option hygiene false in
/-- The leaves read from the codes of the cast tuples of a context. -/
local notation "𝕃𝕍" x => fun a => liftLeaf (routeLiftedU C f conj s C₀) code (RW x).outP (RW x).c
  (List.ofFn ((RW x).cz ((𝕔 x) a)))

variable (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ) (hΦslot : ∀ y : Σ s, Fin ((C.datum f conj).slots s), y.1 ∈ Φ)

include hτ hτΦ hΦslot in
/-- **The codes of the slots under the values of free words at the stored lists of a context combine**
(Lemmas 14.36 and 14.37): `slotCode_combine` at the leaves read from the codes of the cast tuples,
the domain of the text
read by its layout at the leaves (`textLeaves_liftLeaf`), every slot being of a sort of the frame. -/
theorem routeLeaves_slotCode_combine (x : Context) (W : FreeGroup ℕ) (y : Σ s, Fin ((C.datum f conj).slots s))
    (a₁ a₂ a₃ : Fin (arity x) → Fin q) (h₁ : (𝔻 x) a₁) (h₂ : (𝔻 x) a₂) (h₃ : (𝔻 x) a₃) :
    Fin.castLE hq ((C.datum f conj).globalSlot (listValue τ (𝕃𝕍 x) (fun i => op (a₁ i) (a₂ i) (a₃ i)) W y)) =
      op (Fin.castLE hq ((C.datum f conj).globalSlot (listValue τ (𝕃𝕍 x) a₁ W y)))
        (Fin.castLE hq ((C.datum f conj).globalSlot (listValue τ (𝕃𝕍 x) a₂ W y)))
        (Fin.castLE hq ((C.datum f conj).globalSlot (listValue τ (𝕃𝕍 x) a₃ W y))) := by
  have hleaf := fun z (hz : (RW x).D z) => textLeaves_liftLeaf (routeLiftedU C f conj s C₀) X (RW x).ws (RW x).outP
    (RW x).houtP (RW x).hE code M hq Φ τ hτΦ (RW x).π (RW x).hτπ (RW x).hπ (RW x).G (RW x).hΦ words ((RW x).hdec z hz)
    ((RW x).hDt z hz)
  exact (routeLiftedU C f conj s C₀).slotCode_combine laws hq (RW x).e₀ (CExpr.selectOf X (RW x).ws (RW x).hE) Φ τ
    (occTwist (routeLiftedU C f conj s C₀) X (RW x).ws (RW x).outP (RW x).hE M) (RW x).π (RW x).hτπ (RW x).hπ (RW x).G
    (RW x).hΦ words hτ.one hop (RW x).closed (RW x).dflt (RW x).D (RW x).hD
    (fun z => liftLeaf (routeLiftedU C f conj s C₀) code (RW x).outP (RW x).c (List.ofFn ((RW x).cz z))) hleaf
    (W, Sum.inr y) (fun _ _ => hΦslot _) ((𝕔 x) a₁) ((𝕔 x) a₂) ((𝕔 x) a₃) h₁ h₂ h₃

include hτ hτΦ hΦslot in
/-- **The twist and the top label of every visit of a walk of a core of a context are label congruences on the
domain** (Lemmas 12.4 and 14.36), for a walk on the tuples of the record with the codes, the
action, the permutations and the word program of the walk of the text, from the second arm of a composite whose node
expands and carries the stored lists of its occurrences at the leaves read from the codes of the cast tuples. -/
theorem routeCore_twTop_congruent (x : Context)
    {mv : (C.datum f conj).Perms → Equiv.Perm V → List (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) →
      List (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a))}
    {Wk : CoreWalk (C.datum f conj) (C₀.datum f conj).signature (Equiv.Perm V) d mv (Fin (arity x) → Fin q)}
    (hact : Wk.act = act) (hinP : Wk.inProgram = (RW x).inProgram) (houtP : Wk.outP = (RW x).outP) (hws : Wk.ws = (RW x).ws)
    {v : CoreVisit.Of Wk}
    (hE : ∃ (E : Σ u v, OExpr (C₀.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars X Wk.ws v.row.node = some (E, ps))
    (hL : ∃ vb, LeavesAt (routeLiftedU C f conj s C₀) Wk.code Wk.outP (𝕃𝕍 x) (𝔻 x) v.row.node v.row.ρ v.row.y vb)
    {cl U : CExpr (C₀.datum f conj).signature} (hn : v.row.node = .comp cl U) {leafL : ℕ → Bool}
    {carriesC : Fin (C₀.datum f conj).signature.coupons → Bool} {w : CoreVisit.Of Wk}
    (hw : CoreReached Wk leafL carriesC (CoreVisit.armCR Wk v cl U) w) :
    SymPlGH.Core.LabelCongruence op (𝔻 x) w.tw ∧
      SymPlGH.Core.LabelCongruence op (𝔻 x) (CoreVisit.topOf Wk w) := by
  have hDx : PreservesRelation op (𝔻 x) := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD
  have hact' : ∀ t g, τ t * (C.datum f conj).slotSigma g = (C.datum f conj).slotSigma (Wk.act t g) * τ t := by
    rw [hact]; exact hτ.act
  have hinP' : ∀ (c : CExpr (C₀.datum f conj).signature) {E : Σ u v, OExpr (C₀.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
        Wk.inProgram c = wordPerm (routeLiftedU C f conj s C₀).σ E.1 := by
    intro c E ps h
    rw [hws] at h
    rw [hinP]
    exact (RW x).hinP c h
  have houtP' : ∀ (c : CExpr (C₀.datum f conj).signature) {E : Σ u v, OExpr (C₀.datum f conj).signature u v}
      {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
        Wk.outP c = wordPerm (routeLiftedU C f conj s C₀).σ E.2.1 := by
    intro c E ps h
    rw [hws] at h
    rw [houtP]
    exact (RW x).houtP c h
  have hleafU : ∀ c : CExpr (C₀.datum f conj).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
        CExpr.expandVars X Wk.ws c = some (E, ps) →
          wordPerm (routeLiftedU C f conj s C₀).σ E.1 = wordPerm (routeLiftedU C f conj s C₀).σ E.2.1 := by
    intro c hc hk E ps h
    rw [hws] at h
    exact wordPerm_eq_of_untwisted E.2.2 ((RW x).hunt c hc hk h)
  have h₀ := CoreTwistLists.armCR_of (Wk := Wk) (T := routeLiftedU C f conj s C₀) (τ := τ) (leafV := 𝕃𝕍 x)
    (D := 𝔻 x) (X := X) hτ.mul hE hL hn
  exact coreVisit_twTop_congruent hτ.mul hact' hinP' houtP' hleafU hDx
    (fun y => Fin.castLE hq ((C.datum f conj).globalSlot y))
    (fun _ _ e => (C.datum f conj).globalSlot_injective (Fin.castLE_injective hq e))
    (fun W y a₁ a₂ a₃ h₁ h₂ h₃ => routeLeaves_slotCode_combine C f conj s laws C₀ A act readers hreaders hq code hrd
      hrL M τ X Asel Φ words op hop couponOutL carries island arity RW harity hτ hτΦ hΦslot x W y a₁ a₂ a₃ h₁ h₂ h₃)
    h₀ hw

end CoreWalks

end SymPlGH.Record.Direct
