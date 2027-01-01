module

public import SymPlGH.Even.Direct.Route.RouteLeafKinds
public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafBlock

/-!
# The blocks of the island cores of the walk at the route

Lemma 14.36 (at an island core the support of the enlarged root row `u_c` of Lemma 14.37, and that of the column of
the island coefficient), Lemmas 14.36 and 14.37, with Lemma 12.4.

At an island core reached by the walk of the text at the cast tuples, the block of the core denotes its support and its
output classes, in the form of the island cores of the field `leaves` of the fold (`routeLeaves_core`), when the
labels are those of the three segments (`labelsLab`) and at every reached island core the block is the block of the
core with its data (`CoreLeafData`, at the support and the output classes of the node).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

set_option hygiene false in
/-- The visited nodes of the walk at the cast tuples. -/
local notation "𝕍" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (𝔞 x) → Fin q)
  (fun z => ((𝔸 x) z).Sel) (textLabelCount (C.datum f conj))

/-- **The blocks of the island cores reached by the walk denote their supports and their output classes**
(Lemma 14.36; the island cores of the field `leaves` of the fold), when the labels are those of the
three segments and at every reached island core and input permutation the block is the block of the core with its
data at the support and the output classes of the node (`CoreLeafData.denotesAt`). -/
theorem routeLeaves_core {bits : BitEncoding Context} {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}
    {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
    (W F : LabelSegment bits q r₀ 𝔞) (Kd : DescLabels bits q r₀ 𝔞 eΔ eΘ)
    (hlab : ∀ x, lab x = labelsLab W Kd.segment F x)
    (bC : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀)
    (hdata : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws
      (𝔸 x) (ℍ x) carries island (ℝ x) v t → (∃ g h, v.node = .comp g h ∧ island (.comp g h) = true) →
      ∀ σ : Equiv.Perm V, CoreLeafData (R := C.datum f conj) (M := M) (hsize := hsize) (Λ := Λ) (val := val)
        (n := (C₀.datum f conj).letters) (S := (C₀.datum f conj).signature) (H := Equiv.Perm V) (readers := readers)
        (d := textLabelCount (C.datum f conj)) (mv := (routeLiftedU C f conj s C₀).moveSel readers hreaders)
        W F Kd (fun x => 𝔻 x) x (pre x) (𝒱).classes
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z)
        (bC x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ)) :
    ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ g h, v.node = .comp g h ∧ island (.comp g h) = true) →
      ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x) (lab x) B (bC x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel := by
  intro x v t hv hisl σ B rel hrel hB hblk
  rw [hlab x] at hrel ⊢
  exact (hdata x v t hv hisl σ).denotesAt B rel hrel hB hblk

end Words

end SymPlGH.Record.Direct
