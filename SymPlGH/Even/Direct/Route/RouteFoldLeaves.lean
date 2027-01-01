module

public import SymPlGH.Even.Direct.Route.RouteLeavesFinal
public import SymPlGH.Even.Direct.Route.RouteLeavesLF
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeaves
public import SymPlGH.Even.Direct.Route.RouteLeafBlockP

/-!
# The leaf blocks of the fold of the support at the route

Lemma 14.36, with the quotient lemma, Lemma 12.4.

The block of a leaf of the walk at the route (`routeLeafBlk`) is, at a leaf of kind F, the template of the leaf placed
at the first fibre of the legs of its root token (`routeLeafBlkF`); at an identity, a read cup and a read cap the block
of the keys of its word tables after their bases; at a transport the block of a fixed shape over the fibres of the
slots after a base `bA` and of the directions passing the test after a base `bO`; at an island core the block of its
core. With the labels of the three segments, the third the legs, then the last letters and the directions, then the
root, and the further definitions after the fibres of the readings, these blocks denote the supports and the output
classes of the leaves (`routeFoldLeaves`, the field `leaves` of the fold): the leaves of kind F by their legs
(`routeLeaves_hLF`), the island cores by their data (`routeLeaves_core`), the others by `routeLeaves_final`. They have
the width of a row (`length_routeFoldLeafBlk`) and are unions (`routeFoldLeafBlk_unions`).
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
/-- The block of a fixed shape of the table entries of the walk at the fibres and the word tables of the outputs. -/
local notation "𝔗" => tableLeafBlkT (r₀ := r₀) M.blocks (𝒱).classes dS nP fA fO idxOut

variable {nP : ℕ} (trLabel : ℕ) (mT : Context → CExpr (C₀.datum f conj).signature → ℕ) (dS : ℕ)
  (hmT : ∀ x c, mT x c ≤ dS)
  (okT : ∀ x (v₁ : 𝕌 x), Fin M.blocks → Fin (mT x v₁.node) → Fin nP → Prop)
  (fA : Context → ℕ → Fin dS → ℕ) (fO : Context → ℕ → Fin M.blocks → Fin dS → Fin nP → ℕ)
  (Pv : ∀ x (v₁ : 𝕌 x), Fin (mT x v₁.node) → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Prop)
  (dirv : ∀ x, (𝕌 x) → Fin M.blocks → RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Fin (nP + 1))
  (isTr : (x : Context) → ℕ → Bool)
  (hRuleT : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col z,
        v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
            (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
          (RW x).D z ∧ (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
            ∃ a b, Pv x v₁ a z ∧ dirv x v₁ col z = b.castSucc ∧ okT x v₁ col a b)
  (hFA : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ (a : Fin dS) z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (fA x (EvenProg.rootAt t v₁.node) a) z ↔
          ∃ h : a.val < mT x v₁.node, Pv x v₁ ⟨a, h⟩ ((𝕔 x) z)))
  (hFO : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col (a : Fin dS) b z, (𝔻 x) z →
        (FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) (fO x (EvenProg.rootAt t v₁.node) col a b) z ↔
          dirv x v₁ col ((𝕔 x) z) = b.castSucc ∧ ((routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
            ∃ h : a.val < mT x v₁.node, okT x v₁ col ⟨a, h⟩ b)))
  (hisTr : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' →
        isTr x (EvenProg.rootAt t v₁.node) = true)
  (hFALt : ∀ x t, isTr x t = true → ∀ a, fA x t a < (pre x).length)
  (hFOLt : ∀ x t, isTr x t = true → ∀ col a b, fO x t col a b < (pre x).length)

variable {bits : BitEncoding Context}
  (markersP : Program Context (List Unit) bits (listBitEncoding unitBitEncoding)) (Vals : List (Fin r₀))
  (labL : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin r₀)
  (queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r₀) (labelQueryBits bits q) (finBitEncoding r₀))
  (read : ∀ x ℓ (a : Fin (𝔞 x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = labL x ℓ a)
  {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}
  (W Ls Dg Rt : LabelSegment bits q r₀ 𝔞) (Kc : DescLabels bits q r₀ 𝔞 eΔ eΘ) (rest : Context → FoldDefs r₀)
  (By Kd : ℕ)

set_option hygiene false in
/-- The third segment of the labels: the legs, then the last letters and the directions, then the root. -/
local notation "𝔉" => ((uniformSegment markersP Vals labL queryP read).append (Ls.append Dg)).append Rt

/-- **The block of a leaf of kind F** (Lemma 14.36): the template of the leaf at its right lift placed at the
first fibre of the legs of its root token, `By + Kd` legs per token with the values `Vals`. -/
abbrev routeLeafBlkF (x : Context) (c : CExpr (C₀.datum f conj).signature) (t _off : ℕ) (ρ _σ : Equiv.Perm V) :
    FoldDefs r₀ :=
  EvenProg.placeTemplate ((thirdFibreBaseProgram W Kc.segment).run x + t * (By + Kd) * Vals.length) 0
    (leafTmplF WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
      (textLabelCode (C.datum f conj)) hrL X 𝒱 By ρ c Vals (By + Kd))

set_option hygiene false in
/-- The blocks of the leaves of kind F. -/
local notation "𝔅𝔉" => routeLeafBlkF (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
  (act := act) (readers := readers) (hreaders := hreaders) (hq := hq) (hrL := hrL) (M := M) (X := X)
  (couponOutL := couponOutL) (wsOf := wsOf) (cOf := cOf) (st := st) (WL := WL) (hsize := hsize) (hA := hA) (hT := hT)
  (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL) (Vals := Vals) (W := W) (Kc := Kc) (By := By)
  (Kd := Kd)

/-- **The blocks of the leaves at the route have the width of a row** when those of the island cores do. -/
theorem length_routeFoldLeafBlk (bA bO baseIn baseOut : Context → ℕ → ℕ)
    (bC : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀)
    (hC : ∀ x c t off ρ σ, (bC x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes) (x : Context)
    (c : CExpr (C₀.datum f conj).signature) (t off : ℕ) (ρ σ : Equiv.Perm V) :
    (routeLeafBlk M.blocks (𝒱).classes dS nP island 𝔅𝔉 bC bA bO baseOut baseIn baseOut x c t off ρ σ).length =
      rowWidth M.blocks (𝒱).classes :=
  length_routeLeafBlk bA bO baseOut baseIn baseOut (fun _ c _ _ ρ _ => length_placeTemplate_leafTmplF (C := C)
      (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act) (readers := readers)
      (hreaders := hreaders) (hrL := hrL) (M := M) (X := X) (couponOutL := couponOutL) (WL := WL) (hsize := hsize)
      (hA := hA) (hT := hT) (mate := mate)
      (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL) _ 0 By (By + Kd) Vals ρ c) hC x c t off ρ σ

end Rules

end Words

end SymPlGH.Record.Direct
