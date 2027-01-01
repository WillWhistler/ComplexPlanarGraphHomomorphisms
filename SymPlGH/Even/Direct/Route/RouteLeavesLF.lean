module

public import SymPlGH.Even.Direct.Route.RouteLeafKinds

/-!
# The leaves of kind F of the fold at the route

See Lemma 14.36 (at a fixed local node), with Lemma 12.4.

The block of an occurrence or a reader block of the walk is the template of its leaf placed at the first fibre of the
legs of its root token. With the third segment of the labels the legs (a uniform segment), then the
last letters and the directions, and then the root, these blocks denote the supports and the output classes of these
leaves (`routeLeaves_hLF`, the hypothesis `hLF` of `routeLeaves_final`, from `routeLeaves_kindF`); they have the
width of a row (`length_placeTemplate_leafTmplF`) and are unions (`placeTemplate_unions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Template

/-- **A placed template is a list of unions.** -/
theorem placeTemplate_unions {r₀ : ℕ} (a b : ℕ) (tmpl : List (List (List (Bool × ℕ)))) :
    ∀ df ∈ EvenProg.placeTemplate (r₀ := r₀) a b tmpl, df.2 = none := by
  intro df hdf
  simp only [EvenProg.placeTemplate, List.mem_map] at hdf
  obtain ⟨_, -, rfl⟩ := hdf
  rfl

end Template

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

section Rules

set_option hygiene false in
/-- The visited nodes of the walk at the cast tuples. -/
local notation "𝕍" x => RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (𝔞 x) → Fin q)
  (fun z => ((𝔸 x) z).Sel) (textLabelCount (C.datum f conj))

/-- **The blocks of the leaves of kind F have the width of a row**, wherever their template is placed. -/
theorem length_placeTemplate_leafTmplF (a b By B : ℕ) (Vals : List (Fin r₀)) (ρ : Equiv.Perm V)
    (c : CExpr (C₀.datum f conj).signature) :
    (EvenProg.placeTemplate (r₀ := r₀) a b (leafTmplF WL (routeLiftedU C f conj s C₀) readers hreaders
      (routeMat C₀ f conj) A act couponOutL hsize (textLabelCode (C.datum f conj)) hrL X 𝒱 By ρ c Vals B)).length =
      rowWidth M.blocks (𝒱).classes := by
  simp [EvenProg.placeTemplate, leafTmplF, leafTmpl, rowWidth]

include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 in
/-- **The blocks of the leaves of kind F of the walk denote their supports and their output classes** at the labels
of the fold of the route (Lemma 14.36; the hypothesis `hLF` of `routeLeaves_final`): `routeLeaves_kindF` with
the third segment the legs (a uniform segment), then the last letters and the directions `Ls.append Dg`, and then
the root segment `Rt`, the further definitions `rest` after the fibres of the readings. -/
theorem routeLeaves_hLF {bits : BitEncoding Context}
    (markersP : Program Context (List Unit) bits (listBitEncoding unitBitEncoding)) (Vals : List (Fin r₀))
    (labL : (x : Context) → ℕ → (Fin (𝔞 x) → Fin q) → Fin r₀)
    (queryP : Program ((Context × ℕ) × List (Fin q)) (Fin r₀) (labelQueryBits bits q) (finBitEncoding r₀))
    (read : ∀ x ℓ (a : Fin (𝔞 x) → Fin q), queryP.run ((x, ℓ), List.ofFn a) = labL x ℓ a)
    (W K Ls Dg Rt : LabelSegment bits q r₀ 𝔞) (rest : Context → FoldDefs r₀)
    (hd : textLabelCount (C.datum f conj) ≤ r₀)
    (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r₀) (By Kd : ℕ) (dl : Fin r₀)
    (hBy : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → nVars v.node ≤ By)
    (hKd : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → inLen (RW x).ws v.node ≤ Kd)
    (hlegs : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) →
      EvenProg.rootAt t v.node * (By + Kd) + (By + Kd) ≤ (markersP.run x).length)
    (hlab : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → ∀ j < By + Kd, ∀ z, (𝔻 x) z →
      labL x (EvenProg.rootAt t v.node * (By + Kd) + j) z =
        legValue By r₀ hd hs dl (v.y z) ((((𝔸 x) z).den (v.σ z)).take Kd) j)
    (hV : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram
        (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t →
      ((∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node) → ∀ j < By + Kd, ∀ z, (𝔻 x) z →
      labL x (EvenProg.rootAt t v.node * (By + Kd) + j) z ∈ Vals) :
    ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node →
      ∀ (_ : Equiv.Perm V) (B : ℕ) (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (fibreDefs id (labelsRds W K
          (((uniformSegment markersP Vals labL queryP read).append (Ls.append Dg)).append Rt) x) ++ rest x).length,
        rel j = FoldRel (𝔻 x) (fun _ _ => False)
          (labelsLab W K (((uniformSegment markersP Vals labL queryP read).append (Ls.append Dg)).append Rt) x)
          (fibreDefs id (labelsRds W K
            (((uniformSegment markersP Vals labL queryP read).append (Ls.append Dg)).append Rt) x) ++ rest x) j) →
      (fibreDefs id (labelsRds W K
          (((uniformSegment markersP Vals labL queryP read).append (Ls.append Dg)).append Rt) x) ++ rest x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x)
          (labelsLab W K (((uniformSegment markersP Vals labL queryP read).append (Ls.append Dg)).append Rt) x) B
          (EvenProg.placeTemplate ((thirdFibreBaseProgram W K).run x + EvenProg.rootAt t v.node * (By + Kd) * Vals.length) 0
            (leafTmplF WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrL X 𝒱 By v.ρ v.node Vals (By + Kd))) rel := by
  intro x v t hv hF _ B rel hrel hB hblk
  exact routeLeaves_kindF (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (hrd := hrd) (hrL := hrL) (M := M) (τ := τ) (X := X)
      (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
      (island := island) (wsOf := wsOf) (cOf := cOf) (st := st) (RW := RW) (harity := harity) (WL := WL)
      (hsize := hsize) (hA := hA) (hT := hT) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL)
      (hpos := hpos) (hcount := hcount) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ) (couponLetters := couponLetters)
      (hact1 := hact1) markersP Vals labL queryP read W K (Ls.append Dg) Rt rest hd hs By Kd dl hBy hKd hlegs hlab hV
      x v t hv hF B rel hrel hB hblk

end Rules

end Words

end SymPlGH.Record.Direct
