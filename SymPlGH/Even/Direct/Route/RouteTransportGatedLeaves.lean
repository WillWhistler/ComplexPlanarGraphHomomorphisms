module

public import SymPlGH.Even.Direct.Route.RouteFoldLeaves

/-! Table leaves proved on the carried-position domain. The output relation and direction
agreement are required only there. The other leaf kinds keep their existing proofs. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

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
  (Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop)
  (hsubD : ∀ x z, Dz x z → (𝔻 x) z)
  (hFO : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col (a : Fin dS) b z, (Dz x) z →
        (FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) (fO x (EvenProg.rootAt t v₁.node) col a b) z ↔
          dirv x v₁ col ((𝕔 x) z) = b.castSucc ∧ ((routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
            ∃ h : a.val < mT x v₁.node, okT x v₁ col ⟨a, h⟩ b)))
  (hisTr : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' →
        isTr x (EvenProg.rootAt t v₁.node) = true)
  (hFALt : ∀ x t, isTr x t = true → ∀ a, fA x t a < (pre x).length)
  (hFOLt : ∀ x t, isTr x t = true → ∀ col a b, fO x t col a b < (pre x).length)

include hOut hOutLt hmT hRuleT hFA hsubD hFO hisTr hFALt hFOLt in
/-- **The block of a fixed shape of a transport of the walk denotes its support and its output
classes** (Lemma 14.36; the
field `leaves` of the fold at the transports): its support at a reached column is the union over the slots `a`
of the old current and the directions `b` of the bent strip passing the read table (`hRuleT`), the slots padded to the
bound `dS`; the fibres of the slots are the definitions `fA` (`hFA`), the fibres of the directions passing the test at
the reached columns the definitions `fO` (`hFO`), and its output class is the entry of the word table of its output
(`hOut`). The root token of a transport is accepted by `isTr` (`hisTr`), and there the fibres lie in the definitions
(`hFALt`, `hFOLt`). -/
theorem routeLeaves_transportTGated (x : Context) {v : 𝕍 x} {t : ℕ}
    (hv : RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island
      (ℝ x) v t) {p p' : ℕ × Bool} (hn : v.node = .table trLabel p p') (σ : Equiv.Perm V) {B : ℕ}
    {rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop}
    (hrel : ∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j)
    (hB : (pre x).length ≤ B)
    (hblk : BlockRel M.blocks (𝒱).classes (rel := rel) B
      (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
        hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
      (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
        (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z)) :
    DenotesAt (Dz x) (lab x) B (𝔗 x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel := by
  have hsub := hsubD x
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  obtain ⟨E, qs, hE⟩ := expands_of_rowVisits (code := textLabelCode (C.datum f conj)) (act := act) (inProgram := (RW x).inProgram)
    (outP := (RW x).outP) (ws := (RW x).ws) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (carries := carries)
    (island := island) (X := X) (v₀ := (RW x).root) ⟨_, _, (RW x).hE⟩ v₁ hv₁.row_visits
  have hlift : permLift ((RW x).outP v₁.node) v₁.ρ = leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ := by
    rw [(RW x).houtP v₁.node hE]
    rfl
  have htr₁ : isTr x (EvenProg.rootAt t v₁.node) = true := hisTr x v₁ t hv₁ hn
  refine denotesAt_transportTBlock M.blocks (𝒱).classes
    (fun col (a : Fin dS) b => (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
      ∃ h : a.val < mT x v₁.node, okT x v₁ col ⟨a, h⟩ b)
    (fun (a : Fin dS) z => ∃ h : a.val < mT x v₁.node, Pv x v₁ ⟨a, h⟩ ((𝕔 x) z))
    (fun col z => dirv x v₁ col ((𝕔 x) z))
    (fA x (EvenProg.rootAt t v₁.node)) (fO x (EvenProg.rootAt t v₁.node))
    (idxOut x (EvenProg.rootAt t v₁.node))
    (fun a => lt_of_lt_of_le (hFALt x _ htr₁ a) hB) (fun col a b => lt_of_lt_of_le (hFOLt x _ htr₁ col a b) hB)
    (fun col K => lt_of_lt_of_le (hOutLt x _ col K) hB) hblk
    (fun col z => ?_)
    (fun a z hz => by
      rw [hrel _ (hFALt x _ htr₁ a)]
      rw [foldRel_sub hsub (pre x) _ z, and_iff_left hz]
      exact hFA x v₁ t hv₁ hn a z (hsub z hz))
    (fun col a b z hz => by
      rw [hrel _ (hFOLt x _ htr₁ col a b)]
      exact hFO x v₁ t hv₁ hn col a b z hz)
    (fun col K z => ?_)
  · have r := hRuleT x v₁ t hv₁ hn col ((𝕔 x) z)
    constructor
    · rintro ⟨hR₀, hz, hnz⟩
      obtain ⟨-, hR, a, b, hP, hd, hok⟩ := r.mp ⟨hR₀, hsub z hz, hnz⟩
      exact ⟨hz, ⟨a, lt_of_lt_of_le a.2 (hmT x _)⟩, b, ⟨a.2, hP⟩, hd, hR, a.2, hok⟩
    · rintro ⟨hz, a, b, ⟨h, hP⟩, hd, hR, h', hok⟩
      obtain ⟨hR₀, -, hnz⟩ := r.mpr ⟨hsub z hz, hR, ⟨a, h⟩, b, hP, hd, hok⟩
      exact ⟨hR₀, hz, hnz⟩
  · rw [hrel _ (hOutLt x _ col K), foldRel_sub hsub (pre x) _ z]
    constructor
    · intro h
      refine ⟨h.1, (hOut x _ t hv (by rw [hn]; trivial) hE col K z (hsub z h.1)).mpr ⟨h.2.1, hsub z h.1, ?_⟩, h.1⟩
      have h3 := h.2.2
      dsimp only [RowVisit.comap] at h3
      rw [hlift] at h3
      exact h3
    · rintro ⟨hz, h, -⟩
      obtain ⟨hR, -, hK⟩ := (hOut x _ t hv (by rw [hn]; trivial) hE col K z (hsub z hz)).mp h
      refine ⟨hz, hR, ?_⟩
      dsimp only [RowVisit.comap]
      rw [hlift]
      exact hK

include hOut hOutLt hmT hRuleT hFA hsubD hFO hisTr hFALt hFOLt in
/-- **The blocks of a fixed shape of the table entries of the walk denote their supports and their output classes**
(Lemmas 14.34 and 14.36; the hypothesis `hLT` of `routeLeaves_dispatchGated`): every table entry of the walk is a
transport, as for the blocks with the test in the block (`routeLeaves_table`), whose block denotes its support and its
output classes (`routeLeaves_transportTGated`). -/
theorem routeLeaves_tableTGated (coreL : ℕ → Bool) (copyL : ℕ) (coreT : CExpr (C₀.datum f conj).signature → Prop)
    (hcoreC : ∀ f g, island (.comp f g) = false → coreT (.comp f g) → coreT f ∧ coreT g)
    (hcoreT : ∀ f g, coreT (.tensor f g) → coreT f ∧ coreT g)
    (hcoreL : ∀ l p p', coreT (.table l p p') → coreL l = false) (hcore : ∀ x, coreT (RW x).root.node)
    (hcopy : ∀ x, CExpr.TablesAll (fun l _ _ => l ≠ copyL) (RW x).root.node)
    (htab : ∀ l u w, (X.table l u w).isSome = true → coreL l = false → l ≠ copyL → l = trLabel) :
    ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ l s u, v.node = .table l s u) → ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z) →
        DenotesAt (Dz x) (lab x) B (𝔗 x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel := by
  intro x v t hv ⟨l, p, p', hn⟩ σ B rel hrel hB hblk
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  have hn₁ : v₁.node = .table l p p' := hn
  obtain ⟨E, qs, hE⟩ := expands_of_rowVisits (code := textLabelCode (C.datum f conj)) (act := act) (inProgram := (RW x).inProgram)
    (outP := (RW x).outP) (ws := (RW x).ws) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (carries := carries)
    (island := island) (X := X) (v₀ := (RW x).root) ⟨_, _, (RW x).hE⟩ v₁ hv₁.row_visits
  have hsome : (X.table l (portWordAt (RW x).ws p) (portWordAt (RW x).ws p')).isSome = true := by
    rw [hn₁] at hE
    simp only [CExpr.expandVars] at hE
    cases h : X.table l (portWordAt (RW x).ws p) (portWordAt (RW x).ws p') with
    | none => rw [h] at hE; exact absurd hE (by simp)
    | some _ => rfl
  have hc : coreT v₁.node := RowVisits.node_of_root coreT hcoreC hcoreT hv₁.row_visits (hcore x)
  have hp : CExpr.TablesAll (fun l _ _ => l ≠ copyL) v₁.node :=
    RowVisits.node_of_root _ (fun _ _ _ h => h) (fun _ _ h => h) hv₁.row_visits (hcopy x)
  rw [hn₁] at hc hp
  have hl : l = trLabel := htab l _ _ hsome (hcoreL l p p' hc) hp
  subst hl
  exact routeLeaves_transportTGated C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop
      couponOutL
    carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL lab pre idxOut hOut hOutLt l mT dS hmT okT
    fA fO Pv dirv isTr hRuleT hFA Dz hsubD hFO hisTr hFALt hFOLt x hv hn σ hrel hB hblk

end Rules

end Words

end SymPlGH.Record.Direct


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
/-- The support of a visited node of the walk at the cast tuples on a domain. -/
local notation "𝕊" v => fun (D : (Fin (𝔞 x) → Fin q) → Prop) col z => RowVisit.suppAt WL (routeLiftedU C f conj s C₀)
  readers hreaders (routeMat C₀ f conj) A act couponOutL hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws
  (RW x).wp Asel (𝕆 x) (𝔸 x) D v col z

include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR hIn hOut hInLt hOutLt in
/-- **The blocks of the leaves of the walk by their kinds denote their supports and their output classes on a domain
`Dz` inside the domain of the walk** (Lemma 14.36; the field `leaves` of the fold on `Z_*`): the identities, the
leaves of kind F, the table entries and the island cores by the blocks of their kinds on the domain of the walk
(`routeLeaves_identity`, `hLF`, `hLT`, `hLC`), which pass to `Dz` (`denotesAt_sub`), the read cups and the read caps
by their word tables on `Dz` (`routeLeaves_cup`, `routeLeaves_cap`, their rules holding at the tuples of the gate
`Zg`), the kind of a leaf read by `leafBlk_cases`. -/
theorem routeLeaves_dispatchGated (Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop)
    (Zg : ∀ x, RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Prop)
    (hDzZ : ∀ x z, Dz x z → (𝔻 x) z ∧ Zg x ((𝕔 x) z))
    (bF bT bC : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀)
    (hlF : ∀ x c t off ρ σ, (bF x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hlT : ∀ x c t off ρ σ, (bT x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hlC : ∀ x c t off ρ σ, (bC x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hLF : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node →
      ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x) (lab x) B (bF x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
    (hLT : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ l s u, v.node = .table l s u) → ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z) →
        DenotesAt (Dz x) (lab x) B (bT x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
    (hLC : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ g h, v.node = .comp g h ∧ island (.comp g h) = true) →
      ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x) (lab x) B (bC x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
    (hCup : ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cup w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
                (v₁.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL
                  (RW x).HoutL z)
                (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) = some K))
    (hCap : ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cap w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((RW x).AL z).den (v₁.σ z))
                (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) = some K))
    : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsEvalLeaf carries island v.node → ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z) →
        DenotesAt (Dz x) (lab x) B (leafBlk island bF (fun x _ t _ _ _ => idBlock M.blocks (𝒱).classes (idxIn x t))
          (fun x _ t _ _ _ => wordNodeBlock M.blocks (𝒱).classes (idxOut x t) (idxOut x t))
          (fun x _ t _ _ _ => wordNodeBlock M.blocks (𝒱).classes (idxIn x t) (idxOut x t)) bT bC x v.node
          (EvenProg.rootAt t v.node) v.off v.ρ σ) rel := by
  intro x v t hv hl σ B rel hrel hB hblk
  have hsub : ∀ z, Dz x z → (𝔻 x) z := fun z hz => (hDzZ x z hz).1
  have hsv : ∀ col z, (𝕊 v) (Dz x) col z ↔ (𝕊 v) (𝔻 x) col z ∧ Dz x z := by
    intro col z
    simp only [RowVisit.suppAt, RowVisit.supp]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hsub z h2, h3⟩, h2⟩, fun ⟨⟨h1, _, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
  have hov : ∀ col K z, v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
      (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z ↔
        v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z ∧ Dz x z := by
    intro col K z
    simp only [RowVisit.outCls]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hsub z h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  refine leafBlk_cases (P := fun blk => DenotesAt (Dz x) (lab x) B blk rel) x v.node (EvenProg.rootAt t v.node) v.off
    v.ρ σ hl
    (fun h => denotesAt_sub hsub M.blocks (𝒱).classes hB (hlF _ _ _ _ _ _) hsv hov
      (fun rel' hrel' hblk' => hLF x v t hv h σ B rel' hrel' hB hblk') hrel hblk)
    (fun ⟨w, hw⟩ => denotesAt_sub hsub M.blocks (𝒱).classes hB (length_unionBlock _ _ _ _) hsv hov
      (fun rel' hrel' hblk' => routeLeaves_identity (C := C) (f := f) (conj := conj) (s := s) (laws := laws)
        (C₀ := C₀) (A := A) (act := act) (readers := readers) (hreaders := hreaders) (hq := hq) (hrd := hrd)
        (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop)
        (couponOutL := couponOutL) (carries := carries) (island := island) (wsOf := wsOf) (cOf := cOf) (st := st)
        (RW := RW) (harity := harity) (WL := WL) (hsize := hsize) (hA := hA) (hT := hT) (mate := mate) (hA1 := hA1)
        (hf₀ := hf₀) (hf := hf) (hL := hL) (lab := lab) (pre := pre) (hpos := hpos) (hcount := hcount) (hτ := hτ)
        (hΦall := hΦall) (hτΦ := hτΦ) (couponLetters := couponLetters) (hact1 := hact1) (hR := hR)
        (idxIn := idxIn) (hIn := hIn) (hInLt := hInLt) x hv hw hrel' hB hblk') hrel hblk)
    (fun ⟨w, hw⟩ => ?_) (fun ⟨w, hw⟩ => ?_)
    (fun h => hLT x v t hv h σ B rel hrel hB hblk)
    (fun h => denotesAt_sub hsub M.blocks (𝒱).classes hB (hlC _ _ _ _ _ _) hsv hov
      (fun rel' hrel' hblk' => hLC x v t hv h σ B rel' hrel' hB hblk') hrel hblk)
  · exact routeLeaves_cup (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (hrd := hrd) (hrL := hrL) (M := M) (τ := τ) (X := X)
      (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
      (island := island) (wsOf := wsOf) (cOf := cOf) (st := st) (RW := RW) (harity := harity) (WL := WL)
      (hsize := hsize) (hA := hA) (hT := hT) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL)
      (lab := lab) (pre := pre) (idxOut := idxOut) (hOut := hOut) (hOutLt := hOutLt) x Dz Zg (hDzZ x) (hCup x) hv hw
      hrel hB hblk
  · exact routeLeaves_cap (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (hrd := hrd) (hrL := hrL) (M := M) (τ := τ) (X := X)
      (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop) (couponOutL := couponOutL) (carries := carries)
      (island := island) (wsOf := wsOf) (cOf := cOf) (st := st) (RW := RW) (harity := harity) (WL := WL)
      (hsize := hsize) (hA := hA) (hT := hT) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL)
      (lab := lab) (pre := pre)
      (idxIn := idxIn) (idxOut := idxOut) (hIn := hIn) (hOut := hOut) (hInLt := hInLt) (hOutLt := hOutLt) x Dz Zg
      (hDzZ x) (hCap x) hv hw hrel hB hblk


end Rules
end Words
end SymPlGH.Record.Direct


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

include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR hIn hOut hInLt hOutLt in
/-- **The blocks of the leaves with the word tables after their bases denote their supports and their output classes**
(Lemma 14.36; the field `leaves` of the fold at the blocks `wordLeafBlk`, on a domain `Dz` inside the domain of the
walk, the rules of the read cups and caps holding at the tuples of the gate `Zg`): the entries of the word tables at a
root token are the keys after the bases (`hIdxIn`, `hIdxOut`), so the blocks of the leaves by their kinds are these
blocks (`routeLeaves_dispatchGated`). -/
theorem routeLeaves_wordLeafBlkGated (baseIn baseOut : Context → ℕ → ℕ)
    (Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop)
    (Zg : ∀ x, RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Prop)
    (hDzZ : ∀ x z, Dz x z → (𝔻 x) z ∧ Zg x ((𝕔 x) z))
    (hIdxIn : idxIn = fun x t => wordKeyAt M.blocks (𝒱).classes (baseIn x t))
    (hIdxOut : idxOut = fun x t => wordKeyAt M.blocks (𝒱).classes (baseOut x t))
    (bF bT bC : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀)
    (hlF : ∀ x c t off ρ σ, (bF x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hlT : ∀ x c t off ρ σ, (bT x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hlC : ∀ x c t off ρ σ, (bC x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hLF : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node →
      ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x) (lab x) B (bF x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
    (hLT : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ l s u, v.node = .table l s u) → ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z) →
        DenotesAt (Dz x) (lab x) B (bT x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
    (hLC : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ g h, v.node = .comp g h ∧ island (.comp g h) = true) →
      ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x) (lab x) B (bC x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
    (hCup : ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cup w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
                (v₁.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL
                  (RW x).HoutL z)
                (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) = some K))
    (hCap : ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cap w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((RW x).AL z).den (v₁.σ z))
                (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) = some K))
    : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsEvalLeaf carries island v.node → ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z) →
        DenotesAt (Dz x) (lab x) B (wordLeafBlk M.blocks (𝒱).classes island bF bT bC baseIn baseOut x v.node
          (EvenProg.rootAt t v.node) v.off v.ρ σ) rel  := by
  subst hIdxIn hIdxOut
  intro x v t hv hl σ B rel hrel hB hblk
  exact routeLeaves_dispatchGated C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop
      couponOutL
    carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL hpos hcount hτ hΦall hτΦ couponLetters hact1
    hR lab pre _ _ hIn hOut hInLt hOutLt Dz Zg hDzZ bF bT bC hlF hlT hlC hLF hLT hLC hCup hCap x v t hv hl σ B rel
    hrel hB hblk

end Rules

end Words

end SymPlGH.Record.Direct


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
  (hisTr : ∀ x (v₁ : 𝕌 x) t,
    RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
      island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' →
        isTr x (EvenProg.rootAt t v₁.node) = true)
  (hFALt : ∀ x t, isTr x t = true → ∀ a, fA x t a < (pre x).length)
  (hFOLt : ∀ x t, isTr x t = true → ∀ col a b, fO x t col a b < (pre x).length)


include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR hIn hOut hInLt hOutLt hmT hRuleT hFA hisTr hFALt
  hFOLt in
/-- **The blocks of the leaves of the walk denote their supports and their output classes** (Lemma 14.36; the field
`leaves` of the fold at the blocks `wordLeafBlk`, the table entries by `tableLeafBlkT`): the leaves by their kinds
(`routeLeaves_wordLeafBlkGated`), the table entries of the walk being transports (`routeLeaves_tableTGated`). -/
theorem routeLeaves_finalGated (baseIn baseOut : Context → ℕ → ℕ)
    (Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop)
    (Zg : ∀ x, RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Prop)
    (hDzZ : ∀ x z, Dz x z → (𝔻 x) z ∧ Zg x ((𝕔 x) z))
    (hFO : ∀ x (v₁ : 𝕌 x) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col (a : Fin dS) b z,
            (Dz x) z →
          (FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) (fO x (EvenProg.rootAt t v₁.node) col a b) z ↔
            dirv x v₁ col ((𝕔 x) z) = b.castSucc ∧ ((routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
              ∃ h : a.val < mT x v₁.node, okT x v₁ col ⟨a, h⟩ b)))
    (hIdxIn : idxIn = fun x t => wordKeyAt M.blocks (𝒱).classes (baseIn x t))
    (hIdxOut : idxOut = fun x t => wordKeyAt M.blocks (𝒱).classes (baseOut x t))
    (bF bC : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀)
    (hlF : ∀ x c t off ρ σ, (bF x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hlC : ∀ x c t off ρ σ, (bC x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hLF : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ k, v.node = .occ k) ∨ IsReaderBlock carries island v.node →
      ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x) (lab x) B (bF x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
    (hLC : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → (∃ g h, v.node = .comp g h ∧ island (.comp g h) = true) →
      ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (𝔻 x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z) →
        DenotesAt (𝔻 x) (lab x) B (bC x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel)
(hCup : ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cup w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
                (v₁.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL
                  (RW x).HoutL z)
                (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) = some K))
    (hCap : ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cap w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((RW x).AL z).den (v₁.σ z))
                (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) = some K))
    (coreL : ℕ → Bool) (copyL : ℕ) (coreT : CExpr (C₀.datum f conj).signature → Prop)
    (hcoreC : ∀ f g, island (.comp f g) = false → coreT (.comp f g) → coreT f ∧ coreT g)
    (hcoreT : ∀ f g, coreT (.tensor f g) → coreT f ∧ coreT g)
    (hcoreL : ∀ l p p', coreT (.table l p p') → coreL l = false) (hcore : ∀ x, coreT (RW x).root.node)
    (hcopy : ∀ x, CExpr.TablesAll (fun l _ _ => l ≠ copyL) (RW x).root.node)
    (htab : ∀ l u w, (X.table l u w).isSome = true → coreL l = false → l ≠ copyL → l = trLabel) :
    ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsEvalLeaf carries island v.node → ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z) →
        DenotesAt (Dz x) (lab x) B (wordLeafBlk M.blocks (𝒱).classes island bF 𝔗 bC baseIn baseOut x v.node
          (EvenProg.rootAt t v.node) v.off v.ρ σ) rel  :=
  routeLeaves_wordLeafBlkGated C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL hpos hcount hτ hΦall hτΦ couponLetters hact1
    hR lab pre idxIn idxOut hIn hOut hInLt hOutLt baseIn baseOut Dz Zg hDzZ hIdxIn hIdxOut bF 𝔗 bC hlF
    (fun x c t off ρ σ => length_tableLeafBlkT M.blocks (𝒱).classes dS nP fA fO idxOut x c t off ρ σ) hlC hLF
    (routeLeaves_tableTGated C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL lab pre idxOut hOut hOutLt trLabel mT dS
      hmT okT fA fO Pv dirv isTr hRuleT hFA Dz (fun x z hz =>
          (hDzZ x z hz).1) hFO hisTr hFALt hFOLt coreL copyL coreT hcoreC hcoreT hcoreL hcore hcopy
      htab)
    hLC hCup hCap

end Rules

end Words

end SymPlGH.Record.Direct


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

set_option hygiene false in
/-- The blocks of the leaves of kind F. -/
local notation "𝔅𝔉" => routeLeafBlkF (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
  (act := act) (readers := readers) (hreaders := hreaders) (hq := hq) (hrL := hrL) (M := M) (X := X)
  (couponOutL := couponOutL) (wsOf := wsOf) (cOf := cOf) (st := st) (WL := WL) (hsize := hsize) (hA := hA) (hT := hT)
  (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL) (Vals := Vals) (W := W) (Kc := Kc) (By := By)
  (Kd := Kd)
include hpos hcount WL hsize hτ hΦall hτΦ couponLetters hact1 hR hIn hOut hInLt hOutLt hmT hRuleT hFA hisTr
  hFALt hFOLt in
/-- **The blocks of the leaves at the route denote their supports and their output classes** (Lemma 14.36; the field
`leaves` of the fold at the blocks `routeLeafBlk`): at the labels of the three segments, the third the legs, then the
last letters and the directions `Ls.append Dg`, then the root `Rt`, with the further definitions `rest` after the
fibres of the readings, the word tables of the word nodes after the bases `baseIn` and `baseOut`, the fibres of the
transports after the bases `bA` and `bO`, the leaves of kind F by their legs (`routeLeaves_hLF`), the island cores by
their data (`routeLeaves_core`), the table entries of the walk being transports (`routeLeaves_finalGated`); on a domain
`Dz` inside the domain of the walk, the rules of the read cups and caps holding at the tuples of the gate `Zg`. -/
theorem routeFoldLeavesGated (baseIn baseOut bA bO : Context → ℕ → ℕ)
    (Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop)
    (Zg : ∀ x, RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → Prop)
    (hDzZ : ∀ x z, Dz x z → (𝔻 x) z ∧ Zg x ((𝕔 x) z))
    (hFO : ∀ x (v₁ : 𝕌 x) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {p p' : ℕ × Bool}, v₁.node = .table trLabel p p' → ∀ col (a : Fin dS) b z,
            (Dz x) z →
          (FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) (fO x (EvenProg.rootAt t v₁.node) col a b) z ↔
            dirv x v₁ col ((𝕔 x) z) = b.castSucc ∧ ((routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧
              ∃ h : a.val < mT x v₁.node, okT x v₁ col ⟨a, h⟩ b)))
    (hlabE : lab = fun x => labelsLab W Kc.segment 𝔉 x)
    (hpreE : pre = fun x => fibreDefs id (labelsRds W Kc.segment 𝔉 x) ++ rest x)
    (hIdxIn : idxIn = fun x t => wordKeyAt M.blocks (𝒱).classes (baseIn x t))
    (hIdxOut : idxOut = fun x t => wordKeyAt M.blocks (𝒱).classes (baseOut x t))
    (hfA : fA = fun x t (a : Fin dS) => bA x t + (a : ℕ))
    (hfO : fO = fun x t (col : Fin M.blocks) (a : Fin dS) (b : Fin nP) =>
      bO x t + (((col : ℕ) * dS + (a : ℕ)) * nP + (b : ℕ)))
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
      labL x (EvenProg.rootAt t v.node * (By + Kd) + j) z ∈ Vals)
    {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
    (bC : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀)
    (hlC : ∀ x c t off ρ σ, (bC x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (hdata : ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws
      (𝔸 x) (ℍ x) carries island (ℝ x) v t → (∃ g h, v.node = .comp g h ∧ island (.comp g h) = true) →
      ∀ σ : Equiv.Perm V, CoreLeafData (R := C.datum f conj) (M := M) (hsize := hsize) (Λ := Λ) (val := val)
        (n := (C₀.datum f conj).letters) (S := (C₀.datum f conj).signature) (H := Equiv.Perm V) (readers := readers)
        (d := textLabelCount (C.datum f conj)) (mv := (routeLiftedU C f conj s C₀).moveSel readers hreaders)
        W 𝔉 Kc (fun x => 𝔻 x) x (pre x) (𝒱).classes
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z)
        (bC x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ))
    (hCup : ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cup w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders
                (v₁.outSel readers (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL
                  (RW x).HoutL z)
                (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v₁.ρ)) = some K))
    (hCap : ∀ x (v₁ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) (fun z => ((RW x).AL z).Sel)
        (textLabelCount (C.datum f conj))) t,
      RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL carries
        island (RW x).root v₁ t → ∀ {w : ℕ × Bool}, v₁.node = .cap w →
      ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {qs : List ℕ},
        CExpr.expandVars X (RW x).ws v₁.node = some (E, qs) → ∀ col z, Zg x z →
          (v₁.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
              (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (RW x).O (RW x).AL (RW x).D col z ↔
            (RW x).D z ∧ ∃ K, (routeLiftedU C f conj s C₀).Reached M v₁.ρ col ∧ (RW x).D z ∧
              (M.leftOf ((routeLiftedU C f conj s C₀).selWord readers hreaders (((RW x).AL z).den (v₁.σ z))
                (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) col).bind
                  ((𝒱).classOf (leftLift (routeLiftedU C f conj s C₀).σ E.1 v₁.ρ)) = some K))
    (coreL : ℕ → Bool) (copyL : ℕ) (coreT : CExpr (C₀.datum f conj).signature → Prop)
    (hcoreC : ∀ f g, island (.comp f g) = false → coreT (.comp f g) → coreT f ∧ coreT g)
    (hcoreT : ∀ f g, coreT (.tensor f g) → coreT f ∧ coreT g)
    (hcoreL : ∀ l p p', coreT (.table l p p') → coreL l = false) (hcore : ∀ x, coreT (RW x).root.node)
    (hcopy : ∀ x, CExpr.TablesAll (fun l _ _ => l ≠ copyL) (RW x).root.node)
    (htab : ∀ l u w, (X.table l u w).isSome = true → coreL l = false → l ≠ copyL → l = trLabel) :
    ∀ x (v : 𝕍 x) t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x)
      (ℍ x) carries island (ℝ x) v t → IsEvalLeaf carries island v.node → ∀ (σ : Equiv.Perm V) (B : ℕ)
      (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (pre x).length, rel j = FoldRel (Dz x) (fun _ _ => False) (lab x) (pre x) j) → (pre x).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (Dz x) col K z) →
        DenotesAt (Dz x) (lab x) B (routeLeafBlk M.blocks (𝒱).classes dS nP island 𝔅𝔉 bC bA bO baseOut baseIn baseOut
          x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel := by
  subst hlabE hpreE hIdxIn hIdxOut hfA hfO
  exact routeLeaves_finalGated C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL hpos hcount hτ hΦall hτΦ couponLetters hact1
    hR (fun x => labelsLab W Kc.segment 𝔉 x) (fun x => fibreDefs id (labelsRds W Kc.segment 𝔉 x) ++ rest x)
    (fun x t => wordKeyAt M.blocks (𝒱).classes (baseIn x t)) (fun x t => wordKeyAt M.blocks (𝒱).classes (baseOut x t))
    hIn hOut hInLt hOutLt trLabel mT dS hmT okT (fun x t (a : Fin dS) => bA x t + (a : ℕ))
    (fun x t (col : Fin M.blocks) (a : Fin dS) (b : Fin nP) => bO x t + (((col : ℕ) * dS + (a : ℕ)) * nP + (b : ℕ)))
    Pv dirv isTr hRuleT hFA hisTr hFALt hFOLt
    baseIn baseOut Dz Zg hDzZ hFO rfl rfl 𝔅𝔉 bC
    (fun _ c _ _ ρ _ => length_placeTemplate_leafTmplF (C := C) (f := f) (conj := conj) (s := s) (laws := laws)
      (C₀ := C₀) (A := A) (act := act) (readers := readers) (hreaders := hreaders) (hrL := hrL) (M := M) (X := X)
      (couponOutL := couponOutL) (WL := WL) (hsize := hsize) (hA := hA) (hT := hT) (mate := mate) (hA1 := hA1)
      (hf₀ := hf₀) (hf := hf) (hL := hL) _ 0 By (By + Kd) Vals ρ c) hlC
    (routeLeaves_hLF C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL hpos hcount hτ hΦall hτΦ couponLetters hact1
      markersP Vals labL queryP read W Kc.segment Ls Dg Rt rest hd hs By Kd dl hBy hKd hlegs hlab hV)
    (routeLeaves_core C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL (fun x => labelsLab W Kc.segment 𝔉 x)
      (fun x => fibreDefs id (labelsRds W Kc.segment 𝔉 x) ++ rest x) W 𝔉 Kc (fun _ => rfl) bC hdata)
    hCup hCap coreL copyL coreT hcoreC hcoreT hcoreL hcore hcopy htab

end Rules

end Words

end SymPlGH.Record.Direct
