module

public import SymPlGH.Even.Direct.Route.RouteSupportRoot
public import SymPlGH.Evaluation.Odd.Record.Row.RowSupportFold
public import SymPlGH.Evaluation.Odd.Record.Row.RowRootDefs
public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefsP
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafGate

/-!
# The data of the fold of the support of the record of the text at the route

Lemma 14.36 (the support witness of the record of the text on the tuples of its variables), with the quotient lemma of
Section 12.

The data of the fold over the rows of the nodes at the route (`routeSupportData`): at every context the walk of the text
of its state on the tuples of the record (`RouteSupportWalk`); the labels of three segments, the third ending with the
labels of the root; the definitions before the nodes, starting with the fibres of the readings of the labels; the root
definition after the blocks of the nodes. The programs of the tokens, of the definitions before the nodes, of the blocks
of the leaves and of the frame of the domain, with their facts, are the inputs of the fold (`RouteFoldInputs`). The
fields at the composites, the tensor products and the reached nodes are those of the walk at the cast tuples, the root
fields those of the root definition (`denotesAt_rootDefs_labels`, `rootRel_preserved`), and the support is read at the
root of the walk (`routeSupport_last`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured
open SymPlGH.Record (RecordFrameCode RecordFrameFor recordFrameCodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt permsBits)
open SymPlGH.Core (LabelCongruence)

section Data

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
  (bits : BitEncoding Context) {r₀ : ℕ} (hqr : q ≤ r₀) (dfl : Fin r₀)
  {E A' : Type} (eE : BitEncoding E) (eA : BitEncoding A')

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
set_option hygiene false in
/-- The top label of the root at a tuple of the record. -/
local notation "𝕥" => fun x a => topCL (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).c
  (List.ofFn ((RW x).cz ((𝕔 x) a))) 1
/-- **The domain of the fold of the support at the route** (Lemma 14.36: the relations of the fold
live on `Z_*`): a part
of the domain of the walk at the cast tuples, preserved by the operation, containing the support of the record of the
text inside the domain of the walk, with the program of its frame. -/
structure RouteFoldDom where
  Dz : (x : Context) → (Fin (𝔞 x) → Fin q) → Prop
  sub : ∀ x z, Dz x z → (𝔻 x) z
  closed : ∀ x, PreservesRelation op (Dz x)
  supp : ∀ x z, textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X
    wsOf cOf (st x) z ≠ 0 → (𝔻 x) z → Dz x z
  frameP : Program Context (RecordFrameCode q) bits (recordFrameCodeBits q)
  domFor : ∀ x, RecordFrameFor (Dz x) (frameP.run x)

/-- **The inputs of the fold of the support at the route** (Section 12): the programs on an environment read
off the context (the tokens of the root expression and the data at a token, with their facts, and the context itself),
the labels of the three congruent segments with the program of the top label of the root and the label congruences of
the labels of the root, the definitions before the nodes after the fibres of the readings of the labels with their
facts, the leaf blocks with their program, widths and denotations on the domain of the fold `G`, a part of the domain of
the walk with its frame. -/
structure RouteFoldInputs where
  envProgram : Program Context E bits eE
  toksP : Program E (List A') eE (listBitEncoding eA)
  tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB
  startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB
  offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB
  islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB
  inPtP : Program (E × ℕ) (Equiv.Perm V) (prodBitEncoding eE NB) (liftBits (Equiv.Perm V))
  outPtP : Program (E × ℕ) (Equiv.Perm V) (prodBitEncoding eE NB) (liftBits (Equiv.Perm V))
  off₀ : ∀ x, offP.run (envProgram.run x, 0) = (RW x).off₀
  len : ∀ x, (toksP.run (envProgram.run x)).length = (RW x).c.tokens.length
  tagC : ∀ x f g q' v, SubAt (RW x).c 0 0 (.comp f g) q' v → tagP.run (envProgram.run x, EvenProg.rootAt q' (.comp f g)) = 8
  tagT : ∀ x f g q' v, SubAt (RW x).c 0 0 (.tensor f g) q' v →
    tagP.run (envProgram.run x, EvenProg.rootAt q' (.tensor f g)) = 9
  tagL : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → IsLeafC s →
    tagP.run (envProgram.run x, EvenProg.rootAt q' s) ≠ 8 ∧ tagP.run (envProgram.run x, EvenProg.rootAt q' s) ≠ 9
  isl : ∀ x f g q' v, SubAt (RW x).c 0 0 (.comp f g) q' v →
    islP.run (envProgram.run x, EvenProg.rootAt q' (.comp f g)) = (island (.comp f g) || occReadNode carries f g)
  start : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → startP.run (envProgram.run x, EvenProg.rootAt q' s) = q'
  inPt : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → inPtP.run (envProgram.run x, EvenProg.rootAt q' s) = (RW x).inProgram s
  outPt : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → outPtP.run (envProgram.run x, EvenProg.rootAt q' s) = (RW x).outP s
  offC : ∀ x f g q' v, SubAt (RW x).c 0 0 (.comp f g) q' v →
    offP.run (envProgram.run x, q' + f.tokens.length) = offP.run (envProgram.run x, q') + nWord f
  offT : ∀ x f g q' v, SubAt (RW x).c 0 0 (.tensor f g) q' v →
    offP.run (envProgram.run x, q' + f.tokens.length) = offP.run (envProgram.run x, q') + nWord f
  W : LabelSegment bits q r₀ 𝔞
  K : LabelSegment bits q r₀ 𝔞
  FL : LabelSegment bits q r₀ 𝔞
  topP : Program (Context × List (Fin q)) (C.datum f conj).Perms
    (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) permsBits
  htop : ∀ x (a : Fin (𝔞 x) → Fin q), topP.run (x, List.ofFn a) = 𝕥 x a
  G : RouteFoldDom C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
    island wsOf cOf st RW harity bits
  hW : W.Congruent op fun x => 𝔻 x
  hK : K.Congruent op fun x => 𝔻 x
  hFL : FL.Congruent op fun x => 𝔻 x
  ctxP : Program E Context eE bits
  hctx : ∀ x, ctxP.run (envProgram.run x) = x
  restP : Program E (FoldDefs r₀) eE (foldDefsBits r₀)
  restFacts : ∀ x, PreFacts op (G.Dz x) (labelsLab W K (FL.append (rootSegment hq hqr topP 𝕥 htop dfl)) x)
    (fibreDefs id (labelsRds W K (FL.append (rootSegment hq hqr topP 𝕥 htop dfl)) x) ++ restP.run (envProgram.run x))
    (fibreDefs id (labelsRds W K (FL.append (rootSegment hq hqr topP 𝕥 htop dfl)) x)).length (restP.run (envProgram.run x))
  rootCong : ∀ x (i : Fin (C.datum f conj).slotWidth),
    LabelCongruence op (𝔻 x) (fun z => (rootLabels hq hqr (𝕥 x z)).getD i dfl)
  blkL : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀
  blockLP : Program (E × (ℕ × ℕ × Equiv.Perm V × Equiv.Perm V)) (FoldDefs r₀)
    (prodBitEncoding eE (EvenProg.siteDBits (Equiv.Perm V))) (foldDefsBits r₀)
  blockL : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → IsEvalLeaf carries island s → ∀ (ρ σ : Equiv.Perm V),
    blockLP.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
      blkL x s (EvenProg.rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ
  lenL : ∀ x c t off ρ σ, (blkL x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes
  unionsL : ∀ x c t off ρ σ, ∀ df ∈ blkL x c t off ρ σ, df.2 = none
  leaves : ∀ x v t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x)
      carries island (ℝ x) v t →
    IsEvalLeaf carries island v.node → ∀ (σ : Equiv.Perm V) (B : ℕ) (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < (fibreDefs id (labelsRds W K (FL.append (rootSegment hq hqr topP 𝕥 htop dfl)) x) ++
          restP.run (envProgram.run x)).length,
        rel j = FoldRel (G.Dz x) (fun _ _ => False)
          (labelsLab W K (FL.append (rootSegment hq hqr topP 𝕥 htop dfl)) x)
          (fibreDefs id (labelsRds W K (FL.append (rootSegment hq hqr topP 𝕥 htop dfl)) x) ++ restP.run (envProgram.run x))
          j) →
      (fibreDefs id (labelsRds W K (FL.append (rootSegment hq hqr topP 𝕥 htop dfl)) x) ++
        restP.run (envProgram.run x)).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (G.Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (G.Dz x) col K z) →
        DenotesAt (G.Dz x) (labelsLab W K (FL.append (rootSegment hq hqr topP 𝕥 htop dfl)) x) B
          (blkL x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel

variable {C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries island
  wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl eE eA} in
/-- **The definitions before the nodes at a context** are the fibres of the readings of the labels of the three
segments, then the further definitions. -/
theorem RouteFoldInputs.preDefs_run (FI : RouteFoldInputs C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X
    Asel Φ words op hop couponOutL carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl
    eE eA) (x : Context) :
    (preDefsProgram ((labelsRdsProgram FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl))).comp FI.ctxP)
        FI.restP).run (FI.envProgram.run x) =
      fibreDefs id (labelsRds FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl)) x) ++
        FI.restP.run (FI.envProgram.run x) := by
  rw [preDefsProgram_run, Program.comp_run, FI.hctx x, labelsRdsProgram_run]

variable {C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries island
  wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl eE eA} in
/-- **The definitions before the nodes have the facts of the fold** on the domain of the fold at every context: the
fibres of the readings of congruent segments, the labels of the root being label congruences, and the further
definitions with their facts. -/
theorem RouteFoldInputs.pre_facts (FI : RouteFoldInputs C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel
    Φ words op hop couponOutL carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl eE eA)
    (x : Context) :
    PreFacts op (FI.G.Dz x) (labelsLab FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl)) x)
      ((preDefsProgram ((labelsRdsProgram FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl))).comp FI.ctxP)
        FI.restP).run (FI.envProgram.run x)) 0
      ((preDefsProgram ((labelsRdsProgram FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl))).comp FI.ctxP)
        FI.restP).run (FI.envProgram.run x)) := by
  have hroot : (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl).Congruent op fun x => 𝔻 x := by
    intro x lv hlv
    rw [rootSegment_rdsP_run] at hlv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hlv
    exact FI.rootCong x i
  rw [FI.preDefs_run x]
  exact preFacts_preDefs _ _ (FI.G.closed x)
    (fun lv hlv => LabelCongruence.sub (FI.G.sub x) op
      (labelsRds_congruent FI.W FI.K _ FI.hW FI.hK (FI.hFL.append hroot) x lv hlv)) (FI.restFacts x)

variable {C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries island
  wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl eE eA} in
/-- **The support of a node on the domain of the fold** is its support on the domain of the walk cut by it. -/
theorem RouteFoldInputs.suppAt_Dz (FI : RouteFoldInputs C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X
    Asel Φ words op hop couponOutL carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl
    eE eA) (x : Context)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (𝔞 x) → Fin q) (fun z => ((𝔸 x) z).Sel)
      (textLabelCount (C.datum f conj))) (col : Fin M.blocks) (z : Fin (𝔞 x) → Fin q) :
    v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
        (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (FI.G.Dz x) col z ↔
      v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
        (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (𝔻 x) col z ∧
          FI.G.Dz x z := by
  simp only [RowVisit.suppAt, RowVisit.supp]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, FI.G.sub x z h2, h3⟩, h2⟩, fun ⟨⟨h1, _, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩

variable {C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries island
  wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl eE eA} in
/-- **The output class of a node on the domain of the fold** is its output class on the domain of the walk cut by
it. -/
theorem RouteFoldInputs.outCls_Dz (FI : RouteFoldInputs C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X
    Asel Φ words op hop couponOutL carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl
    eE eA) (x : Context)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (𝔞 x) → Fin q) (fun z => ((𝔸 x) z).Sel)
      (textLabelCount (C.datum f conj))) (col : Fin M.blocks) (K : Fin (𝒱).classes) (z : Fin (𝔞 x) → Fin q) :
    v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
        (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (FI.G.Dz x) col K z ↔
      v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
        (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (𝔻 x) col K z ∧ FI.G.Dz x z := by
  simp only [RowVisit.outCls]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨FI.G.sub x z h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩

variable (laws₀ : (C₀.datum f conj).Laws) (hpos : ∀ a, 0 < readers a)
  (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1) (hR : TwistsReaders A (routeLifted C f conj s) readers hreaders)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  {couponOutLM : Equiv.Perm V → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms →
    TSel readers → TSel readers}
  (hco : ∀ ρ k g tu, couponOutLM ρ ((C₀.datum f conj).embedIdx k) g tu = couponOutL ρ k g tu)
  (φK : K' →+* L.K) (hφ : ∀ x, L.complexEmbedding (φK x) = e x) (Hc : TypedCouponsOf C s C₀)
  (hmal : IsMalTsev op)
  (hfam : ∀ m (F : (Fin m → Fin q) → L.K),
    F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
  (hexp : ∀ x, CExpr.expandVars X (wsOf (st x)) (cOf (st x)) =
    CExpr.expandVars X (RW x).ws (RW x).c) (RR : ∀ x, RouteRootAt (RW x))

/-- **The data of the fold of the support of the record of the text at the route** (Section 12 and
Lemma 14.36): at every
context the walk of the text of its state at the cast tuples, the labels of the three segments with the
labels of the root last, the definitions before the nodes and the leaf blocks of the inputs, and the root definition
after the blocks of the nodes, whose relation is the support of the root at the reading block with every label of the
root at the label of its slot. -/
def routeSupportData (FI : RouteFoldInputs C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op
    hop couponOutL carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl eE eA) :
    RowSupportData bits q r₀ op 𝔞
      (fun x t => textBlockRecord C s C₀ laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A readers hreaders X
        wsOf cOf (st x) t ≠ 0)
      (C₀.datum f conj).signature (Equiv.Perm V) (textLabelCode (C.datum f conj)) act (fun x => (RW x).inProgram)
      (fun x => (RW x).outP) carries island ((routeLiftedU C f conj s C₀).moveSel readers hreaders) M.blocks
      (𝒱).classes (fun K => ((𝒱).rep K).2) 1 eE eA where
  ws x := (RW x).ws
  AL x := 𝔸 x
  HoutL x := ℍ x
  v₀ x := ℝ x
  D x := FI.G.Dz x
  lab x := labelsLab FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl)) x
  query := labelsQueryProgram FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl))
  supp x v col z := v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
    hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (FI.G.Dz x) col z
  outR x v col K z := v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
    (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (FI.G.Dz x) col K z
  blkL := FI.blkL
  rootRels x := [fun z => FI.G.Dz x z ∧
    (ℝ x).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL hsize
      (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (FI.G.Dz x) M.readingBlock z ∧
    ∀ i : Fin (C.datum f conj).slotWidth,
      (rootLabels hq hqr (𝕥 x z)).getD i dfl = slotLabel hq hqr (slotOf (C.datum f conj) i)]
  envProgram := FI.envProgram
  toksP := FI.toksP
  tagP := FI.tagP
  startP := FI.startP
  offP := FI.offP
  islP := FI.islP
  inPtP := FI.inPtP
  outPtP := FI.outPtP
  blockLP := FI.blockLP
  preProgram := preDefsProgram ((labelsRdsProgram FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl))).comp FI.ctxP)
    FI.restP
  rootP := rootDefsProgram (rowWidth M.blocks (𝒱).classes) M.readingBlock (C.datum f conj).slotWidth
    ((rootFibreBaseProgram FI.W FI.K FI.FL).comp FI.ctxP)
  frameP := FI.G.frameP
  off₀ := FI.off₀
  ρ₀_eq _ := rfl
  len := FI.len
  tagC := FI.tagC
  tagT := FI.tagT
  tagL := FI.tagL
  isl := FI.isl
  start := FI.start
  inPt := FI.inPt
  outPt := FI.outPt
  offC := FI.offC
  offT := FI.offT
  blockL := FI.blockL
  lenL := FI.lenL
  unionsL := FI.unionsL
  domFor := FI.G.domFor
  domClosed x := FI.G.closed x
  read x ℓ a := labelsQueryProgram_run FI.W FI.K (FI.FL.append (rootSegment hq hqr FI.topP 𝕥 FI.htop dfl)) x ℓ a
  preRefs x := (FI.pre_facts x).fields.1
  preFib x := (FI.pre_facts x).fields.2.1
  preClosed x := (FI.pre_facts x).fields.2.2.1
  preCong x := (FI.pre_facts x).fields.2.2.2
  leaves x v t hv hl σ B rel hrel hB hblk := by
    rw [FI.preDefs_run x] at hrel hB
    exact FI.leaves x v t hv hl σ B rel hrel hB hblk
  comp x v g h hv hn hi col z := by
    have h0 := routeSupport_comp
      (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj)) (hrd := hrd)
      (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (island := island) (arity := 𝔞) (RW := RW) (harity := harity)
      (hpos := hpos) (hcount := hcount) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ) (couponLetters := couponLetters)
      (hact1 := hact1) (hA := hA) (hT := hT) (hR := hR) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL)
      (laws₀ := laws₀) (WL := WL) (hsize := hsize) (hS := hS) (hco := hco) x v g h hv hn hi col z
    have hs := FI.G.sub x z
    simp only [FI.suppAt_Dz x]
    rw [h0]
    (first | (clear * -; tauto) | tauto)
  compO x v g h hv hn hi col K z := by
    have h0 := routeSupport_compO
      (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj)) (hrd := hrd)
      (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (island := island) (arity := 𝔞) (RW := RW) (harity := harity)
      (hpos := hpos) (hcount := hcount) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ) (couponLetters := couponLetters)
      (hact1 := hact1) (hA := hA) (hT := hT) (hR := hR) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL)
      (laws₀ := laws₀) (WL := WL) (hsize := hsize) (hS := hS) (hco := hco) x v g h hv hn hi col K z
    have hs := FI.G.sub x z
    simp only [FI.outCls_Dz x]
    rw [h0]
    (first | (clear * -; tauto) | tauto)
  tens x v g h hv hn col z := by
    have h0 := routeSupport_tens
      (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj)) (hrd := hrd)
      (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (island := island) (arity := 𝔞) (RW := RW) (harity := harity)
      (hpos := hpos) (hcount := hcount) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ) (couponLetters := couponLetters)
      (hact1 := hact1) (hA := hA) (hT := hT) (hR := hR) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL)
      (laws₀ := laws₀) (WL := WL) (hsize := hsize) (hS := hS) (hco := hco) x v g h hv hn col z
    simp only [FI.suppAt_Dz x, FI.outCls_Dz x]
    rw [h0]
    constructor
    · rintro ⟨⟨-, K, h1, h2, h3⟩, hz⟩
      exact ⟨hz, K, ⟨h1, hz⟩, ⟨h2, hz⟩, ⟨h3, hz⟩⟩
    · rintro ⟨hz, K, ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩⟩
      exact ⟨⟨FI.G.sub x z hz, K, h1, h2, h3⟩, hz⟩
  tensO x v g h hv hn col K z := by
    have h0 := routeSupport_tensO
      (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act)
      (readers := readers) (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj)) (hrd := hrd)
      (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop)
      (couponOutL := couponOutL) (carries := carries) (island := island) (arity := 𝔞) (RW := RW) (harity := harity)
      (hpos := hpos) (hcount := hcount) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ) (couponLetters := couponLetters)
      (hact1 := hact1) (hA := hA) (hT := hT) (hR := hR) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL)
      (laws₀ := laws₀) (WL := WL) (hsize := hsize) (hS := hS) (hco := hco) x v g h hv hn col K z
    simp only [FI.outCls_Dz x]
    rw [h0]
    constructor
    · rintro ⟨⟨-, K', h1, h2⟩, hz⟩
      exact ⟨hz, K', ⟨h1, hz⟩, ⟨h2, hz⟩⟩
    · rintro ⟨hz, K', ⟨h1, -⟩, ⟨h2, -⟩⟩
      exact ⟨⟨FI.G.sub x z hz, K', h1, h2⟩, hz⟩
  closedS x v hv col := by
    have h0 := routeSupport_closedS
      (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (act := act) (readers := readers) (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj))
      (hrd := hrd) (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op)
      (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := island) (arity := 𝔞) (RW := RW)
      (harity := harity) (hpos := hpos) (hcount := hcount) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ)
      (couponLetters := couponLetters) (hact1 := hact1) (hA := hA) (hT := hT) (hR := hR) (mate := mate) (hA1 := hA1)
      (hf₀ := hf₀) (hf := hf) (hL := hL) (laws₀ := laws₀) (WL := WL) (hsize := hsize) (hco := hco) (φK := φK) (hφ := hφ)
      (H := Hc) (hmal := hmal) (hfam := hfam) x v hv col
    intro a b c ha hb hc
    simp only [FI.suppAt_Dz x] at ha hb hc ⊢
    exact ⟨h0 a b c ha.1 hb.1 hc.1, FI.G.closed x a b c ha.2 hb.2 hc.2⟩
  closedO x v hv col K := by
    have h0 := routeSupport_closedO
      (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (act := act) (readers := readers) (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj))
      (hrd := hrd) (hrL := hrL) (M := M) (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op)
      (hop := hop) (couponOutL := couponOutL) (carries := carries) (island := island) (arity := 𝔞) (RW := RW)
      (harity := harity) (hpos := hpos) (hcount := hcount) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ)
      (couponLetters := couponLetters) (hact1 := hact1) (hA := hA) (hT := hT) (hR := hR) (mate := mate) (hA1 := hA1)
      (hf₀ := hf₀) (hf := hf) (hL := hL) (φK := φK) (hφ := hφ) (H := Hc) (hmal := hmal) (hfam := hfam) x v hv col K
    intro a b c ha hb hc
    simp only [FI.outCls_Dz x] at ha hb hc ⊢
    exact ⟨h0 a b c ha.1 hb.1 hc.1, FI.G.closed x a b c ha.2 hb.2 hc.2⟩
  rootLen x B := by rw [rootDefsProgram_run, length_rootDefs]; rfl
  rootNe _ := List.cons_ne_nil _ _
  rootUnions x B := by rw [rootDefsProgram_run]; exact rootDefs_unions _ _ _ _ _
  root x B rel hrel hB hblk hrels := by
    rw [rootDefsProgram_run, Program.comp_run, FI.hctx x]
    rw [FI.preDefs_run x] at hrel hB
    refine denotesAt_rootDefs_labels hq hqr FI.topP 𝕥 FI.htop dfl FI.W FI.K FI.FL x (FI.G.Dz x)
      (FI.restP.run (FI.envProgram.run x)) M.readingBlock hrel hB hblk fun z => ?_
    have h0 := hrels 0 (by simp)
    rw [Nat.add_zero] at h0
    rw [h0]
    rfl
  rootClosed x P hP := by
    rw [List.mem_singleton] at hP
    subst hP
    have hS₀ := routeSupport_closedS
      (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A) (act := act) (readers := readers)
      (hreaders := hreaders) (hq := hq) (code := textLabelCode (C.datum f conj)) (hrd := hrd) (hrL := hrL) (M := M)
      (τ := τ) (X := X) (Asel := Asel) (Φ := Φ) (words := words) (op := op) (hop := hop) (couponOutL := couponOutL)
      (carries := carries) (island := island) (arity := 𝔞) (RW := RW) (harity := harity) (hpos := hpos)
      (hcount := hcount) (hτ := hτ) (hΦall := hΦall) (hτΦ := hτΦ) (couponLetters := couponLetters) (hact1 := hact1)
      (hA := hA) (hT := hT) (hR := hR) (mate := mate) (hA1 := hA1) (hf₀ := hf₀) (hf := hf) (hL := hL) (laws₀ := laws₀)
      (WL := WL) (hsize := hsize) (hco := hco) (φK := φK) (hφ := hφ) (H := Hc) (hmal := hmal) (hfam := hfam)
    have hS : PreservesRelation op (fun z => (ℝ x).suppAt WL (routeLiftedU C f conj s C₀) readers hreaders
        (routeMat C₀ f conj) A act couponOutL hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp
        Asel (𝕆 x) (𝔸 x) (FI.G.Dz x) M.readingBlock z) := by
      intro a b c ha hb hc
      simp only [FI.suppAt_Dz x] at ha hb hc ⊢
      exact ⟨hS₀ x (ℝ x) RowVisits.root M.readingBlock a b c ha.1 hb.1 hc.1, FI.G.closed x a b c ha.2 hb.2 hc.2⟩
    exact rootRel_preserved hmal (FI.G.closed x) hS (fun i z => (rootLabels hq hqr (𝕥 x z)).getD i dfl)
      (fun i => slotLabel hq hqr (slotOf (C.datum f conj) i))
      (fun i => LabelCongruence.sub (FI.G.sub x) op (FI.rootCong x i))
  last x z := by
    have h0 := routeSupport_last C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island wsOf cOf st RW harity WL hsize hτ couponLetters hact1 hA hT hexp RR hqr dfl x z
    have hZ := FI.G.supp x z
    show _ ↔ FI.G.Dz x z ∧ _ ∧ _
    rw [FI.suppAt_Dz x]
    exact ⟨fun hs => ⟨hZ hs (h0.mp hs).1, ⟨(h0.mp hs).2.1, hZ hs (h0.mp hs).1⟩, (h0.mp hs).2.2⟩,
      fun ⟨hD, ⟨h2, _⟩, h3⟩ => h0.mpr ⟨FI.G.sub x z hD, h2, h3⟩⟩

end Data

end SymPlGH.Record.Direct
