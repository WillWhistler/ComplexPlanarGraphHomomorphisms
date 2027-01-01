module

public import SymPlGH.Even.Direct.Route.RouteSupportData
public import SymPlGH.Evaluation.Odd.Record.Row.RowRestDefs
public import SymPlGH.Evaluation.Odd.Record.Row.RowFLLabels

/-!
# The inputs of the fold of the support at the route from their parts

Lemma 14.36, with the quotient lemma, Lemma 12.4.

The inputs of the fold of the support at the route (`RouteFoldInputs`) from their parts (`RouteFoldInputs.ofParts`):
the third segment of the labels is the legs, the last letters and the directions of the bent strips
(`congruent_third`), and the further definitions before the nodes are parts one after the other, each with the facts
of the fold at its start (`restListProgram`, `preFacts_restList`). With the environment of a context paired with the
context, every program of the environment read on its second part, the context is read off the first part
(`RouteFoldInputs.ofPartsEnv`).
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

section Parts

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
set_option hygiene false in
/-- The third segment of the labels: the legs, the last letters and the directions. -/
local notation "𝔽" => Lg.append (Ls.append Dg)

set_option hygiene false in
/-- The labels of the three segments with the root. -/
local notation "𝕃𝔸𝔹" => fun x => labelsLab W K ((𝔽).append (rootSegment hq hqr topP 𝕥 htop dfl)) x

set_option hygiene false in
/-- The fibres of the readings of the labels of the three segments with the root. -/
local notation "𝔽𝕀𝔹" => fun x => fibreDefs id (labelsRds W K ((𝔽).append (rootSegment hq hqr topP 𝕥 htop dfl)) x)

/-- **The inputs of the fold of the support at the route from their parts** (Section 12): the programs of
the tokens and their facts, the first two segments of the labels and the parts of the third (the legs `Lg`, the last
letters `Ls` and the directions `Dg`), each congruent, the program of the top label of the root, the parts `ps` of the
further definitions before the nodes with the facts of the fold at their starts, the label congruences of the labels
of the root, the leaf blocks with their program, widths and denotations, and the frame of the domain. -/
def RouteFoldInputs.ofParts (envProgram : Program Context E bits eE) (toksP : Program E (List A') eE (listBitEncoding eA))
    (tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (inPtP : Program (E × ℕ) (Equiv.Perm V) (prodBitEncoding eE NB) (liftBits (Equiv.Perm V)))
    (outPtP : Program (E × ℕ) (Equiv.Perm V) (prodBitEncoding eE NB) (liftBits (Equiv.Perm V)))
    (off₀ : ∀ x, offP.run (envProgram.run x, 0) = (RW x).off₀)
    (len : ∀ x, (toksP.run (envProgram.run x)).length = (RW x).c.tokens.length)
    (tagC : ∀ x f g q' v, SubAt (RW x).c 0 0 (.comp f g) q' v →
      tagP.run (envProgram.run x, EvenProg.rootAt q' (.comp f g)) = 8)
    (tagT : ∀ x f g q' v, SubAt (RW x).c 0 0 (.tensor f g) q' v →
      tagP.run (envProgram.run x, EvenProg.rootAt q' (.tensor f g)) = 9)
    (tagL : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → IsLeafC s →
      tagP.run (envProgram.run x, EvenProg.rootAt q' s) ≠ 8 ∧ tagP.run (envProgram.run x, EvenProg.rootAt q' s) ≠ 9)
    (isl : ∀ x f g q' v, SubAt (RW x).c 0 0 (.comp f g) q' v →
      islP.run (envProgram.run x, EvenProg.rootAt q' (.comp f g)) = (island (.comp f g) || occReadNode carries f g))
    (start : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → startP.run (envProgram.run x, EvenProg.rootAt q' s) = q')
    (inPt : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → inPtP.run (envProgram.run x, EvenProg.rootAt q' s) = (RW x).inProgram s)
    (outPt : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → outPtP.run (envProgram.run x, EvenProg.rootAt q' s) = (RW x).outP s)
    (offC : ∀ x f g q' v, SubAt (RW x).c 0 0 (.comp f g) q' v →
      offP.run (envProgram.run x, q' + f.tokens.length) = offP.run (envProgram.run x, q') + nWord f)
    (offT : ∀ x f g q' v, SubAt (RW x).c 0 0 (.tensor f g) q' v →
      offP.run (envProgram.run x, q' + f.tokens.length) = offP.run (envProgram.run x, q') + nWord f)
    (W K Lg Ls Dg : LabelSegment bits q r₀ 𝔞)
    (topP : Program (Context × List (Fin q)) (C.datum f conj).Perms
      (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) permsBits)
    (htop : ∀ x (a : Fin (𝔞 x) → Fin q), topP.run (x, List.ofFn a) = 𝕥 x a)
    (hW : W.Congruent op fun x => 𝔻 x) (hK : K.Congruent op fun x => 𝔻 x) (hLg : Lg.Congruent op fun x => 𝔻 x)
    (hLs : Ls.Congruent op fun x => 𝔻 x) (hDg : Dg.Congruent op fun x => 𝔻 x)
    (ctxP : Program E Context eE bits) (hctx : ∀ x, ctxP.run (envProgram.run x) = x)
    (ps : List (Program E (FoldDefs r₀) eE (foldDefsBits r₀)))
    (G : RouteFoldDom C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island wsOf cOf st RW harity bits)
    (hparts : ∀ x k (hk : k < ps.length), PreFacts op (G.Dz x) ((𝕃𝔸𝔹) x)
      ((𝔽𝕀𝔹) x ++ (restListProgram ps).run (envProgram.run x))
      (((𝔽𝕀𝔹) x).length + ((ps.take k).map fun p => p.run (envProgram.run x)).flatten.length)
      (ps[k].run (envProgram.run x)))
    (rootCong : ∀ x (i : Fin (C.datum f conj).slotWidth),
      LabelCongruence op (𝔻 x) (fun z => (rootLabels hq hqr (𝕥 x z)).getD i dfl))
    (blkL : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀)
    (blockLP : Program (E × (ℕ × ℕ × Equiv.Perm V × Equiv.Perm V)) (FoldDefs r₀)
      (prodBitEncoding eE (EvenProg.siteDBits (Equiv.Perm V))) (foldDefsBits r₀))
    (blockL : ∀ x s q' v, SubAt (RW x).c 0 0 s q' v → IsEvalLeaf carries island s → ∀ (ρ σ : Equiv.Perm V),
      blockLP.run (envProgram.run x, (EvenProg.rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
        blkL x s (EvenProg.rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ)
    (lenL : ∀ x c t off ρ σ, (blkL x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (unionsL : ∀ x c t off ρ σ, ∀ df ∈ blkL x c t off ρ σ, df.2 = none)
    (leaves : ∀ x v t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x)
      carries island (ℝ x) v t →
    IsEvalLeaf carries island v.node → ∀ (σ : Equiv.Perm V) (B : ℕ) (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < ((𝔽𝕀𝔹) x ++ (restListProgram ps).run (envProgram.run x)).length,
        rel j = FoldRel (G.Dz x) (fun _ _ => False) ((𝕃𝔸𝔹) x) ((𝔽𝕀𝔹) x ++ (restListProgram ps).run (envProgram.run x)) j) →
      ((𝔽𝕀𝔹) x ++ (restListProgram ps).run (envProgram.run x)).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (G.Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (G.Dz x) col K z) →
        DenotesAt (G.Dz x) ((𝕃𝔸𝔹) x) B (blkL x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel) :
    RouteFoldInputs C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl eE eA where
  envProgram := envProgram
  toksP := toksP
  tagP := tagP
  startP := startP
  offP := offP
  islP := islP
  inPtP := inPtP
  outPtP := outPtP
  off₀ := off₀
  len := len
  tagC := tagC
  tagT := tagT
  tagL := tagL
  isl := isl
  start := start
  inPt := inPt
  outPt := outPt
  offC := offC
  offT := offT
  W := W
  K := K
  FL := 𝔽
  topP := topP
  htop := htop
  hW := hW
  hK := hK
  hFL := congruent_third Lg Ls Dg hLg hLs hDg
  ctxP := ctxP
  hctx := hctx
  restP := restListProgram ps
  restFacts x := by
    rw [restListProgram_run]
    refine preFacts_restList _ _ fun k hk => ?_
    have hk' : k < ps.length := by simpa using hk
    have e := hparts x k hk'
    rw [restListProgram_run] at e
    simpa [List.map_take] using e
  rootCong := rootCong
  blkL := blkL
  blockLP := blockLP
  blockL := blockL
  lenL := lenL
  unionsL := unionsL
  G := G
  leaves := leaves


/-- The environment of a context paired with the context. -/
abbrev pairEnvProgram (envProgram : Program Context E bits eE) : Program Context (Context × E) bits (prodBitEncoding bits eE) :=
  (Program.identity bits).fanout envProgram

/-- A program of the environment and a value read on the paired environment. -/
abbrev pairProgProgram {α β : Type} {eα : BitEncoding α} {eβ : BitEncoding β}
    (P : Program (E × α) β (prodBitEncoding eE eα) eβ) :
    Program ((Context × E) × α) β (prodBitEncoding (prodBitEncoding bits eE) eα) eβ :=
  P.comp (((projectSecond bits eE).comp (projectFirst _ eα)).fanout (projectSecond _ eα))

/-- Running the program `pairEnvProgram bits eE envProgram` on `x` returns `(x, envProgram.run x)`. -/
theorem pairEnvProgram_run (envProgram : Program Context E bits eE) (x : Context) :
    (pairEnvProgram bits eE envProgram).run x = (x, envProgram.run x) := by
  simp only [pairEnvProgram, Program.fanout_run, Program.identity_run]

/-- Running the program `pairProgProgram bits eE P` on `((x, y), t)` returns `P.run (y, t)`. -/
theorem pairProgProgram_run {α β : Type} {eα : BitEncoding α} {eβ : BitEncoding β}
    (P : Program (E × α) β (prodBitEncoding eE eα) eβ) (x : Context) (y : E) (t : α) :
    (pairProgProgram bits eE P).run ((x, y), t) = P.run (y, t) := by
  simp only [pairProgProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

end Parts

end SymPlGH.Record.Direct
