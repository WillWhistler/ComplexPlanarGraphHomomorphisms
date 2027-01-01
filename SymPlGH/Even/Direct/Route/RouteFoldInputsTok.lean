module

public import SymPlGH.Even.Direct.Route.RouteFoldInputsOf
public import SymPlGH.Even.Direct.Route.RouteFoldTokens

/-!
# The inputs of the fold of the support at the route on the environment of the walk

Lemmas 14.36 and 14.37 (Theorem 14.1).

When the environment program reads off the walks of the texts (`RouteEnvWalks`), the environment of the fold at a
context is the environment of the walk at the lifts at the empty tuple (`routeWalkEnvP`); the programs of the tokens
are the programs of the tags, the first tokens, the offsets of the word nodes, the block tests and the permutations of
the input and output words read off it, with the facts of the walk (`routeFoldTok_tagC`, `routeFoldTok_len`,
`routeFoldTok_off0` and the others). The inputs of the fold are then given by the labels of the three segments, the
parts of the further definitions, the root, the leaf blocks and the frame of the domain
(`RouteFoldInputs.ofEnvWalks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured
open SymPlGH.Record (RecordFrameCode RecordFrameFor recordFrameCodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt permsBits LedgerOps WEnvL wenvLBits)
open SymPlGH.Core (LabelCongruence)

section EnvWalks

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

variable {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (dE : ℕ) (act_e : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (envInP : Program (Context × List (Fin dE))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding bits (listBitEncoding (finBitEncoding dE)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj) (d := dE)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (codeE : (C.datum f conj).Perms ↪ Fin dE) {d₀ : ℕ} (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀)

set_option hygiene false in
/-- The environment of the fold at a context, as a program. -/
local notation "𝔼" => routeWalkEnvP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE (routeLiftedU C f conj s C₀) act_e
  bits envInP X letterP letter_run codeE code₀

set_option hygiene false in
/-- The environments of the fold. -/
local notation "𝔈" => WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) dE

set_option hygiene false in
/-- The encoding of the environments of the fold. -/
local notation "𝔈𝔅" => wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE

set_option hygiene false in
/-- The offsets of the word nodes at the tokens. -/
local notation "𝕆𝔽" => EvenProg.envOffProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE

set_option hygiene false in
/-- The environment of the fold at a context paired with the context. -/
local notation "𝔼𝔓" => pairEnvProgram bits 𝔈𝔅 𝔼

set_option hygiene false in
/-- The paired environments of the fold. -/
local notation "𝔈𝔓" => Context × 𝔈

set_option hygiene false in
/-- The encoding of the paired environments of the fold. -/
local notation "𝔈𝔓𝔅" => prodBitEncoding bits 𝔈𝔅

set_option hygiene false in
/-- The offsets of the word nodes read on the paired environment. -/
local notation "𝕆𝔓" => pairProgProgram bits 𝔈𝔅 𝕆𝔽

/-- **The inputs of the fold of the support at the route on the environment of the walk**
(Lemmas 12.4, 14.36 and 14.37): `RouteFoldInputs.ofParts` at the environment of the walk at the
lifts at the empty tuple paired with
the context, with the programs of the tokens read off its second part and their facts from the walks of the texts
(`RouteEnvWalks`, the oracle of every walk starting at `0`), the context read off its first part, from the labels of
the three segments, the parts of the further definitions on the paired environment, the root, the leaf blocks and the
frame of the domain. -/
def RouteFoldInputs.ofEnvWalks (henv : RouteEnvWalks RW envInP) (h₀ : ∀ x, (RW x).off₀ = 0)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (hisl : ∀ t : CExpr (C₀.datum f conj).signature, islandTokProgram.run t.tokens = island t)
    (W K Lg Ls Dg : LabelSegment bits q r₀ 𝔞)
    (topP : Program (Context × List (Fin q)) (C.datum f conj).Perms
      (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) permsBits)
    (htop : ∀ x (a : Fin (𝔞 x) → Fin q), topP.run (x, List.ofFn a) = 𝕥 x a)
    (hW : W.Congruent op fun x => 𝔻 x) (hK : K.Congruent op fun x => 𝔻 x) (hLg : Lg.Congruent op fun x => 𝔻 x)
    (hLs : Ls.Congruent op fun x => 𝔻 x) (hDg : Dg.Congruent op fun x => 𝔻 x)
    (ps : List (Program 𝔈𝔓 (FoldDefs r₀) 𝔈𝔓𝔅 (foldDefsBits r₀)))
    (G : RouteFoldDom C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island wsOf cOf st RW harity bits)
    (hparts : ∀ x k (hk : k < ps.length), PreFacts op (G.Dz x) ((𝕃𝔸𝔹) x)
      ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x))
      (((𝔽𝕀𝔹) x).length + ((ps.take k).map fun p => p.run ((𝔼𝔓).run x)).flatten.length)
      (ps[k].run ((𝔼𝔓).run x)))
    (rootCong : ∀ x (i : Fin (C.datum f conj).slotWidth),
      LabelCongruence op (𝔻 x) (fun z => (rootLabels hq hqr (𝕥 x z)).getD i dfl))
    (blkL : Context → CExpr (C₀.datum f conj).signature → ℕ → ℕ → Equiv.Perm V → Equiv.Perm V → FoldDefs r₀)
    (blockLP : Program (𝔈𝔓 × (ℕ × ℕ × Equiv.Perm V × Equiv.Perm V)) (FoldDefs r₀)
      (prodBitEncoding 𝔈𝔓𝔅 (EvenProg.siteDBits (Equiv.Perm V))) (foldDefsBits r₀))
    (blockL : ∀ x s' q' v, SubAt (RW x).c 0 0 s' q' v → IsEvalLeaf carries island s' → ∀ (ρ σ : Equiv.Perm V),
      blockLP.run ((𝔼𝔓).run x, (EvenProg.rootAt q' s', (𝕆𝔓).run ((𝔼𝔓).run x, q'), ρ, σ)) =
        blkL x s' (EvenProg.rootAt q' s') ((𝕆𝔓).run ((𝔼𝔓).run x, q')) ρ σ)
    (lenL : ∀ x c t off ρ σ, (blkL x c t off ρ σ).length = rowWidth M.blocks (𝒱).classes)
    (unionsL : ∀ x c t off ρ σ, ∀ df ∈ blkL x c t off ρ σ, df.2 = none)
    (leaves : ∀ x v t, RowVisitsAt (textLabelCode (C.datum f conj)) act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x)
      carries island (ℝ x) v t →
    IsEvalLeaf carries island v.node → ∀ (σ : Equiv.Perm V) (B : ℕ) (rel : ℕ → (Fin (𝔞 x) → Fin q) → Prop),
      (∀ j < ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)).length,
        rel j = FoldRel (G.Dz x) (fun _ _ => False) ((𝕃𝔸𝔹) x) ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)) j) →
      ((𝔽𝕀𝔹) x ++ (restListProgram ps).run ((𝔼𝔓).run x)).length ≤ B →
      BlockRel M.blocks (𝒱).classes (rel := rel) B
        (fun col z => v.suppAt WL (routeLiftedU C f conj s C₀) readers hreaders (routeMat C₀ f conj) A act couponOutL
          hsize (textLabelCode (C.datum f conj)) hrd hrL X (RW x).ws (RW x).wp Asel (𝕆 x) (𝔸 x) (G.Dz x) col z)
        (fun col K z => v.outCls (routeLiftedU C f conj s C₀) readers hreaders (textLabelCode (C.datum f conj)) act
          (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) 𝒱 (G.Dz x) col K z) →
        DenotesAt (G.Dz x) ((𝕃𝔸𝔹) x) B (blkL x v.node (EvenProg.rootAt t v.node) v.off v.ρ σ) rel) :
    RouteFoldInputs C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL carries
      island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl 𝔈𝔓𝔅 ctokenBits :=
  RouteFoldInputs.ofParts C f conj s laws C₀ A act readers hreaders hq hrd hrL M τ X Asel Φ words op hop couponOutL
    carries island wsOf cOf st RW harity WL hsize hA hT mate hA1 hf₀ hf hL bits hqr dfl 𝔈𝔓𝔅 ctokenBits
    (envProgram := 𝔼𝔓) (toksP := (EvenProg.elToks Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).comp (projectSecond bits 𝔈𝔅))
    (tagP := pairProgProgram bits 𝔈𝔅 (EvenProg.tagELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE))
    (startP := pairProgProgram bits 𝔈𝔅 (EvenProg.startELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE))
    (offP := 𝕆𝔓)
    (islP := pairProgProgram bits 𝔈𝔅 (routeIslOccP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE islandTokProgram carries))
    (inPtP := pairProgProgram bits 𝔈𝔅 (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE)))
    (outPtP := pairProgProgram bits 𝔈𝔅 (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE)))
    (off₀ := fun x => by rw [pairEnvProgram_run, pairProgProgram_run]; exact routeFoldTok_off0 h₀ x)
    (len := fun x => by rw [Program.comp_run, pairEnvProgram_run, projectSecond_run]; exact routeFoldTok_len henv x)
    (tagC := fun x f g q' v h => by rw [pairEnvProgram_run, pairProgProgram_run]; exact routeFoldTok_tagC henv x f g q' v h)
    (tagT := fun x f g q' v h => by rw [pairEnvProgram_run, pairProgProgram_run]; exact routeFoldTok_tagT henv x f g q' v h)
    (tagL := fun x s' q' v h hl => by rw [pairEnvProgram_run, pairProgProgram_run]; exact routeFoldTok_tagL henv x s' q' v h hl)
    (isl := fun x f g q' v h => by
      rw [pairEnvProgram_run, pairProgProgram_run]; exact routeFoldTok_isl henv islandTokProgram hisl x f g q' v h)
    (start := fun x s' q' v h => by rw [pairEnvProgram_run, pairProgProgram_run]; exact routeFoldTok_start henv x s' q' v h)
    (inPt := fun x s' q' v h => by rw [pairEnvProgram_run, pairProgProgram_run]; exact routeFoldTok_inPt henv x s' q' v h)
    (outPt := fun x s' q' v h => by rw [pairEnvProgram_run, pairProgProgram_run]; exact routeFoldTok_outPt henv x s' q' v h)
    (offC := fun x f g q' v h => by
      rw [pairEnvProgram_run, pairProgProgram_run, pairProgProgram_run]; exact routeFoldTok_offC henv x f g q' v h)
    (offT := fun x f g q' v h => by
      rw [pairEnvProgram_run, pairProgProgram_run, pairProgProgram_run]; exact routeFoldTok_offT henv x f g q' v h)
    (W := W) (K := K) (Lg := Lg) (Ls := Ls) (Dg := Dg) (topP := topP) (htop := htop) (hW := hW) (hK := hK)
    (hLg := hLg) (hLs := hLs) (hDg := hDg) (ctxP := projectFirst bits 𝔈𝔅)
    (hctx := fun x => by rw [pairEnvProgram_run, projectFirst_run])
    (ps := ps) (hparts := hparts) (rootCong := rootCong) (blkL := blkL)
    (blockLP := blockLP) (blockL := blockL) (lenL := lenL) (unionsL := unionsL) (leaves := leaves) (G := G)

end EnvWalks

end SymPlGH.Record.Direct
