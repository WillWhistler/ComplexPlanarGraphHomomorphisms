module

public import SymPlGH.Paper.Section14PlusC1HcodeEntry
public import SymPlGH.Paper.Section14PlusC1KeyFinalLeg
public import SymPlGH.Paper.Section14PlusKindProgs
public import SymPlGH.Paper.Section14PlusC1LegExCLink
public import SymPlGH.Paper.Section14PlusC1CupOutcome
public import SymPlGH.Paper.Section14PlusDiscReaderRun
public import SymPlGH.Paper.Section14PlusC1SeamSide

/-!
# The key of an entry of Rule 1 printed by the key program, and the codes of its variables (Lemma 14.36)

At an input with an outcome whose text closes, at an entry `.local p (some l) b` of the list at the root with seams,
the key with names of the fold at the entry is the key printed by the key program `c1KeyFinP'` of the entries of Rule 1:
`c1KeyT` at the atoms of the entries of its hidden turns and legs, the pair indices of its legs and the variables of
`T` with the keys of its local variables followed by the variables at the starts of the entries (`c1KeyFin_nk`, `c1KeyFin_key`); its
name component has at most `M` names (`c1KeyFin_key`); and the code read off the label of the fold at the key is,
on the domain, the code of the tuple of the closed text of the data of the root at every variable of the local tensor
(`plusC1_hcode_keyFin`): the clause of the codes of the premise `hprog` of `plusC1D_entry_some` (Lemma 14.50).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB TB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))

/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

variable (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
  (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
    (prodBitEncoding (InputBits D) NB) compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (kD : Program (Input D) (List CToken) (InputBits D) TB)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
  (jsD : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits)
    (listBitEncoding natBitEncoding))
  (capLegP : Program (𝐉 × ℕ) (ℕ × ℕ) (prodBitEncoding 𝐈𝐁 NB) (prodBitEncoding NB NB))
  (q1L : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)))

/-- The key program of the entries of Rule 1. -/
local notation "𝐊𝐅" => c1KeyFinP' X H legPosP lamC csP posP kD fP jsD capLegP q1L

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥) {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r')
variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
variable (s₁ : Fin 𝐝)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep (plusIsAP X) 𝐊𝐅).run x)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The entry at `t`. -/
local notation "𝐋𝐭" x:max t:max ht:max => (plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht
/-- The index of the label key of the entry at `t`. -/
local notation "𝐤𝐭" x:max t:max => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + t
/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD
/-- A tuple of the table of an input carried to the closed text of the data of the root. -/
local notation "𝐳𝐃" hT:max z:max => plusFoldTupleD X H.concrete rd hT z
/-- The keys of the expansion of a record. -/
local notation "𝐤𝐓" r:max => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
/-- The keys of the disc of the root with seams. -/
local notation "𝐤𝐃" r:max root:max => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root
/-- The key with names of an entry from the variables of its local tensor. -/
local notation "𝐤𝐞𝐲" x:max r:max root:max tT:max p:max atoms:max ti:max rest:max =>
  c1KeyT X atoms ti ((entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) p).map
    (c1VarIdxT (𝐤𝐓 r) (𝐤𝐃 r root) (PlusClosedText.ps tT).length) ++ rest)


/-- The entry at `t` with its index and the input: the input of the programs of the entry. -/
local notation "𝐲" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : 𝐉)

set_option maxHeartbeats 4000000 in
/-- **The key with names of the fold at an entry of Rule 1 is the key printed by the key program** at the entry, where
the program of the entries prints the entries of the list at the root with seams. -/
theorem c1KeyFin_nk
    (hep : ∀ x, ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {x : Input D} {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p (some l) b) :
    ((plusNkP X ep (plusIsAP X) 𝐊𝐅).run x).getD t ([], []) = 𝐊𝐅.run (𝐲 x t ht) := by
  rw [plusNkP_run, hep, List.getD_eq_getElem _ _ (by simpa using ht)]
  simp only [List.getElem_mapIdx, List.getElem_map]
  have hA : (plusIsAP X).run (𝐲 x t ht) = true := by
    simp only [plusIsAP_run, plusRunEntry', plusC3TagP_run, discEntryOf, hδ, discTag]
    exact decide_eq_true (le_refl 1)
  simp only [hA, ↓reduceIte]

set_option maxHeartbeats 4000000 in
/-- The keys of the expansion of the closed record of an outcome are as many as the variables of its closed text. -/
theorem c1TextKeys_length {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tT : PlusClosedText X Cp r) :
    (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r).length = tT.ps.length := by
  obtain ⟨c, hpl⟩ := c1_plusAt_root H h
  rw [← Record.envTR_root, Record.envTR_count hpl, ← CExpr.length_varKinds _ _ _ tT.hE]
  have hc : runText X Cp r = c := by
    show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
      (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
    rw [show (PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
      (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none = some c from hpl]
    rfl
  rw [hc]; rfl

set_option maxHeartbeats 16000000 in
include s₁ in
/-- **The key printed at an entry of Rule 1 in the form of the codes of the key, and its length**: at an entry
`.local p (some l) b` the key printed is `c1KeyT` at the atoms of the entries `q1` printed, the pair indices printed and
the variables `c1VarIdxT` of `T` at the variable indices of the entry followed by the variables at the starts of the
entries; with the bound `B` of the numbers of labels of the local tensors and of the entries of the hidden turns, its
name component has at most `M` names. -/
theorem c1KeyFin_key
    (hlp : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), ∀ (p : Word)
        (lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))))
        (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).1 = .local p lam b →
        legPosP.run (x, t) = c1LegPosE (arrBodyItems (concreteCat X) r.program
          (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]])
    (hjs : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ p, jsD.run (x, p) = entryVarIds (entryVarCounts tD.Δ.family) p)
    (hD : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      kD.run x = (𝐤𝐃 r root).map keyTok)
    {B : ℕ}
    (hB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
        ∀ {t : ℕ} {u : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
          {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {p : List Step},
          tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
          ∀ {a b' : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
            {el : Expr (plusRD X (routeTyping X) (concExtra X)).signature a b'} {qs : List ℕ},
            CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
              (flatten (concreteCat X) r.program l) = some (⟨a, b', el⟩, qs) →
            Expr.arity el ≤ B)
    (hq1L : ∀ y : 𝐉, (q1L.run y).length ≤ B) (hMB : c1LegDk X + (B + (B + c1LegDk X)) ≤ M)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p (some l) b) :
    𝐊𝐅.run (𝐲 x t ht) = 𝐤𝐞𝐲 x r root tT (𝐋𝐭 x t ht).2.1
        (c1Q1Atoms X ((c1KeyQ1P' X H legPosP capLegP q1L).run (𝐲 x t ht)))
        ((c1LegTiP X H legPosP lamC csP posP kD fP).run (𝐲 x t ht))
        (((c1KeyQ1P' X H legPosP capLegP q1L).run (𝐲 x t ht)).map Prod.snd) ∧
      (𝐊𝐅.run (𝐲 x t ht)).2.length ≤ M := by
  have hE := c1KeyFinal_entry' X H legPosP lamC csP posP kD fP jsD capLegP q1L hlp hjs hB hq1L hMB
    (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    s₁ (fun _ _ _ h => plusDiscText_starts H h) h hT ht hδ
  obtain ⟨hk, hti, -, -, hl, -⟩ := hE
  have hnm := c1KeyFinal_names' X H legPosP kD jsD capLegP q1L hjs
    (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    s₁ (fun _ _ _ h => plusDiscText_starts H h) h hT (hD x r root h) (c1TextKeys_length X H h tT) ht
  rw [plusSeamRootDisc_eq X H h] at hnm
  have hkey : 𝐊𝐅.run (𝐲 x t ht) = 𝐤𝐞𝐲 x r root tT (𝐋𝐭 x t ht).2.1
      (c1Q1Atoms X ((c1KeyQ1P' X H legPosP capLegP q1L).run (𝐲 x t ht)))
      ((c1LegTiP X H legPosP lamC csP posP kD fP).run (𝐲 x t ht))
      (((c1KeyQ1P' X H legPosP capLegP q1L).run (𝐲 x t ht)).map Prod.snd) := by
    rw [c1KeyFinP'_run, hnm]
  refine ⟨hkey, ?_⟩
  rw [hk, c1KeyT_snd_length, List.length_map]
  exact hl

set_option maxHeartbeats 200000000 in
/-- **The codes of the variables of an entry of Rule 1 read off the label of the key printed by the key program**
(Lemma 14.50, the clause of the codes in the premise `hprog` of `plusC1D_entry_some`, at the key program `c1KeyFinP'`):
at an input with an outcome whose text closes, at an entry `.local p (some l) b` of the list at the root with seams,
the code read off the label of the fold at the key at the place of the number of the pair indices printed, with the
number of the names of the key printed, is, on the domain, the code of the tuple of the closed text of the data of the
root at every variable of the local tensor. -/
theorem plusC1_hcode_keyFin
    (hpair : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v v', keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v = some v' →
          (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
            ReaderPairOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v v')
    (hβ : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v = none →
          ((RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
            ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
              (textLabelCode 𝐓𝐃 1)).isSome)
    (hep : ∀ x, ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hlp : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), ∀ (p : Word)
        (lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))))
        (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).1 = .local p lam b →
        legPosP.run (x, t) = c1LegPosE (arrBodyItems (concreteCat X) r.program
          (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]])
    (hjs : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      ∀ p, jsD.run (x, p) = entryVarIds (entryVarCounts tD.Δ.family) p)
    (hD : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      kD.run x = (𝐤𝐃 r root).map keyTok)
    {B : ℕ}
    (hB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
        ∀ {t : ℕ} {u : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
          {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {p : List Step},
          tD.Δ.family[t]? = some (Disc.local u (some l) b, p) →
          ∀ {a b' : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
            {el : Expr (plusRD X (routeTyping X) (concExtra X)).signature a b'} {qs : List ℕ},
            CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
              (flatten (concreteCat X) r.program l) = some (⟨a, b', el⟩, qs) →
            Expr.arity el ≤ B)
    (hq1L : ∀ y : 𝐉, (q1L.run y).length ≤ B) (hMB : c1LegDk X + (B + (B + c1LegDk X)) ≤ M)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p (some l) b)
    (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht))
    {w : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
    (eΛ₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature hex.choose.u w)
    (eb₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature w hex.choose.v)
    (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) :
    ∀ z, plusFoldDom X H.concrete words x z → ∀ j : Fin (𝐭𝐃 x r tT).ps.length,
      hex.choose.o + 1 ≤ (𝐭𝐃 x r tT).ps.get j → (𝐭𝐃 x r tT).ps.get j < hex.choose.o + 1 + Expr.arity eΛ₀ →
      c1CodeF X r₁ r₂ (𝐊𝐅.run (𝐲 x t ht)).2.length ((c1LegTiP X H legPosP lamC csP posP kD fP).run (𝐲 x t ht)).length
          (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) (𝐋𝐭 x t ht).2.1)
          (𝐋𝐌 x (𝐤𝐭 x t) z) j =
        plusCodes ((concreteCat X).plusProgram r.program) (𝐭𝐃 x r tT).hE (𝐳𝐃 hT z) j := by
  obtain ⟨hk, hMl⟩ := c1KeyFin_key X H legPosP lamC csP posP kD fP jsD capLegP q1L s₁ hlp hjs hD hB hq1L hMB h tT hT
    ht hδ
  have hkey := (c1KeyFin_nk X H ep legPosP lamC csP posP kD fP jsD capLegP q1L hep ht hδ).trans hk
  rw [hk]
  rw [hk] at hMl
  exact plusC1_hcode_entry X H ep (plusIsAP X) 𝐊𝐅 words x₀ hK hKp hM h12 s₁ hpair hβ h ht hδ tT hT hex eΛ₀ eb₀ he₀
    _ _ _ hkey hMl

end SymPlGH.Paper.Section14Record
