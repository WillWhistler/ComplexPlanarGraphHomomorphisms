module

public import SymPlGH.Paper.Section14PlusC1KeyValRule1On
public import SymPlGH.Paper.Section14PlusC1SeamFoldVals
public import SymPlGH.Paper.Section14PlusNkP
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCatalogue
public import SymPlGH.Paper.Section14PlusC1CodeKeyRoot
public import SymPlGH.Paper.Section14PlusC3RootLink

/-!
# The codes of the variables of an entry of Rule 1 read off the label of its key, at the table of `D⁺` (Lemma 14.36)

At an input with an outcome whose text closes, at an entry `.local p (some l) b` of the list at the root with seams
whose key with names is `c1KeyT atoms ti (js ++ rest)`, `js` the variables of `T` with the keys of the local variables
(`c1VarIdxT` at the indices `entryVarIds` of the local variables of the disc of the root), the code read off the label
of the fold at the key (`c1CodeF` at the place `|ti|`) is, on the domain, the code of the tuple of the closed text of
the data of the root at every variable of the local tensor (`plusC1_hcode_entry`): the clause of the codes of the facts
of the programs of Rule 1 at the entry (Lemma 14.50, the premise `hprog` of `plusC1D_entry_some`).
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
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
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
  (isA : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) SymPlGH.Record.Direct.CompileProg.BB)
  (c1KeyP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) (PlusPairKey X)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) (pairKeyB X))

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥) {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r')
variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
variable (s₁ : Fin 𝐝)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x)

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

set_option maxHeartbeats 200000000 in
/-- **The codes of the variables of an entry of Rule 1 read off the label of its key** (Lemma 14.50, the clause of the
codes in the premise `hprog` of `plusC1D_entry_some`): at an input with an outcome whose text closes, at an entry
`.local p (some l) b` of the list at the root with seams whose key with names is `c1KeyT atoms ti (js ++ rest)` with
at most `M` names, `js` the variables of `T` with the keys of the local variables, the code read off the label of the
fold at the key at the place `|ti|` is, on the domain, the code of the tuple of the closed text of the data of the root
at every variable of the local tensor. -/
theorem plusC1_hcode_entry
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
    (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀)
    (atoms : PlusLabKey X) (ti rest : List ℕ)
    (hkey : ((plusNkP X ep isA c1KeyP).run x).getD t ([], []) = 𝐤𝐞𝐲 x r root tT (𝐋𝐭 x t ht).2.1 atoms ti rest)
    (hMl : (𝐤𝐞𝐲 x r root tT (𝐋𝐭 x t ht).2.1 atoms ti rest).2.length ≤ M) :
    ∀ z, plusFoldDom X H.concrete words x z → ∀ j : Fin (𝐭𝐃 x r tT).ps.length,
      hex.choose.o + 1 ≤ (𝐭𝐃 x r tT).ps.get j → (𝐭𝐃 x r tT).ps.get j < hex.choose.o + 1 + Expr.arity eΛ₀ →
      c1CodeF X r₁ r₂ (𝐤𝐞𝐲 x r root tT (𝐋𝐭 x t ht).2.1 atoms ti rest).2.length ti.length
          (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) (𝐋𝐭 x t ht).2.1)
          (𝐋𝐌 x (𝐤𝐭 x t) z) j =
        plusCodes ((concreteCat X).plusProgram r.program) (𝐭𝐃 x r tT).hE (𝐳𝐃 hT z) j := by
  intro z hz j hlo hhi
  have ho : hex.choose.o = offAt (𝐭𝐃 x r tT).E (𝐋𝐭 x t ht).2.1 := by
    have e := (hex.choose_spec.2.offAt_append []).1
    simp only [List.append_nil, offAt_nil, Nat.add_zero] at e
    exact e.symm
  obtain ⟨w', eΛ', eb', pΛ, pb, hl, -, he'⟩ := plusKeyC1_split X (plusHidOn X) hex hδ
  have har : Expr.arity eΛ₀ = Expr.arity eΛ' := by
    have e := he₀.symm.trans he'
    injection e with _ hw _ h1 h2
    subst hw
    cases eq_of_heq h1
    rfl
  rw [ho] at hlo hhi
  rw [har] at hhi
  -- the label at the key
  rw [plusLabMapH_eq_plusPairLab X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK _ _ hT t
    (by rw [hkey]; exact hMl) z, hkey]
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) h tT
  have hΔ := plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot
  have hmem : (𝐋𝐭 x t ht) ∈ plusRunList' X H.concrete (plusSeamCands X) x := List.getElem_mem ht
  have hfam0 : ((𝐋𝐭 x t ht).1, (𝐋𝐭 x t ht).2.1) ∈ (plusRunDisc' X H.concrete (plusSeamCands X) x).family :=
    mem_family_of_mem_discPruned _ _ _ (mem_plusDiscList.mp hmem).1
  rw [hδ, hΔ] at hfam0
  have hzT := (plusFoldDom_seam X H.concrete words hT z).mp hz
  have key : ∀ R : PlusRootRead X r tT, R = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1) →
      ∀ j : Fin R.tD.ps.length, offAt R.tD.E (𝐋𝐭 x t ht).2.1 + 1 ≤ R.tD.ps.get j →
        R.tD.ps.get j < offAt R.tD.E (𝐋𝐭 x t ht).2.1 + 1 + Expr.arity eΛ' →
        c1CodeF X r₁ r₂ (𝐤𝐞𝐲 x r root tT (𝐋𝐭 x t ht).2.1 atoms ti rest).2.length ti.length
            (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) (𝐋𝐭 x t ht).2.1)
            (plusPairLab X r tT.hE words hKp hM h12 (hidR X (plusHidR X x₀) r tT)
              (𝐤𝐞𝐲 x r root tT (𝐋𝐭 x t ht).2.1 atoms ti rest) (plusFoldTupleT X H.concrete hT z)) j =
          plusCodes ((concreteCat X).plusProgram r.program) R.tD.hE (R.B.tuple (plusFoldTupleT X H.concrete hT z)) j := by
    rintro R rfl j hlo hhi
    rw [hΔ]
    exact c1Hcode_root H h _ _ tT tD hroot s₁ (fun _ => True) (hpair x r tT hT root h tD hroot hone)
      (hβ x r tT hT root h tD hroot hone) hfam0 hl words hKp hM h12 (plusHidR X x₀) atoms ti rest
      (by rw [← hΔ]; exact hMl) hzT j hlo hhi
  exact key _ hrd j hlo hhi

end SymPlGH.Paper.Section14Record
