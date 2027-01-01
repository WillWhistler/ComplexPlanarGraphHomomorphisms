module

public import SymPlGH.Paper.Section14PlusHidCupQ1
public import SymPlGH.Paper.Section14PlusDiscTotalSim
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapReach

/-!
# The name of the disc of the root at a turn carried by the image of a letter of the expansion (Lemma 14.47, Lemma 14.36)

Let `lm` map the letters of the closed text `T` of the expansion to the letters of the closed text `D` of the disc of
the root, matching the steps of the chains of `T` on the letters on the runs (`LetterStepSimOnS` at `Record.labRun`)
and the readers of the variables (`hvar`). At a letter `ℓT` of `T` on the runs, reached from the reader of a variable
by a chain with the pair `Φ`, carrying the turn index `mT` of `T`, whose image carries the turn index `m` of `D`: the
name of `T` at `mT` is the image of the code of the start under the move of the chain, and so is the name of `D` at `m`
along the matched chain (`plusHiddenName_reach` at both texts); the two starts have one code (`hcodes`) and, the moves
following one `Φ` with typed letters of one sort, the two names agree (`plusTurnName_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The turn coordinates of the text. -/
local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
/-- The typed datum. -/
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The word program of the record. -/
local notation "𝐰" => runWs X Cp r
/-- The text of the record. -/
local notation "𝐜𝐭" => runText X Cp r
/-- The letters carrying the turn coordinates of the text. -/
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)
/-- The codes of a tuple of the expansion. -/
local notation "𝐲𝐓" => List.ofFn (plusCodes (𝐰) t.hE zT)
/-- The codes of the tuple of the disc at a tuple of the expansion. -/
local notation "𝐲𝐃" => List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))

/-- The chains of letters of a text with their pairs. -/
local notation "𝐏𝐂" => PairChainOK (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1

/-- The matchings of the steps of the chains of the expansion in the disc. -/
local notation "𝐒𝐢𝐦" => LetterStepSimOnS (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1

set_option maxHeartbeats 8000000

/-- **The name of the disc of the root at a turn carried by the image of a letter of the expansion is the name of the
expansion at the turn of the letter** (the name clause of `PlusTurnMap`; Lemma 14.47, Lemma 14.36): at a closed record
of the run, a closed text `t` of the expansion, a closed text `tD` of a disc with one start per run, a bridge `B` from
`t` to `tD` and a tuple `zT` of `Inv`, with a map `lm` of the letters matching the steps of the chains on the runs at the
codes of `zT` and of `B.tuple zT` (`hsim`) and the readers of the variables (`hvar`), related variables having one code
(`hcodes`): at a letter `ℓT` on the runs reached from the reader of a variable by a chain with a pair (`hpc`), carrying
the turn index `mT` of `T`, whose image carries the turn index `m` of `D`, the name of `D` at the turn coordinate of `m`
is the name of `T` at the pair index `2 mT`. -/
theorem plusTurnName_letter {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (words : List GroupWordNode) (dflt : 𝐃𝐟) (honeD : PlusOneStart X (𝐰) (𝐜𝐃)) (lm : ℕ × ℕ → ℕ × ℕ)
    {zT : plusTextTupleOf t.hE} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hsim : 𝐒𝐢𝐦 (𝐜𝐭) (𝐜𝐃) (𝐲𝐓) (𝐲𝐃) lm (Record.labRun 𝐂 𝐊 r))
    (hvar : ∀ x v, Record.labRun 𝐂 𝐊 r x → (x, v) ∈ varLetters (𝐜𝐭) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters (𝐜𝐃) 0 0 ∧ plusKappaRel X B vD v)
    (hcodes : ∀ vD vT, plusKappaRel X B vD vT → slotVal (𝐲𝐃) vD = slotVal (𝐲𝐓) vT)
    {ℓT : ℕ × ℕ} (hrun : Record.labRun 𝐂 𝐊 r ℓT) {x₀T : ℕ × ℕ} {vT : ℕ}
    {Φ : Equiv.Perm (Σ s, Fin ((𝐃).slots s))} (hv : (x₀T, vT) ∈ varLetters (𝐜𝐭) 0 0)
    (hpc : 𝐏𝐂 (𝐜𝐭) (𝐲𝐓) x₀T ℓT Φ)
    {mT : ℕ} (hmT : mT < (𝐰𝐜).length) (hcarT : (ℓT, mT) ∈ (𝐓𝐬))
    {m : ℕ} (hm : m < (𝐰𝐜𝐃).length) (hcar : (lm ℓT, m) ∈ turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐃) 0 0) :
    plusHiddenName (𝐰) tD.hE (plusDiscTurns (𝐰) tD.hE) (B.tuple zT) (𝐰𝐜𝐃)[m] = plusPairName (𝐰) t.hE zT (2 * mT) := by
  have hU : ∀ st x z, StepJoins (𝐰) (plusPasses (𝐰)) (𝐜𝐭) st x z →
      (Record.labRun 𝐂 𝐊 r x ↔ Record.labRun 𝐂 𝐊 r z) := fun _ _ _ hs => labRun_step hs
  have hpassT := concTablesPassC (X := X) (Option.isSome_iff_exists.mpr ⟨_, t.hE⟩)
  have hpassD := concTablesPassC (X := X) (Option.isSome_iff_exists.mpr ⟨_, tD.hE⟩)
  have hO := plusOneStart_holds X S h ⟨_, _, t.hE⟩
  obtain ⟨sT, hsT, a, a', ha, ha', -, hf⟩ := hpc
  have hx0 := mem_of_letterChainOK hU sT x₀T ℓT hsT hrun
  obtain ⟨sD, hsD, e⟩ := letterChainOK_simStep hU hsim.step sT x₀T ℓT hsT hrun
  obtain ⟨b, -, eb⟩ := hsim.entry x₀T a hx0 ha
  obtain ⟨b', -, eb'⟩ := hsim.entry ℓT a' hrun ha'
  have hfD := hf.congr_sort eb.symm eb'.symm
  rw [← e] at hfD
  obtain ⟨vD, hvD, hκ⟩ := hvar x₀T vT hx0 hv
  have nT := plusHiddenName_reach (hE := t.hE) hpassT hO zT hmT hv hsT hcarT
  have nD := plusHiddenName_reach (hE := tD.hE) hpassD honeD (B.tuple zT) hm hvD hsD hcar
  -- the code of the start is a slot of the sort of its typed letter
  obtain ⟨hj, b₀, hk⟩ := reader_of_varLetters X r t.hE hv
  have hkg : ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD vT 0) .unit = .reader b₀ := by
    have hlt : t.ps.getD vT 0 < ((𝐓𝐋𝐔).liftKinds 1 t.E).length := by
      rw [(𝐓𝐋𝐔).length_liftKinds 1 t.E, List.getD_eq_getElem _ _ hj]
      exact (CExpr.expandVars_spec (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) _ t.hE).2 _
        (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hlt, ← hk]
    unfold LiftedLetters.liftKindAt
    rw [List.get_eq_getElem]
    simp only [Fin.val_cast, CExpr.selectOf_apply, List.get_eq_getElem, List.getD_eq_getElem _ _ hj]
    have hidx : ((CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE
        ⟨vT, hj⟩ : Fin _) : ℕ) = t.ps[vT] := by
      rw [CExpr.selectOf_apply, List.get_eq_getElem]
    first
      | exact List.getElem_congr_idx hidx.symm
      | (congr 1; exact hidx.symm)
      | simp only [hidx]
  have hab : a = b₀ := leafEntry_eq_of_liftKind (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE _ hv
    ha hkg
  subst hab
  obtain ⟨hb, -⟩ := plusStart_slot (dflt := dflt) hj hk hz
  have hsl : slotVal (𝐲𝐓) vT = (plusCodes (runWs X Cp r) t.hE zT ⟨vT, hj⟩).val := by
    simp [slotVal, List.getElem?_ofFn, hj]
  have hn : slotVal (𝐲𝐓) vT < (𝐃).slots ((𝐃).letterSort a) := hsl ▸ hb
  have key := name_val_eq_of_common Φ eb (hcodes vD vT hκ) hn (hfD _) (hf _)
  rw [plusPairName_turn, plusDiscTurns_getD_eq (hE := t.hE) zT hmT]
  exact Fin.ext (by rw [nD, nT]; exact key)

end SymPlGH.Paper.Section14Record
