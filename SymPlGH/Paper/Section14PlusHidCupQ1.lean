module

public import SymPlGH.Paper.Section14PlusHidCupT
public import SymPlGH.Paper.Section14PlusHidCupMap
public import SymPlGH.Paper.Section14PlusDiscCupNamesOcc
public import SymPlGH.Paper.Section14PlusCupNameIdentity

/-!
# The names of the disc of the root at the turns of its cups are those of the expansion (Lemma 14.47, Lemma 14.36)

At a closed record of the run, the name of the run of the expansion at a turn carried by the letter of a labelled leaf
`Y` at its occurrence `x` is the slot that `Φ = a_x ∘ w_Y` takes the label at the start of the run of `Y` to
(`plusHidLeafT_rel`, at the reader of the variable `startVar Y`). At the turn of the disc of the root with the
occurrence `(Y, x)` (`Record.occOn`) the name is the slot that the same `Φ` takes the code of a variable of the disc
related to the start to (`plusHiddenName_occOn`). So, when the variable of the disc is related to `startVar Y`, the two
starts have one code and the typed letters of their readers one sort, the two names agree: the name clause of
`PlusTurnMap` at the turns of the cups (`plusTurnName_cup`).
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

attribute [local instance] Classical.propDecidable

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
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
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
/-- The readers of the variables of the text. -/
local notation "𝐯𝐬" => varLetters (𝐜𝐭) 0 0
/-- The defaults of the starts of the layout. -/
local notation "𝐃𝐟" => (s : Fin (plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).starts) →
    Fin (((𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (𝐗) (𝐰) t.hE words).code s))
/-- The lists of the leaves at a text tuple. -/
local notation "𝐋𝐯" => Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))

set_option maxHeartbeats 8000000

/-- **The name of the run of the expansion at a turn carried by the letter of a labelled leaf at an occurrence, from
the start of the run** (Lemma 14.47, at the text of a closed record of the run): at every tuple `z` of `Inv`, the reader
`x₀` of the variable `startVar Y`, joined to the carrier by a chain, has a typed letter `aT`, the carrier a typed letter `aT'`, the code at the start is a
slot of the sort of `aT`, and `a_xo ∘ w_Y` takes it to the slot of `aT'` named by the name of the run. -/
theorem plusHidLeafT_rel {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (words : List GroupWordNode) (dflt : 𝐃𝐟)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y) {m : ℕ} (hm : m < (𝐰𝐜).length)
    (hcar : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, m) ∈ (𝐓𝐬))
    {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z) :
    ∃ (x₀ : ℕ × ℕ) (aT aT' : Fin (𝐃).letters),
      Record.startVar 𝐂 𝐊 r Y = Record.startLabel 𝐂 𝐊 r x₀ ∧
      (x₀, Record.startLabel 𝐂 𝐊 r x₀) ∈ (𝐯𝐬) ∧
      (∃ s, LetterChainOK (𝐰) (plusPasses (𝐰)) (𝐜𝐭) x₀ s (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0)) ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐭) 0 x₀ aT ∧
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐭) 0
        (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0) aT' ∧
      ∃ hn : slotVal (List.ofFn (plusCodes (𝐰) t.hE z)) (Record.startLabel 𝐂 𝐊 r x₀) < (𝐃).slots ((𝐃).letterSort aT),
        ∃ h' : (plusHiddenName (𝐰) t.hE (plusDiscTurns (𝐰) t.hE) z (𝐰𝐜)[m]).val < (𝐃).slots ((𝐃).letterSort aT'),
          listHom (concHτ X).act (concHτ X).mul
              ((𝐃𝐠).aOcc (𝐋𝐯 (List.ofFn (plusCodes (𝐰) t.hE z))) Y xo.1 xo.2 *
                (𝐃𝐠).wLeaf (𝐋𝐯 (List.ofFn (plusCodes (𝐰) t.hE z))) Y)
              ⟨(𝐃).letterSort aT, ⟨slotVal (List.ofFn (plusCodes (𝐰) t.hE z)) (Record.startLabel 𝐂 𝐊 r x₀), hn⟩⟩ =
            ⟨(𝐃).letterSort aT', ⟨(plusHiddenName (𝐰) t.hE (plusDiscTurns (𝐰) t.hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  have hO := plusOneStart_holds X S h ⟨_, _, t.hE⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, ((𝐃𝐠).path Y).head? = some x0 := by
    cases eq : (𝐃𝐠).path Y with
    | nil => exact absurd hxo (by simp [eq])
    | cons a l => exact ⟨a, rfl⟩
  obtain ⟨x₀, hsv, hv, hpc⟩ := leaf_name_seed X S h (List.ofFn (plusCodes (𝐰) t.hE z)) hY hlab hx0 hxo
  have hpc' := hpc
  obtain ⟨s, hs, -⟩ := hpc'
  obtain ⟨e, s₀, he, hend⟩ := hO.2 x₀ _ hv
  obtain ⟨s', hs'⟩ := plusWrapSlot_unshare X r t he
  have hx := letterChainOK_cat (𝐰) (plusPasses (𝐰)) (𝐜𝐭) s' s _ _ _ hs' hs
  have hex : ∃ (p : ℕ × List (FlowStep × Bool)) (y₀ y₁ : ℕ × ℕ),
      (y₀, p.1) ∈ (𝐯𝐬) ∧ LetterChainOK (𝐰) (plusPasses (𝐰)) (𝐜𝐭) y₀ p.2 y₁ ∧ (y₁, m) ∈ (𝐓𝐬) :=
    ⟨(_, s), x₀, _, hv, hs, hcar⟩
  have hp : plusChainAt X (routeTyping X) (concExtra X) (𝐰) (𝐜𝐭) m = some (Classical.choose hex) := by
    unfold plusChainAt
    rw [dite_eq_left hex]
  have hnd : (𝐰𝐜).Nodup := nodup_wordCoords (𝐗) (𝐰) (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐗) _ (𝐰) g) (𝐜𝐭) t.hE
  have hd : 0 < textLabelCount (𝐃) := Nat.zero_lt_of_lt (textLabelCode (𝐃) 1).isLt
  obtain ⟨a, a', ha, ha', H⟩ := plusHiddenName_of_pairChain (hE := t.hE)
    (concTablesPassC (Option.isSome_iff_exists.mpr ⟨_, t.hE⟩)) hd hm (hnd.idxOf_getElem m hm) hm hp
    (fun _ hc => plusOneStart_carrier X t.hE hc hcar) hO.1 hv z hpc hx (by
      intro d₁ d₂ h₁ h₂ h₃ h₄ h₅ h₆
      rw [hend d₁ d₂ h₁ h₂ h₃ h₄ h₅ h₆]
      exact ⟨rfl, rfl, rfl⟩)
  obtain ⟨hj, b, hk⟩ := reader_of_varLetters X r t.hE hv
  have hkg : ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD (Record.startLabel 𝐂 𝐊 r x₀) 0) .unit = .reader b := by
    have hlt : t.ps.getD (Record.startLabel 𝐂 𝐊 r x₀) 0 < ((𝐓𝐋𝐔).liftKinds 1 t.E).length := by
      rw [(𝐓𝐋𝐔).length_liftKinds 1 t.E, List.getD_eq_getElem _ _ hj]
      exact (CExpr.expandVars_spec (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) _ t.hE).2 _
        (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hlt, ← hk]
    unfold LiftedLetters.liftKindAt
    rw [List.get_eq_getElem]
    simp only [Fin.val_cast, CExpr.selectOf_apply, List.get_eq_getElem, List.getD_eq_getElem _ _ hj]
    have hidx : ((CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE
        ⟨Record.startLabel 𝐂 𝐊 r x₀, hj⟩ : Fin _) : ℕ) = t.ps[Record.startLabel 𝐂 𝐊 r x₀] := by
      rw [CExpr.selectOf_apply, List.get_eq_getElem]
    first
      | exact List.getElem_congr_idx hidx.symm
      | (congr 1; exact hidx.symm)
      | simp only [hidx]
  have hab : a = b := leafEntry_eq_of_liftKind (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE _ hv
    ha hkg
  subst hab
  obtain ⟨hb, -⟩ := plusStart_slot (dflt := dflt) hj hk hz
  have hsl : slotVal (List.ofFn (plusCodes (runWs X Cp r) t.hE z)) (Record.startLabel 𝐂 𝐊 r x₀) =
      (plusCodes (runWs X Cp r) t.hE z ⟨Record.startLabel 𝐂 𝐊 r x₀, hj⟩).val := by
    simp [slotVal, List.getElem?_ofFn, hj]
  have hn : slotVal (List.ofFn (plusCodes (runWs X Cp r) t.hE z)) (Record.startLabel 𝐂 𝐊 r x₀) <
      (𝐃).slots ((𝐃).letterSort a) := hsl ▸ hb
  exact ⟨x₀, a, a', hsv, hv, ⟨s, hs⟩, ha, ha', hn, H hn⟩

/-- **The relation of the variables of the disc to those of the expansion through a bridge**: the variable `vD` of `D`
is read off the variable `vT` of `T`. -/
def plusKappaRel {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r} (B : PlusTextBridge t.hE tD.hE)
    (vD vT : ℕ) : Prop :=
  ∃ h : vD < tD.ps.length, (B.κ ⟨vD, h⟩).map Fin.val = some vT

/-- **The admissible pairs of codes**: the codes of the tuple `B.tuple zT` of the disc and of the tuple `zT` of the
expansion, for a tuple `zT` of the support of the table of the expansion. -/
def plusAdm {r : Record} {t : PlusClosedText X Cp r} {tD : PlusDiscText X Cp r} (B : PlusTextBridge t.hE tD.hE)
    (y yT : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) : Prop :=
  ∃ zT : plusTextTupleOf t.hE, plusLiftedTable (runWs X Cp r) t.hE zT ≠ 0 ∧
    y = List.ofFn (plusCodes (runWs X Cp r) tD.hE (B.tuple zT)) ∧ yT = List.ofFn (plusCodes (runWs X Cp r) t.hE zT)

/-- The flattened term of the disc of a closed text of a disc. -/
local notation "𝐜𝐃" => flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
/-- The turn coordinates of the closed text of the disc. -/
local notation "𝐰𝐜𝐃" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (𝐜𝐃)

/-- **The names of the disc of the root at the turns of its cups are those of the expansion** (the name clause of
`PlusTurnMap` at the turns of the cups; Lemma 14.47, Lemma 14.36): at a closed record of the run, a closed text `t` of
the expansion, a closed text `tD` of a disc with one start per run and a bridge `B` from `t` to `tD` relating every
variable of `T` to at most one variable of `D` (`hκ`), with the letters of the occurrences corresponding at the
admissible pairs (`Record.TotalA`): at a turn index `m` of `D` with the occurrence `(Y, xo)` of a labelled leaf
(`Record.occOn`) whose letter carries the turn index `mT` of `T`, when the readers of related variables have typed
letters of one sort (`hsort`, `startSort_of_sim`) and related variables one code (`hcodes`), at every tuple `zT` of the
support of the table of `T`, the name of `D` at the turn coordinate of `m` at `B.tuple zT` is the name of `T` at the pair
index `2 mT`. -/
theorem plusTurnName_cup {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (B : PlusTextBridge t.hE tD.hE)
    (words : List GroupWordNode) (dflt : 𝐃𝐟)
    (honeD : PlusOneStart X (𝐰) (𝐜𝐃))
    (hκ : ∀ vD vD' vT, plusKappaRel X B vD vT → plusKappaRel X B vD' vT → vD = vD')
    (hTot : Record.TotalA 𝐂 𝐊 r (concTL X) (plusAct X (routeTyping X) (concExtra X)) (textLabelCode (𝐃))
      (plusKappaRel X B) (𝐜𝐃) (plusAdm X B))
    {m : ℕ} (hm : m < (𝐰𝐜𝐃).length) {Y : ℕ} {xo : Occ}
    (hocc : Record.occOn 𝐂 𝐊 r (𝐜𝐃) (Record.lmA 𝐂 𝐊 r (concTL X) (plusAct X (routeTyping X) (concExtra X))
      (textLabelCode (𝐃)) (plusKappaRel X B) (𝐜𝐃) (plusAdm X B)) (𝐜𝐮) m = some (Y, xo))
    {mT : ℕ} (hmT : mT < (𝐰𝐜).length) (hcarT : (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) 0, mT) ∈ (𝐓𝐬))
    (hsort : ∀ (x₀T : ℕ × ℕ) (aT : Fin (𝐃).letters) (x₀D : ℕ × ℕ) (vD : ℕ) (aD : Fin (𝐃).letters),
      (x₀T, Record.startLabel 𝐂 𝐊 r x₀T) ∈ (𝐯𝐬) → (x₀D, vD) ∈ varLetters (𝐜𝐃) 0 0 →
      plusKappaRel X B vD (Record.startLabel 𝐂 𝐊 r x₀T) →
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐭) 0 x₀T aT →
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) 1 (𝐜𝐃) 0 x₀D aD →
      (𝐃).letterSort aD = (𝐃).letterSort aT)
    {zT : plusTextTupleOf t.hE} (hl : plusLiftedTable (𝐰) t.hE zT ≠ 0)
    (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT)
    (hcodes : ∀ vD vT, plusKappaRel X B vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE (B.tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT) :
    plusHiddenName (𝐰) tD.hE (plusDiscTurns (𝐰) tD.hE) (B.tuple zT) (𝐰𝐜𝐃)[m] = plusPairName (𝐰) t.hE zT (2 * mT) := by
  obtain ⟨hleaf, hlabY, hxoY, -⟩ := occOn_spec hocc
  have h47 := lemma_14_47_concrete X S h (List.ofFn (plusCodes (𝐰) t.hE zT))
  obtain ⟨x₀D, v, aD, aD', hvD, hsvD, haD, -, HD⟩ := plusHiddenName_occOn X (hE := tD.hE) honeD hκ hTot hm hocc
    (B.tuple zT) (List.ofFn (plusCodes (𝐰) t.hE zT)) ⟨zT, hl, rfl, rfl⟩ h47
  obtain ⟨x₀T, x0, hx0, hvT, hκv, Φ0, hpc0⟩ := hsvD
  obtain ⟨x₀, aT, aT', -, hv, ⟨s, hs⟩, haT, -, hn, HT⟩ :=
    plusHidLeafT_rel X S h t words dflt hleaf hlabY hxoY hmT hcarT hz
  have hpos : 0 < ((Record.tws 𝐂 𝐊 r).word Y).length := by
    obtain ⟨c₀, o, hnl, -⟩ := hlabY
    have h1 := word_letter_len (ws := Record.tws 𝐂 𝐊 r) hnl
    omega
  obtain ⟨s0, hs0, -⟩ := hpc0
  obtain ⟨s1, hs1, -⟩ := h47.2.2.1 Y x0 hx0 xo hxoY 0 hpos
  have hcat := letterChainOK_cat (𝐰) (plusPasses (𝐰)) (𝐜𝐭) s0 s1 _ _ _ hs0 hs1
  have hO := plusOneStart_holds X S h ⟨_, _, t.hE⟩
  have hxx : x₀T = x₀ := hO.1 x₀T x₀ _ _ _ _ mT _ _ hvT hv hcat hs hcarT hcarT
  subst hxx
  have hcv := hcodes v _ hκv
  have hso := hsort x₀T aT x₀D v aD hv hvD hκv haT haD
  rw [plusPairName_turn, plusDiscTurns_getD_eq (hE := t.hE) zT hmT]
  exact Fin.ext (name_val_eq_of_common _ hso hcv hn HD (fun _ => HT))

end SymPlGH.Paper.Section14Record
