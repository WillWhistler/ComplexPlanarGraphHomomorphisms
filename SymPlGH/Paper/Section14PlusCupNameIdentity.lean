module

public import SymPlGH.Paper.Section14PlusLeafSeedNames
public import SymPlGH.Paper.Section14PlusStartSlot
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCodes
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsLifts

/-!
# The name of the run at a turn of a wrap is `a_o` of the name `ν_Y` of the fold (Lemma 14.47, at the text)

At a closed record of the run, let a turn coordinate of the closed expression of the text be carried by the letter of
a labelled leaf `Y` of the program at an occurrence `x`. The name of the run at the coordinate is the slot of the
carrier that `a_x ∘ w_Y` takes the label at the start of the run of `Y` to (`leaf_name_seed`,
`plusHiddenName_of_pairChain`); the label at the start is the start of the reader variable `startVar Y` in the layout
of the text (`plusStart_slot`), the start at which the name `ν_Y` of the fold is read (`plusNu`, `plusStS`). So the
name of the run is the image of `ν_Y` under the bijection `a_x` (`plusHiddenName_eq_aOcc_nu`): the names of the runs
at the turns of a wrap are the names `a_o • ν_Y` at which the classes that the strings reach are read.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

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

local notation "𝐰𝐜" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮)
  (plusPasses (runWs X Cp r)) plusTabTurns (runText X Cp r)
local notation "𝐝𝐰" => chainDartW (𝐓𝐋𝐔) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
  (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
  (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
  (runWs X Cp r) 1 (runText X Cp r)

set_option maxHeartbeats 8000000 in
/-- **The name of the run at a turn carried by the letter of a labelled leaf at an occurrence is `a_x • ν_Y`**
(Lemma 14.47, at the text of a closed record of the run): let the turn coordinate `(wordCoords …)[m]`, first at its
place and with a chain, be carried by the letter of the leaf `Y` at its occurrence `x` alone, let the letters carrying
one turn coordinate be reached from the reader of at most one variable (`hone`, the first part of `PlusOneStart`), and
let the carrier be reached from a letter `e` of at most one dart at the tuple `z` of `Inv`. Then the carrier has a typed
letter `a'` whose slot named by the name of the run is the image, under `a_x` at the codes of `z`, of the name `ν_Y`
of the fold at `z`. -/
theorem plusHiddenName_eq_aOcc_nu {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []}
    {ps : List ℕ} (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).code s)))
    (xz : ((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).Slot)
    (hpass : TablesPassC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r))
    (hd : 0 < textLabelCount (plusTDatum X (routeTyping X) (concExtra X))) {m : ℕ} (hm : m < (𝐰𝐜).length)
    (hfirst : (𝐰𝐜).idxOf (𝐰𝐜)[m] = m)
    (hmT : m < nTurns (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) (runText X Cp r))
    {p : ℕ × List (FlowStep × Bool)}
    (hp : plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r) (runText X Cp r) m = some p)
    {Y : ℕ} (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {x0 : Occ} (hx0 : ((𝐃𝐠).path Y).head? = some x0) {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y)
    (hcar : ∀ x', (x', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
      (runText X Cp r) 0 0 → x' = blockLetter (runWs X Cp r) Y (Record.occOf 𝐂 𝐊 r xo) 0)
    (hone : ∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m' : ℕ) (s s' : List (FlowStep × Bool)),
      (x₀, v) ∈ varLetters (runText X Cp r) 0 0 → (x₀', v') ∈ varLetters (runText X Cp r) 0 0 →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀ s x₁ →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀' s' x₁' →
      (x₁, m') ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
        (runText X Cp r) 0 0 →
      (x₁', m') ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
        (runText X Cp r) 0 0 → x₀ = x₀')
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) →
        Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z)
    {e : ℕ × ℕ} {s₀ : List (FlowStep × Bool)}
    (he : LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) e s₀
      (blockLetter (runWs X Cp r) Y (Record.occOf 𝐂 𝐊 r xo) 0))
    (hbase : ∀ d₁ d₂, 𝐨𝐤 d₁ → 𝐨𝐤 d₂ → d₁.1 = e → d₂.1 = e → d₁.2.2 ≠ e → d₂.2.2 ≠ e →
      SymPlGH.Paper.WalkTransport.Same Prod.fst (fun dt => dt.2.2) (𝐝𝐰 (List.ofFn (plusCodes (runWs X Cp r) hE z)))
        d₁ d₂) :
    ∃ a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)) (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) 1 (runText X Cp r) 0 (blockLetter (runWs X Cp r) Y (Record.occOf 𝐂 𝐊 r xo) 0) a' ∧
      ∃ h' : (plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m]).val <
          (plusTDatum X (routeTyping X) (concExtra X)).slots
            ((plusTDatum X (routeTyping X) (concExtra X)).letterSort a'),
        listHom (concHτ X).act (concHτ X).mul
            ((𝐃𝐠).aOcc (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
              (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
                (List.ofFn (plusCodes (runWs X Cp r) hE z))) Y xo.1 xo.2)
            (plusNu X r hE words dflt (plusStS X r hE words xz) Y z) =
          ⟨(plusTDatum X (routeTyping X) (concExtra X)).letterSort a',
            ⟨(plusHiddenName (runWs X Cp r) hE (plusDiscTurns (runWs X Cp r) hE) z (𝐰𝐜)[m]).val, h'⟩⟩ := by
  obtain ⟨x₀, hsv, hv₀, hpc⟩ := leaf_name_seed X S h (List.ofFn (plusCodes (runWs X Cp r) hE z)) hY hlab hx0 hxo
  obtain ⟨a, a', ha, ha', H⟩ := plusHiddenName_of_pairChain (hE := hE) hpass hd hm hfirst hmT hp hcar hone hv₀ z hpc
    he hbase
  obtain ⟨hj, b, hk⟩ := reader_of_varLetters X r hE hv₀
  have hkg : ((𝐓𝐋𝐔).liftKinds 1 E).getD (ps.getD (Record.startLabel 𝐂 𝐊 r x₀) 0) .unit = .reader b := by
    have hlt : ps.getD (Record.startLabel 𝐂 𝐊 r x₀) 0 < ((𝐓𝐋𝐔).liftKinds 1 E).length := by
      rw [(𝐓𝐋𝐔).length_liftKinds 1 E, List.getD_eq_getElem _ _ hj]
      exact (CExpr.expandVars_spec (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) _ hE).2 _
        (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hlt, ← hk]
    unfold LiftedLetters.liftKindAt
    rw [List.get_eq_getElem]
    simp only [Fin.val_cast, CExpr.selectOf_apply, List.get_eq_getElem, List.getD_eq_getElem _ _ hj]
    have hidx : ((CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE
        ⟨Record.startLabel 𝐂 𝐊 r x₀, hj⟩ : Fin _) : ℕ) = ps[Record.startLabel 𝐂 𝐊 r x₀] := by
      rw [CExpr.selectOf_apply, List.get_eq_getElem]
    first
      | exact List.getElem_congr_idx hidx.symm
      | (congr 1; exact hidx.symm)
      | simp only [hidx]
  have hab : a = b := leafEntry_eq_of_liftKind (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE _ hv₀
    ha hkg
  subst hab
  obtain ⟨hb, hst⟩ := plusStart_slot (dflt := dflt) hj hk hz
  have hsl : slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) (Record.startLabel 𝐂 𝐊 r x₀) =
      (plusCodes (runWs X Cp r) hE z ⟨Record.startLabel 𝐂 𝐊 r x₀, hj⟩).val := by
    simp [slotVal, List.getElem?_ofFn, hj]
  have hn : slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) (Record.startLabel 𝐂 𝐊 r x₀) <
      (plusTDatum X (routeTyping X) (concExtra X)).slots ((plusTDatum X (routeTyping X) (concExtra X)).letterSort a) :=
    hsl ▸ hb
  obtain ⟨h', hΦ⟩ := H hn
  refine ⟨a', ha', h', ?_⟩
  have hstS : plusStS X r hE words xz Y = .inl (Fintype.equivFin ((𝐓𝐋𝐔).RdVar E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE)) ⟨⟨_, hj⟩, a, hk⟩) := by
    unfold plusStS
    rw [if_pos ⟨hY, hlab⟩, hsv]
    unfold plusSlotOf
    simp only [↓reduceIte]
    rw [dif_pos ⟨hj, a, hk⟩]
    rfl
  have hnu : plusNu X r hE words dflt (plusStS X r hE words xz) Y z =
      listHom (concHτ X).act (concHτ X).mul ((𝐃𝐠).wLeaf (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
        (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (List.ofFn (plusCodes (runWs X Cp r) hE z))) Y)
        ⟨(plusTDatum X (routeTyping X) (concExtra X)).letterSort a,
          ⟨slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) (Record.startLabel 𝐂 𝐊 r x₀), hn⟩⟩ := by
    unfold plusNu plusLeafW
    rw [if_pos ⟨hY, hlab⟩, hstS]
    erw [hst]
    congr 2
    exact Fin.ext hsl.symm
  rw [hnu, ← Equiv.Perm.mul_apply, ← map_mul]
  exact hΦ

end SymPlGH.Paper.Section14Record
