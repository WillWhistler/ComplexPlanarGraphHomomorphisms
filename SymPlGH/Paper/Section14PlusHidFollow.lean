module

public import SymPlGH.Paper.Section14PlusHidCarriers
public import SymPlGH.Paper.Section14PlusLeafSeedNames
public import SymPlGH.Paper.Section14PlusFoldLabelsQuery
public import SymPlGH.Paper.Section14DiscHiddenFidelity

/-!
# The name along the chain of the search, from the value of the chain (Lemma 14.55 (b), Lemmas 14.23, 14.47)

The chain found by the search has no ribbon edge (`hidWalk_flow`), so its value from the start (`Record.startVal`) is
the product of the pairs of its steps (`startVal_eq_stepsVal`), and the move along the chain follows the list of that
value from the typed letter of the reader to the typed letter of the carrier (`pairChainOK_steps`). The reader reads
the variable of the chain at its kind (`plusVarKind`), the code of the variable is a slot of its letter on `Inv`, and
the move along two chains from the reader to the carrier is one move when every run has one start. So the name along
the chain of the search is the image of the slot of the code at the reader under the list of the value of the chain
(`plusHid_follow`): the number that the programs compute.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The chains of the search have no ribbon edge -/

section Flow

/-- A step of a chain of letters or the passage of a reader: no ribbon edge. -/
def StartStep.isFlow : StartStep → Bool
  | .ribbon _ _ _ => false
  | _ => true

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

theorem walkNbrs_isFlow {c : CExpr R₀.signature} {x y : ℕ × ℕ} {s : StartStep} (h : (y, s) ∈ walkNbrs ws c x) :
    s.isFlow = true := by
  obtain ⟨⟨y', st⟩, -, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  rcases st with _ | ⟨st, d⟩ <;> rfl

theorem listedChain_isFlow {c : CExpr R₀.signature} :
    ∀ {x y : ℕ × ℕ} {ls : List StartStep}, ListedChain (walkNbrs ws c) x ls y → ∀ s ∈ ls, s.isFlow = true
  | _, _, [], _, s, hs => by simp at hs
  | _, _, t :: ls, ⟨z, hz, h⟩, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact walkNbrs_isFlow ws hz
      · exact listedChain_isFlow h s hs

/-- **The chain of the search has no ribbon edge.** -/
theorem hidWalk_flow {c : CExpr R₀.signature} {fuel : ℕ} {x₁ : ℕ × ℕ} {v : ℕ} {steps : List StartStep}
    (h : hidWalk ws c fuel x₁ = some (v, steps)) : ∀ s ∈ steps, s.isFlow = true := by
  obtain ⟨p, -, hpv⟩ := List.exists_of_findSome?_eq_some h
  split at hpv
  · simp only [Option.some.injEq, Prod.mk.injEq] at hpv
    obtain ⟨-, rfl⟩ := hpv
    simp
  · obtain ⟨sd, hsd, hw⟩ := List.exists_of_findSome?_eq_some hpv
    obtain ⟨ls, hls, he⟩ := Option.map_eq_some_iff.mp hw
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    obtain ⟨ls₁, w, tail, rfl, hc, hs⟩ := degWalk_sound (stopAt x₁) fuel p.1 sd.1 ls hls
    unfold stopAt at hs
    split_ifs at hs
    simp only [Option.some.injEq] at hs
    subst hs
    intro s hs
    rw [List.append_nil] at hs
    rcases List.mem_append.mp hs with hs | hs
    · simp only [hidSeeds, List.mem_append, List.mem_map] at hsd
      rcases hsd with ⟨e, he, rfl⟩ | hsd
      · simp only [List.mem_singleton] at hs
        subst hs
        exact walkNbrs_isFlow ws he
      · split at hsd
        · simp only [List.mem_singleton] at hsd
          subst hsd
          simp only [List.mem_singleton] at hs
          subst hs
          rfl
        · simp at hsd
    · exact listedChain_isFlow ws hc s hs

end Flow

section Values

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K}
  {act : G → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (r : Record) (y : List (Fin d))

/-- **The value of a chain from a start without ribbon edges is the value of its chain of letters.** -/
theorem startVal_eq_stepsVal : ∀ (ss : List StartStep), (∀ s ∈ ss, s.isFlow = true) →
    Record.startVal Cat K TL hτ code r y ss = Record.stepsVal Cat K TL hτ code r y (ss.map StartStep.flow)
  | [], _ => rfl
  | s :: ss, h => by
      have ih := startVal_eq_stepsVal ss fun t ht => h t (List.mem_cons_of_mem _ ht)
      cases s with
      | step st dir => simp only [Record.startVal, List.map_cons, StartStep.flow, Record.stepsVal, ih]
      | read o => simp only [Record.startVal, List.map_cons, StartStep.flow, Record.stepsVal, ih,
          Record.stepPairOne, mul_one]
      | ribbon X p dir => exact absurd (h _ List.mem_cons_self) (by simp [StartStep.isFlow])

end Values

/-! ## The kind of the reader of a variable -/

section Kind

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The reader of a variable reads it at its kind**: at a letter of the reader of the variable `v`, with the typed
letter `a`, the kind of the coordinate of `v` is the reader of `a`, and the untyped letter of `v` has as many readers
as `a`. -/
theorem plusVarKind (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) {x₀ : ℕ × ℕ} {v : ℕ}
    {a : Fin (plusTDatum X R ex).letters} (hx : (x₀, v) ∈ varLetters c 0 0)
    (ha : LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws 1 c 0
      x₀ a) :
    ∃ (hv : v < ps.length) (a' : Fin (plusRD X R ex).letters),
      (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE ⟨v, hv⟩) = .reader a ∧
      (CExpr.varKinds c)[v]? = some (some a') ∧
      (plusTDatum X R ex).readerCount a = (plusRD X R ex).readerCount a' := by
  obtain ⟨a', l, h1, h2, h3⟩ := leafEntry_varLifts (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) (plusX X R ex) ws c 1 0 0 x₀ v a hx ha
  simp only [Nat.sub_zero] at h1 h2
  have hv : v < (CExpr.varKinds c).length := (List.getElem?_eq_some_iff.mp h1).1
  have hlen : (List.range (CExpr.varKinds c).length).length = (CExpr.varKinds c).length := List.length_range
  have hps : (List.range (CExpr.varKinds c).length).Pairwise (· < ·) := List.pairwise_lt_range
  have hk := coordKind_getD (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a' c _ hps (v, 0) (by rw [hlen]; exact hv) h1
  have hst : varStart (𝐓𝐋𝐔) (outPC (𝐓𝐋𝐔) (plusX X R ex) ws) a' c (v, 0) = (l, a') := by
    simp only [varStart, h1, h2]
  rw [hst] at hk
  have hk' := coordKind_liftKind (𝐓𝐋𝐔) (plusX X R ex) ws hE a' hps hlen hv hk
  have hvp : v < ps.length := by rw [← CExpr.length_varKinds (plusX X R ex) ws c hE]; exact hv
  have hsel : ((CExpr.selectOf (plusX X R ex) ws hE ⟨v, hvp⟩ : Fin _) : ℕ) = ps.getD v 0 := by
    rw [CExpr.selectOf_apply, List.get_eq_getElem, List.getD_eq_getElem]
  refine ⟨hvp, a', ?_, h1, ?_⟩
  · rw [← kindAt_val_eq_liftKindAt, hsel, h3]
    exact hk'
  · rw [h3]
    exact (𝐡𝐫) l a'

end Kind

/-! ## The name along the chain of the search at a closed record -/

section Route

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
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)

set_option maxHeartbeats 8000000 in
/-- **The name along the chain of the search is read off the value of the chain** (Lemma 14.55 (b), Lemmas 14.23 and
14.47): at a closed record of the run whose text closes and whose runs have one start, on `Inv`, when the search
finds the variable `v` and the chain `steps`, the move along the chain of the slot of the code of `v` is the number of
the image, under the list of the value of the chain, of the slot of the code of `v` at the kind of `v`. -/
theorem plusHid_follow {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps))
    (hone : PlusOneStart X (runWs X Cp r) (runText X Cp r)) (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
      (CExpr.selectOf 𝐗 (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth}
    (hz : plusInv (le_refl _) 𝐗 (runWs X Cp r) hE words z) {fuel : ℕ} {x₁ : ℕ × ℕ} {v : ℕ}
    {steps : List StartStep} (hw : hidWalk (runWs X Cp r) (runText X Cp r) fuel x₁ = some (v, steps)) (x0 : 𝐒𝐥) :
    ((listHom (concHτ X).act (concHτ X).mul (Record.startVal 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 r
        (List.ofFn (plusCodes (runWs X Cp r) hE z)) steps))
      (plusReaderSlot X ((List.ofFn fun j : Fin ps.length =>
          ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex).getD v 0,
        (List.ofFn (plusCodes (runWs X Cp r) hE z)).getD v (𝐜𝐨𝐝𝐞 1), x0))).2.val =
      chainTransport (𝐓𝐋𝐔) 𝐜𝐨𝐝𝐞 (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) 𝐗 (runWs X Cp r))
        (outPC (𝐓𝐋𝐔) 𝐗 (runWs X Cp r)) 𝐗 (runWs X Cp r) 1 (runText X Cp r)
        (List.ofFn (plusCodes (runWs X Cp r) hE z)) (steps.map StartStep.flow)
        (slotVal (List.ofFn (plusCodes (runWs X Cp r) hE z)) v) := by
  letI : (plusTDatum X (routeTyping X) (concExtra X)).PrincipalReaders := concPrincipal X
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hcov := hplus.covered
  have hn0 : 0 < (concreteCat X).n0 r.program := by
    rw [n0_eq_flatD hf, length_flatD]
    omega
  have htyp : LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂 𝐊 r) (Record.plusD 𝐂 𝐊 r) :=
    letTyped_of_expandVars _ _ _ hE
  have hσ : ∀ x', (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x')) *
      (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x') = 1 :=
    plusLifts_mate X (routeTyping X) (concExtra X)
  have hdualL : ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (x' : Letter),
      (concTL X).lo ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x') * l)
        ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x')) =
      (plusTDatum X (routeTyping X) (concExtra X)).dual
        ((concTL X).lo l ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x')) :=
    fun l x' => plusLifts_dual X (routeTyping X) (concExtra X) l x'
  have hds : ∀ b, (plusTDatum X (routeTyping X) (concExtra X)).letterSort
      ((plusTDatum X (routeTyping X) (concExtra X)).dual b) = (plusTDatum X (routeTyping X) (concExtra X)).letterSort b :=
    plusTDatum_sort_dual X (routeTyping X) (concExtra X)
  have hpass := concTablesPassC (X := X) (Option.isSome_iff_exists.mpr ⟨_, hE⟩)
  set y := List.ofFn (plusCodes (runWs X Cp r) hE z) with hy_def
  obtain ⟨x₀, hv, hsch⟩ := hidWalk_sound _ hw
  rw [startVal_eq_stepsVal 𝐂 𝐊 (concTL X) (concHτ X) 𝐜𝐨𝐝𝐞 r y steps (hidWalk_flow _ hw)]
  obtain ⟨s', hs', a, a', ha, ha', hsl, hF⟩ := @pairChainOK_steps _ 𝐂 𝐊 _ _ _ (concTL X) _ _ _ _ (concHτ X) _ 𝐜𝐨𝐝𝐞 (concPrincipal X) htr r hcov hn0
    htyp hσ hdualL hds y (steps.map StartStep.flow) x₀ x₁ hsch (leafEntry_of_varLetters 𝐂 𝐊 r (concTL X) hv)
  obtain ⟨e, s₀, he, hend⟩ := hone.2 x₀ v hv
  have hct := chainTransport_eq_of_end (T := 𝐓𝐋𝐔) (code := 𝐜𝐨𝐝𝐞) (act := plusAct X (routeTyping X) (concExtra X))
    (inProgram := inPC (𝐓𝐋𝐔) 𝐗 (runWs X Cp r)) (outP := outPC (𝐓𝐋𝐔) 𝐗 (runWs X Cp r)) (ρ := 1) (y := y)
    (plusTables_hcl hpass) hend he hs' hsch
  obtain ⟨hvp, a'', hkind, hvk, hrc⟩ := plusVarKind hE hv ha
  -- the code of the variable
  have hrange := (plusCodes_readsRange hz).2 v a'' hvk
  have hyv : y[v]? = some (plusCodes (runWs X Cp r) hE z ⟨v, hvp⟩) := by
    rw [hy_def, List.getElem?_ofFn]; simp [hvp]
  rw [hyv] at hrange
  simp only [Option.map_some, Option.getD_some] at hrange
  set n := plusCodes (runWs X Cp r) hE z ⟨v, hvp⟩ with hn_def
  have hna : (n : ℕ) < (𝐓𝐃).readerCount a := by rw [hrc]; exact hrange
  have hns : (n : ℕ) < (𝐓𝐃).slots ((𝐓𝐃).letterSort a) := (𝐓𝐃).readerCount_eq_slots a ▸ hna
  have hsv : slotVal y v = n := by unfold slotVal; rw [hyv]; rfl
  have hyd : y.getD v (𝐜𝐨𝐝𝐞 1) = n := by rw [List.getD_eq_getElem?_getD, hyv]; rfl
  have hkd : (List.ofFn fun j : Fin ps.length =>
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 (runWs X Cp r) hE j)).kindIndex).getD v 0 = a.succ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hvp, hkind, LabShape.kindIndex]
  have hslot : plusReaderSlot X (a.succ, n, x0) = ⟨(𝐓𝐃).letterSort a, ⟨n, hns⟩⟩ := by
    unfold plusReaderSlot
    simp only [Expr.kindShape_succ, dite_eq_left_of_eq_true (eq_true hna)]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ((𝐓𝐃).readerSlot_val a _)))
  rw [hkd, hyd, hslot, hsv]
  obtain ⟨hlt, heq⟩ := hF n hns
  exact (congrArg (fun p => (p.2 : ℕ)) heq).trans (congrArg (fun f => f (n : ℕ)) (congrArg DFunLike.coe hct))

end Route

end SymPlGH.Paper.Section14Record
