module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafRoute
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTablePorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootCarrierChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafSlots

/-!
# A turn coordinate of a decoder leaf at the kit is carried by the walk of its letter (Section 14.10,
Lemma 14.47; Lemma 14.37)

At the kit of the route let a turn coordinate `m` be carried by the letter `k` of the target of a leaf table of the
evaluation expression (the last leaf of a decoder leaf of an island core). The walk of that letter (`islWalk`) is the
chain of the leaf (`route_islLeafChain`), since the letter `k` of the target continues the letter `k + 1` of the
source `[Aᵛ] Z [A]` (`kit_privLeafCont_leaf`); the label and the value of the letter `k` of the copy of the leaf are the
start and the value of that chain (`islLab_eq`, `privIslVal_eq`). A leaf table carries at its letter `k` the four slots
`4k, …, 4k + 3` and no other letter carries them, so the letter `k` is the only carrier of `m` (`leafCoord_carriers`):
the coordinate has the coordinate data of an island letter (`kit_decoderLeafCoord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## A leaf table is a word node -/

section Nodes

variable {n : ℕ} {S : CouponSignature n}

/-- **A leaf table is a word node**, at some offset. -/
theorem exists_wordNode_of_tableLeaf : ∀ (c : CExpr S) (off o : ℕ) {p l : ℕ} {s t : ℕ × Bool},
    (p, CExpr.table l s t) ∈ leavesFrom c o → ∃ k, (k, p, CExpr.table l s t) ∈ wordNodesFrom c off o
  | .comp f g, off, o, p, l, s, t, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨k, hk⟩ := exists_wordNode_of_tableLeaf f off o h
        exact ⟨k, List.mem_append_left _ hk⟩
      · obtain ⟨k, hk⟩ := exists_wordNode_of_tableLeaf g (off + nWord f) (o + leafCount f) h
        exact ⟨k, List.mem_append_right _ hk⟩
  | .tensor f g, off, o, p, l, s, t, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨k, hk⟩ := exists_wordNode_of_tableLeaf f off o h
        exact ⟨k, List.mem_append_left _ hk⟩
      · obtain ⟨k, hk⟩ := exists_wordNode_of_tableLeaf g (off + nWord f) (o + leafCount f) h
        exact ⟨k, List.mem_append_right _ hk⟩
  | .table l' s' t', off, o, p, l, s, t, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨off, by simp [wordNodesFrom]⟩
  | .occ _, _, _, _, _, _, _, h | .read _, _, _, _, _, _, _, h | .select _, _, _, _, _, _, _, h
  | .identity _, _, _, _, _, _, _, h | .cup _, _, _, _, _, _, _, h | .cap _, _, _, _, _, _, _, h => by
      simp [leavesFrom] at h

end Nodes

/-! ## The value of the chain of a decoder leaf reads no variable -/

section Tuples

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The moves of an input letter of an expression without variables do not depend on the text tuple.** -/
theorem srcMovesL_tuple (inProgram outP : CExpr R₀.signature → H) : ∀ (ρ : H) (c : CExpr R₀.signature) (vb : ℕ)
    (y y' : List (Fin d)) (j : ℕ), nVars c = 0 →
    srcMovesL T code act inProgram outP X ws ρ c vb y j = srcMovesL T code act inProgram outP X ws ρ c vb y' j
  | ρ, .comp f g, vb, y, y', j, h => by
      have hf : nVars f = 0 := by simp only [nVars, CExpr.varKinds, List.length_append] at h ⊢; omega
      simp only [srcMovesL]
      exact srcMovesL_tuple inProgram outP ρ f vb y y' j hf
  | ρ, .tensor f g, vb, y, y', j, h => by
      have hf : nVars f = 0 := by simp only [nVars, CExpr.varKinds, List.length_append] at h ⊢; omega
      have hg : nVars g = 0 := by simp only [nVars, CExpr.varKinds, List.length_append] at h ⊢; omega
      simp only [srcMovesL, hg, List.take_zero]
      rw [srcMovesL_tuple inProgram outP _ f vb y y' j hf, srcMovesL_tuple inProgram outP ρ g _ y y' _ hg]
  | _, .occ _, _, _, _, _, _ | _, .read _, _, _, _, _, _ | _, .select _, _, _, _, _, _
  | _, .table _ _ _, _, _, _, _, _ | _, .identity _, _, _, _, _, _ | _, .cup _, _, _, _, _, _
  | _, .cap _, _, _, _, _, _ => rfl

/-- **The pair of a band whose second arm has no variables does not depend on the text tuple.** -/
theorem bandPair_tuple (inProgram outP : CExpr R₀.signature → H) (ρ : H) (c : CExpr R₀.signature) (y y' : List (Fin d))
    (i k : ℕ) (h : nVars ((compInfo (outP := outP) ρ c 0 0).getD i (1, c, c, 0, 0)).2.2.1 = 0) :
    bandPair hτ code (inProgram := inProgram) (outP := outP) (X := X) (ws := ws) ρ c y i k =
      bandPair hτ code (inProgram := inProgram) (outP := outP) (X := X) (ws := ws) ρ c y' i k := by
  simp only [bandPair, srcPair]
  rw [srcMovesL_tuple T code X ws inProgram outP _ _ _ y y' k h]

/-- **The value of the chain of a letter of the leaf of a decoder leaf does not depend on the text tuple**: its two
bands have second arms without variables (the identities and the cap of the rails, and the leaf table). -/
theorem chainStepsVal_decoderLeafC_tuple {c : CExpr R₀.signature} (y y' : List (Fin d))
    {kd : Fin R₀.signature.coupons} {pV pw pe : ℕ × Bool} {pa l : ℕ} {p₁ p₀ : ℕ × Bool} {o₀ i₀ vb₀ : ℕ}
    (hpos : PosAt c (decoderLeafC kd pV pw pe pa l p₁ p₀) o₀ i₀ vb₀) (k : ℕ) :
    chainStepsVal T hτ code X ws c y [(some (FlowStep.band (i₀ + 1) k), true),
        (some (FlowStep.band i₀ (1 + k)), true), (some (FlowStep.cross (o₀ + 10) k), true)] =
      chainStepsVal T hτ code X ws c y' [(some (FlowStep.band (i₀ + 1) k), true),
        (some (FlowStep.band i₀ (1 + k)), true), (some (FlowStep.cross (o₀ + 10) k), true)] := by
  have hi₂ : ((compInfo (outP := outPC T X ws) 1 c 0 0).getD (i₀ + 1) (1, c, c, 0, 0)).2.2.1 =
      .tensor (.identity pw) (.tensor (.cap pV) (.identity pe)) :=
    compInfo_arm_posAt (outPC T X ws) hpos fun ρd => by simp [decoderLeafC, compInfo]
  have hi₁ : ((compInfo (outP := outPC T X ws) 1 c 0 0).getD (i₀ + 0) (1, c, c, 0, 0)).2.2.1 = .table l p₁ p₀ :=
    compInfo_arm_posAt (outPC T X ws) hpos fun ρd => by simp [decoderLeafC, compInfo]
  rw [Nat.add_zero] at hi₁
  simp only [chainStepsVal, chainStepPair, ↓reduceIte]
  rw [bandPair_tuple T hτ code X ws _ _ 1 c y y' (i₀ + 1) k (by rw [hi₂]; simp [nVars, CExpr.varKinds]),
    bandPair_tuple T hτ code X ws _ _ 1 c y y' i₀ (1 + k) (by rw [hi₁]; simp [nVars, CExpr.varKinds])]

end Tuples

/-! ## The carriers of a coordinate of a leaf -/

section Carriers

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

theorem mem_privLeafTurns {t : ℕ × Bool} {p q : ℕ} (h : (p, q) ∈ privLeafTurns ws t) :
    p < (portWordAt ws t).length ∧ 4 * p ≤ q ∧ q < 4 * p + 4 := by
  unfold privLeafTurns at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨j, hj, i, hi, rfl, rfl⟩ := h
  omega

/-- **A coordinate carried by a letter of a leaf table has that letter as its only carrier**: the turn coordinates being
numbered leaf by leaf at the carriers and the leaf table carrying the four slots of each letter of its target
(`privLeafTurns`), every carrier of the coordinate of the letter `k` is that letter. -/
theorem leafCoord_carriers {c : CExpr R.signature}
    (hTI : TurnsIn X ws letterCup tabTurns (CarrierAt X ws letterCup c) c 0 0) {o l : ℕ} {s t : ℕ × Bool}
    (hleaf : (o, CExpr.table l s t) ∈ leavesFrom c 0) (htab : tabTurns l s t = privLeafTurns ws t) {k m : ℕ}
    (hm : ((o, (portWordAt ws s).length + k), m) ∈ turnLetters X ws letterCup tabTurns c 0 0) :
    ∀ x', (x', m) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x' →
      x' = (o, (portWordAt ws s).length + k) := by
  intro x' hx' hcx'
  have hcx : CarrierAt X ws letterCup c (o, (portWordAt ws s).length + k) := by
    intro q hq
    cases leaf_unique hq hleaf
  rcases turnLetters_share c 0 0 hTI _ x' m hm hx' hcx hcx' with e | ⟨o', l', s', t', p, p', q, hm', hp, hp', hx, hx₂⟩
  · exact e.symm
  · simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, hx⟩ := hx
    have hu := leaf_unique hm' hleaf
    simp only [CExpr.table.injEq] at hu
    obtain ⟨rfl, rfl, rfl⟩ := hu
    rw [htab] at hp hp'
    have h1 := mem_privLeafTurns hp
    have h2 := mem_privLeafTurns hp'
    have : p' = p := by omega
    subst this
    rw [hx₂, ← hx]

end Carriers

/-! ## The coordinate data at the kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐡𝐝₀" => (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (𝐂) K r
set_option hygiene false in
local notation "𝐰𝐬'" => Record.evalProgram (𝐂) 𝐄 K r
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) 𝐰𝐬'
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) 𝐰𝐬'

/-- **The turn slots of a leaf table of the private expression** are those of `privLeafTurns`. -/
theorem privTabTurns_leaf (ws : WordProgram) {l : ℕ} (hl : coreLeafL (𝐤) l = true) (s t : ℕ × Bool) :
    privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws l s t = privLeafTurns ws t := by
  unfold privTabTurns
  simp [coreLeafL_ne_trLabel (X := X) l hl, (coreLeaf_disj _ l hl).2, hl]

/-- **The value of the letter `k` of the copy of a leaf does not depend on the text tuple** at the kit of the route
(Lemma 14.47): at a covered record whose detached nodes carry listed decoders, with the evaluation expression
having its expansion, the leaf is the last leaf of a decoder leaf (`route_decLeavesOut`), the walk of its letter `k` is
the chain of the decoder leaf (`islWalk_decoderLeafC`), and the value of that chain reads no variable
(`chainStepsVal_decoderLeafC_tuple`). -/
theorem kit_privIslVal_tuple (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (K : RecordKit) (r : Record)
    (hcov : r.Covered (𝐂) K) (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached (𝐂) 𝐄 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ (𝐁).decs sg.1)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps₀ : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ rail (plusIslandTableI X 𝐁 𝐕)) 𝐰𝐬'
      (Record.evalWith (𝐂) 𝐄 K 𝐬𝐭 r).2 = some (E, ps₀))
    {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
    (code : RT.Perms ↪ Fin d) {A : H → Matrix RT.Reg RT.Reg 𝐐.L.K} {act : H → RT.Perms → RT.Perms}
    {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = 𝐐.R.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hτ : SlotTwist TL A act 𝐐.R.readerCount hreaders τ) (X' : CompressedExpansion 𝐐.R.signature)
    (wl : ℕ → Word) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    {off o l : ℕ} {s t : ℕ × Bool}
    (hoff : (off, o, CExpr.table l s t) ∈ wordNodesFrom (Record.evalWith (𝐂) 𝐄 K 𝐬𝐭 r).2 0 0)
    (hl : coreLeafL (𝐤) l = true) {k : ℕ} (hk : k < (portWordAt 𝐰𝐬' t).length) (y y' : List (Fin d)) :
    Record.privIslVal (𝐂) 𝐄 wl K 𝐬𝐭 X' (coreStripL (𝐤)) (coreLeafL (𝐤)) TL hτ code r y startVal off k =
      Record.privIslVal (𝐂) 𝐄 wl K 𝐬𝐭 X' (coreStripL (𝐤)) (coreLeafL (𝐤)) TL hτ code r y' startVal off k := by
  have hleaf := mem_leavesFrom_of_wordNodes _ hoff
  have hold := plusCatalogue_oldWords X (𝐁) (𝐕) r.program
  have hcont := kit_privLeafCont_leaf X (𝐁) (𝐕) K r hcov hold hin
    (Record.fwdOut (𝐂) K r) (𝐬𝐭) (𝐰𝐬') ⟨[], (List.append_nil _).symm⟩ rail hE hleaf hl k hk
  have hp : (𝐏𝐒) l s t k := Or.inr ⟨hl, hk, hcont⟩
  have hcr := privCross_kit (X := X) (B := 𝐁) (V := 𝐕) rail (𝐰𝐬') _ hE o l s t k hleaf hk hp
  have hsl : coreStripL (𝐤) l = false := (coreLeaf_disj _ l hl).2
  -- the decoder leaf of the leaf
  have hLO := route_decLeavesOut X K NT r hcov hold hin hdec (Record.fwdOut (𝐂) K r) (𝐬𝐭) (𝐰𝐬')
    ⟨[], (List.append_nil _).symm⟩
  obtain ⟨J, o', i', vb', hJ, -, hcore, hJe⟩ := leaf_in_core _ hLO 0 hleaf (fun h => by
    have h2 : coreLeafL (𝐤) l = false := by rw [(h.1 l s t rfl).1]; exact coreLeafL_trLabel
    rw [hl] at h2
    cases h2)
  obtain ⟨kd, pV, pe, pa, o₀, i₀, vb₀, hp', ho, hV, hpe, hout⟩ := hcore _ _ _ _ _ hJe hl
  have hpos := PosAt.trans hJ hp'
  have hw := islWalk_decoderLeafC (𝐰𝐬') (coreStripL (𝐤)) (coreLeafL (𝐤)) hpos hsl hl hV hpe hk (by omega)
    (by omega) (by rw [hcont]; omega)
  rw [show o' + o₀ + 10 = o by omega] at hw
  have hsb : islStripB (coreStripL (𝐤)) (CExpr.table l s t : CExpr 𝐐.R.signature) = false := by
    simp [islStripB, hsl]
  rw [privIslVal_eq (𝐂) 𝐄 wl K 𝐬𝐭 X' (coreStripL (𝐤)) (coreLeafL (𝐤)) TL hτ code r y startVal hoff k,
    privIslVal_eq (𝐂) 𝐄 wl K 𝐬𝐭 X' (coreStripL (𝐤)) (coreLeafL (𝐤)) TL hτ code r y' startVal hoff k]
  simp only [hsb, Bool.false_eq_true, ↓reduceIte]
  erw [hw]
  simp only [Option.map_some, Option.getD_some]
  have hcv := chainStepsVal_decoderLeafC_tuple TL hτ code X' (𝐰𝐬') y y' hpos k
  rw [show o' + o₀ + 10 = o by omega] at hcv
  exact hcv

/-- **A turn coordinate carried by a letter of a decoder leaf has the coordinate data of an island letter** at the kit
of the route (Lemma 14.47; the second branch of `IslCoordCarriers`): at a covered record whose detached nodes
carry listed decoders, with the evaluation expression `c` having its expansion, let the coordinate `m` be carried by
the letter `k` of the target of a leaf table of `c`, its start variable and value being the label and the value of the
letter `k` of the copy of the leaf (`Record.privCopyLab`, `Record.privIslVal`). Then the walk of the letter `k` is the
chain of the leaf, whose start carries the start variable of `m` and whose value is the value of `m`, and the letter `k`
is the only carrier of `m`. -/
theorem kit_decoderLeafCoord (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (K : RecordKit) (r : Record)
    (hcov : r.Covered (𝐂) K) (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached (𝐂) 𝐄 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ (𝐁).decs sg.1)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps₀ : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ rail (plusIslandTableI X 𝐁 𝐕)) 𝐰𝐬'
      (Record.evalWith (𝐂) 𝐄 K 𝐬𝐭 r).2 = some (E, ps₀))
    {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
    (code : RT.Perms ↪ Fin d) {A : H → Matrix RT.Reg RT.Reg 𝐐.L.K} {act : H → RT.Perms → RT.Perms}
    {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = 𝐐.R.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hτ : SlotTwist TL A act 𝐐.R.readerCount hreaders τ) [RT.PrincipalReaders]
    (X' : CompressedExpansion 𝐐.R.signature) (sm : Fin 𝐐.R.letters → Bool)
    (letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
    (wl : ℕ → Word) (varOf : ℕ → ℕ) (y yv : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    {c : CExpr 𝐐.R.signature} (hc : c = (Record.evalWith (𝐂) 𝐄 K 𝐬𝐭 r).2)
    {o l : ℕ} {s t : ℕ × Bool} (hleaf : (o, CExpr.table l s t) ∈ leavesFrom c 0) (hl : coreLeafL (𝐤) l = true)
    {k : ℕ} (hk : k < (portWordAt 𝐰𝐬' t).length)
    {kind : ℕ → LabShape RT.letters} {ps : List ℕ} {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))} {m : ℕ}
    (hm : ((o, (portWordAt 𝐰𝐬' s).length + k), m) ∈ turnLetters X' 𝐰𝐬' letterCup' 𝐓𝐓 c 0 0)
    (hsv : ∀ off, (off, o, CExpr.table l s t) ∈ wordNodesFrom c 0 0 →
      sv m = (Record.privCopyLab (𝐂) 𝐄 wl K 𝐬𝐭 (coreStripL (𝐤)) (coreLeafL (𝐤)) varOf r off k).1 ∧
      V m = listHom hτ.act hτ.mul
        (Record.privIslVal (𝐂) 𝐄 wl K 𝐬𝐭 X' (coreStripL (𝐤)) (coreLeafL (𝐤)) TL hτ code r yv startVal off k))
    (hkind : ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)), kind (ps.getD (sv m) 0) = .reader xs ∧
      (y[sv m]?).map Fin.val = some is.val ∧
      ∀ x₀ a, (x₀, sv m) ∈ varLetters c 0 0 →
        LeafEntry TL (inPC TL X' 𝐰𝐬') (outPC TL X' 𝐰𝐬') X' 𝐰𝐬' 1 c 0 x₀ a → RT.letterSort a = RT.letterSort xs)
    (hTI : TurnsIn X' 𝐰𝐬' letterCup' 𝐓𝐓 (CarrierAt X' 𝐰𝐬' letterCup' c) c 0 0) :
    IslCoordCarriers (T := TL) (code := code) (X := X') (ws := 𝐰𝐬') (sm := sm) (letterCup := letterCup')
      (tabTurns := 𝐓𝐓) hτ (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐏𝐒) c kind ps sv V y m := by
  subst hc
  -- the letter `k` of the target continues the letter `k + 1` of the source
  have hcont := kit_privLeafCont_leaf X (𝐁) (𝐕) K r hcov (plusCatalogue_oldWords X (𝐁) (𝐕) r.program) hin
    (Record.fwdOut (𝐂) K r) (𝐬𝐭) (𝐰𝐬') ⟨[], (List.append_nil _).symm⟩ rail hE hleaf hl k hk
  have hp : (𝐏𝐒) l s t k := Or.inr ⟨hl, hk, hcont⟩
  -- the chain of the leaf
  obtain ⟨v, i₀, hch⟩ := route_islLeafChain X K NT r hcov (plusCatalogue_oldWords X (𝐁) (𝐕) r.program) hin hdec
    (Record.fwdOut (𝐂) K r) (𝐬𝐭) (𝐰𝐬') ⟨[], (List.append_nil _).symm⟩ rail hE hleaf hl hk hp
  have hsl : coreStripL (𝐤) l = false := (coreLeaf_disj _ l hl).2
  have hw : islWalk (𝐰𝐬') (coreStripL (𝐤)) (coreLeafL (𝐤)) (Record.evalWith (𝐂) 𝐄 K 𝐬𝐭 r).2 o
      (CExpr.table l s t) k = some (v, [(some (FlowStep.band (i₀ + 1) k), true),
        (some (FlowStep.band i₀ (1 + k)), true), (some (FlowStep.cross o k), true)]) := by
    simp only [islWalk, hsl, hl, and_self, ↓reduceIte]
    exact hch
  -- the label and the value of the copy
  obtain ⟨off, hoff⟩ := exists_wordNode_of_tableLeaf _ 0 0 hleaf
  obtain ⟨hsv1, hsv2⟩ := hsv off hoff
  rw [kit_privIslVal_tuple X NT K r hcov hin hdec rail hE TL code hτ X' wl startVal hoff hl hk yv y] at hsv2
  have hsb : islStripB (coreStripL (𝐤)) (CExpr.table l s t : CExpr 𝐐.R.signature) = false := by
    simp [islStripB, hsl]
  have hlab := islLab_eq (𝐰𝐬') (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privStripLab (𝐂) 𝐄 wl K 𝐬𝐭 (coreStripL (𝐤)) varOf r) (Record.evalWith (𝐂) 𝐄 K 𝐬𝐭 r).2 hoff k
  have hval := privIslVal_eq (𝐂) 𝐄 wl K 𝐬𝐭 X' (coreStripL (𝐤)) (coreLeafL (𝐤)) TL hτ code r y startVal hoff k
  simp only [hsb, Bool.false_eq_true, ↓reduceIte, hw, Option.map_some, Option.getD_some] at hlab hval
  have hsvm : sv m = v := by rw [hsv1]; exact congrArg Prod.fst hlab
  rw [← hsvm] at hw
  obtain ⟨xs, is, hk1, hk2, hk3⟩ := hkind
  refine Or.inr ⟨o, .table l s t, k, _, xs, is, hleaf, fun l' s' t' hJ _ _ => ?_, hw, by rw [hsv2, hval], hm, hk1, hk2,
    hk3, fun x' hx' hcx' => ?_⟩
  · simp only [CExpr.table.injEq] at hJ
    obtain ⟨rfl, rfl, rfl⟩ := hJ
    exact ⟨hk, hp⟩
  · obtain rfl := leafCoord_carriers hTI hleaf (privTabTurns_leaf X _ hl s t) hm x' hx' hcx'
    exact ⟨[], rfl, rfl⟩

end Kit

end SymPlGH.Paper.Section14Record
