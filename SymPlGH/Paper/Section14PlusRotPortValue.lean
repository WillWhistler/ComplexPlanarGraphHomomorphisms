module

public import SymPlGH.Paper.Section14PlusRotSideChainHyps
public import SymPlGH.Paper.Section14CompositeKitLawsRoute
public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordTableLedgerKit
public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordPlusValueLegsS
public import SymPlGH.Paper.Section14DiscLinkedDefs

/-!
# The value of a block of a port at the datum of the expansion (Lemma 14.43, 'The map of a form')

At the catalogue of the expansion at the matrix of the datum, the block of a port `q` of a side (`rotBlockE`: the
inclusion of the wire of the dual current `A^∨` into the matrices of the colour wire, the colour and the dual colour
passing the string `Y` of the port from its left, and the adjoint of the inclusion of the wire of `B^∨`) and the
transport of `B` past the port with its two current legs bent (`bendE … (transB q B)`), where both expand, have the
same words and the same value (`plusRotPort`); and so have the block of the empty port and the bent identity of the
current (`plusRotPort0`). These are the fields `port` and `port0` of `RotSideHyps`.

The block denotes the inverse map `β` of `Y` through the crossings of the colour (`PlusCatalogue.betaInvRV`), the bent
transport the transport `transV Y B` with its current legs bent (`currentBendV`), and the two agree on the indices of
their strings (`betaInvRV_eqOn_bend`). Where the bent transport expands, the port is a port of a node of old letters
(`portOK_of_bendE`): past the nodes of the program the concatenations of the port with the currents have no word, and
a transport entry travels through old letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Section14RecordKit
  SymPlGH.Evaluation.Odd.Record

/-! ## Expansions of composites -/

section Generic

variable {n : ℕ} {S : CouponSignature n} (Xc : CompressedExpansion S) (pw : WordProgram)

theorem expandVars_comp_parts_isSome {f g : CExpr S} {r : (Σ u v, OExpr S u v) × List ℕ}
    (h : CExpr.expandVars Xc pw (.comp f g) = some r) :
    (CExpr.expandVars Xc pw f).isSome ∧ (CExpr.expandVars Xc pw g).isSome := by
  rcases hf : CExpr.expandVars Xc pw f with _ | ⟨⟨u, v, e⟩, pf⟩
  · simp [CExpr.expandVars, hf] at h
  rcases hg : CExpr.expandVars Xc pw g with _ | ⟨⟨u', v', e'⟩, pg⟩
  · simp [CExpr.expandVars, hf, hg] at h
  simp

theorem expandVars_tensor_parts_isSome {f g : CExpr S} {r : (Σ u v, OExpr S u v) × List ℕ}
    (h : CExpr.expandVars Xc pw (.tensor f g) = some r) :
    (CExpr.expandVars Xc pw f).isSome ∧ (CExpr.expandVars Xc pw g).isSome := by
  rcases hf : CExpr.expandVars Xc pw f with _ | ⟨⟨u, v, e⟩, pf⟩
  · simp [CExpr.expandVars, hf] at h
  rcases hg : CExpr.expandVars Xc pw g with _ | ⟨⟨u', v', e'⟩, pg⟩
  · simp [CExpr.expandVars, hf, hg] at h
  simp

theorem expandVars_table_isSome {l : ℕ} {s t : ℕ × Bool} (h : (CExpr.expandVars Xc pw (.table l s t)).isSome) :
    (Xc.table l (portWordAt pw s) (portWordAt pw t)).isSome := by
  simpa [CExpr.expandVars] using h

/-- **A word past the end of a program is empty.** -/
theorem word_of_length_le {ws : WordProgram} {i : ℕ} (h : ws.length ≤ i) : ws.word i = [] := by
  unfold WordProgram.word WordProgram.reads
  rw [List.getD_eq_default]
  rw [WordProgram.length_readsFrom]
  simpa using h

end Generic

/-! ## At the datum of the expansion -/

section Route

open SymPlGH.CopyPartition SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.WireSystemRoute
  SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open SymPlGH.Evaluation.Frames SymPlGH.Even.Record

variable {nq : ℕ} [Nonempty (Fin nq)] {period phasePeriod : ℕ} {P₀ : Presentation nq nq}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin nq ↪ Fin nq ⊕ Fin nq)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour nq nq) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

local notation "𝕋" => routeTable X (routeTyping X)
local notation "𝒫" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)

/-- **An inclusion at a wire spelled as a dual current** is that of the undualled letter of a bank wire of its side. -/
theorem inclusion_dualWire {s : Bool} {c : Letter} {k : Fin (𝒫).R.signature.coupons}
    (hk : (𝒞).inclusion s c = some k) {A : ℕ} (hw : (𝒞).wl c = [(A, true)]) :
    c.2 = false ∧ c.1 ∈ (routeBanks X).banks s := by
  have hb : c.1 ∈ (routeBanks X).banks s :=
    plusCatalogue_inclusion_bank X (routeBlocks X) (routeBanks X) (by rw [hk]; rfl)
  refine ⟨?_, hb⟩
  obtain ⟨c1, c2⟩ := c
  cases c2
  · rfl
  · exfalso
    rw [plusCatalogue_wl_eq] at hw
    simp only [flatLetter, ite_true, (routeBanks X).bankWord s c1 hb, WordNode.dualWord] at hw
    simp at hw

/-- **An adjoint of an inclusion at a wire spelled as a dual current** is that of the undualled letter of a bank wire
of its side. -/
theorem inclusionAdj_dualWire {s : Bool} {c : Letter} {k : Fin (𝒫).R.signature.coupons}
    (hk : (𝒞).inclusionAdj s c = some k) {A : ℕ} (hw : (𝒞).wl c = [(A, true)]) :
    c.2 = false ∧ c.1 ∈ (routeBanks X).banks s := by
  have hb : c.1 ∈ (routeBanks X).banks s :=
    plusCatalogue_inclusionAdj_bank X (routeBlocks X) (routeBanks X) (by rw [hk]; rfl)
  refine ⟨?_, hb⟩
  obtain ⟨c1, c2⟩ := c
  cases c2
  · rfl
  · exfalso
    rw [plusCatalogue_wl_eq] at hw
    simp only [flatLetter, ite_true, (routeBanks X).bankWord s c1 hb, WordNode.dualWord] at hw
    simp at hw

/-- The table of the expansion has no entry at an empty source. -/
theorem plusTable_nil (l : ℕ) (v : Word) : (𝒫).X.table l [] v = none := by
  show plusTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) l [] v = none
  rcases h : plusTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) l [] v with _ | e
  · rfl
  · exfalso
    obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X (routeTyping X) _ h
    · obtain ⟨s, Y, hu, -⟩ := crossTable_shape X (routeTyping X) _ hc
      simp at hu
    · unfold transTable at ht
      obtain ⟨Y, N, hu, -⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht
      simp at hu

/-- **A transport entry at a port travels through old letters.** -/
theorem plusTable_trans_old {l : ℕ} {Y : Word} {B : ℕ} (hB : (𝒞).bank B) {v : Word}
    (h : ((𝒫).X.table l (Y ++ [(B, false)]) v).isSome) : ∀ a ∈ Y, a.1 ∈ (𝒞).oldNames := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  change plusTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) l _ v = some e at he
  obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X (routeTyping X) _ he
  · rw [crossTable_transport X (routeTyping X) _ Y B hB v] at hc
    cases hc
  · unfold transTable at ht
    obtain ⟨Y', N, hu, -, hg, -⟩ := transportTableAt_guard _ _ _ _ _ _ _ ht
    obtain ⟨rfl, -⟩ := List.append_inj' hu rfl
    exact hg.1

theorem length_plusProgram' (ws : WordProgram) :
    ((𝒞).plusProgram ws).length = 18 * (𝒞).n1 ws + 4 * (𝒞).letters.length * (𝒞).n1 ws := by
  rw [PlusCatalogue.plusProgram_eq0, List.length_append, (𝒞).length_plusProgram0 ws]
  simp only [List.length_flatMap, (𝒞).length_transNodes ws, List.map_const', List.length_range,
    List.sum_replicate, smul_eq_mul]
  ring

/-- **Where the transport past a port with its current legs bent expands, the port is a port of a node of old
letters.** -/
theorem portOK_of_bendE {ws : WordProgram} {q : ℕ × Bool} {A B : ℕ} (hB : (𝒞).bank B)
    {r : (Σ u v, OExpr (𝒫).R.signature u v) × List ℕ}
    (h : CExpr.expandVars (𝒫).X ((𝒞).plusProgram ws) (bendE 𝒞 ws [q] A B ((𝒞).transB ws q B)) = some r) :
    (𝒞).PortOK ws q := by
  have F := recordKit_fold X
  -- the transport table expands
  have h1 := (expandVars_comp_parts_isSome _ _ h).2
  obtain ⟨r1, h1⟩ := Option.isSome_iff_exists.mp h1
  have h2 := (expandVars_comp_parts_isSome _ _ h1).1
  obtain ⟨r2, h2⟩ := Option.isSome_iff_exists.mp h2
  have h3 := (expandVars_tensor_parts_isSome _ _ h2).2
  obtain ⟨r3, h3⟩ := Option.isSome_iff_exists.mp h3
  have h4 := (expandVars_tensor_parts_isSome _ _ h3).1
  obtain ⟨r4, h4⟩ := Option.isSome_iff_exists.mp h4
  have h5 := (expandVars_comp_parts_isSome _ _ h4).1
  have ht := expandVars_table_isSome _ _ h5
  have hBl : (B, false) ∈ (𝒞).letters := F.bank_letters B hB
  by_cases hq : q.1 < (𝒞).n1 ws
  · refine ⟨hq, ?_⟩
    have e1 : portWordAt ((𝒞).plusProgram ws) ((𝒞).transAddr ws q.1 q.2 (B, false) true, false) =
        portWordAt ((𝒞).plusProgram ws) q ++ [(B, false)] := by
      show ((𝒞).plusProgram ws).word _ = _
      rw [(𝒞).word_transAddr ws _ hq _ _ hBl, ite_eq_left rfl, PlusCatalogue.word_portNode _ _ _ hq]
    rw [e1] at ht
    exact plusTable_trans_old X hB ht
  · exfalso
    have hlen : ((𝒞).plusProgram ws).length ≤ (𝒞).transAddr ws q.1 q.2 (B, false) true := by
      rw [length_plusProgram']
      unfold PlusCatalogue.transAddr
      have : (𝒞).n1 ws ≤ q.1 := Nat.le_of_not_lt hq
      have : 4 * (𝒞).letters.length * (𝒞).n1 ws ≤ 4 * (𝒞).letters.length * q.1 := Nat.mul_le_mul_left _ this
      omega
    have e1 : portWordAt ((𝒞).plusProgram ws) ((𝒞).transAddr ws q.1 q.2 (B, false) true, false) = [] := by
      show ((𝒞).plusProgram ws).word _ = _
      exact word_of_length_le hlen
    rw [e1, plusTable_nil] at ht
    exact absurd ht (by simp)

/-! ## The block of a port -/

/-- **The block of a port denotes the inverse map `β` through the crossings of the colour**: at a port of a node of
old letters, the inclusion of the wire `(w, false)` of a bank of the side `s`, the colour and the dual colour passing
the string `Y` of the port from its left, and the adjoint of the inclusion of `(b, false)`, with legs that read, denote
`betaInvRV Y (w, false) (b, false)`. -/
theorem rotBlock_cden (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr (𝒫).R.signature)
    (hl : LegsRead 𝒞 ws leg) (i ji ja : ℕ) {s : Bool} {w b : ℕ} {k k' : Fin (𝒫).R.signature.coupons}
    (hk : (𝒞).inclusion s (w, false) = some k) (hk' : (𝒞).inclusionAdj s (b, false) = some k')
    (hw : w ∈ (routeBanks X).banks s) {q : ℕ × Bool} (hq : (𝒞).PortOK ws q) :
    CDen ((𝒞).plusProgram ws) (rotBlockE 𝒞 ws s (occPiece 𝒞 ws leg i ji k ((𝒞).wl (w, false)) (colourPair 𝒞 s))
        (occPiece 𝒞 ws leg i ja k' (colourPair 𝒞 s) ((𝒞).wl (b, false))) q)
      ((𝒞).betaInvRV (𝕋).alphabet.dim (portWordAt ((𝒞).plusProgram ws) q) (w, false) (b, false)) := by
  have hP := pieceHyps_kit X (routeBlocks X) (routeBanks X) ws
  set Y := portWordAt ((𝒞).plusProgram ws) q with hY
  have lY : (𝒞).Listed Y := hP.port q
  have lCv : (𝒞).colourLetter s true ∈ (𝒞).letters := (𝒞).colourLetter_mem s true
  have lC : (𝒞).colourLetter s false ∈ (𝒞).letters := (𝒞).colourLetter_mem s false
  have hcp : (𝒞).Listed (colourPair 𝒞 s) := by
    intro a ha
    simp only [colourPair, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact lCv
    · exact lC
  have hcpm : (colourPair 𝒞 s).map (𝒫).X.letterOf =
      [(𝒫).X.letterOf (((𝒞).colour s).1, !((𝒞).colour s).2), (𝒫).X.letterOf ((𝒞).colour s)] := by
    simp [colourPair, PlusCatalogue.colourLetter]
  obtain ⟨hu, hv⟩ := (𝒞).inclusion_words s _ k hk
  have i1 := cden_wrapOcc hP (hl i ji) k ((𝒞).wl (w, false)) (colourPair 𝒞 s) hu (hv.trans hcpm.symm)
    (hP.wl _) hcp
  obtain ⟨hu', hv'⟩ := (𝒞).inclusionAdj_words s _ k' hk'
  have a1 := cden_wrapOcc hP (hl i ja) k' (colourPair 𝒞 s) ((𝒞).wl (b, false)) (hu'.trans hcpm.symm) hv'
    hcp (hP.wl _)
  have iY := cden_identity (P := 𝒫) (pw := (𝒞).plusProgram ws) q
  rw [← hY] at iY
  have iCv := cden_identity (P := 𝒫) (pw := (𝒞).plusProgram ws) ((𝒞).colourPort ws s true)
  rw [word_colourPort] at iCv
  have iC := cden_identity (P := 𝒫) (pw := (𝒞).plusProgram ws) ((𝒞).colourPort ws s false)
  rw [word_colourPort] at iC
  have cr0 := (pieceDen_crossPiece hP s hq).1
  have cr := cr0.of_eqOn (crossRightV_single s false Y)
    (hP.dfits (by rw [crossRightV_src]; simpa [lC] using lY))
    (hP.dfits (by rw [crossRightV_tgt]; simpa [lC] using lY))
  have cd0 := (pieceDen_crossDual hP s hq).1
  rw [bendColV_colour _ _ (fun _ => rfl)] at cd0
  have cd : CDen ((𝒞).plusProgram ws) (crossDualExpr 𝒞 ws s [q]) ((𝒞).crossDualV (𝕋).alphabet.dim s Y) := cd0
  have hcv : (𝒞).colourLetter s true = (((𝒞).colour s).1, true) := rfl
  have c4 := cden_tensor iY a1
  have c3 := cden_tensor cd iC
  have c2 := cden_tensor iCv cr
  have c1 := cden_tensor i1 iY
  have c34 := cden_comp (dimE := (𝕋).alphabet.dim) c3 c4
    (by simp [NVal.tensor, NVal.idOn, PlusCatalogue.crossDualV, currentBendV_tgt, couponVal, colourPair, hcv])
    (hP.dfits (by
      simp only [NVal.tensor, NVal.idOn, PlusCatalogue.crossDualV, currentBendV_tgt, PlusCatalogue.listed_append]
      exact ⟨⟨lY, by simp [hcv] at lCv ⊢; exact lCv⟩, by simp [lC]⟩))
  have c234 := cden_comp (dimE := (𝕋).alphabet.dim) c2 c34
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, PlusCatalogue.crossDualV, currentBendV_src, crossRight1V_tgt, hcv])
    (hP.dfits (by
      simp only [NVal.tensor, NVal.idOn, crossRight1V_tgt, PlusCatalogue.listed_append]
      exact ⟨by simp [lCv], lY, by simp [lC]⟩))
  have c1234 := cden_comp (dimE := (𝕋).alphabet.dim) c1 c234
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, couponVal, colourPair, crossRight1V_src])
    (hP.dfits (by
      simp only [NVal.tensor, NVal.idOn, couponVal, PlusCatalogue.listed_append]
      exact ⟨hcp, lY⟩))
  have hside : (𝒞).side (w, false) = s := side_bankWire X hw
  unfold PlusCatalogue.betaInvRV
  rw [hside, hk, hk']
  exact c1234

/-- **The bent transport past a port against the block of the port**: at a port of a node of old letters, where the
expression `x` denotes the transport `transV Y B` with its current legs bent, and the block of the port, with the
inclusion of the wire of `A^∨`, `A` the transport of `B` past `Y`, and the adjoint of the inclusion of the wire of
`B^∨`, both expand, they have the same words and the same value. -/
theorem rotPort_of_cden (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr (𝒫).R.signature)
    (hl : LegsRead 𝒞 ws leg) (i ji ja : ℕ) {s : Bool} {c c' : Letter} {k k' : Fin (𝒫).R.signature.coupons}
    {q : ℕ × Bool} {B : ℕ} (hk : (𝒞).inclusion s c = some k) (hk' : (𝒞).inclusionAdj s c' = some k')
    (hwc : (𝒞).wl c = [((𝒞).trW (portWordAt ((𝒞).plusProgram ws) q) B, true)])
    (hwc' : (𝒞).wl c' = [(B, true)]) (hB : (𝒞).bank B) (hq : (𝒞).PortOK ws q) {x : CExpr (𝒫).R.signature}
    (hx : CDen ((𝒞).plusProgram ws) x (currentBendV (𝕋).alphabet.dim
      ((𝒞).transV (portWordAt ((𝒞).plusProgram ws) q) B) (portWordAt ((𝒞).plusProgram ws) q)
      ((𝒞).trW (portWordAt ((𝒞).plusProgram ws) q) B) B))
    {u v u' v' : List (Fin (𝒫).R.letters)} {e : Expr (𝒫).R.signature u v} {e' : Expr (𝒫).R.signature u' v'}
    {ps ps' : List ℕ} (h : CExpr.expandVars (𝒫).X ((𝒞).plusProgram ws) x = some (⟨u, v, e⟩, ps))
    (h' : CExpr.expandVars (𝒫).X ((𝒞).plusProgram ws) (rotBlockE 𝒞 ws s
      (occPiece 𝒞 ws leg i ji k ((𝒞).wl c) (colourPair 𝒞 s))
      (occPiece 𝒞 ws leg i ja k' (colourPair 𝒞 s) ((𝒞).wl c')) q) = some (⟨u', v', e'⟩, ps')) :
    u = u' ∧ v = v' ∧ HEq (Expr.value (𝒫).R.letterDim (𝒫).R.signatureMat e)
      (Expr.value (𝒫).R.letterDim (𝒫).R.signatureMat e') := by
  have hP := pieceHyps_kit X (routeBlocks X) (routeBanks X) ws
  have F := recordKit_fold X
  obtain ⟨hc2, hw⟩ := inclusion_dualWire X hk hwc
  obtain ⟨hc2', hb⟩ := inclusionAdj_dualWire X hk' hwc'
  obtain ⟨w, cb⟩ := c
  obtain ⟨b, cb'⟩ := c'
  simp only at hc2 hc2' hw hb
  subst hc2 hc2'
  set Y := portWordAt ((𝒞).plusProgram ws) q with hY
  have hblk := rotBlock_cden X ws leg hl i ji ja hk hk' hw hq
  have hM : (routeBlocks X).wl b = [(B, true)] := hwc'
  have hN : (routeBlocks X).wl w = [((𝒞).trW Y B, true)] := hwc
  have hE := betaInvRV_eqOn_bend X Y hq.2 s hw hb hM hN
  have hBl : (B, false) ∈ (𝒞).letters := F.bank_letters B hB
  have hAl : ((𝒞).trW Y B, false) ∈ (𝒞).letters := F.bank_letters _ (F.bank_trW Y B hB)
  have lY : (𝒞).Listed Y := hP.port q
  refine value_heq_of_cden hx hblk hE.symm (hP.dfits ?_) (hP.dfits ?_) h h'
  · rw [currentBendV_src]
    simp only [PlusCatalogue.listed_append]
    exact ⟨by simpa using (𝒞).letters_dual _ hAl, lY⟩
  · rw [currentBendV_tgt]
    simp only [PlusCatalogue.listed_append]
    exact ⟨lY, by simpa using (𝒞).letters_dual _ hBl⟩

/-! ## The fields `port` and `port0` -/

/-- **The value of a block of a port is that of the transport past the port with its current legs bent** (Lemma 14.43,
'The map of a form'; the field `port` of `RotSideHyps`), at the catalogue of the expansion at the matrix of the datum,
for legs that read. -/
theorem plusRotPort (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr (𝒫).R.signature)
    (hl : LegsRead 𝒞 ws leg) (i : ℕ) :
    ∀ (s : Bool) (ji ja : ℕ) (c c' : Letter) (k k' : Fin (𝒫).R.signature.coupons) (q : ℕ × Bool) (A B : ℕ),
      (𝒞).inclusion s c = some k → (𝒞).inclusionAdj s c' = some k' → (𝒞).wl c = [(A, true)] →
      (𝒞).wl c' = [(B, true)] → (𝒞).bank B → A = (𝒞).trW (portWordAt ((𝒞).plusProgram ws) q) B →
      ∀ (u v u' v' : List (Fin (𝒫).R.letters)) (e : Expr (𝒫).R.signature u v) (e' : Expr (𝒫).R.signature u' v')
        (ps ps' : List ℕ),
        CExpr.expandVars (𝒫).X ((𝒞).plusProgram ws) (bendE 𝒞 ws [q] A B ((𝒞).transB ws q B)) =
          some (⟨u, v, e⟩, ps) →
        CExpr.expandVars (𝒫).X ((𝒞).plusProgram ws) (rotBlockE 𝒞 ws s (occPiece 𝒞 ws leg i ji k ((𝒞).wl c)
            (colourPair 𝒞 s)) (occPiece 𝒞 ws leg i ja k' (colourPair 𝒞 s) ((𝒞).wl c')) q) =
          some (⟨u', v', e'⟩, ps') →
        u = u' ∧ v = v' ∧ HEq (Expr.value (𝒫).R.letterDim (𝒫).R.signatureMat e)
          (Expr.value (𝒫).R.letterDim (𝒫).R.signatureMat e') := by
  intro s ji ja c c' k k' q A B hk hk' hwc hwc' hB hA u v u' v' e e' ps ps' h h'
  subst hA
  have hP := pieceHyps_kit X (routeBlocks X) (routeBanks X) ws
  have F := recordKit_fold X
  have hq := portOK_of_bendE X hB h
  set Y := portWordAt ((𝒞).plusProgram ws) q with hY
  have hT := cden_transB hP F hq.1 hq.2 hB
  have hBl : (B, false) ∈ (𝒞).letters := F.bank_letters B hB
  have hAl : ((𝒞).trW Y B, false) ∈ (𝒞).letters := F.bank_letters _ (F.bank_trW Y B hB)
  have hbend := cden_currentBend hP hT [q] (N := (𝒞).trW Y B) (M := B)
    (by simp [PlusCatalogue.transV, tableVal, pws_single])
    (by simp [PlusCatalogue.transV, tableVal, pws_single, hY])
    (by simpa using (𝒞).letters_dual _ hAl) (by simpa using (𝒞).letters_dual _ hBl)
  rw [pws_single] at hbend
  exact rotPort_of_cden X ws leg hl i ji ja hk hk' hwc hwc' hB hq hbend h h'

/-- **The value of the block of the empty port is the bent identity of the current** (Lemma 14.43; the field `port0`
of `RotSideHyps`), at the catalogue of the expansion at the matrix of the datum, for legs that read. -/
theorem plusRotPort0 (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr (𝒫).R.signature)
    (hl : LegsRead 𝒞 ws leg) (i : ℕ) :
    ∀ (s : Bool) (ji ja : ℕ) (c c' : Letter) (k k' : Fin (𝒫).R.signature.coupons) (M : ℕ),
      (𝒞).inclusion s c = some k → (𝒞).inclusionAdj s c' = some k' → (𝒞).wl c = [(M, true)] →
      (𝒞).wl c' = [(M, true)] → (𝒞).bank M →
      ∀ (u v u' v' : List (Fin (𝒫).R.letters)) (e : Expr (𝒫).R.signature u v) (e' : Expr (𝒫).R.signature u' v')
        (ps ps' : List ℕ),
        CExpr.expandVars (𝒫).X ((𝒞).plusProgram ws)
            (bendE 𝒞 ws [] M M (.identity ((𝒞).leafAddr ws (M, false), false))) = some (⟨u, v, e⟩, ps) →
        CExpr.expandVars (𝒫).X ((𝒞).plusProgram ws) (rotBlockE 𝒞 ws s (occPiece 𝒞 ws leg i ji k ((𝒞).wl c)
            (colourPair 𝒞 s)) (occPiece 𝒞 ws leg i ja k' (colourPair 𝒞 s) ((𝒞).wl c'))
            ((𝒞).emptyAddr ws, false)) = some (⟨u', v', e'⟩, ps') →
        u = u' ∧ v = v' ∧ HEq (Expr.value (𝒫).R.letterDim (𝒫).R.signatureMat e)
          (Expr.value (𝒫).R.letterDim (𝒫).R.signatureMat e') := by
  intro s ji ja c c' k k' M hk hk' hwc hwc' hB u v u' v' e e' ps ps' h h'
  have hP := pieceHyps_kit X (routeBlocks X) (routeBanks X) ws
  have F := recordKit_fold X
  have hY : portWordAt ((𝒞).plusProgram ws) ((𝒞).emptyAddr ws, false) = [] := word_emptyPort
  have hq : (𝒞).PortOK ws ((𝒞).emptyAddr ws, false) :=
    ⟨(𝒞).n0_lt_n1' ws, fun a ha => by rw [hY] at ha; cases ha⟩
  have hMl : (M, false) ∈ (𝒞).letters := F.bank_letters M hB
  have iM := cden_identity (P := 𝒫) (pw := (𝒞).plusProgram ws) ((𝒞).leafAddr ws (M, false), false)
  rw [show portWordAt ((𝒞).plusProgram ws) ((𝒞).leafAddr ws (M, false), false) = [(M, false)] by
    simp [portWordAt, (𝒞).word_leafAddr ws _ hMl]] at iM
  have hT := iM.of_eqOn (dimE := (𝕋).alphabet.dim) (F.transV_nil M hB).symm
    (hP.dfits (by simp [NVal.idOn, hMl])) (hP.dfits (by simp [NVal.idOn, hMl]))
  have hbend := cden_currentBend hP hT [] (N := M) (M := M)
    (by simp [PlusCatalogue.transV, tableVal, PlusCatalogue.pws])
    (by simp [PlusCatalogue.transV, tableVal, PlusCatalogue.pws, F.trW_nil M])
    (by simpa using (𝒞).letters_dual _ hMl) (by simpa using (𝒞).letters_dual _ hMl)
  have hbend' : CDen ((𝒞).plusProgram ws) (bendE 𝒞 ws [] M M (.identity ((𝒞).leafAddr ws (M, false), false)))
      (currentBendV (𝕋).alphabet.dim ((𝒞).transV (portWordAt ((𝒞).plusProgram ws) ((𝒞).emptyAddr ws, false)) M)
        (portWordAt ((𝒞).plusProgram ws) ((𝒞).emptyAddr ws, false))
        ((𝒞).trW (portWordAt ((𝒞).plusProgram ws) ((𝒞).emptyAddr ws, false)) M) M) := by
    rw [hY, F.trW_nil M]
    exact hbend
  have hwc2 : (𝒞).wl c = [((𝒞).trW (portWordAt ((𝒞).plusProgram ws) ((𝒞).emptyAddr ws, false)) M, true)] := by
    rw [hY, F.trW_nil M]; exact hwc
  exact rotPort_of_cden X ws leg hl i ji ja hk hk' hwc2 hwc' hB hq hbend' h h'

/-- **The legs of the discs of a record read** (`Record.discLeg`), so `plusRotPort` and `plusRotPort0` apply to them. -/
theorem legsRead_discLeg (K : RecordKit) (r : Record) : LegsRead 𝒞 r.program (Record.discLeg 𝒞 K r) :=
  legsRead_stdLegS _ _

end Route

end SymPlGH.Paper.Section14Composite
