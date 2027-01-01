module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapDiscDiag

/-!
# The two turns and the two ends of a band (Lemma 14.36)

The wires transport the names from the two consecutive turns to the two
ends. Only the four reader kinds matter, so the positions and the lift
can be specified independently of a particular cup expression.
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
  {L₀ : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L₀} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0
local notation "𝐯𝐬" => varLetters (𝐜𝐭) 0 0
local notation "𝐜𝐡" => LetterChainOK (𝐰) (plusPasses (𝐰)) (𝐜𝐭)

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐕" => WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1 (𝐜𝐭)
  (List.ofFn (plusCodes (𝐰) hE z))
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
local notation "𝐧" => plusPresNum (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 3300000
private theorem bandInverse {F : PlanarCounting.Statement.ExactFieldPresentation} {B : RecordDatum F}
    (g : B.Perms) (a : Fin B.letters) (i : Fin (B.readerCount a)) (j : ℕ)
    (h : i.val = moveAtEquiv g a j) : (B.readerAct g⁻¹ a i).val = j := by
  have he : (moveAtEquiv g a).symm i.val = j := (Equiv.symm_apply_eq _).mpr h
  change B.moveAt g⁻¹ a i.val = j at he
  rw [RecordDatum.moveAt, dite_eq_left i.isLt] at he
  exact he

set_option maxHeartbeats 2000000 in
private theorem bandRead {words : List GroupWordNode}
    {z : 𝒵} (hz : plusInv (le_refl _) (𝐗) (𝐰) hE words z)
    {m i : ℕ} (hm : (𝐰𝐜)[m]? = some i) {a : Fin (𝐔).letters} {l : 𝐇}
    (hk : (𝐓𝐋𝐔).kindAt 1 E i = .reader ((𝐓𝐋𝐔).lo l a)) :
    (𝐧 i a).val = (𝐡 i).val := by
  obtain ⟨hmt, he⟩ := List.getElem?_eq_some_iff.mp hm
  subst i
  obtain ⟨_, pos, _, _⟩ := hz.1
  have hltE := readSlots_lt _ _ (plusWordCoords_sub_readSlots X _ _ _ _ hE _ (List.getElem_mem hmt))
  have hn := wrapDisc_off_vars X (hE := hE) (List.getElem_mem hmt)
  obtain ⟨_, _, hs⟩ := plusHiddenNamed_route (hE := hE) (dflt := pos) _ hltE hn _ hk
  obtain ⟨i, hi, _⟩ := hs z hz
  have hlt : (plusHiddenName ws hE (plusDiscTurns ws hE) z (𝐰𝐜)[m]).val < (𝐔).readerCount a := by
    rw [hi, ← plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) l a]
    exact i.isLt
  unfold plusPresNum
  rw [plusRootPres_hidden (plusHiddenName ws hE (plusDiscTurns ws hE)) z (by rwa [exists_get_iff_mem]) hk]
  simp only [Option.map_some, Option.getD_some, decSlot, hlt, dite_true]

local notation "𝐚" => plusLo X (routeTyping X) (concExtra X) x
local notation "𝐛" => plusLo X (routeTyping X) (concExtra X) (dualLetter x)
local notation "𝐀𝐱" => (𝐓𝐋𝐔).lo L (𝐚)
local notation "𝐢" => (𝐧) iC (𝐚)
local notation "𝐣" => (𝐧) jC (𝐛)

/-- The right end reads the name at the first turn. The left end is its
image under the transport of the band. -/
theorem plusBand_disc_diag (hone : PlusOneStart X (𝐰) (𝐜𝐭))
    {words : List GroupWordNode} {z : 𝒵}
    (hz : plusInv (le_refl _) (𝐗) (𝐰) hE words z)
    (x : Letter) (L : 𝐇) (g : (𝐃).Perms)
    {a u v v' : ℕ × ℕ} {k : ℕ} {s : List (FlowStep × Bool)}
    (ha : (a,k) ∈ 𝐯𝐬) (hs : (𝐜𝐡) a s u)
    {m n n' i₁ i₂ iC jC : ℕ}
    (hm : (𝐰𝐜)[m]? = some i₁) (hm' : (𝐰𝐜)[m+1]? = some i₂)
    (hn : (𝐰𝐜)[n]? = some iC) (hn' : (𝐰𝐜)[n']? = some jC)
    (hu : (u,m) ∈ 𝐓𝐬) (hu' : (u,m+1) ∈ 𝐓𝐬) (hv : (v,n) ∈ 𝐓𝐬) (hv' : (v',n') ∈ 𝐓𝐬)
    (hL : (𝐕) u v (moveAtEquiv (R := 𝐃) g (𝐀𝐱))) (hR : (𝐕) u v' 1)
    {l₁ l₂ l₃ l₄ : 𝐇}
    (hk₁ : (𝐓𝐋𝐔).kindAt 1 E i₁ = .reader ((𝐓𝐋𝐔).lo l₁ (𝐚)))
    (hk₂ : (𝐓𝐋𝐔).kindAt 1 E i₂ = .reader ((𝐓𝐋𝐔).lo l₂ (𝐛)))
    (hk₃ : (𝐓𝐋𝐔).kindAt 1 E iC = .reader ((𝐓𝐋𝐔).lo l₃ (𝐚)))
    (hk₄ : (𝐓𝐋𝐔).kindAt 1 E jC = .reader ((𝐓𝐋𝐔).lo l₄ (𝐛))) :
    ((𝐃).readerAct g⁻¹ (𝐀𝐱) (finCongr ((𝐡𝐫) L (𝐚)).symm (𝐢))).val = (𝐣).val ∧
    (𝐧 i₁ (𝐚)).val = (𝐣).val ∧ (𝐧 i₂ (𝐛)).val = (𝐣).val ∧ (𝐣).val = (𝐡 i₁).val := by
  have hcup : (𝐡 i₂).val = (𝐡 i₁).val :=
    wrapDisc_wire X (hE := hE) hone z ha hs hm hm' hu hu' (show (𝐕) u u 1 from ⟨[], rfl, rfl⟩)
  have hi : (𝐢).val = moveAtEquiv (R := 𝐃) g (𝐀𝐱) (𝐡 i₁).val :=
    (bandRead X (hE := hE) hz hn hk₃).trans (wrapDisc_wire X (hE := hE) hone z ha hs hm hn hu hv hL)
  have hj : (𝐣).val = (𝐡 i₁).val :=
    (bandRead X (hE := hE) hz hn' hk₄).trans (wrapDisc_wire X (hE := hE) hone z ha hs hm hn' hu hv' hR)
  exact ⟨(bandInverse (B := 𝐃) g (𝐀𝐱) (finCongr ((𝐡𝐫) L (𝐚)).symm (𝐢)) _ hi).trans hj.symm,
    (bandRead X (hE := hE) hz hm hk₁).trans hj.symm,
    ((bandRead X (hE := hE) hz hm' hk₂).trans hcup).trans hj.symm, hj⟩

/-- The same slot equations from witnesses of the wires to both ends. -/
theorem plusBand_slots_of_wires (hone : PlusOneStart X (𝐰) (𝐜𝐭))
    {words : List GroupWordNode} {z : 𝒵}
    (hz : plusInv (le_refl _) (𝐗) (𝐰) hE words z)
    (x : Letter) (L : 𝐇) (g : (𝐃).Perms)
    {u : ℕ × ℕ} {m i₁ i₂ : ℕ}
    (hm : (𝐰𝐜)[m]? = some i₁) (hm' : (𝐰𝐜)[m+1]? = some i₂)
    (hu : (u, m) ∈ 𝐓𝐬) (hu' : (u, m+1) ∈ 𝐓𝐬)
    {a : ℕ × ℕ} {k : ℕ} {s : List (FlowStep × Bool)} (ha : (a, k) ∈ 𝐯𝐬) (hs : (𝐜𝐡) a s u)
    {iC jC : ℕ}
    (hL : ∃ w, (𝐕) u w (moveAtEquiv (R := 𝐃) g (𝐀𝐱)) ∧
      ∃ n, (𝐰𝐜)[n]? = some iC ∧ (w, n) ∈ 𝐓𝐬)
    (hR : ∃ w, (𝐕) u w 1 ∧ ∃ n, (𝐰𝐜)[n]? = some jC ∧ (w, n) ∈ 𝐓𝐬)
    {l₁ l₂ l₃ l₄ : 𝐇}
    (hk₁ : (𝐓𝐋𝐔).kindAt 1 E i₁ = .reader ((𝐓𝐋𝐔).lo l₁ (𝐚)))
    (hk₂ : (𝐓𝐋𝐔).kindAt 1 E i₂ = .reader ((𝐓𝐋𝐔).lo l₂ (𝐛)))
    (hk₃ : (𝐓𝐋𝐔).kindAt 1 E iC = .reader ((𝐓𝐋𝐔).lo l₃ (𝐚)))
    (hk₄ : (𝐓𝐋𝐔).kindAt 1 E jC = .reader ((𝐓𝐋𝐔).lo l₄ (𝐛))) :
    ((𝐃).readerAct g⁻¹ (𝐀𝐱) (finCongr ((𝐡𝐫) L (𝐚)).symm (𝐢))).val = (𝐣).val ∧
    (𝐧 i₁ (𝐚)).val = (𝐣).val ∧ (𝐧 i₂ (𝐛)).val = (𝐣).val ∧ (𝐣).val = (𝐡 i₁).val := by
  obtain ⟨w, hw, n, hn, hv⟩ := hL
  obtain ⟨w', hw', n', hn', hv'⟩ := hR
  exact plusBand_disc_diag X hone hz x L g ha hs hm hm' hn hn' hu hu' hv hv' hw hw' hk₁ hk₂ hk₃ hk₄


end SymPlGH.Paper.Section14Record
