module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapRead
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapReach
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapSlotName
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBand
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLive
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPos

/-! Slot relations at the two ends and the read cup of a one-letter wrap (Lemma 14.36). -/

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
include hE in
/-- The turn coordinates of the closed text avoid the variable coordinates. -/
theorem wrapDisc_off_vars {j : ℕ} (hj : j ∈ 𝐰𝐜) : j ∉ ps := by
  intro hp
  refine disjoint_vars_wordCoords ws (fun J hJ _ _ h' p hp => ?_) c hE j hp hj
  exact readSlots_lt _ p (by rwa [plusWp_eq_readSlots X (routeTyping X) (concExtra X) ws J hJ h'] at hp)

private theorem wrapDisc_inverse {F : PlanarCounting.Statement.ExactFieldPresentation} {B : RecordDatum F}
    (g : B.Perms) (a : Fin B.letters) (i : Fin (B.readerCount a)) (j : ℕ)
    (h : i.val = moveAtEquiv g a j) : (B.readerAct g⁻¹ a i).val = j := by
  have he : (moveAtEquiv g a).symm i.val = j := (Equiv.symm_apply_eq _).mpr h
  change B.moveAt g⁻¹ a i.val = j at he
  rw [RecordDatum.moveAt, dite_eq_left i.isLt] at he
  exact he

set_option maxHeartbeats 2000000 in
/-- Read the name transported along an actual wire from one turn to another. -/
theorem wrapDisc_wire (hone : PlusOneStart X (𝐰) (𝐜𝐭))
    (z : 𝒵) {a u v : ℕ × ℕ} {k : ℕ} {s : List (FlowStep × Bool)}
    (ha : (a, k) ∈ 𝐯𝐬) (hs : (𝐜𝐡) a s u)
    {m n j j' : ℕ} (hm : (𝐰𝐜)[m]? = some j) (hn : (𝐰𝐜)[n]? = some j')
    (hu : (u,m) ∈ 𝐓𝐬) (hv : (v,n) ∈ 𝐓𝐬)
    {π : Equiv.Perm ℕ} (hp : (𝐕) u v π) :
    (𝐡 j').val = π (𝐡 j).val := by
  obtain ⟨p, hpt, he⟩ := hp
  obtain ⟨hmt, ej⟩ := List.getElem?_eq_some_iff.mp hm
  obtain ⟨hnt, ej'⟩ := List.getElem?_eq_some_iff.mp hn
  subst j j' π
  exact plusHiddenName_move (hE := hE) (concTablesPassC (Option.isSome_iff_exists.mpr ⟨_, hE⟩))
    hone z hmt hnt ha hs hu hv hpt

set_option maxHeartbeats 2000000 in
private theorem wrapDisc_read {words : List GroupWordNode}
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

local notation "𝐰𝐄" => plusWrap1E X (routeTyping X) (concExtra X) x ed
local notation "𝐰𝐌" => plusWrap1EM X (routeTyping X) (concExtra X) x ed'
local notation "𝐚" => plusLo X (routeTyping X) (concExtra X) x
local notation "𝐛" => plusLo X (routeTyping X) (concExtra X) (dualLetter x)
local notation "𝐋" => leftLift (𝐓𝐋𝐔).σ [𝐚] (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐛]) ρ)
local notation "𝐀𝐱" => (𝐓𝐋𝐔).lo (𝐋) (𝐚)
local notation "𝐢" => (𝐧) iC (𝐚)
local notation "𝐣" => (𝐧) jC (𝐛)
local notation "𝐛₁" => offAt E p + 13
local notation "𝐛₂" => offAt E p + 16

set_option maxHeartbeats 3500000 in
/-- The left front number is the transported cup number, while the right front
number and both readings in the cup agree. The final equality identifies the
right number with the name at the first turn of the cup. -/
theorem plusWrap1_disc_diag (hone : PlusOneStart X (𝐰) (𝐜𝐭))
    {words : List GroupWordNode} {z : 𝒵}
    (hz : plusInv (le_refl _) (𝐗) (𝐰) hE words z)
    (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : OExpr (𝐔).signature [] vd)
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)}
    {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (hD : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE))) p W o ρ)
    (ed' : OExpr (𝐔).signature [] vd) (μ : Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐌))
    (hμ : μ.2.1 = ((𝐔).labelsToMirrors (𝐰𝐄) (lab z)).2.1) (g : (𝐃).Perms)
    {a u v v' : ℕ × ℕ} {k : ℕ} {s : List (FlowStep × Bool)}
    (ha : (a,k) ∈ 𝐯𝐬) (hs : (𝐜𝐡) a s u)
    {m n n' iC jC : ℕ}
    (hm : (𝐰𝐜)[m]? = some (𝐛₁)) (hm' : (𝐰𝐜)[m+1]? = some (𝐛₂))
    (hn : (𝐰𝐜)[n]? = some iC) (hn' : (𝐰𝐜)[n']? = some jC)
    (hu : (u,m) ∈ 𝐓𝐬) (hu' : (u,m+1) ∈ 𝐓𝐬) (hv : (v,n) ∈ 𝐓𝐬) (hv' : (v',n') ∈ 𝐓𝐬)
    (hL : (𝐕) u v (moveAtEquiv (R := 𝐃) g (𝐀𝐱))) (hR : (𝐕) u v' 1)
    {l₁ l₂ l₃ l₄ : 𝐇}
    (hk₁ : (𝐓𝐋𝐔).kindAt 1 E (𝐛₁) = .reader ((𝐓𝐋𝐔).lo l₁ (𝐚)))
    (hk₂ : (𝐓𝐋𝐔).kindAt 1 E (𝐛₂) = .reader ((𝐓𝐋𝐔).lo l₂ (𝐛)))
    (hk₃ : (𝐓𝐋𝐔).kindAt 1 E iC = .reader ((𝐓𝐋𝐔).lo l₃ (𝐚)))
    (hk₄ : (𝐓𝐋𝐔).kindAt 1 E jC = .reader ((𝐓𝐋𝐔).lo l₄ (𝐛))) :
    ((𝐃).readerAct g⁻¹ (𝐀𝐱) (finCongr ((𝐡𝐫) (𝐋) (𝐚)).symm (𝐢))).val = (𝐣).val ∧
    valsAt (𝐰𝐌) μ 13 = (𝐣).val ∧ valsAt (𝐰𝐌) μ 16 = (𝐣).val ∧ (𝐣).val = (𝐡 (𝐛₁)).val := by
  have hcup : (𝐡 (𝐛₂)).val = (𝐡 (𝐛₁)).val :=
    wrapDisc_wire X (hE := hE) hone z ha hs hm hm' hu hu' (show (𝐕) u u 1 from ⟨[], rfl, rfl⟩)
  have hi : (𝐢).val = moveAtEquiv (R := 𝐃) g (𝐀𝐱) (𝐡 (𝐛₁)).val :=
    (wrapDisc_read X (hE := hE) hz hn hk₃).trans (wrapDisc_wire X (hE := hE) hone z ha hs hm hn hu hv hL)
  have hj : (𝐣).val = (𝐡 (𝐛₁)).val :=
    (wrapDisc_read X (hE := hE) hz hn' hk₄).trans (wrapDisc_wire X (hE := hE) hone z ha hs hm hn' hu hv' hR)
  obtain ⟨h13, h16⟩ := plusWrap1_vals_of_gate (hE := hE) (plusHiddenName ws hE (plusDiscTurns ws hE)) x ed hD z ed' μ hμ
  exact ⟨(wrapDisc_inverse (B := 𝐃) g (𝐀𝐱) (finCongr ((𝐡𝐫) (𝐋) (𝐚)).symm (𝐢)) _ hi).trans hj.symm,
    (h13.trans (wrapDisc_read X (hE := hE) hz hm hk₁)).trans hj.symm,
    ((h16.trans (wrapDisc_read X (hE := hE) hz hm' hk₂)).trans hcup).trans hj.symm, hj⟩


end SymPlGH.Paper.Section14Record
