module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandDiag
public import SymPlGH.Paper.Section14PlusHidCarriers
public import SymPlGH.Paper.Section14PlusC3FrontKinds
public import SymPlGH.Paper.Section14PlusExpReaders

/-!
# The names at the turns wired to the cup of a letter of a wrap (Lemma 14.47, Lemma 14.36)

With one label per run, the name at a turn reached with no move by a wire from a turn carrying a chain from a
variable is the name at that turn (`plusName_of_wire`). At a turn coordinate the labelling of the root reads the name
of its run (`plusRoot_val_turn`), and at a reader of a letter the number prescribed is the name (`plusPresNum_turn`).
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

set_option maxHeartbeats 2000000 in
/-- **At a reader coordinate of a turn the number prescribed is the name of its run.** -/
theorem plusPresNum_turn {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (𝐗) (𝐰) hE words z)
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

set_option maxHeartbeats 2000000 in
/-- **At a turn coordinate the labelling of the root reads the name of its run.** -/
theorem plusRoot_val_turn {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (𝐗) (𝐰) hE words z)
    {m i : ℕ} (hm : (𝐰𝐜)[m]? = some i) :
    valsAt E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z) i = (𝐡 i).val := by
  have hmem : i ∈ readSlots E :=
    plusWordCoords_sub_readSlots X _ _ _ _ hE _ (List.mem_of_getElem? hm)
  obtain ⟨x, hx⟩ := Section14Composite.kindAt_reader_of_mem_readSlots (𝐓𝐋𝐔) 1 E i hmem
  obtain ⟨a, l, hki, rfl⟩ := SymPlGH.Evaluation.Odd.Record.kindIdx_of_kindAt_reader (T := 𝐓𝐋𝐔) 1 E i x hx
  rw [← plusPresNum_turn X hz hm hx]
  unfold plusPresNum plusRootLab
  exact valsAt_fillL_reader _ _ _ _ _ _ _ _ _ hki

include hE in
/-- A turn of a closed text has a coordinate. -/
theorem plusTurn_coord {x : ℕ × ℕ} {m : ℕ} (h : (x, m) ∈ 𝐓𝐬) : ∃ i, (𝐰𝐜)[m]? = some i := by
  obtain ⟨hT, hl⟩ := turnLetters_carriers (X := X) (R := routeTyping X) (ex := concExtra X) (ws := ws) c 0 0 hE
  rw [hT, List.mem_iff_getElem] at h
  obtain ⟨k, hk, he⟩ := h
  simp only [List.getElem_mapIdx, Prod.mk.injEq, Nat.zero_add] at he
  rw [List.length_mapIdx] at hk
  obtain ⟨-, rfl⟩ := he
  have : k < (𝐰𝐜).length := by
    rw [hl] at hk; exact hk
  exact ⟨_, List.getElem?_eq_getElem this⟩

set_option maxHeartbeats 2000000 in
/-- **With one label per run, a turn reached with no move from a turn carrying a chain has its name.** -/
theorem plusName_of_wire (hone : PlusOneStart X (𝐰) (𝐜𝐭)) (z : 𝒵) {u v : ℕ × ℕ} {m n i j : ℕ}
    (hm : (𝐰𝐜)[m]? = some i) (hu : (u, m) ∈ 𝐓𝐬) (hstart : (plusChainAt X (routeTyping X) (concExtra X) ws c m).isSome)
    (hn : (𝐰𝐜)[n]? = some j) (hv : (v, n) ∈ 𝐓𝐬) (hw : (𝐕) u v 1) :
    (𝐡 j).val = (𝐡 i).val := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hstart
  obtain ⟨a, w, hav, hc, hw'⟩ := plusChainAt_spec hs
  have he : w = u := plusCarrier_unique (hE := hE) hw' hu
  subst w
  simpa using wrapDisc_wire X (hE := hE) hone z hav hc hm hn hu hv hw

end SymPlGH.Paper.Section14Record
