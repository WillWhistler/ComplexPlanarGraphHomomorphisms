module

public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurn
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnWindow
public import SymPlGH.Paper.Section14PlusDiscC1HidCover
public import SymPlGH.Paper.Section14PlusDiscTextLinked

/-! Hidden turns in the interval of a local tensor in a root text of D⁺. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

private theorem localTurn_comp_arm {P : PlusData} {c f g : CExpr P.R.signature} {p : List Step}
    (hp : compressedSub c p = some (.comp f g)) : compressedSub c (p ++ [.compL]) = some f := by
  refine (compressedSub_append (P := P) [.compL] hp).trans ?_
  simp only [compressedSub]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 2400000

local notation "𝐏" => plusDataAt X R ex
local notation "𝐒" => (plusRD X R ex).signature
local notation "𝐗" => plusX X R ex
local notation "𝐜𝐮" => letterCupOf (R := plusRD X R ex) (plusLo X R ex)
  ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

variable {Cat : PlusCatalogue 𝐏} {r : Record} {c f g : CExpr 𝐒}
  {p : List Step} {E : Σ u v, OExpr 𝐒 u v} {ps : List ℕ}

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐟𝐥" => flatten Cat r.program
local notation "𝐖𝐜" => wordCoords 𝐖 𝐗 (plusWp X R ex 𝐖)
local notation "𝐂𝐪" => plusColourCoords X R ex Cat r.program 𝐖 c
local notation "𝐓" => turnLetters 𝐗 𝐖 𝐜𝐮 plusTabTurns
local notation "𝐍" => nTurns 𝐗 𝐖 𝐜𝐮
local notation "𝐇" => c1HidTurns (𝐖𝐜 c) 𝐂𝐪 (offAt E.2.2 p)
local notation "𝐛" => compressedBase c (p ++ [.compL]) 0
local notation "𝐳" => 0 + compressedTurnBase 𝐍 c (p ++ [.compL])

/-- A listed hidden turn of the first arm is carried inside that arm, off the colour wires of the root. -/
theorem c1HidTurns_local_carrier (hp : compressedSub c p = some (.comp f g))
    (he : CExpr.expandVars 𝐗 𝐖 c = some (E, ps))
    {m : ℕ} (hm : m ∈ 𝐇 (arityC 𝐖 𝐗 f)) :
    ∃ x, (x, m) ∈ 𝐓 f 𝐳 𝐛 ∧ (x, m) ∈ 𝐓 c 0 0 ∧ ¬ ColourTurnC Cat r.program c x := by
  obtain ⟨hml, hmc⟩ := List.mem_filter.mp hm
  have hml := List.mem_range.mp hml
  simp only [decide_eq_true_eq, List.getD_eq_getElem _ _ hml] at hmc
  have hp' : compressedSub c (p ++ [.compL]) = some f := localTurn_comp_arm (P := 𝐏) hp
  have ho := compressedSub_offAt_left hp he
  have hm' : (𝐖𝐜 c)[m]? = some ((𝐖𝐜 c)[m]) := List.getElem?_eq_getElem hml
  obtain ⟨hf, i, y, hi, -, hmi⟩ := compressedSub_wordCoord_inv (turnCoords_lt (fun _ => rfl))
    hp' he hm' (by rw [ho]; exact hmc.1) (by rw [ho]; exact hmc.2.1)
  have hi' : i < 𝐍 f := (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨x, hx⟩ := exists_turnLetter 𝐗 𝐖 𝐜𝐮 plusTabTurns f 𝐳 𝐛
    (fun o' e hm' tb' j hj => plus_leaf_carrier X R ex 𝐖 o' e (not_comp_of_mem_leavesFrom f 𝐛 hm').1
      (not_comp_of_mem_leavesFrom f 𝐛 hm').2 (expands_of_mem_leavesFrom 𝐗 𝐖 f 𝐛 hf _ hm') tb' j hj) i hi'
  have hx' : (x, m) ∈ 𝐓 f 𝐳 𝐛 := by
    rw [hmi]
    simpa only [Nat.zero_add] using hx
  have hroot : (x, m) ∈ 𝐓 c 0 0 := localTurn_at_root hp' hx'
  exact ⟨x, hx', hroot, not_colourTurnC_of_plusColourCoords X R ex Cat r.program 𝐖 hml hmc.2.2 hroot⟩

/-- The four local shapes contribute no hidden turns to a C1 key in the whole expression. -/
theorem c1HidTurns_localShape (hinj : Cat.LettersApart) (hX : ColTables Cat r.program c)
    {a : Section14Composite.Piece 𝐏} (ha : LocalShape Cat r.program a)
    (hp : compressedSub c p = some (.comp a.expr g)) (he : CExpr.expandVars 𝐗 𝐖 c = some (E, ps)) :
    𝐇 (arityC 𝐖 𝐗 a.expr) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  obtain ⟨x, hx, -, hn⟩ := c1HidTurns_local_carrier X R ex hp he hm
  have hp' : compressedSub c (p ++ [.compL]) = some a.expr := localTurn_comp_arm (P := 𝐏) hp
  exact hn (localShape_turnColour_at hinj hX ha ((subAt_self _).of_compressedSub hp') hx)

/-- Every hidden turn of a C1 port comes from a separate one-letter cup on a non-colour wire.
Its carrier and precise leaf number are displayed. -/
theorem c1HidTurns_inPort (hinj : Cat.LettersApart) (hX : ColTables Cat r.program c)
    {t : Term Letter (Section14Composite.Piece 𝐏)} (ht : InPort 𝐊 t) (hs : Section14Composite.AtomShapes Cat r.program t)
    (hp : compressedSub c p = some (.comp (𝐟𝐥 t) g)) (he : CExpr.expandVars 𝐗 𝐖 c = some (E, ps))
    {m : ℕ} (hm : m ∈ 𝐇 (arityC 𝐖 𝐗 (𝐟𝐥 t))) :
    ∃ X' j a o', ((𝐊).cup X', o') ∈ atomsAt Cat r.program t 𝐛 ∧ X'[j]? = some a ∧
      a ∈ Cat.letters ∧ Cat.isColour a = false ∧
      (o' + 2*j, CExpr.cup (Cat.leafAddr r.program a, false)) ∈ leavesFrom c 0 ∧
      ((o' + 2*j, 0), m) ∈ 𝐓 c 0 0 := by
  obtain ⟨x, hx, hr, hn⟩ := c1HidTurns_local_carrier X R ex hp he hm
  have hp' : compressedSub c (p ++ [.compL]) = some (𝐟𝐥 t) := localTurn_comp_arm (P := 𝐏) hp
  obtain ⟨X', j, a, o', hA, hj, ha, hc, rfl, hl⟩ :=
    inPort_turnCup hinj hX ht hs ((subAt_self _).of_compressedSub hp') hx hn
  exact ⟨X', j, a, o', hA, hj, ha, hc, hl, hr⟩


end SymPlGH.Paper.Section14Record
