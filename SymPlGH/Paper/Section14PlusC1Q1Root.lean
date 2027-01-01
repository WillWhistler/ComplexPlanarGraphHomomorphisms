module

public import SymPlGH.Paper.Section14PlusC1Q1Win
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnOn
public import SymPlGH.Paper.Section14PlusDiscPathLeaves

/-!
# The hidden turns of an entry of Rule 1 of the disc with seams of the root (proof of Lemma 14.36)

At an entry `(local u (some l) b, p)` of the family of the closed disc with seams of the root, the turns of the
written-out local tensor `𝐟𝐥 l` are the turns of the text in the window of the local tensor: the turn `i` of `𝐟𝐥 l` is
the turn `z + i` of the text, at the coordinate `y + 1 + offAt E p` for its coordinate `y`, carried by its carrier moved
to the first leaf `𝐛` of the local tensor, with the same colour bit; and every turn of the text whose coordinate lies
in the window is of this form (`c1HidWin_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 4800000

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐀" => Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)
local notation "𝐗" => plusX X 𝐑 𝐞𝐱
local notation "𝐒" => (plusRD X 𝐑 𝐞𝐱).signature
local notation "𝐜𝐮" => letterCupOf (R := plusRD X 𝐑 𝐞𝐱) (plusLo X 𝐑 𝐞𝐱)
  ((plusCore X 𝐑 𝐞𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐖" => runWs X Cp r
local notation "𝐊" => plusKinds 𝐂 r.program
local notation "𝐟𝐥" => flatten 𝐂 r.program
local notation "𝐜" => 𝐟𝐥 (Disc.term 𝐊 tD.Δ)
local notation "𝐖𝐜" => wordCoords 𝐖 𝐗 (plusWp X 𝐑 𝐞𝐱 𝐖) 𝐜
local notation "𝐂𝐪" => plusColourCoords X 𝐑 𝐞𝐱 𝐂 r.program 𝐖 𝐜
local notation "𝐓" => turnLetters 𝐗 𝐖 𝐜𝐮 plusTabTurns 𝐜 0 0
local notation "𝐛" => compressedBase 𝐜 (p ++ [.compL]) 0

local notation "𝐳" => compressedTurnBase (nTurns 𝐗 𝐖 𝐜𝐮) 𝐜 (p ++ [.compL])
local notation "𝐰𝐜𝐋" => wordCoords 𝐖 𝐗 (plusWp X 𝐑 𝐞𝐱 𝐖) (𝐟𝐥 l)
local notation "𝐡𝐜𝐋" => hidCarriers X 𝐑 𝐞𝐱 𝐖 (𝐟𝐥 l) 0

/-- **The turns of the local tensor of an entry of Rule 1 in the window of the text**: (forward) every turn `i` of the
written-out local tensor is the turn `z + i` of the text at the coordinate `y + 1 + offAt E p`, carried by its carrier
moved to `𝐛`; (back) every turn of the text with its coordinate in the window is such a turn; (colour) the colour bit
of the moved carrier is that of the carrier in the local tensor. -/
theorem c1HidWin_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family)
    {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr 𝐒 a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs)) :
    (∀ i < (𝐰𝐜𝐋).length, ∃ y z, (𝐰𝐜𝐋)[i]? = some y ∧ (𝐡𝐜𝐋)[i]? = some z ∧
      (𝐖𝐜)[𝐳 + i]? = some (y + 1 + offAt tD.E p) ∧ ((𝐛 + z.1, z.2), 𝐳 + i) ∈ 𝐓) ∧
    (∀ m j, (𝐖𝐜)[m]? = some j → offAt tD.E p + 1 ≤ j → j < offAt tD.E p + 1 + Expr.arity el →
      ∃ i y, (𝐰𝐜𝐋)[i]? = some y ∧ j = y + 1 + offAt tD.E p ∧ m = 𝐳 + i) ∧
    (∀ z ∈ 𝐡𝐜𝐋, colAt 𝐂 r.program (leavesFrom 𝐜 0) (𝐛 + z.1, z.2) = colAt 𝐂 r.program (leavesFrom (𝐟𝐥 l) 0) z) := by
  obtain ⟨hdv, -, -⟩ := c1HidTurns_root_facts X H h tD hΔ
  obtain ⟨hsub, -⟩ := Disc.family_sub _ _ hdv _ hfam
  have hp : compressedSub 𝐜 p = some (.comp (𝐟𝐥 l) (𝐟𝐥 (Body.term 𝐊 b))) := compressedSub_flatten hsub
  have hp' : compressedSub 𝐜 (p ++ [.compL]) = some (𝐟𝐥 l) := by
    rw [compressedSub_append_bind, hp]; simp [compressedSub]
  have he : CExpr.expandVars 𝐗 𝐖 𝐜 = some (⟨[], [], tD.E⟩, tD.ps) := tD.hE
  have ho : offAt tD.E (p ++ [.compL]) = offAt tD.E p + 1 := compressedSub_offAt_left hp he
  refine ⟨fun i hi => ?_, fun m j hm hlo hhi => ?_, fun z hz => ?_⟩
  · obtain ⟨y, z, hy, hz, hw, ht⟩ := c1TurnWin_fwd X 𝐑 𝐞𝐱 𝐖 hp' he hl hi
    refine ⟨y, z, hy, hz, ?_, ht⟩
    simp only at hw
    rw [hw, ho]
    congr 1
    omega
  · have hwb := turnCoords_lt (X := 𝐗) (ws := 𝐖) (letterCup := 𝐜𝐮) (fun _ => rfl)
    obtain ⟨-, i, y, hy, hj, hmi⟩ := compressedSub_wordCoord_inv hwb hp' he hm (by simp only; rw [ho]; exact hlo)
      (by simp only; rw [ho, arityC_eq 𝐖 hl]; exact hhi)
    refine ⟨i, y, hy, ?_, ?_⟩
    · simp only at hj; rw [hj, ho]; omega
    · rw [hmi]
  · exact c1TurnWin_colAt X 𝐑 𝐞𝐱 𝐂 r.program 𝐖 hp' hz

open Classical in
/-- **Every listed hidden turn of the window is a turn of the local tensor off the colour**: a turn `m` of
`c1HidTurns` (in the window of the local tensor, off the colour turns) is the turn `z + i` of a turn `i` of the
written-out local tensor whose coordinate `y` gives the coordinate `y + 1 + offAt E p` of `m`, whose carrier has the
colour bit `false` in the local tensor, and whose moved carrier carries `m`. -/
theorem c1HidReader_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family)
    {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr 𝐒 a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs))
    {m : ℕ} (hm : m ∈ c1HidTurns 𝐖𝐜 𝐂𝐪 (offAt tD.E p) (Expr.arity el)) :
    ∃ i y z, (𝐰𝐜𝐋)[i]? = some y ∧ (𝐡𝐜𝐋)[i]? = some z ∧ m = 𝐳 + i ∧
      (𝐖𝐜).getD m 0 = y + 1 + offAt tD.E p ∧
      colAt 𝐂 r.program (leavesFrom (𝐟𝐥 l) 0) z = false ∧ ((𝐛 + z.1, z.2), m) ∈ 𝐓 := by
  obtain ⟨hfwd, hback, hcol⟩ := c1HidWin_root X H h tD hΔ hfam hl
  obtain ⟨hml, hmc⟩ := List.mem_filter.mp hm
  have hml := List.mem_range.mp hml
  simp only [decide_eq_true_eq, List.getD_eq_getElem _ _ hml] at hmc
  obtain ⟨i, y, hy, hj, hmi⟩ := hback m _ (List.getElem?_eq_getElem hml) hmc.1 hmc.2.1
  have hi : i < (𝐰𝐜𝐋).length := (List.getElem?_eq_some_iff.mp hy).1
  obtain ⟨y', z, hy', hz, -, ht⟩ := hfwd i hi
  rw [hy] at hy'
  obtain rfl := Option.some.inj hy'
  refine ⟨i, y, z, hy, hz, hmi, by rw [List.getD_eq_getElem _ _ hml, hj], ?_, by rw [hmi]; exact ht⟩
  cases hc : colAt 𝐂 r.program (leavesFrom (𝐟𝐥 l) 0) z
  · rfl
  · exfalso
    have hzm : z ∈ 𝐡𝐜𝐋 := List.mem_of_getElem? hz
    have hcg : colAt 𝐂 r.program (leavesFrom 𝐜 0) (𝐛 + z.1, z.2) = true := by rw [hcol z hzm, hc]
    have hq := hmc.2.2
    unfold plusColourCoords at hq
    exact of_decide_eq_false hq ⟨(compressedBase 𝐜 (p ++ [Step.compL]) 0 + z.1, z.2), m, by rw [hmi]; exact ht,
      hcg, List.getElem?_eq_getElem hml⟩

/-- **The order of the hidden turns of an entry of Rule 1** (the ordering of the names in the key): for every turn `m`
of `c1HidTurns` in the window of the local tensor off the colour turns, its local coordinate `k` (the coordinate of
`m` is `k + 1 + offAt E p`) is a kept hidden reader of `c1HidL`, and the key at its place in `c1Q1L` is the key `kf z`
of the carrier `z` of its local turn, whose move to the first leaf `𝐛` carries `m`. -/
theorem c1Q1Order_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family)
    {a b' : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} {el : Expr 𝐒 a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs)) {α : Type} (kf : ℕ × ℕ → α)
    {m : ℕ} (hm : m ∈ c1HidTurns 𝐖𝐜 𝐂𝐪 (offAt tD.E p) (Expr.arity el)) :
    ∃ k i z, (𝐖𝐜).getD m 0 = k + 1 + offAt tD.E p ∧ m = 𝐳 + i ∧ (𝐡𝐜𝐋)[i]? = some z ∧
      ((𝐛 + z.1, z.2), m) ∈ 𝐓 ∧
      k ∈ c1HidL (colAt 𝐂 r.program (leavesFrom (𝐟𝐥 l) 0)) ((𝐰𝐜𝐋).zip 𝐡𝐜𝐋) ∧
      (c1Q1L (colAt 𝐂 r.program (leavesFrom (𝐟𝐥 l) 0)) kf ((𝐰𝐜𝐋).zip 𝐡𝐜𝐋))[(c1HidL
        (colAt 𝐂 r.program (leavesFrom (𝐟𝐥 l) 0)) ((𝐰𝐜𝐋).zip 𝐡𝐜𝐋)).idxOf k]? = some (kf z) := by
  obtain ⟨i, y, z, hy, hz, hmi, hj, hc, ht⟩ := c1HidReader_root X H h tD hΔ hfam hl hm
  have hnd : (𝐰𝐜𝐋).Nodup := nodup_wordCoords 𝐗 𝐖 (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup 𝐗 _ 𝐖 g) (𝐟𝐥 l) hl
  obtain ⟨h1, h2⟩ := c1Q1L_at _ kf _ _ hnd hy hz hc
  exact ⟨y, i, z, hj, hmi, hz, ht, h1, h2⟩

end SymPlGH.Paper.Section14Record
