module

public import SymPlGH.Paper.Section14PlusC3CapNames
public import SymPlGH.Paper.Section14PlusHidTurnIdx
public import SymPlGH.Paper.Section14PlusDiscCloseSim

/-! # Turn indices of an expanded cap and the cap of a pairing -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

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
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐓𝐬" => turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0

set_option maxHeartbeats 3000000

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps))

include hE in
/-- The program's first turn index for a letter of an expanded cap is in range
and is carried by this letter. -/
theorem c1Cap_turn_leaf {ℓ : ℕ × ℕ} {qp : ℕ × Bool} (hcap : (ℓ.1, CExpr.cap qp) ∈ leavesFrom c 0)
    (hk : ℓ.2 < (portWordAt ws qp).length) :
    let m := (plusTurnIdxAt X (routeTyping X) (concExtra X) ws c ℓ).getD 0
    m < (𝐰𝐜).length ∧ (ℓ,m) ∈ (𝐓𝐬) := by
  have h : (plusTurnIdxAt X (routeTyping X) (concExtra X) ws c ℓ).isSome :=
    plusTurnIdxAt_of_mem (mem_hidCarriers_cap hcap hk)
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h₁, h₂, -⟩ := plusTurnIdxAt_spec hE hm
  rw [hm]
  exact ⟨h₂, h₁⟩

include hE in
/-- Both orientations of a cap source give the matching carrier at their actual
turn index. The coordinate is measured in the expanded expression. -/
theorem c1Cap_turn_coord {p : List Step} {qp : ℕ × Bool} {k : ℕ} {y : (ℕ × ℕ) × Bool}
    (hp : compressedSub c p = some (.cap qp))
    (hsrc : (runSrc ws (CExpr.cap qp : CExpr (𝐔).signature) (compressedBase c p 0))[k]? = some y) :
    let m := compressedTurnBase (nTurns (𝐗) ws (𝐜𝐮)) c p + k
    (𝐰𝐜)[m]? = some (offAt E p + (3*k+3)) ∧ (y.1,m) ∈ (𝐓𝐬) := by
  have hk := (List.getElem?_eq_some_iff.mp hsrc).choose
  have hb : k < 2 * (portWordAt ws qp).length := by
    simpa [runSrc, lettersAt, two_mul] using hk
  refine ⟨compressedSub_wordCoord hp hE (plusCap_wordCoords_getElem? X qp hb), ?_⟩
  have h0 := runSrc_shift ws (CExpr.cap qp : CExpr (𝐔).signature) 0 (compressedBase c p 0)
  rw [Nat.zero_add] at h0
  rw [h0, List.getElem?_map] at hsrc
  obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hsrc
  have hm : y₀ ∈ runSrc ws (CExpr.cap qp : CExpr (𝐔).signature) 0 := List.mem_of_getElem? hy₀
  have he : y₀.1.1 = 0 := by
    simp only [runSrc, lettersAt, List.mem_append, List.mem_reverse, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩ <;> rfl
  have ht (tb o : ℕ) : ((o + 0, y₀.1.2), tb + k) ∈ turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns (.cap qp) tb o := by
    have hs := runSrc_shift ws (CExpr.cap qp : CExpr (𝐔).signature) 0 o
    rw [Nat.zero_add] at hs
    have hy : (runSrc ws (CExpr.cap qp : CExpr (𝐔).signature) o)[k]? = some ((o,y₀.1.2), y₀.2) := by
      rw [hs, List.getElem?_map, hy₀]
      simp [shiftLB, shiftL, he]
    obtain ⟨hi, hiy⟩ := List.getElem?_eq_some_iff.mp hy
    simp only [turnLetters, List.mem_map, List.mem_range]
    exact ⟨k, hi, by rw [List.getD_eq_getElem _ _ hi, hiy, Nat.add_zero]⟩
  simpa only [shiftLB, shiftL, he, Nat.zero_add, Nat.add_zero] using compressedSub_turnLetter hp ht 0 0


end SymPlGH.Paper.Section14Record
