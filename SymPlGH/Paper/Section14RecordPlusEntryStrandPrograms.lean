module

public import SymPlGH.Paper.Section14RecordPlusEntryStrandStates
public import SymPlGH.Paper.Section14RecordPlusEntryEvalStates

/-!
# The programs of the states of the currents of `D⁺` (Section 14.10, Lemma 14.37)

At the currents of `D⁺`, the bank letters and the strands (`plusCurS`), the current of a state and its transition
through a typed letter are read by programs (`plusClStrandP`, `plusTrStrandP`) off the test of the currents
(`plusCurSP`), and the currents read by the walk are closed under the transitions (`plusGl_trStrand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (letterBits)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The current of a state** at the currents of `D⁺`: a bank letter or a strand at the lift of the state. -/
abbrev plusClStrand : ℕ → Fin (plusTDatum X R ex).letters :=
  stateCl (plusTD X R ex) (routePerm X) (plusCurS X R) (routeM₀ X)

/-- **The transition of a state through a typed letter** at the currents of `D⁺`. -/
abbrev plusTrStrand : Letter → ℕ → ℕ :=
  stateTrT (routeKeyData X R) (routePerm X) (plusCurS X R) (routeM₀ X)

/-- **The test of the currents of `D⁺`**: the bank letters and the two strands. -/
abbrev plusCurSP : Program ℕ Bool NB BB :=
  memNatProgram ((routeLetters X).bankLetterList ++ [plusStrandName X R false, plusStrandName X R true])

theorem plusCurSP_run (m : ℕ) : (plusCurSP X R).run m = true ↔ plusCurS X R m := by
  rw [memNatProgram_run, decide_eq_true_iff]
  simp [plusCurS, List.mem_append]

/-- **The current of a state as a program** at the currents of `D⁺`. -/
abbrev plusClStrandP : Program ℕ (Fin (plusTDatum X R ex).letters) NB (finBitEncoding _) :=
  stateClProgram (plusTD X R ex) (routePerm X) (routeM₀ X) (plusCurSP X R)

theorem plusClStrandP_run (N : ℕ) : (plusClStrandP X R ex).run N = plusClStrand X R ex N :=
  stateClProgram_run (plusTD X R ex) (routePerm X) (routeM₀ X) _ (plusCurSP_run X R) N

/-- **The transition of a state through a typed letter as a program** at the currents of `D⁺`. -/
abbrev plusTrStrandP : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB :=
  stateTrTP (routeKeyData X R) (routePerm X) (routeM₀ X) (plusCurSP X R)

theorem plusTrStrandP_run (y : Letter) (N : ℕ) : (plusTrStrandP X R).run (y, N) = plusTrStrand X R y N :=
  stateTrTP_run (routePerm X) (routeM₀ X) _ (plusCurSP_run X R) y N

/-- **The currents of the walk are closed under the transitions** at the currents of `D⁺`: a transition is a typed
name. -/
theorem plusGl_trStrand (y : Letter) (N : ℕ) (_ : N ∈ plusGl X R) : plusTrStrand X R y N ∈ plusGl X R := by
  refine List.mem_cons_of_mem _ (typedName_mem _ ?_ _)
  have hm := plusCurS_tr X R (untypeL y) _ (cur_stateCur (plusCurS_m₀ X R) N)
  rcases plusCurS_cases X R hm with hb | ⟨s, hs⟩
  · exact routeNames_old X R _ (routeBankLetter_old X R hb)
  · rw [hs]
    exact (routeStrand_names X R s).1

end SymPlGH.Paper.Section14Record
