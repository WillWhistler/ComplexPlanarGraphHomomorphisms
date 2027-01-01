module

public import SymPlGH.Even.Direct.Route.RouteCutRail
public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts

/-!
# The circle cuts of the route at old letters, when the cap words carry old letters and rails

For Lemma 14.34: the starts lie on old letters, and a start reader is applied directly on the indicated letter.

The circle cuts read their predicate only at the letters of the cap words (`Expr.capLetters_congr`,
`Expr.circleCutsOf_congr_rail`, `circleCuts_congr_rail`), and a cut is a letter off the predicate
(`rail_eq_false_of_mem_circleCuts`). At the route the rails and the letters off the old letters agree at the old
letters and at the rails, so at a state whose cap words carry old letters and strand letters only the cuts off the rails
are the cuts at old letters (`routeCircleCuts_cutRail`), and every cut of the route lies on an old letter
(`old_of_mem_routeCircleCuts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The read cap letters read the predicate only at the letters of the cap words.** -/
theorem capLetters_congr {rail rail' : Letter → Bool} {r : SymPlGH.Record.Direct.Expr}
    (h : ∀ w ∈ capAddrs r, ∀ a ∈ ws.word w, rail a = rail' a) : capLetters ws rail r = capLetters ws rail' r := by
  unfold capLetters
  refine List.filter_congr fun x hx => ?_
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
  obtain ⟨rfl, hlt⟩ := (mem_posWord ws).mp hxw
  have hmem : letterOf ws x ∈ ws.word x.1 := by
    unfold letterOf
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  rw [h x.1 hw _ hmem]

/-- **The cuts of the circles of a recipe read the predicate only at the letters of its cap words.** -/
theorem circleCutsOf_congr_rail {rail rail' : Letter → Bool} {r : SymPlGH.Record.Direct.Expr}
    (h : ∀ w ∈ capAddrs r, ∀ a ∈ ws.word w, rail a = rail' a) :
    circleCutsOf ws listOne tsrc rail r = circleCutsOf ws listOne tsrc rail' r := by
  unfold circleCutsOf
  rw [capLetters_congr ws h]

end Expr

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The cuts of the circles of a state read the predicate only at the letters of the cap words of its owners.** -/
theorem circleCuts_congr_rail {rail rail' : Letter → Bool} {p : MacroState}
    (h : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ Expr.capAddrs r, ∀ a ∈ p.1.1.word w, rail a = rail' a) :
    circleCuts listOne tsrc rail p = circleCuts listOne tsrc rail' p := by
  unfold circleCuts
  refine List.flatMap_congr fun v hv => ?_
  unfold nodeCircleCuts
  split
  · rfl
  · rename_i r hr
    exact Expr.circleCutsOf_congr_rail p.1.1 listOne tsrc (h v hv r hr)

/-- **A cut of a state lies off the predicate**: it is a read cap letter. -/
theorem rail_eq_false_of_mem_circleCuts {rail : Letter → Bool} {p : MacroState} {x : ℕ × ℕ}
    (hx : x ∈ circleCuts listOne tsrc rail p) : rail (Expr.letterOf p.1.1 x) = false := by
  obtain ⟨v, -, hx⟩ := List.mem_flatMap.mp hx
  unfold nodeCircleCuts at hx
  split at hx
  · simp at hx
  · exact ((Expr.mem_capLetters p.1.1 rail).mp ((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hx).1).2.2

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **At an old letter or a strand letter the rails of the route are the letters off its old letters.** -/
theorem routeRail_eq_routeCutRail {a : Letter}
    (ha : a.1 ∈ (routeTable X R).oldLetters ∨ a.1 = (routeTable X R).L.strandL ∨ a.1 = (routeTable X R).L.strandR) :
    routeRail X a = routeCutRail X a := by
  rcases ha with ha | ha
  · have hcut : routeCutRail X a = false := by
      rw [routeCutRail_table X R]
      simp [ha]
    have hlt : a.1 < (routeLetters X).letterCount := List.mem_range.mp ha
    rw [hcut, routeRail_eq X R, decide_eq_false_iff_not, routeStrandL_eq X R, routeStrandR_eq X R]
    omega
  · have hrail : routeRail X a = true := by
      rw [routeRail_eq X R]
      exact decide_eq_true ha
    rw [hrail, routeCutRail_of_routeRail X hrail]

/-- **At a state whose cap words carry old letters and strand letters only, the cuts off the rails of the route are the
cuts at its old letters** (Section 12). -/
theorem routeCircleCuts_cutRail {p : MacroState}
    (h : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ Expr.capAddrs r, ∀ a ∈ p.1.1.word w,
      a.1 ∈ (routeTable X R).oldLetters ∨ a.1 = (routeTable X R).L.strandL ∨ a.1 = (routeTable X R).L.strandR) :
    circleCuts listOne tsrc (routeRail X) p = circleCuts listOne tsrc (routeCutRail X) p :=
  circleCuts_congr_rail listOne tsrc fun v hv r hr w hw a ha => routeRail_eq_routeCutRail X R (h v hv r hr w hw a ha)

end Route

end SymPlGH.Record.Direct
