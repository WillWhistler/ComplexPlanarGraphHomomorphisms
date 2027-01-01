module

public import SymPlGH.Paper.Census.AssemblyCore
public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Reduction
public import SymPlGH.Paper.Census.OperationsPlanar
public import SymPlGH.Paper.Census.OperationsConnected
public import SymPlGH.Paper.Census.DegreeBound
public import SymPlGH.Paper.Census.IsoGraph
public import SymPlGH.Paper.Census.ValueOfParities
public import SymPlGH.Paper.Census.LoopPendantParities
public import SymPlGH.Paper.Census.PlanarCores
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.ViaDefs

/-!
# The census from its certificates

The completeness of the enumerations, by induction on the number of edge occurrences, from
certificates of the shapes checked in `Census/Data`: the simple graphs on at most eight vertices
(`simple_complete`), and the connected multigraphs that are not plane (`complete`), through the
reduction to cores (`reduction`). The two parities of every representative (`parities_of_level`).
The data enter as hypotheses (`CensusData`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example
open SymPlGH.Paper.Census.GraphCode ParityCheck

/-- The two parities of a valid code. -/
def Par (R : GraphCode) : Prop :=
  ∃ h : R.Valid, FourCutsEvenAt (R.toGraph h) ∧ ThreeCutsDivisibleAt (R.toGraph h)

/-- The properties of the data that the proof uses, each checked in `Census/Data`. -/
structure CensusData where
  levelOf : ℕ → List GraphCode
  stepsOf : ℕ → List StepCert
  simpleLevel : ℕ → ℕ → List GraphCode
  simpleStepsOf : ℕ → ℕ → List SimpleStepCert
  levelOf_small : ∀ n, n ≤ 8 → levelOf n = []
  rep_ok : ∀ n R, R ∈ levelOf n → R.Valid ∧ Connected R ∧ ¬ PlaneCode R
  stepsOf_check : ∀ n, 2 ≤ n → n ≤ 13 →
    (stepsOf n).all (StepCert.check (levelOf (n - 1)) (levelOf n)) = true
  stepsOf_cover : ∀ n, 2 ≤ n → n ≤ 13 → (stepsOf n).map (fun c => (c.src, c.op)) =
    (List.range (levelOf (n - 1)).length).flatMap
      (fun s => (opsOf ((levelOf (n - 1)).getD s ⟨0, []⟩)).map (s, ·))
  simpleStepsOf_check : ∀ V e, 1 ≤ V → V ≤ 8 → 1 ≤ e → e ≤ 13 →
    (simpleStepsOf V e).all (SimpleStepCert.check (simpleLevel V (e - 1)) (simpleLevel V e)) = true
  simpleStepsOf_cover : ∀ V e, 1 ≤ V → V ≤ 8 → 1 ≤ e → e ≤ 13 →
    (simpleStepsOf V e).map (fun c => (c.src, c.u, c.w)) =
      (List.range (simpleLevel V (e - 1)).length).flatMap (fun s =>
        (nonEdgesOf ((simpleLevel V (e - 1)).getD s ⟨0, []⟩)).map fun p => (s, p.1, p.2))
  simpleLevel_zero : ∀ V, 1 ≤ V → V ≤ 8 → simpleLevel V 0 = [⟨V, []⟩]
  simple_valid : ∀ V e R, 1 ≤ V → V ≤ 8 → e ≤ 13 → R ∈ simpleLevel V e → R.Valid
  simple_core : ∀ V e R, 1 ≤ V → V ≤ 8 → e ≤ 13 → R ∈ simpleLevel V e → IsCore R →
    R ∈ planarCores ∨ R ∈ levelOf e

variable (D : CensusData)

/-! ### Small facts -/

theorem vertices_eq_one_of_nil {g : GraphCode} (hc : Connected g) (hnil : g.edges = []) :
    g.vertices = 1 := by
  obtain ⟨hg, ⟨v₀⟩, hpre⟩ := hc
  by_contra hne
  have h2 : 1 < g.vertices := by have := v₀.2; omega
  have hr := hpre ⟨0, by omega⟩ ⟨1, h2⟩
  have hstep : ∀ a b : Fin g.vertices, ¬ (g.toGraph hg).EdgeStep a b := by
    rintro a b ⟨e, -⟩
    have := e.2
    simp [hnil] at this
  have key : ∀ {b : Fin g.vertices}, Relation.ReflTransGen (g.toGraph hg).EdgeStep ⟨0, by omega⟩ b →
      b = ⟨0, by omega⟩ := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hbc _ => exact absurd hbc (hstep _ _)
  have := key hr
  simp [Fin.ext_iff] at this

theorem connected_valid {g : GraphCode} (hc : Connected g) : g.Valid := hc.1

theorem multiConnected {g : GraphCode} (hg : g.Valid) (hc : Connected g) :
    MultiGraph.Connected (g.toGraph hg) := by
  obtain ⟨_, h⟩ := hc; exact h

theorem plane_one_vertex_loop : PlaneCode ⟨1, [(0, 0)]⟩ :=
  (planeCode_iff_decision _).2 (by decide +kernel)

theorem plane_one_edge : PlaneCode ⟨2, [(0, 1)]⟩ :=
  (planeCode_iff_decision _).2 (by decide +kernel)

theorem plane_one_vertex : PlaneCode ⟨1, []⟩ :=
  (planeCode_iff_decision _).2 (by decide +kernel)

/-! ### Simple graphs -/

theorem simple_complete : ∀ e, e ≤ 13 → ∀ g : GraphCode, g.Valid → SimpleCode g →
    1 ≤ g.vertices → g.vertices ≤ 8 → g.edges.length = e →
    ∃ R ∈ D.simpleLevel g.vertices e, IsoCode g R := by
  intro e
  induction e with
  | zero =>
    intro _ g hg _ h₁ h₂ hlen
    obtain ⟨V, E⟩ := g
    simp only [List.length_eq_zero_iff] at hlen
    subst hlen
    rw [D.simpleLevel_zero V h₁ h₂]
    exact ⟨_, List.mem_singleton_self _, isoCode_refl _ hg⟩
  | succ e ih =>
    intro he g hg hs h₁ h₂ hlen
    obtain ⟨V, E⟩ := g
    simp only at h₁ h₂ hlen ⊢
    have hne : E ≠ [] := by rintro rfl; simp at hlen
    set p := E.getLast hne with hp
    set E₀ := E.dropLast with hE₀
    have hsplit : E = E₀ ++ [p] := (List.dropLast_append_getLast hne).symm
    have hval := (valid_iff_mem ⟨V, E⟩).mp hg
    have hmem₀ : ∀ q ∈ E₀, q ∈ E := fun q hq => List.mem_of_mem_dropLast hq
    have hg₀ : (⟨V, E₀⟩ : GraphCode).Valid :=
      (valid_iff_mem _).mpr fun q hq => hval q (hmem₀ q hq)
    obtain ⟨hloop, hnd⟩ := hs
    have hnd' := hnd
    rw [hsplit, List.map_append, List.nodup_append] at hnd'
    have hs₀ : SimpleCode ⟨V, E₀⟩ := ⟨fun q hq => hloop q (hmem₀ q hq), hnd'.1⟩
    have hlen₀ : E₀.length = e := by rw [hE₀, List.length_dropLast, hlen]; rfl
    obtain ⟨R₀, hR₀, hiso₀⟩ := ih (by omega) ⟨V, E₀⟩ hg₀ hs₀ h₁ h₂ hlen₀
    have hpE : p ∈ E := List.getLast_mem hne
    have hp₁ := (hval p hpE).1
    have hp₂ := (hval p hpE).2
    have hpq : p.1 ≠ p.2 := hloop p hpE
    have hj : ¬ Joined ⟨V, E₀⟩ p.1 p.2 := by
      have hdis := hnd'.2.2
      rintro (h | h)
      · exact hdis _ (List.mem_map.mpr ⟨_, h, rfl⟩) _ (List.mem_singleton_self _) rfl
      · refine hdis _ (List.mem_map.mpr ⟨_, h, rfl⟩) _ (List.mem_singleton_self _) ?_
        simp only [Prod.mk.injEq]
        exact ⟨min_comm _ _, max_comm _ _⟩
    have hc := D.simpleStepsOf_check V (e + 1) h₁ h₂ (by omega) he
    have hcv := D.simpleStepsOf_cover V (e + 1) h₁ h₂ (by omega) he
    simp only [Nat.add_sub_cancel] at hc hcv
    obtain ⟨h, hh, hiso⟩ := exists_iso_of_simpleStep (D.simpleLevel V e) (D.simpleLevel V (e + 1))
      (D.simpleStepsOf V (e + 1)) (fun h hh => D.simple_valid V (e + 1) h h₁ h₂ he hh) hc hcv hR₀
      hiso₀ hp₁ hp₂ hpq hj
    refine ⟨h, hh, ?_⟩
    have : addEdge ⟨V, E₀⟩ p.1 p.2 = ⟨V, E⟩ := by
      unfold addEdge; rw [hsplit]
    rwa [this] at hiso

/-! ### The census -/

theorem rep_valid {n : ℕ} {R : GraphCode} (hR : R ∈ D.levelOf n) : R.Valid := (D.rep_ok n R hR).1

theorem complete : ∀ n, n ≤ 13 → ∀ g : GraphCode, g.Valid → Connected g → ¬ PlaneCode g →
    g.edges.length = n → ∃ R ∈ D.levelOf n, IsoCode g R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn g hg hc hnp hlen
  by_cases hn0 : n = 0
  · exfalso
    subst hn0
    have hnil : g.edges = [] := List.length_eq_zero_iff.mp hlen
    have h1 := vertices_eq_one_of_nil hc hnil
    obtain ⟨V, E⟩ := g
    simp only at hnil h1
    subst hnil h1
    exact hnp plane_one_vertex
  have hE : 0 < Fintype.card (Fin g.edges.length) := by rw [Fintype.card_fin]; omega
  obtain ⟨g₁, hg₁, hlen₁, hiso, hcase⟩ := reduction (g.toGraph hg) (multiConnected hg hc) hE
  rw [Fintype.card_fin] at hlen₁
  have hgg₁ : IsoCode g g₁ := ⟨hg, hg₁, hiso⟩
  obtain ⟨-, hpl, hcn, hcore⟩ := isoInvariants g g₁ hgg₁
  have hnp₁ : ¬ PlaneCode g₁ := fun h => hnp (hpl.mpr h)
  have hc₁ : Connected g₁ := hcn.mp hc
  rcases hcase with hcore₁ | ⟨g', o, hg', ho, hc', hlen', rfl⟩
  · -- a core
    have hdeg := degreeBound g₁ hg₁ hcore₁
    have hV1 : 1 ≤ g₁.vertices := by obtain ⟨_, ⟨v⟩, _⟩ := hc₁; have := v.2; omega
    have hV8 : g₁.vertices ≤ 8 := by omega
    obtain ⟨R, hR, hiso₁⟩ := simple_complete D n hn g₁ hg₁ ⟨hcore₁.1, hcore₁.2.1⟩ hV1 hV8
      (by omega)
    obtain ⟨-, hplR, -, hcoreR⟩ := isoInvariants g₁ R hiso₁
    rcases D.simple_core _ n R hV1 hV8 hn hR (hcoreR.mp hcore₁) with hpc | hlev
    · exact absurd (hplR.mpr (planeCode_of_mem_planarCores hpc)) hnp₁
    · exact ⟨R, hlev, hgg₁.trans' hiso₁⟩
  · -- one operation on a smaller connected code
    by_cases hnil : g'.edges = []
    · exfalso
      have h1 := vertices_eq_one_of_nil hc' hnil
      obtain ⟨V, E⟩ := g'
      simp only at hnil h1
      subst hnil h1
      cases o with
      | loop v =>
        have : v = 0 := by simp [Op.Fits] at ho; omega
        subst this; exact hnp₁ plane_one_vertex_loop
      | pendant v =>
        have : v = 0 := by simp [Op.Fits] at ho; omega
        subst this; exact hnp₁ plane_one_edge
      | parallel i => simp [Op.Fits] at ho
      | subdivide i => simp [Op.Fits] at ho
    have hnp' : ¬ PlaneCode g' := fun h => hnp₁ ((operationsPlanar g' o hg' ho hnil).mpr h)
    rw [Fintype.card_fin] at hlen'
    have hlen'' : g'.edges.length = n - 1 := by omega
    obtain ⟨R', hR', hiso'⟩ := ih (n - 1) (by omega) (by omega) g' hg' hc' hnp' hlen''
    have hn2 : 2 ≤ n := by
      by_contra h
      have : n - 1 = 0 := by omega
      rw [this, D.levelOf_small 0 (by omega)] at hR'
      simp at hR'
    obtain ⟨h, hh, hisoh⟩ := exists_iso_of_step (D.levelOf (n - 1)) (D.levelOf n) (D.stepsOf n)
      (fun h hh => rep_valid D hh) (D.stepsOf_check n hn2 hn) (D.stepsOf_cover n hn2 hn) hR'
      hiso' ho
    exact ⟨h, hh, hgg₁.trans' hisoh⟩

/-! ### The two parities of the representatives -/

theorem par_of_check {R : GraphCode} (hR : R.Valid) (h : (fourCheck R && threeCheck R) = true) :
    Par R := by
  rw [Bool.and_eq_true] at h
  exact ⟨hR, fourCutsEvenAt_of_fourCheck hR h.1, threeCutsDivisibleAt_of_threeCheck hR h.2⟩

theorem par_of_iso {R S : GraphCode} (hiso : IsoCode R S) (hR : Par R) : Par S := by
  obtain ⟨hr, hs, hi⟩ := hiso
  obtain ⟨hr', h4, h3⟩ := hR
  obtain ⟨e4, e3⟩ := isoParities (R.toGraph hr) (S.toGraph hs) hi
  exact ⟨hs, e4.mp h4, e3.mp h3⟩

theorem par_of_viaOp {S : GraphCode} {o : Op} (hS : Par S) (ho : o.Fits S)
    (hlp : isLoopOrPendant o = true) :
    Par (apply S o) := by
  obtain ⟨hs, h4, h3⟩ := hS
  have hv := apply_valid hs ho
  refine ⟨hv, ?_⟩
  cases o with
  | loop v =>
    obtain ⟨e4, e3⟩ := (loopPendantParities S v hs ho).1 hv
    exact ⟨e4.mpr h4, e3.mpr h3⟩
  | pendant v =>
    obtain ⟨e4, e3⟩ := (loopPendantParities S v hs ho).2 hv
    exact ⟨e4.mpr h4, e3.mpr h3⟩
  | parallel i => simp [isLoopOrPendant] at hlp
  | subdivide i => simp [isLoopOrPendant] at hlp

/-- **The parities of one level**, from those of the previous level. -/
theorem parities_of_level (prev cur : List GraphCode) (steps : List StepCert) (idx : List ℕ)
    (via : List (ℕ × ℕ)) (hvalid : ∀ h ∈ cur, h.Valid)
    (hcheck : steps.all (StepCert.check prev cur) = true)
    (hcover : steps.map (fun c => (c.src, c.op)) =
      (List.range prev.length).flatMap (fun s => (opsOf (prev.getD s ⟨0, []⟩)).map (s, ·)))
    (hdirect : ∀ i ∈ idx, (fourCheck (cur.getD i ⟨0, []⟩) && threeCheck (cur.getD i ⟨0, []⟩)) = true)
    (hvia : via.all (viaOk steps) = true)
    (hcov : (List.range cur.length).all (fun i => idx.contains i || (via.map Prod.fst).contains i) = true)
    (hprev : ∀ R ∈ prev, Par R) : ∀ R ∈ cur, Par R := by
  intro R hR
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem ⟨0, []⟩ hR
  have hc := (List.all_eq_true.mp hcov) i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at hc
  rcases hc with hd | ⟨x, hx, rfl⟩
  · exact par_of_check (hvalid _ hR) (hdirect _ hd)
  · have hv := (List.all_eq_true.mp hvia) x hx
    unfold viaOk at hv
    cases hs : steps[x.2]? with
    | none => rw [hs] at hv; simp at hv
    | some c =>
      rw [hs] at hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      obtain ⟨hdst, hlp⟩ := hv
      have hcm : c ∈ steps := List.mem_of_getElem? hs
      have hmem : (c.src, c.op) ∈ (List.range prev.length).flatMap
          (fun s => (opsOf (prev.getD s ⟨0, []⟩)).map (s, ·)) := by
        rw [← hcover]; exact List.mem_map.mpr ⟨c, hcm, rfl⟩
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hmem
      obtain ⟨s, hsl, o, hof, rfl, rfl⟩ := hmem
      have hfit := (mem_opsOf_iff _ _).mp hof
      have hS := hprev (prev.getD c.src ⟨0, []⟩) (getD_mem_of_lt ⟨0, []⟩ hsl)
      have hP := par_of_viaOp hS hfit hlp
      have hch := (List.all_eq_true.mp hcheck) c hcm
      unfold StepCert.check at hch
      rw [List.getElem?_eq_getElem hsl] at hch
      have hdl : c.dst < cur.length := by rw [hdst]; exact hi
      rw [List.getElem?_eq_getElem hdl] at hch
      simp only at hch
      rw [← List.getD_eq_getElem _ ⟨0, []⟩ hsl, ← List.getD_eq_getElem _ ⟨0, []⟩ hdl, hdst] at hch
      exact par_of_iso ⟨hP.1, hvalid _ hR, isoCheckSound _ _ _ hP.1 (hvalid _ hR) hch⟩ hP

/-- **The parities of one level**, with the certificate of a loop or pendant edge given for each
representative that is not checked directly. -/
theorem parities_of_level' (prev cur : List GraphCode) (steps : List StepCert) (idx : List ℕ)
    (hvalid : ∀ h ∈ cur, h.Valid)
    (hcheck : steps.all (StepCert.check prev cur) = true)
    (hcover : steps.map (fun c => (c.src, c.op)) =
      (List.range prev.length).flatMap (fun s => (opsOf (prev.getD s ⟨0, []⟩)).map (s, ·)))
    (hdirect : ∀ i ∈ idx, (fourCheck (cur.getD i ⟨0, []⟩) && threeCheck (cur.getD i ⟨0, []⟩)) = true)
    (hcov : ∀ i < cur.length, i ∈ idx ∨ ∃ c ∈ steps, c.dst = i ∧ isLoopOrPendant c.op = true)
    (hprev : ∀ R ∈ prev, Par R) : ∀ R ∈ cur, Par R := by
  intro R hR
  obtain ⟨i, hi, rfl⟩ := exists_index_of_mem ⟨0, []⟩ hR
  rcases hcov i hi with hd | ⟨c, hcm, hdst, hlp⟩
  · exact par_of_check (hvalid _ hR) (hdirect _ hd)
  · have hmem : (c.src, c.op) ∈ (List.range prev.length).flatMap
        (fun s => (opsOf (prev.getD s ⟨0, []⟩)).map (s, ·)) := by
      rw [← hcover]; exact List.mem_map.mpr ⟨c, hcm, rfl⟩
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hmem
    obtain ⟨s, hsl, o, hof, rfl, rfl⟩ := hmem
    have hfit := (mem_opsOf_iff _ _).mp hof
    have hS := hprev (prev.getD c.src ⟨0, []⟩) (getD_mem_of_lt ⟨0, []⟩ hsl)
    have hP := par_of_viaOp hS hfit hlp
    have hch := (List.all_eq_true.mp hcheck) c hcm
    unfold StepCert.check at hch
    rw [List.getElem?_eq_getElem hsl] at hch
    have hdl : c.dst < cur.length := by rw [hdst]; exact hi
    rw [List.getElem?_eq_getElem hdl] at hch
    simp only at hch
    rw [← List.getD_eq_getElem _ ⟨0, []⟩ hsl, ← List.getD_eq_getElem _ ⟨0, []⟩ hdl, hdst] at hch
    exact par_of_iso ⟨hP.1, hvalid _ hR, isoCheckSound _ _ _ hP.1 (hvalid _ hR) hch⟩ hP

end SymPlGH.Paper.Census
