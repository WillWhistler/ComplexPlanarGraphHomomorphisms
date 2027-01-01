module

public import SymPlGH.Geometry.PlaneTreeTables

/-!
# Plane tree codes of connected one-sorted plane graphs

Lemmas 15.7 and 17.22 and Section 13.

`planeTreeCorrectOn_treeCodeOf`: for a connected plane graph with at least one vertex
(isolated vertex and loops allowed) and a correct contour code of its computed map, the code
written from the number lists (`treeCodeOf`) is a correct plane tree code for the one-sorted far
ends and legs, with the vertex `i` named `(false, i)`. A graph without edges is a single vertex;
its code is the root alone.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Source PlanarHom.Complexity SymPlGH.Medial TreeWalk
open PlanarCounting.Statement SymPlGH.Algorithm.Pfaffian SymPlGH.Source.Permutation

/-- The walk of a single component covers every dart once. -/
theorem contourWalk_perm_of_single (M : MapCode) (cc : ContourCode) (hc : ContourCorrect M cc)
    (c : ℕ × ℕ × List ℕ × List ℕ) (hcc : cc.2 = [c]) (h : c.1 < M.dartCount) :
    (contourWalk M (fun d => cc.1[d.val]?.getD false) ⟨c.1, h⟩ c.2.1).Perm
      (List.finRange M.dartCount) := by
  have := hc.covers
  rw [flatMap_attach_eq cc.2 (fun x => x.1 < M.dartCount) (hc.roots_valid)
    (fun x h => contourWalk M (fun d => cc.1[d.val]?.getD false) ⟨x.1, h⟩ x.2.1)
    (fun x => if h : x.1 < M.dartCount then
      contourWalk M (fun d => cc.1[d.val]?.getD false) ⟨x.1, h⟩ x.2.1 else [])
    (fun x h => by simp [h])] at this
  rw [hcc] at this
  simpa [h] using this

/-- The contour walk of length `k` has `k` entries. -/
theorem length_contourWalk (M : MapCode) (f : Fin M.dartCount → Bool) :
    ∀ (a : Fin M.dartCount) (k : ℕ), (contourWalk M f a k).length = k
  | _, 0 => rfl
  | a, k + 1 => by simp [contourWalk, length_contourWalk M f _ k]

/-- The orbit tour of the empty table is empty. -/
theorem numericOrbitTour_nil (r : ℕ) : numericOrbitTour [] r = [] := by
  simp [numericOrbitTour, numericOrbitTourVisits, numericFirstOccurrences]

variable (g : PlanarCounting.Statement.GraphCode) (h : g.Valid)

/-- The host of a dart of the mixed code read from the sources and targets of the edges. -/
theorem hostN_mixed (d : ℕ) :
    hostN g.toPlanarHomMixedCode.edges d =
      if d % 2 = 1 then (g.edges.map Prod.fst).getD (d / 2) 0
      else (g.edges.map Prod.snd).getD (d / 2) 0 := by
  simp only [hostN, GraphCode.toPlanarHomMixedCode, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases g.edges[d / 2]? <;> simp

/-- Every vertex of a connected graph with an edge hosts a dart. -/
theorem incident_of_preconnected (hconn : (g.toGraph h).Preconnected)
    (hpos : 0 < g.edges.length) :
    ∀ v < g.toPlanarHomMixedCode.vertices,
      ∃ d < 2 * g.toPlanarHomMixedCode.edges.length, hostN g.toPlanarHomMixedCode.edges d = v := by
  have hlen : g.toPlanarHomMixedCode.edges.length = g.edges.length := by
    simp [GraphCode.toPlanarHomMixedCode]
  have hsrc : ∀ e : Fin g.edges.length, hostN g.toPlanarHomMixedCode.edges (2 * e.val + 1) =
      (g.edges.get e).1 := by
    intro e
    rw [hostN_mixed]
    simp only [show (2 * e.val + 1) % 2 = 1 by omega, ↓reduceIte,
      show (2 * e.val + 1) / 2 = e.val by omega, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem e.isLt, Option.map_some, Option.getD_some, List.get_eq_getElem]
  have hdst : ∀ e : Fin g.edges.length, hostN g.toPlanarHomMixedCode.edges (2 * e.val) =
      (g.edges.get e).2 := by
    intro e
    rw [hostN_mixed]
    simp only [show ¬ (2 * e.val % 2 = 1) by omega, ↓reduceIte,
      show 2 * e.val / 2 = e.val by omega, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem e.isLt, Option.map_some, Option.getD_some, List.get_eq_getElem]
  intro v hv
  have hv' : v < g.vertices := by simpa [GraphCode.toPlanarHomMixedCode] using hv
  let e0 : Fin g.edges.length := ⟨0, hpos⟩
  rcases Relation.ReflTransGen.cases_tail (hconn ((g.toGraph h).src e0) ⟨v, hv'⟩) with h1 | ⟨b, -, e, he⟩
  · refine ⟨2 * 0 + 1, by rw [hlen]; omega, ?_⟩
    rw [hsrc e0]
    exact congrArg Fin.val h1.symm
  · rcases he with ⟨-, hd⟩ | ⟨hs, -⟩
    · refine ⟨2 * e.val, by rw [hlen]; omega, ?_⟩
      rw [hdst e]
      exact congrArg Fin.val hd
    · refine ⟨2 * e.val + 1, by rw [hlen]; omega, ?_⟩
      rw [hsrc e]
      exact congrArg Fin.val hs

/-- **The plane tree code of a graph with a connected computed map is correct**, when every
vertex hosts a dart. -/
theorem planeTreeCorrectOn_treeCodeOf_of_connected (hE : 0 < g.edges.length)
    (hconnG : (g.computedMap h).Connected)
    (hinc : ∀ v < g.toPlanarHomMixedCode.vertices,
      ∃ d < 2 * g.toPlanarHomMixedCode.edges.length, hostN g.toPlanarHomMixedCode.edges d = v)
    (cc : ContourCode) (hc : ContourCorrect (g.computedMap h) cc) :
    PlaneTreeCorrectOn (farOne g.edges) ((List.range g.vertices).map fun i => (false, i))
      g.edges.length (legsOne g.edges)
      (treeCodeOf (g.edges.map Prod.fst) (g.edges.map Prod.snd)
        (SymPlGH.Problem.Potts.rawPottsTables (g.computedMap h)).1 cc) := by
  set code := g.toPlanarHomMixedCode with hcodeDef
  have hv : code.Valid 1 0 := g.toPlanarHomMixedCode_valid h
  have hlen : code.edges.length = g.edges.length := by simp [code, GraphCode.toPlanarHomMixedCode]
  have hcodeE : 0 < code.edges.length := by omega
  have hconnM : (computedRotationMap code hv).Connected := hconnG
  set M := computedRotationMap code hv with hM
  have hMg : g.computedMap h = M := rfl
  have hwf := computedRotationMap_wellFormed code hv
  set f : Fin M.dartCount → Bool := fun d => cc.1[d.val]?.getD false with hf
  have ht : ∀ x, f (M.pairing x) = f x := fun x => (hc.tree_pairing x).symm
  set walk := numericOrbitTour (contourTableN cc.1 (SymPlGH.Problem.Potts.rawPottsTables M).1)
    (cc.2.headD (0, 0, [], [])).1 with hwalkDef
  have htable : contourTableN cc.1 (SymPlGH.Problem.Potts.rawPottsTables M).1 =
      numericSuccessorTable (contourStep M f) := by
    apply List.ext_getElem (by simp [contourTableN, numericSuccessorTable,
      SymPlGH.Problem.Potts.rawPottsTables])
    intro i h1 h2
    have hi : i < M.dartCount := by simpa [numericSuccessorTable] using h2
    have hmi : mateN i < M.dartCount := mateN_lt (n := code.edges.length) hi
    have hp : M.pairing ⟨i, hi⟩ = ⟨mateN i, hmi⟩ := Fin.ext (computed_pairing_val code hv _)
    simp only [contourTableN, numericSuccessorTable, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, contourStep, hp, SymPlGH.Problem.Potts.rawPottsTables,
      List.getD_eq_getElem?_getD, f]
    split_ifs <;> simp [hi, hmi]
  have hwalk : ∀ c, cc.2 = [c] → ∀ (hc1 : c.1 < 2 * code.edges.length),
      walk = (contourWalk M f ⟨c.1, hc1⟩ c.2.1).map Fin.val := by
    intro c hcc hc1
    have hperm := contourWalk_perm_of_single M cc hc c hcc hc1
    have hk : 0 < c.2.1 := by
      have := hperm.length_eq
      rw [length_contourWalk, List.length_finRange] at this
      change c.2.1 = 2 * code.edges.length at this
      omega
    have hcl := hc.closes c (by rw [hcc]; exact List.mem_singleton_self c) hc1
    rw [hwalkDef, htable, hcc]
    exact tour_eq_contourWalk M hwf f ht ⟨c.1, hc1⟩ c.2.1 hk hcl
      (hperm.nodup_iff.mpr (List.nodup_finRange _))
  have hfar : ∀ d < 2 * code.edges.length,
      farOne g.edges (d / 2) (false, hostN code.edges d) =
        some (false, hostN code.edges (mateN d)) := by
    intro d hd
    have he : d / 2 < g.edges.length := by omega
    obtain ⟨a, b⟩ := g.edges[d / 2]
    have hab : g.edges[d / 2]? = some (g.edges[d / 2]'he) := List.getElem?_eq_getElem he
    rw [hostN_mixed, hostN_mixed, div_two_mateN]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hab, Option.map_some,
      Option.getD_some, farOne]
    have hpar : mateN d % 2 = 1 ↔ ¬ d % 2 = 1 := by unfold mateN; split_ifs <;> omega
    by_cases hd1 : d % 2 = 1
    · simp [hd1, hpar]
    · by_cases hba : (g.edges[d / 2]'he).2 = (g.edges[d / 2]'he).1 <;> simp [hd1, hpar, hba]
  have hlegs : ∀ e < code.edges.length, (legsOne g.edges e).Perm
      [(e, (false, hostN code.edges (2 * e + 1))), (e, (false, hostN code.edges (2 * e)))] := by
    intro e he
    have he' : e < g.edges.length := by omega
    apply List.Perm.of_eq
    rw [hostN_mixed, hostN_mixed]
    simp only [show (2 * e + 1) % 2 = 1 by omega, show ¬ (2 * e % 2 = 1) by omega, ↓reduceIte,
      show (2 * e + 1) / 2 = e by omega, show 2 * e / 2 = e by omega, legsOne,
      List.getElem?_eq_getElem he', List.getD_eq_getElem?_getD, List.getElem?_map,
      Option.map_some, Option.getD_some]
  have key := planeTreeCorrectOn_readBack_of_connected code hv hcodeE hconnM
    hinc (fun n => (false, n))
    (fun a b e => by simpa using e) (farOne g.edges) hfar (legsOne g.edges) hlegs cc hc
    walk hwalk
  have hcode : treeCodeOf (g.edges.map Prod.fst) (g.edges.map Prod.snd)
      (SymPlGH.Problem.Potts.rawPottsTables (g.computedMap h)).1 cc =
        readBack (fun n => (false, n)) code.edges cc walk := by
    have hs := stepsAux_eq_mapIdx cc.1 walk []
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] at hs
    simp only [treeCodeOf, readBack, hMg, ← hwalkDef, hs, hcodeDef, hostN_mixed]
  rw [hcode]
  rw [hlen] at key
  exact key


/-- **The plane tree code of a connected plane graph is correct.** -/
theorem planeTreeCorrectOn_treeCodeOf (hplane : (g.toGraph h).IsPlane)
    (hconn : (g.toGraph h).Preconnected) (hpos : 0 < g.vertices) (cc : ContourCode)
    (hc : ContourCorrect (g.computedMap h) cc) :
    PlaneTreeCorrectOn (farOne g.edges) ((List.range g.vertices).map fun i => (false, i))
      g.edges.length (legsOne g.edges)
      (treeCodeOf (g.edges.map Prod.fst) (g.edges.map Prod.snd)
        (SymPlGH.Problem.Potts.rawPottsTables (g.computedMap h)).1 cc) := by
  rcases Nat.eq_zero_or_pos g.edges.length with h0 | hE
  · -- a graph without edges is one vertex
    have hnil : g.edges = [] := List.length_eq_zero_iff.mp h0
    have hv1 : g.vertices = 1 := by
      by_contra hne
      have h2 : 1 < g.vertices := by omega
      rcases Relation.ReflTransGen.cases_tail (hconn ⟨0, hpos⟩ ⟨1, h2⟩) with h1 | ⟨b, -, e, -⟩
      · exact absurd (congrArg Fin.val h1) (by simp)
      · have := e.isLt
        simp [h0] at this
    have hdc : (g.computedMap h).dartCount = 0 := by
      rw [GraphCode.computedMap_dartCount, h0]
    have hcomp : (g.computedMap h).componentCount = 0 := by
      unfold MapCode.componentCount
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun x _ => absurd x.isLt (by omega)
    have hcc : cc.2 = [] := by
      have := hc.one_walk
      rw [hcomp] at this
      exact List.length_eq_zero_iff.mp this
    have hrot : (SymPlGH.Problem.Potts.rawPottsTables (g.computedMap h)).1 = [] := by
      apply List.length_eq_zero_iff.mp
      simp [SymPlGH.Problem.Potts.rawPottsTables, hnil]
    have hcode : treeCodeOf (g.edges.map Prod.fst) (g.edges.map Prod.snd)
        (SymPlGH.Problem.Potts.rawPottsTables (g.computedMap h)).1 cc = ((false, 0), [], []) := by
      simp [treeCodeOf, hcc, hrot, hnil, contourTableN, numericOrbitTour_nil]
    rw [hcode, hv1, hnil]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> intro st hst <;>
      simp only [walkRunOn, Option.some.injEq] at hst <;> subst hst <;>
      first | rfl | simp [WalkState.init]
  · have hpv : g.toPlanarHomMixedCode.PlanarValid 1 0 :=
      (g.toPlanarHomMixedCode_planarValid_iff h).mpr hplane
    exact planeTreeCorrectOn_treeCodeOf_of_connected g h hE
      (computedRotationMap_isPlane _ hpv (g.sourceSupport_connected h hconn hpos)
        (by simpa [GraphCode.toPlanarHomMixedCode] using hE)).2.2.1
      (incident_of_preconnected g h hconn hE) cc hc
end SymPlGH.Geometry
