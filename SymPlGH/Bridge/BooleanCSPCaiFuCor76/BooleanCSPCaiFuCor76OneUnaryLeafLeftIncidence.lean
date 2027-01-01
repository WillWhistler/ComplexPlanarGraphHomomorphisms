module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafSource

/-!
# Complete variable-shore incidence after repeated unary leaves

Each old edge retains its original unique variable incidence. Each
new edge inherits the unique variable incidence of its recorded old
site, including when several new edges share that site.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

private theorem caiFuCor76PowerOldEdge_ne_newEdge
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (old : Fin base.edgeCount) (index : Fin sites.length) :
    caiFuCor76PowerOldEdge base sites.length old ≠
      caiFuCor76PowerNewEdge base sites.length index := by
  intro heq
  have hval := congrArg Fin.val heq
  simp [caiFuCor76PowerOldEdge,
    caiFuCor76PowerNewEdge] at hval
  omega

private theorem caiFuCor76PowerOldEdge_injective
    (base : RawCode) (sites : List (Fin base.edgeCount)) :
    Function.Injective (caiFuCor76PowerOldEdge base sites.length) := by
  intro first second heq
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simpa [caiFuCor76PowerOldEdge] using hval

private theorem caiFuCor76PowerNewEdge_injective
    (base : RawCode) (sites : List (Fin base.edgeCount)) :
    Function.Injective (caiFuCor76PowerNewEdge base sites.length) := by
  intro first second heq
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simpa [caiFuCor76PowerNewEdge] using Nat.add_left_cancel hval

private theorem caiFuCor76PowerLeavesAt_count_old
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (site old : Fin base.edgeCount) :
    (caiFuCor76PowerLeavesAt base sites site).count
      (caiFuCor76PowerOldEdge base sites.length old) = 0 := by
  apply List.count_eq_zero.mpr
  intro hmem
  obtain ⟨index, _, hvalue⟩ := List.mem_map.mp hmem
  exact caiFuCor76PowerOldEdge_ne_newEdge
    base sites old index hvalue.symm

private theorem caiFuCor76PowerLeavesAt_count_new
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (site : Fin base.edgeCount) (index : Fin sites.length) :
    (caiFuCor76PowerLeavesAt base sites site).count
      (caiFuCor76PowerNewEdge base sites.length index) =
        if sites[index.val] = site then 1 else 0 := by
  rw [caiFuCor76PowerLeavesAt,
    List.count_map_of_injective _ _
      (caiFuCor76PowerNewEdge_injective base sites)]
  simp only [List.filter_reverse, List.count_reverse]
  by_cases hsite : sites[index.val] = site
  · have hp : (sites[index.val] == site) = true := by
      simp [hsite]
    rw [List.count_filter
      (p := fun item : Fin sites.length => sites[item.val] == site)
      (a := index) (l := List.finRange sites.length) hp]
    simp [hsite, List.count_finRange]
  · have hzero :
        (List.finRange sites.length |>.filter fun item =>
          sites[item.val] == site).count index = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      have hp := (List.mem_filter.mp hmem).2
      simp [hsite] at hp
    simp [hsite, hzero]

/-- An old edge occurs among the power leaf ports as often as it occurs among the ports. -/
theorem caiFuCor76PowerLeafPorts_count_old
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (ports : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) :
    (ports.flatMap fun old =>
      caiFuCor76PowerOldEdge base sites.length old ::
        caiFuCor76PowerLeavesAt base sites old).count
          (caiFuCor76PowerOldEdge base sites.length edge) =
      ports.count edge := by
  induction ports with
  | nil => rfl
  | cons old tail ih =>
      have hinj := caiFuCor76PowerOldEdge_injective base sites
      simp [List.flatMap_cons, List.count_cons,
        caiFuCor76PowerLeavesAt_count_old, ih,
        beq_iff_eq, hinj.eq_iff]

/-- The new edge of site `index` occurs among the power leaf ports as often as that site occurs
    among the ports. -/
theorem caiFuCor76PowerLeafPorts_count_new
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (ports : List (Fin base.edgeCount))
    (index : Fin sites.length) :
    (ports.flatMap fun old =>
      caiFuCor76PowerOldEdge base sites.length old ::
        caiFuCor76PowerLeavesAt base sites old).count
          (caiFuCor76PowerNewEdge base sites.length index) =
      ports.count sites[index.val] := by
  induction ports with
  | nil => rfl
  | cons old tail ih =>
      have hne := caiFuCor76PowerOldEdge_ne_newEdge
        base sites old index
      simp [List.flatMap_cons, List.count_cons,
        caiFuCor76PowerLeavesAt_count_new, ih,
        beq_iff_eq, hne]
      by_cases hsite : sites[index.val] = old
      · simp [hsite]
        omega
      · have hreverse : old ≠ sites[index.val] :=
          fun h => hsite h.symm
        simp [hsite, hreverse]

private theorem caiFuCor76OneUnaryLeafCode_sidePortsLeft
    (code : RawInstance) (base : RawCode) :
    let sites := caiFuCor76OneUnaryLeafSites code base
    sidePorts (caiFuCor76OneUnaryLeafCode code base).left =
      (sidePorts base.left).flatMap fun old =>
        caiFuCor76PowerOldEdge base sites.length old ::
          caiFuCor76PowerLeavesAt base sites old := by
  dsimp only
  simp [sidePorts, caiFuCor76OneUnaryLeafCode,
    caiFuCor76PowerLeafLeftRow,
    List.flatMap_map, List.flatMap_assoc]

/-- Every enlarged edge has exactly one variable-shore incidence. -/
theorem caiFuCor76OneUnaryLeafCode_leftIncidence
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (edge : Fin (caiFuCor76OneUnaryLeafCode code base).edgeCount) :
    (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
      edge = 1 := by
  rw [caiFuCor76OneUnaryLeafCode_sidePortsLeft]
  let sites := caiFuCor76OneUnaryLeafSites code base
  refine Fin.addCases (motive := fun current =>
    ((sidePorts base.left).flatMap fun old =>
      caiFuCor76PowerOldEdge base sites.length old ::
        caiFuCor76PowerLeavesAt base sites old).count current = 1)
    ?_ ?_ edge
  · intro old
    change ((sidePorts base.left).flatMap fun original =>
      caiFuCor76PowerOldEdge base sites.length original ::
        caiFuCor76PowerLeavesAt base sites original).count
          (caiFuCor76PowerOldEdge base sites.length old) = 1
    rw [caiFuCor76PowerLeafPorts_count_old]
    exact hleft old
  · intro index
    change ((sidePorts base.left).flatMap fun original =>
      caiFuCor76PowerOldEdge base sites.length original ::
        caiFuCor76PowerLeavesAt base sites original).count
          (caiFuCor76PowerNewEdge base sites.length index) = 1
    rw [caiFuCor76PowerLeafPorts_count_new]
    exact hleft sites[index.val]

/-- The one-unary leaf code of a source uses each edge once on the left. -/
theorem caiFuCor76OneUnaryLeafCode_sourceLeftIncidence
    (P : SymPlGH.Statement.Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω))
    (edge : Fin
      (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).edgeCount) :
    (sidePorts
      (caiFuCor76OneUnaryLeafCode input.val.1 input.val.2).left).count
        edge = 1 := by
  exact caiFuCor76OneUnaryLeafCode_leftIncidence
    input.val.1 input.val.2
    (input.incidence_counts P
      (caiFuCor76TargetLanguage table ω)).1 edge

end SymPlGH.Bridge
