module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeftRowCombinatorics
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeftTablePort
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryOccurrenceDecomposition

/-!
# Left rotation of repeated fourth-root unary leaves

The explicit encoded left rows and the attached-marker fold have the
same successor at every old and new edge, even when several requests
use the same old attachment edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem caiFuOneUnaryFold_eq_sites
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane) :
    stateAfter markerLeafNumericThreadStep.run
      (markerMapNumericTables
        (caiFuCor76BaseMap base hleft hright))
      (caiFuRepeatedSiteControls
        (caiFuCor76OneUnaryLeafSites code base)) =
    markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright)) := by
  rw [caiFuRepeatedSiteControls_eq_ofFn]
  exact cai_fu_cor76_one_unary_fold_tables
    code base hleft hright hplane

private theorem cai_fu_one_unary_base_left_length
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1) :
    (markerMapNumericTables
      (caiFuCor76BaseMap base hleft hright)).1.length =
        2 * base.edgeCount := by
  simp [markerMapNumericTables, caiFuCor76BaseMap]
  omega

/-- Every old left dart has the same explicit and scheduled
successor, including sites used repeatedly. -/
theorem caiFuCor76OneUnaryLeftRotation_old
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (edge : Fin base.edgeCount) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[2 * edge.val]? =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val]? := by
  let sites := caiFuCor76OneUnaryLeafSites code base
  let tables := markerMapNumericTables
    (caiFuCor76BaseMap base hleft hright)
  let position := (sidePortEquiv base.left hleft).symm edge
  have hedge :
      (base.left.get position.1).ports.get position.2 = edge := by
    change (sidePortEquiv base.left hleft) position = edge
    exact Equiv.apply_symm_apply _ edge
  have hbase := markerMapNumericTables_toMapCode_left_port
    base (canonicalRotation base hleft hright)
    (canonicalRotation_matches base hleft hright)
    position.1 position.2
  rw [hedge] at hbase
  have hfold := caiFuOneUnaryFold_eq_sites
    code base hleft hright hplane
  have hlength := cai_fu_one_unary_base_left_length
    base hleft hright
  rcases caiFuSite_old_absent_or_last sites edge with
    habsent | ⟨earlier, later, hsplit, hlater⟩
  · have habsentIndex : ∀ index : Fin sites.length,
        sites[index.val] ≠ edge :=
      caiFuSite_absent_at_index sites edge habsent
    obtain ⟨targetPort, hcurrent, hnext⟩ :=
      caiFuPowerLeftRow_old_absent
        base sites (base.left.get position.1) position.2
        (by simpa only [hedge] using habsentIndex)
    have htarget := caiFuCor76OneUnaryTargetMap_left_at_sourcePort
      code base htargetLeft htargetRight
      position.1 targetPort
    rw [hcurrent, hnext, hedge] at htarget
    have hschedule := caiFuRepeatedFold_old_absent
      tables hlength sites edge habsent
    rw [hfold] at hschedule
    exact (htarget.trans hbase.symm).trans
      hschedule.symm
  · let last : Fin sites.length :=
      ⟨earlier.length, by rw [hsplit]; simp⟩
    have hsite : sites[last.val] = edge := by
      have hopt := caiFuSite_lastOccurrence_index
        earlier later edge
      rw [← hsplit] at hopt
      have hbound : earlier.length < sites.length := by
        rw [hsplit]
        simp
      rw [List.getElem?_eq_getElem hbound] at hopt
      simpa [last] using Option.some.inj hopt
    have hlast : ∀ laterIndex : Fin sites.length,
        last < laterIndex →
          sites[laterIndex.val] ≠ edge := by
      intro laterIndex hgreater
      have hotherBound : laterIndex.val <
          (earlier ++ edge :: later).length := by
        rw [← congrArg List.length hsplit]
        exact laterIndex.isLt
      have hgreaterVal : earlier.length < laterIndex.val :=
        hgreater
      have hreadOpt : sites[laterIndex.val]? =
          (earlier ++ edge :: later)[laterIndex.val]? :=
        congrArg (fun current : List (Fin base.edgeCount) =>
          current[laterIndex.val]?) hsplit
      have hread : sites[laterIndex.val] =
          (earlier ++ edge :: later)[laterIndex.val] := by
        simpa only [List.getElem?_eq_getElem laterIndex.isLt,
          List.getElem?_eq_getElem hotherBound,
          Option.some.injEq] using hreadOpt
      rw [hread]
      exact caiFuSite_lastOccurrence_maximal
        earlier later edge hlater laterIndex.val
        hgreaterVal hotherBound
    obtain ⟨targetPort, hcurrent, hnext⟩ :=
      caiFuPowerLeftRow_old_last
        base sites (base.left.get position.1) position.2
        last (by simpa only [hedge] using hsite)
        (by simpa only [hedge] using hlast)
    have htarget := caiFuCor76OneUnaryTargetMap_left_at_sourcePort
      code base htargetLeft htargetRight
      position.1 targetPort
    rw [hcurrent, hnext, hedge] at htarget
    have hschedule := caiFuRepeatedFold_old_last
      tables hlength earlier later edge hlater
    rw [← hsplit] at hschedule
    rw [hfold] at hschedule
    have hlastVal : last.val = earlier.length := rfl
    change (markerMapNumericTables
        (caiFuCor76OneUnaryTargetMap code base
          htargetLeft htargetRight)).1[2 * edge.val]? =
      some (2 * (base.edgeCount + last.val)) at htarget
    rw [hlastVal] at htarget
    exact htarget.trans hschedule.symm

/-- Every appended left dart has the same explicit and scheduled
successor. Its next dart is either the original old successor or the
leaf inserted at the immediately previous matching request. -/
theorem caiFuCor76OneUnaryLeftRotation_new
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (index : Fin (caiFuCor76OneUnaryLeafSites code base).length) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[
          2 * (base.edgeCount + index.val)]? =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * (base.edgeCount + index.val)]? := by
  let sites := caiFuCor76OneUnaryLeafSites code base
  let edge := sites[index.val]
  let tables := markerMapNumericTables
    (caiFuCor76BaseMap base hleft hright)
  let position := (sidePortEquiv base.left hleft).symm edge
  have hedge :
      (base.left.get position.1).ports.get position.2 = edge := by
    change (sidePortEquiv base.left hleft) position = edge
    exact Equiv.apply_symm_apply _ edge
  have hbase := markerMapNumericTables_toMapCode_left_port
    base (canonicalRotation base hleft hright)
    (canonicalRotation_matches base hleft hright)
    position.1 position.2
  rw [hedge] at hbase
  have hfold := caiFuOneUnaryFold_eq_sites
    code base hleft hright hplane
  have hlength := cai_fu_one_unary_base_left_length
    base hleft hright
  rcases caiFuSite_new_first_or_previous sites index with
    ⟨earlier, later, hsplit, hprefixLength, hfirst⟩ |
    ⟨before, between, later, hsplit, hprefixLength, hbetween⟩
  · have hfirstIndex : ∀ earlierIndex : Fin sites.length,
        earlierIndex < index →
          sites[earlierIndex.val] ≠ edge := by
      intro earlierIndex hsmaller
      have hbound : earlierIndex.val <
          (earlier ++ edge :: later).length := by
        rw [← congrArg List.length hsplit]
        exact earlierIndex.isLt
      have hsmallerVal : earlierIndex.val < earlier.length := by
        simpa [hprefixLength] using hsmaller
      have hreadOpt : sites[earlierIndex.val]? =
          (earlier ++ edge :: later)[earlierIndex.val]? :=
        congrArg (fun current : List (Fin base.edgeCount) =>
          current[earlierIndex.val]?) hsplit
      have hread : sites[earlierIndex.val] =
          (earlier ++ edge :: later)[earlierIndex.val] := by
        simpa only [List.getElem?_eq_getElem earlierIndex.isLt,
          List.getElem?_eq_getElem hbound,
          Option.some.injEq] using hreadOpt
      rw [hread]
      exact caiFuSite_first_minimal
        earlier later edge hfirst
        ⟨earlierIndex.val, hbound⟩ hsmallerVal
    obtain ⟨targetPort, hcurrent, hnext⟩ :=
      caiFuPowerLeftRow_new_first
        base sites (base.left.get position.1) position.2
        index hedge.symm
        (by simpa only [hedge] using hfirstIndex)
    have htarget := caiFuCor76OneUnaryTargetMap_left_at_sourcePort
      code base htargetLeft htargetRight
      position.1 targetPort
    rw [hcurrent, hnext] at htarget
    have hschedule := caiFuRepeatedFold_new_first
      tables hlength earlier later edge hfirst
    rw [← hsplit] at hschedule
    rw [hprefixLength] at hschedule
    rw [hfold] at hschedule
    change (markerMapNumericTables
        (caiFuCor76OneUnaryTargetMap code base
          htargetLeft htargetRight)).1[
            2 * (base.edgeCount + index.val)]? =
      some (2 * ((base.left.get position.1).nextPort
        position.2).val) at htarget
    exact (htarget.trans hbase.symm).trans
      hschedule.symm
  · let previous : Fin sites.length :=
      ⟨before.length, by rw [hsplit]; simp⟩
    have hpreviousSite : sites[previous.val] = edge := by
      have hopt := caiFuSite_lastOccurrence_index
        before between edge
      have hprefixBound : before.length <
          (before ++ edge :: between).length := by simp
      have hwholeBound : before.length < sites.length := by
        rw [hsplit]
        simp
      have hprefixRead :
          ((before ++ edge :: between) ++ edge :: later)[
            before.length]? =
          (before ++ edge :: between)[before.length]? :=
        List.getElem?_append_left hprefixBound
      have hwholeRead : sites[before.length]? =
          ((before ++ edge :: between) ++ edge :: later)[
            before.length]? :=
        congrArg (fun current : List (Fin base.edgeCount) =>
          current[before.length]?) hsplit
      have hread : sites[before.length]? = some edge :=
        hwholeRead.trans (hprefixRead.trans hopt)
      rw [List.getElem?_eq_getElem hwholeBound] at hread
      simpa [previous] using Option.some.inj hread
    have hpreviousLt : previous < index := by
      change before.length < index.val
      rw [← hprefixLength]
      simp
    have hgap : ∀ betweenIndex : Fin sites.length,
        previous < betweenIndex → betweenIndex < index →
          sites[betweenIndex.val] ≠ edge := by
      intro betweenIndex hafter hbefore
      have hwholeBound : betweenIndex.val <
          (((before ++ edge :: between) ++
            edge :: later)).length := by
        rw [← congrArg List.length hsplit]
        exact betweenIndex.isLt
      have hafterVal : before.length < betweenIndex.val :=
        hafter
      have hbeforeVal : betweenIndex.val <
          (before ++ edge :: between).length := by
        have hbefore' : betweenIndex.val < index.val := hbefore
        rw [← hprefixLength] at hbefore'
        exact hbefore'
      have hreadOpt : sites[betweenIndex.val]? =
          (((before ++ edge :: between) ++
            edge :: later))[betweenIndex.val]? :=
        congrArg (fun current : List (Fin base.edgeCount) =>
          current[betweenIndex.val]?) hsplit
      have hread : sites[betweenIndex.val] =
          (((before ++ edge :: between) ++
            edge :: later))[betweenIndex.val] := by
        simpa only [List.getElem?_eq_getElem betweenIndex.isLt,
          List.getElem?_eq_getElem hwholeBound,
          Option.some.injEq] using hreadOpt
      rw [hread]
      exact caiFuSite_previous_gap before between later
        edge hbetween
        ⟨betweenIndex.val, hwholeBound⟩
        hafterVal hbeforeVal
    obtain ⟨targetPort, hcurrent, hnext⟩ :=
      caiFuPowerLeftRow_new_previous
        base sites (base.left.get position.1) position.2
        index previous
        hedge.symm
        (by simpa only [hedge] using hpreviousSite)
        hpreviousLt
        (by simpa only [hedge] using hgap)
    have htarget := caiFuCor76OneUnaryTargetMap_left_at_sourcePort
      code base htargetLeft htargetRight
      position.1 targetPort
    rw [hcurrent, hnext] at htarget
    have hschedule := caiFuRepeatedFold_new_previous
      tables hlength before between later edge hbetween
    rw [← hsplit] at hschedule
    rw [hprefixLength] at hschedule
    rw [hfold] at hschedule
    change (markerMapNumericTables
        (caiFuCor76OneUnaryTargetMap code base
          htargetLeft htargetRight)).1[
            2 * (base.edgeCount + index.val)]? =
      some (2 * (base.edgeCount + previous.val)) at htarget
    change (markerMapNumericTables
        ((caiFuCor76OneUnaryLeafSchedule code base).build
          (caiFuCor76OneUnaryLeafSites code base).length
          (caiFuCor76BaseMap base hleft hright))).1[
            2 * (base.edgeCount + index.val)]? =
      some (2 * (base.edgeCount + before.length)) at hschedule
    have hpreviousVal : previous.val = before.length := rfl
    rw [hpreviousVal] at htarget
    exact htarget.trans hschedule.symm

/-- Every even dart of the explicit target map and the physical
marker schedule has the same successor. -/
theorem caiFuCor76OneUnaryLeftRotation_all
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1)
    (edge : Fin (caiFuCor76OneUnaryLeafCode code base).edgeCount) :
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[2 * edge.val]? =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * edge.val]? := by
  refine Fin.addCases (motive := fun current =>
    (markerMapNumericTables
      (caiFuCor76OneUnaryTargetMap code base
        htargetLeft htargetRight)).1[2 * current.val]? =
    (markerMapNumericTables
      ((caiFuCor76OneUnaryLeafSchedule code base).build
        (caiFuCor76OneUnaryLeafSites code base).length
        (caiFuCor76BaseMap base hleft hright))).1[
          2 * current.val]?) ?_ ?_ edge
  · intro old
    exact caiFuCor76OneUnaryLeftRotation_old
      code base hleft hright hplane
      htargetLeft htargetRight old
  · intro index
    exact caiFuCor76OneUnaryLeftRotation_new
      code base hleft hright hplane
      htargetLeft htargetRight index

/-- The fully encoded repeated-leaf incidence code preserves source
planarity, including when a unary site repeats. -/
theorem caiFuCor76OneUnaryLeafCode_isPlane
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hplane : base.IsPlane)
    (htargetLeft : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).left).count
        edge = 1)
    (htargetRight : ∀ edge : Fin
        (caiFuCor76OneUnaryLeafCode code base).edgeCount,
      (sidePorts (caiFuCor76OneUnaryLeafCode code base).right).count
        edge = 1) :
    (caiFuCor76OneUnaryLeafCode code base).IsPlane :=
  caiFuCor76OneUnaryLeafCode_isPlane_of_left
    code base hleft hright hplane
    htargetLeft htargetRight
    (caiFuCor76OneUnaryLeftRotation_all
      code base hleft hright hplane
      htargetLeft htargetRight)

/-- A certified fixed-language source supplies all incidences needed
by the repeated-leaf planar rewrite. -/
theorem caiFuCor76OneUnaryLeafCode_sourceIsPlane
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    (caiFuCor76OneUnaryLeafCode
      input.val.1 input.val.2).IsPlane := by
  let code := input.val.1
  let base := input.val.2
  have hinc := input.incidence_counts P
    (caiFuCor76TargetLanguage table ω)
  exact caiFuCor76OneUnaryLeafCode_isPlane code base
    hinc.1 hinc.2
    (input.code_is_plane P
      (caiFuCor76TargetLanguage table ω))
    (caiFuCor76OneUnaryLeafCode_sourceLeftIncidence
      P table ω input)
    (caiFuCor76OneUnaryLeafCode_sourceRightIncidence
      P table ω input)

end SymPlGH.Bridge
