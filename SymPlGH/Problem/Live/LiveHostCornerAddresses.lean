module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCutInvariant
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoOpenedHost
public import SymPlGH.Problem.Live.LiveRootContourOrbit

/-!
# Read every live host corner at its original root and host sockets
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Complexity.Structured SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped Classical

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  {cut : FieldedCheckerboardCutRead source well step}

/-- A projected corner retains both the face visit and the incident
live root at its original directed dart. -/
structure LiveHostCornerRead (cut : FieldedCheckerboardCutRead source well step)
    (roots : RootRoster) (dir : RootFringeDirectory) (width negative : ℕ)
    (base : Fin cut.current.dartCount) (mark : LiveHostProjectorMark) where
  dart : Fin cut.current.dartCount
  onFace : (cut.current.facePermutation cut.plane.1).SameCycle base dart
  original : originalProjectedHostMark (cut.origin dart).val = mark
  root : List DecoratedRootSlot
  selected : (rootWordContainingPortProgram physicalRootPortBits).run ((false,mark.2),roots) = root
  present : root ∈ roots
  contact : (false,mark.2) ∈ root
  rotation : rootContourFlags root ~r
    (orbitPortList (cut.current.rotationPermutation cut.plane.1) dart).map (Fin.val ∘ cut.origin)
  copyWords : ∀ id ∈ copiedRootDecoderNames root (checkerboardBlackSocketPair negative mark.2),
    ∃ word : Fin width, dir.read id = some (mark.1,word.val)

variable {G Kind : Type} [CommGroup G]
  {k a w cols count : ℕ} {kindBits : BitEncoding Kind}
  {kinds : StripColumnKinds Kind cols} {ports : Fin 2 ↪ Fin w}
  {stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols}
  {route : Fin count → Bool → WordBlockRoute cols} {column : Fin cols}
  {old : CheckerboardPaidWordState G k Kind a w cols}
  (entered : CheckerboardLiveCutRead kindBits kinds ports stencil route column old cut)

set_option maxRecDepth 2600 in
/-- The host and the COPY row use the same original mark, including
at a face already changed by another move. -/
theorem CheckerboardLiveCutRead.hostCorner (i : Fin old.1.liveProjected.length)
    (mark : LiveHostProjectorMark) (found : mark ∈ projectedHostMarks (entered.live i.val)) :
    Nonempty (LiveHostCornerRead cut old.1.roots old.1.boundHosts.1.1 entered.size old.1.negativeOffset
      (entered.base i) mark) := by
  let origin := Fin.val ∘ cut.origin
  let face := cut.current.facePermutation cut.plane.1
  let turn := cut.current.rotationPermutation cut.plane.1
  let tree := entered.live i.val
  let site := checkerboardBlackSocketPair old.1.negativeOffset mark.2
  have same : (projectedHostCornerOccurrences tree).map Prod.fst =
      (orbitPortList face.symm (entered.base i)).map (originalProjectedHostMark ∘ origin) := entered.faces.reads i
  have atOrbit : mark ∈ (orbitPortList face.symm (entered.base i)).map (originalProjectedHostMark ∘ origin) := by
    rw [← same]
    exact found
  obtain ⟨d,on_orbit,name⟩ := List.mem_map.mp atOrbit
  have onFace : face.SameCycle (entered.base i) d :=
    Equiv.Perm.sameCycle_inv.mp ((mem_orbitPortList_iff_sameCycle face.symm _ _).mp on_orbit)
  have number : origin d = mark.2 := congrArg Prod.snd name
  have atSite : site.1 = (cut.origin d).val := number.symm
  obtain ⟨before,after,row,_,_⟩ := entered.rootBank.contours d
  change old.1.roots.filter (fun r => decide ((false,origin d) ∈ r)) =
    [before ++ (false,origin d) :: after] at row
  rw [number] at row
  let root := before ++ (false,mark.2) :: after
  obtain ⟨present,contact,only⟩ := root_contour_selected row
  have selected : (rootWordContainingPortProgram physicalRootPortBits).run ((false,mark.2),old.1.roots) = root :=
    rootWordContainingPortProgram_at physicalRootPortBits _ present contact only
  have originalContact : (false,origin d) ∈ root := by
    rw [number]
    exact contact
  have rotated : rootContourFlags root ~r (orbitPortList turn d).map origin :=
    entered.rootBank.contours.rotated present originalContact
  refine ⟨⟨d,onFace,name,root,selected,present,contact,rotated,?_⟩⟩
  intro id onRoot
  have atRoot := entered.rootBank.copyWord d site atSite
  change ∀ key ∈ copiedRootDecoderNames
    ((rootWordContainingPortProgram physicalRootPortBits).run ((false,mark.2),old.1.roots)) site,
    ∃ word, old.1.boundHosts.1.1.read key = some (openedLeafShore mark.2,word) at atRoot
  rw [selected] at atRoot
  obtain ⟨word,binding⟩ := atRoot id onRoot
  have shore : openedLeafShore mark.2 = mark.1 :=
    (congrArg openedLeafShore number).symm.trans (congrArg Prod.fst name)
  have bounded := entered.rootWords word
    (List.mem_of_getElem? (RootFringeDirectory.word_at_binding binding))
  exact ⟨⟨word,bounded⟩,by simpa only [shore] using binding⟩

end SymPlGH.Record
