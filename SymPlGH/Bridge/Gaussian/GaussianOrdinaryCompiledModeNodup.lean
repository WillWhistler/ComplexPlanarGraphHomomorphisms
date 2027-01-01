module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompiledModeWord
public import SymPlGH.Core.KoszulOrderPolar

/-!
# Unique physical and auxiliary compiler modes

The complementary principal matrix decomposes by the
compiler's vertex blocks. Its mode order first requires that no
physical or auxiliary mode is repeated. The statements here use the
actual public incidence lists and the printed auxiliary count row.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Core.Gaussian

/-- A single wire block has distinct local mode numbers. -/
theorem ordinaryWireModeBlock_nodup
    {e : ℕ} (width : Fin e → ℕ)
    (edge : Fin e) (right : Bool) :
    (wireModeBlock width edge right).Nodup := by
  unfold wireModeBlock
  apply List.nodup_ofFn_ofInjective
  intro first second h
  exact Fin.ext (congrArg (fun letter : EdgeModeLetter e =>
    letter.2.1) h)

/-- Distinct edges on one shore supply disjoint physical blocks. -/
theorem ordinaryWireModeWord_nodup
    {e : ℕ} (width : Fin e → ℕ)
    (edges : List (Fin e))
    (hedges : edges.Nodup) (right : Bool) :
    (edges.flatMap fun edge =>
      wireModeBlock width edge right).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro edge _
    exact ordinaryWireModeBlock_nodup width edge right
  · apply hedges.imp
    intro first second hneq
    apply List.disjoint_left.mpr
    intro letter hfirst hsecond
    have hf := (mem_wireModeBlock width first right letter hfirst).1
    have hs := (mem_wireModeBlock width second right letter hsecond).1
    exact hneq (hf.symm.trans hs)

/-- Both occupied physical shores together have a unique mode at
every used edge, even when some edge is unoccupied. -/
theorem ordinaryPhysicalModeWord_nodup
    {e : ℕ} (width : Fin e → ℕ)
    (leftEdges rightEdges : List (Fin e))
    (hleft : leftEdges.Nodup)
    (hright : rightEdges.Nodup) :
    (leftWireModeWord width leftEdges ++
      rightWireModeWord width rightEdges).Nodup := by
  apply List.nodup_append.mpr
  constructor
  · exact ordinaryWireModeWord_nodup width leftEdges hleft false
  constructor
  · exact ordinaryWireModeWord_nodup width rightEdges hright true
  · intro letter hleftLetter other hrightLetter
    change letter ∈ leftEdges.flatMap
      (fun edge => wireModeBlock width edge false) at hleftLetter
    change other ∈ rightEdges.flatMap
      (fun edge => wireModeBlock width edge true) at hrightLetter
    obtain ⟨first, _, hfirst⟩ := List.mem_flatMap.mp hleftLetter
    obtain ⟨second, _, hsecond⟩ := List.mem_flatMap.mp hrightLetter
    have hf := (mem_wireModeBlock width first false letter hfirst).2.1
    have hs := (mem_wireModeBlock width second true other hsecond).2.1
    intro heq
    rw [heq] at hf
    simp [hs] at hf

/-- Unit incidence of a well-formed code supplies the physical
part of the compiler's vertex-word partition without duplication. -/
theorem ordinaryCompiled_physicalWord_nodup
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    (physicalModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).Nodup := by
  rw [ordinaryCompiledModeBlocks_physicalWord]
  have hleft : (sidePorts code.left).Nodup :=
    List.nodup_iff_count_le_one.mpr
      (fun edge => (hcode.2.2.1 edge).le)
  have hright : (sidePorts code.right).Nodup :=
    List.nodup_iff_count_le_one.mpr
      (fun edge => (hcode.2.2.2 edge).le)
  exact (ordinaryPhysicalModeWord_nodup
    (ordinaryOccupiedWidth assignment)
      (sidePorts code.left) (sidePorts code.right)
      hleft hright).map Sum.inl_injective

/-- The printed auxiliary count row produces a unique increasing
suffix, regardless of chart parity or zero coefficients. -/
theorem ordinaryCompiled_auxiliaryWord_nodup
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (assignment : Fin code.edgeCount → Fin 2) :
    (auxiliaryModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).Nodup := by
  rw [ordinaryCompiledModeBlocks_auxiliaryWord]
  exact List.nodup_range.map Sum.inr_injective

/-- In the exact compiler order, physical and auxiliary mode names
are individually unique and live in disjoint summands. -/
theorem ordinaryCompiled_splitWord_nodup
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2) :
    (physicalModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment) ++
      auxiliaryModeBlocks
        (ordinaryCompiledModeBlocks tables code assignment)).Nodup := by
  apply List.nodup_append.mpr
  constructor
  · exact ordinaryCompiled_physicalWord_nodup
      tables code hcode assignment
  constructor
  · exact ordinaryCompiled_auxiliaryWord_nodup
      tables code assignment
  · rw [ordinaryCompiledModeBlocks_physicalWord,
        ordinaryCompiledModeBlocks_auxiliaryWord]
    intro physical hphysical auxiliary hauxiliary
    obtain ⟨letter, _, rfl⟩ := List.mem_map.mp hphysical
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hauxiliary
    simp

/-- Interleaving local physical and auxiliary words only permutes
the separate physical-prefix/auxiliary-suffix word. -/
theorem interleavedModeBlocks_perm_split
    {α : Type} (blocks : List (List α × List α)) :
    (interleavedModeBlocks blocks).Perm
      (physicalModeBlocks blocks ++ auxiliaryModeBlocks blocks) := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      simp only [interleavedModeBlocks,
        physicalModeBlocks, auxiliaryModeBlocks,
        List.flatMap_cons]
      have p1 : ((block.1 ++ block.2) ++
          interleavedModeBlocks rest).Perm
        (block.1 ++ (interleavedModeBlocks rest ++
          block.2)) := by
        simpa only [List.append_assoc] using
          (List.perm_append_comm :
            (block.2 ++ interleavedModeBlocks rest).Perm
              (interleavedModeBlocks rest ++ block.2)).append_left
                block.1
      have p2 : (block.1 ++
          (interleavedModeBlocks rest ++ block.2)).Perm
        (block.1 ++ ((physicalModeBlocks rest ++
          auxiliaryModeBlocks rest) ++ block.2)) :=
        (ih.append_right block.2).append_left block.1
      have p3 : (block.1 ++
          ((physicalModeBlocks rest ++
            auxiliaryModeBlocks rest) ++ block.2)).Perm
        ((block.1 ++ physicalModeBlocks rest) ++
          (block.2 ++ auxiliaryModeBlocks rest)) := by
        simpa only [List.append_assoc] using
          (List.perm_append_comm :
            (auxiliaryModeBlocks rest ++ block.2).Perm
              (block.2 ++ auxiliaryModeBlocks rest)).append_left
                (block.1 ++ physicalModeBlocks rest)
      exact p1.trans (p2.trans p3)

end SymPlGH.Bridge.Gaussian
