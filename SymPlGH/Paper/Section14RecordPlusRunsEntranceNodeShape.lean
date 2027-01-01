module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceReadouts
public import SymPlGH.Paper.Section14RecordPlusReadoutNodeShapeRecord

/-!
# The readout leaves of the entrance have the node shape (Lemma 14.21, Lemma 14.40)

The one readout leaf of the tree of a site has no absorbed crossing (`siteTree_readoutLeaves`), so the readout
leaves of the record of `D₀` with forms have the node shape (`entranceWithForms_readoutsNodeShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Instance

variable {P : PlusData} {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- **The readout leaves of the record of `D₀` with forms have the node shape**: each is the readout leaf of the
tree of a site, without absorbed crossings. -/
theorem entranceWithForms_readoutsNodeShape : (entranceWithForms C x wt ops B banks).ReadoutsNodeShape := by
  intro t ht o ho
  rw [entranceWithForms_trees C x wt K ops B banks] at ht
  simp only [Record.trees, entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil,
    List.map_map, List.mem_map, Function.comp] at ht
  obtain ⟨v, _, rfl⟩ := ht
  rw [siteTree_readoutLeaves, List.mem_singleton] at ho
  subst ho
  trivial

end Instance

end SymPlGH.Paper.Section14Record
