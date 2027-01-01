module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFaceCover
public import SymPlGH.Paper.Section14RecordEntranceRunInvForms
public import SymPlGH.Paper.Section14RecordSeedDenotesVerts
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# The readout leaves of the entrance are split (Lemma 14.21, Lemma 14.40)

The trees of the record of `D₀` with forms are the trees of its sites, and the one readout leaf of the tree of a site
has no absorbed crossing (`siteTree_readoutLeaves`); its node lies on the program (the trees refer to the program).
So the readout leaves of the entrance are split (`entranceWithForms_readoutsSplit`), and with the cover of the faces
(`entrance_faceCover`) the entrance keeps both (`entranceWithForms_coverSplit`).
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

/-- **The readout leaves of the record of `D₀` with forms are split**: each is the readout leaf of the tree of a
site, without absorbed crossings, on a node of the program. -/
theorem entranceWithForms_readoutsSplit : (entranceWithForms C x wt ops B banks).ReadoutsSplit := by
  have hb := (entranceWithForms_static C x wt K ops B banks).2.1
  intro t ht o ho
  have hlt := (RTree.readoutLeaves_spec_m2d t (hb t ht) o ho).2
  refine ⟨hlt, ?_⟩
  rw [entranceWithForms_trees C x wt K ops B banks] at ht
  simp only [Record.trees, entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil,
    List.map_map, List.mem_map, Function.comp] at ht
  obtain ⟨v, _, rfl⟩ := ht
  rw [siteTree_readoutLeaves, List.mem_singleton] at ho
  subst ho
  exact readoutShape_zero _ _

variable (Cat : PlusCatalogue P)

/-- **The entrance covers its faces and has split readout leaves.** -/
theorem entranceWithForms_coverSplit (hC : EntranceClassWires C)
    (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks)) :
    FaceCover Cat K (entranceWithForms C x wt ops B banks) ∧ (entranceWithForms C x wt ops B banks).ReadoutsSplit :=
  ⟨entrance_faceCover C x wt ops B banks Cat hC hcov, entranceWithForms_readoutsSplit C x wt ops B banks⟩

end Instance

end SymPlGH.Paper.Section14Record
