module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapsPlain
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-! Map cost at the entrance. The initial expression list is empty, and the
face steps introduce only plain nodes and rotations without applications. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_mapsGrow (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) :
    MapsGrow r (boxStep banks base₀ R L tag t g r).1 :=
  MapsGrow.pushPlain _ (by simp [ENode.isPlain])

theorem cupStep_mapsGrow (p : ℕ) (r : Record) : MapsGrow r (cupStep p r).1 :=
  MapsGrow.pushPlain _ (by simp [ENode.isPlain])

theorem scalarStep_mapsGrow (c : ℕ) (rf : Record × BVForm) : MapsGrow rf.1 (scalarStep c rf).1 :=
  MapsGrow.pushPlain _ (by simp [ENode.isPlain])

theorem scalarsStep_mapsGrow : ∀ (cs : List ℕ) (rf : Record × BVForm), MapsGrow rf.1 (scalarsStep cs rf).1
  | [], _ => MapsGrow.refl _
  | c :: cs, rf => by
    show MapsGrow rf.1 (scalarsStep cs (scalarStep c rf)).1
    exact (scalarStep_mapsGrow c rf).trans (scalarsStep_mapsGrow cs _)

theorem juxtStep_mapsGrow (f₁ : BVForm) (rf : Record × BVForm) : MapsGrow rf.1 (juxtStep banks base₀ ops f₁ rf).1 :=
  (MapsGrow.pushPlain rf.1 (l := [_]) (by simp [ENode.isPlain])).trans
    (MapsGrow.pushPlain _ (juxtNodes_isPlain _ _ _ _ _))

theorem rotStep_mapsGrow (p k : ℕ) (rf : Record × BVForm) : MapsGrow rf.1 (rotStep ops p k rf).1 :=
  MapsGrow.pushExprs _ (rotateNodes_noApply ops _ _ _ _)

end Steps

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

theorem sectorStep_mapsGrow (s : Bool) (key m o k : ℕ) (r : Record) :
    MapsGrow r (sectorStep C x wt ops B banks s key m o k r).1 := by
  unfold sectorStep
  split_ifs
  · exact boxStep_mapsGrow _ _ _ _ _ _ _ _
  · exact cupStep_mapsGrow _ _
  · exact (boxStep_mapsGrow _ _ _ _ _ _ _ _).trans (rotStep_mapsGrow ops _ _ _)
  · exact ((((boxStep_mapsGrow _ _ _ _ _ _ _ _).trans (rotStep_mapsGrow ops _ _ _)).trans
      (boxStep_mapsGrow _ _ _ _ _ _ _ _)).trans (juxtStep_mapsGrow ops banks _ _ _)).trans (closeStep_mapsGrow _ _ _)
where
  closeStep_mapsGrow (i p : ℕ) (rf : Record × BVForm) : MapsGrow rf.1 (closeStep i p rf).1 :=
    MapsGrow.pushPlain _ (by simp [ENode.isPlain])

theorem dartStep_mapsGrow (d : Fin (board D x).dartCount) (r : Record) :
    MapsGrow r (dartStep C x wt ops B banks d r).1 :=
  sectorStep_mapsGrow C x wt ops B banks _ _ _ _ _ r

theorem pairStep_mapsGrow (dR dL : Fin (board D x).dartCount) (r : Record) :
    MapsGrow r (pairStep C x wt ops B banks dR dL r).1 := by
  unfold pairStep
  exact (((((((boxStep_mapsGrow _ _ _ _ _ _ _ _).trans (rotStep_mapsGrow ops _ _ _)).trans
    (dartStep_mapsGrow C x wt ops B banks dR _)).trans (juxtStep_mapsGrow ops banks _ _ _)).trans
    (sectorStep_mapsGrow.closeStep_mapsGrow _ _ _)).trans (rotStep_mapsGrow ops _ _ _)).trans
    (dartStep_mapsGrow C x wt ops B banks dL _)).trans (juxtStep_mapsGrow ops banks _ _ _) |>.trans
    (sectorStep_mapsGrow.closeStep_mapsGrow _ _ _)

theorem pairsRest_mapsGrow : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    MapsGrow rf.1 (pairsRest C x wt ops B banks l rf).1
  | dR :: dL :: l, rf => by
    rw [pairsRest]
    exact ((pairStep_mapsGrow C x wt ops B banks dR dL rf.1).trans (juxtStep_mapsGrow ops banks _ _ _)).trans
      (pairsRest_mapsGrow l _)
  | [], _ => MapsGrow.refl _
  | [_], _ => MapsGrow.refl _

theorem faceStep_mapsGrow (d : Fin (board D x).dartCount) (r : Record) :
    MapsGrow r (faceStep C x wt ops B banks d r).1 := by
  unfold faceStep
  split
  · exact (pairStep_mapsGrow C x wt ops B banks _ _ r).trans (pairsRest_mapsGrow C x wt ops B banks _ _)
  · exact boxStep_mapsGrow _ _ _ _ _ _ _ _

theorem facesStep_mapsGrow : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    MapsGrow r (facesStep C x wt ops B banks first ds r).1
  | _, [], _ => MapsGrow.refl _
  | first, d :: ds, r => by
    simp only [facesStep]
    refine MapsGrow.trans ?_ (facesStep_mapsGrow false ds _)
    split
    · exact (faceStep_mapsGrow C x wt ops B banks d r).trans (scalarsStep_mapsGrow _ _)
    · exact faceStep_mapsGrow C x wt ops B banks d r

/-- The face construction preserves the map bound starting from the empty list. -/
theorem entranceWithForms_mapsPaid : MapsPaid (entranceWithForms C x wt ops B banks).exprs := by
  have h := facesStep_mapsGrow C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  apply h.paid
  simp [entranceBase, MapsPaid]

end Instance

section Concrete

open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- All applied maps of the concrete entrance satisfy the uniform cost bound. -/
theorem concreteEntrance_mapsPaid (x : Input D) : MapsPaid (concreteEntrance X Cp x).exprs :=
  entranceWithForms_mapsPaid _ _ _ _ _ _

end Concrete


end SymPlGH.Paper.Section14Record
