module

public import SymPlGH.Paper.Section14RecordFormCodesTargetsGrow
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The shape of the expressions for their targets at the entrance (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

Every step that writes the contents of the faces of `D₀` with their forms grows the expressions with the shape for
their targets: the boxes, the cups, the closings, the fixed scalars and the juxtapositions write plain nodes, and each
rotation writes the nodes of a rotation, whose transports are read by the map of the rotated form. The record of `D₀`
before its faces has no expressions. So the expressions of the record of `D₀` with forms have the shape
(`entranceWithForms_tgtShape`, `concreteEntrance_tgtShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_tgtGrow (R L : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record) :
    TgtGrow r (boxStep banks base₀ R L tag t g r).1 :=
  TgtGrow.pushPlain _ (by simp [ENode.isPlain])

theorem cupStep_tgtGrow (p : ℕ) (r : Record) : TgtGrow r (cupStep p r).1 :=
  TgtGrow.pushPlain _ (by simp [ENode.isPlain])

theorem scalarStep_tgtGrow (c : ℕ) (rf : Record × BVForm) : TgtGrow rf.1 (scalarStep c rf).1 :=
  TgtGrow.pushPlain _ (by simp [ENode.isPlain])

theorem scalarsStep_tgtGrow : ∀ (cs : List ℕ) (rf : Record × BVForm), TgtGrow rf.1 (scalarsStep cs rf).1
  | [], _ => TgtGrow.refl _
  | c :: cs, rf => by
    show TgtGrow rf.1 (scalarsStep cs (scalarStep c rf)).1
    exact (scalarStep_tgtGrow c rf).trans (scalarsStep_tgtGrow cs _)

theorem juxtStep_tgtGrow (f₁ : BVForm) (rf : Record × BVForm) : TgtGrow rf.1 (juxtStep banks base₀ ops f₁ rf).1 :=
  (TgtGrow.pushPlain rf.1 (l := [_]) (by simp [ENode.isPlain])).trans
    (TgtGrow.pushPlain _ (juxtNodes_isPlain _ _ _ _ _))

theorem rotStep_tgtGrow (p k : ℕ) (rf : Record × BVForm) : TgtGrow rf.1 (rotStep ops p k rf).1 :=
  TgtGrow.pushExprs _ (rotateNodes_tgtBlock ops _ _ _ _)

end Steps

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

theorem sectorStep_tgtGrow (s : Bool) (key m o k : ℕ) (r : Record) :
    TgtGrow r (sectorStep C x wt ops B banks s key m o k r).1 := by
  unfold sectorStep
  split_ifs
  · exact boxStep_tgtGrow _ _ _ _ _ _ _ _
  · exact cupStep_tgtGrow _ _
  · exact (boxStep_tgtGrow _ _ _ _ _ _ _ _).trans (rotStep_tgtGrow ops _ _ _)
  · exact ((((boxStep_tgtGrow _ _ _ _ _ _ _ _).trans (rotStep_tgtGrow ops _ _ _)).trans
      (boxStep_tgtGrow _ _ _ _ _ _ _ _)).trans (juxtStep_tgtGrow ops banks _ _ _)).trans (closeStep_tgtGrow _ _ _)
where
  closeStep_tgtGrow (i p : ℕ) (rf : Record × BVForm) : TgtGrow rf.1 (closeStep i p rf).1 :=
    TgtGrow.pushPlain _ (by simp [ENode.isPlain])

theorem dartStep_tgtGrow (d : Fin (board D x).dartCount) (r : Record) :
    TgtGrow r (dartStep C x wt ops B banks d r).1 :=
  sectorStep_tgtGrow C x wt ops B banks _ _ _ _ _ r

theorem pairStep_tgtGrow (dR dL : Fin (board D x).dartCount) (r : Record) :
    TgtGrow r (pairStep C x wt ops B banks dR dL r).1 := by
  unfold pairStep
  exact (((((((boxStep_tgtGrow _ _ _ _ _ _ _ _).trans (rotStep_tgtGrow ops _ _ _)).trans
    (dartStep_tgtGrow C x wt ops B banks dR _)).trans (juxtStep_tgtGrow ops banks _ _ _)).trans
    (sectorStep_tgtGrow.closeStep_tgtGrow _ _ _)).trans (rotStep_tgtGrow ops _ _ _)).trans
    (dartStep_tgtGrow C x wt ops B banks dL _)).trans (juxtStep_tgtGrow ops banks _ _ _) |>.trans
    (sectorStep_tgtGrow.closeStep_tgtGrow _ _ _)

theorem pairsRest_tgtGrow : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm),
    TgtGrow rf.1 (pairsRest C x wt ops B banks l rf).1
  | dR :: dL :: l, rf => by
    rw [pairsRest]
    exact ((pairStep_tgtGrow C x wt ops B banks dR dL rf.1).trans (juxtStep_tgtGrow ops banks _ _ _)).trans
      (pairsRest_tgtGrow l _)
  | [], _ => TgtGrow.refl _
  | [_], _ => TgtGrow.refl _

theorem faceStep_tgtGrow (d : Fin (board D x).dartCount) (r : Record) :
    TgtGrow r (faceStep C x wt ops B banks d r).1 := by
  unfold faceStep
  split
  · exact (pairStep_tgtGrow C x wt ops B banks _ _ r).trans (pairsRest_tgtGrow C x wt ops B banks _ _)
  · exact boxStep_tgtGrow _ _ _ _ _ _ _ _

theorem facesStep_tgtGrow : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record),
    TgtGrow r (facesStep C x wt ops B banks first ds r).1
  | _, [], _ => TgtGrow.refl _
  | first, d :: ds, r => by
    simp only [facesStep]
    refine TgtGrow.trans ?_ (facesStep_tgtGrow false ds _)
    split
    · exact (faceStep_tgtGrow C x wt ops B banks d r).trans (scalarsStep_tgtGrow _ _)
    · exact faceStep_tgtGrow C x wt ops B banks d r

/-- **The expressions of the record of `D₀` with forms have the shape for their targets** (Lemma 14.21, proof of
Lemma 14.23, `Boxes`). -/
theorem entranceWithForms_tgtShape : ExprsTgtShape (entranceWithForms C x wt ops B banks).exprs := by
  have h := facesStep_tgtGrow C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  exact (TgtGrow.congr_right (r₃ := entranceWithForms C x wt ops B banks) rfl h).shape
    (by simpa [entranceBase] using ExprsTgtShape.nil)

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

/-- **The expressions of the entrance at the matrix of the datum have the shape for their targets.** -/
theorem concreteEntrance_tgtShape (x : Input D) : ExprsTgtShape (concreteEntrance X Cp x).exprs :=
  entranceWithForms_tgtShape _ _ _ _ _ _

end Concrete

end SymPlGH.Paper.Section14Record
