module

public import SymPlGH.Problem.BlackFace.BlackFaceRailQuery
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededQuery

/-!
# Bundle the named rails in the original checkerboard contraction

A negative edge supplies one left and one right colour. Each
original black dart supplies the row and column of one matrix unit.
The selected and unopened visits use the same named dart at both
ends of their physical rails.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable {l r d : ℕ} {P : Presentation l r}
variable (input : SeededCheckerboardInput P)

abbrev BlackFaceNativeContractionChart.graph := input.source.graph
open BlackFaceNativeContractionChart
abbrev BlackFaceNativeContractionChart.Wire := CheckerboardNativeWire (graph input) input.success
abbrev Negative := PublicNegativeEdge (graph input) input.success
abbrev Black_blackFaceNativeContractionChart := PublicBlackDart (graph input)
abbrev BlackFaceNativeContractionChart.Left := {w : Wire input // checkerboardNativeWireShore (graph input) input.success w = false}
abbrev BlackFaceNativeContractionChart.Right := {w : Wire input // checkerboardNativeWireShore (graph input) input.success w = true}
abbrev BlackFaceNativeContractionChart.Boundary := PublicCheckerboardBoundary (graph input) input.success input.seed
abbrev BlackFaceNativeContractionChart.Face := PublicCheckerboardTrace (graph input) input.seed
abbrev BlackFaceNativeContractionChart.Visit := (f : Face input) × Fin (publicCheckerboardTraceWidth (graph input) input.seed f)

/-- A named colouring of the left and right rails. -/
abbrev CheckerboardNativeNamedColours := (Left input → Fin l) × (Right input → Fin r)

def leftWire (e : Negative input) : Left input := ⟨.inl (e,true),rfl⟩
def rightWire (e : Negative input) : Right input := ⟨.inl (e,false),rfl⟩
def blackWire (p : Black_blackFaceNativeContractionChart input × Fin 2) : Left input := ⟨.inr p,rfl⟩

def readLeftWires : (Negative input ⊕ (Black_blackFaceNativeContractionChart input × Fin 2)) ≃ Left input := by
  refine Equiv.ofBijective (Sum.elim (leftWire input) (blackWire input)) ⟨?_,?_⟩
  · rintro (e | p) (f | q) same
    · exact congrArg Sum.inl (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val same)))
    · exact (Sum.inl_ne_inr (congrArg Subtype.val same)).elim
    · exact (Sum.inr_ne_inl (congrArg Subtype.val same)).elim
    · exact congrArg Sum.inr (Sum.inr.inj (congrArg Subtype.val same))
  · rintro ⟨(⟨e,dir⟩ | p),side⟩
    · cases dir
      · cases side
      · exact ⟨.inl e,rfl⟩
    · exact ⟨.inr p,rfl⟩

def readRightWires : Negative input ≃ Right input := by
  refine Equiv.ofBijective (rightWire input) ⟨?_,?_⟩
  · intro e f same
    exact congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val same))
  · rintro ⟨(⟨e,dir⟩ | p),side⟩
    · cases dir
      · exact ⟨e,rfl⟩
      · cases side
    · cases side

def BlackFaceNativeContractionChart.visitDart : Boundary input ⊕ Visit input ≃ Black_blackFaceNativeContractionChart input :=
  ((publicCheckerboardBoundaryIndex (graph input) input.success input.seed).sumCongr (Equiv.refl _)).trans
    (publicCheckerboardContourSlots (graph input) input.success input.seed)

variable (basis : Domain d ≃ Fin l × Fin l)

abbrev BlackFaceNativeContractionChart.Named :=
  (((Negative input → Fin l) × (Negative input → Fin r)) ×
    ((Boundary input → Domain d) × (Visit input → Domain d)))

abbrev Raw_blackFaceNativeContractionChart :=
  (((Negative input → Domain d) × (Negative input → Domain d)) ×
    ((Boundary input → Domain d) × (Visit input → Domain d)))

def matrixColour :
    (Black_blackFaceNativeContractionChart input × Fin 2 → Fin l) ≃ ((Boundary input → Domain d) × (Visit input → Domain d)) :=
  (Equiv.curry (Black_blackFaceNativeContractionChart input) (Fin 2) (Fin l)).trans
    (((visitDart input).symm.arrowCongr (finTwoArrowEquiv (Fin l) |>.trans basis.symm)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))

def BlackFaceNativeContractionChart.reorder {A B C : Type} : ((A × B) × C) ≃ ((A × C) × B) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def typedCoordinates : CheckerboardNativeNamedColours input ≃ Named (d := d) input :=
  ((((readLeftWires input).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).prodCongr
    ((readRightWires input).symm.arrowCongr (Equiv.refl _))).trans
    (reorder.trans ((Equiv.refl _).prodCongr (matrixColour input basis)))

def rawCoordinates : CheckerboardRailColours (d := d) P input ≃ Raw_blackFaceNativeContractionChart (d := d) input where
  toFun a := ((fun e => a.2 (.inl (.inl e)),fun e => a.2 (.inl (.inr e))),
    (a.1,fun j => a.2 (.inr j)))
  invFun a := (a.2.1,Sum.elim (Sum.elim a.1.1 a.1.2) a.2.2)
  left_inv a := Prod.ext rfl (funext fun w => by rcases w with (e | e) | j <;> rfl)
  right_inv _ := rfl

variable (leftCode : Fin l ↪ Domain d) (rightCode : Fin r ↪ Domain d)

/-- Only the signed-arm indices of the bundled diagram have a
restricted colour vocabulary. Every paired matrix colour is allowed. -/
def CheckerboardRailSupported (a : CheckerboardRailColours (d := d) P input) : Prop :=
  (∀ e : Negative input, a.2 (.inl (.inl e)) ∈ Set.range leftCode) ∧
    (∀ e : Negative input, a.2 (.inl (.inr e)) ∈ Set.range rightCode)

def encodeFunctions {I A B : Type} (code : A ↪ B) :
    (I → A) ≃ {f : I → B // ∀ i, f i ∈ Set.range code} :=
  ((Equiv.refl I).arrowCongr (Equiv.ofInjective code code.injective)).trans Equiv.subtypePiEquivPi.symm

def rawSupported (a : Raw_blackFaceNativeContractionChart (d := d) input) : Prop :=
  (∀ e, a.1.1 e ∈ Set.range leftCode) ∧ ∀ e, a.1.2 e ∈ Set.range rightCode

def encodeRaw : Named (d := d) input ≃ {a : Raw_blackFaceNativeContractionChart (d := d) input // rawSupported input leftCode rightCode a} :=
  (((encodeFunctions leftCode).prodCongr (encodeFunctions rightCode)).trans
    Equiv.subtypeProdEquivProd.symm |>.prodCongr (Equiv.refl _)).trans
      Equiv.prodSubtypeFstEquivSubtypeProd.symm

/-- The actual bipartite rail assignment is exactly one supported
bundled assignment, including all repeated black dart visits. -/
def checkerboardNativeColourChart :
    CheckerboardNativeNamedColours input ≃
      {a : CheckerboardRailColours (d := d) P input // CheckerboardRailSupported input leftCode rightCode a} :=
  (typedCoordinates input basis).trans ((encodeRaw input leftCode rightCode).trans
    (((rawCoordinates input).subtypeEquiv (fun _ => Iff.rfl)).symm))

abbrev BlackFaceNativeContractionChart.chart := checkerboardNativeColourChart input basis leftCode rightCode

/-- The colour chart reads a left arm through the left code of its wire colour. -/
@[simp] theorem checkerboardNativeColourChart_leftArm (a : CheckerboardNativeNamedColours input)
    (e : Negative input) :
    (chart input basis leftCode rightCode a).val.2 (.inl (.inl e)) = leftCode (a.1 (leftWire input e)) := rfl

/-- The colour chart reads a right arm through the right code of its wire colour. -/
@[simp] theorem checkerboardNativeColourChart_rightArm (a : CheckerboardNativeNamedColours input)
    (e : Negative input) :
    (chart input basis leftCode rightCode a).val.2 (.inl (.inr e)) = rightCode (a.2 (rightWire input e)) := rfl

/-- A boundary rail of the colour chart carries the pair of black wire colours of its visited dart. -/
@[simp] theorem checkerboardNativeColourChart_boundary (a : CheckerboardNativeNamedColours input)
    (b : Boundary input) :
    basis ((chart input basis leftCode rightCode a).val.1 b) =
      (a.1 (blackWire input (visitDart input (.inl b),0)),
        a.1 (blackWire input (visitDart input (.inl b),1))) :=
  basis.apply_symm_apply _

/-- An unopened rail of the colour chart carries the pair of black wire colours of its visited
    dart. -/
@[simp] theorem checkerboardNativeColourChart_unopened (a : CheckerboardNativeNamedColours input)
    (j : Visit input) :
    basis ((chart input basis leftCode rightCode a).val.2 (.inr j)) =
      (a.1 (blackWire input (visitDart input (.inr j),0)),
        a.1 (blackWire input (visitDart input (.inr j),1))) :=
  basis.apply_symm_apply _

attribute [local irreducible] publicCheckerboardBoundaryIndex publicExteriorRawShapeProgram
  MapCode.orbitPortList otherBlackFaceRoots numberedCheckerboardProgram

/-- Keep each fine signed colour and bundle the paired host rails
into a separate numbered word on every black face. -/
abbrev CheckerboardFineRailColours :=
  ((Negative input → Fin l) × (Negative input → Fin r)) ×
    ((f : CheckerboardNativeFace (graph input) input.seed) →
      Fin (checkerboardNativeFaceWidth (graph input) input.seed f) → Domain d)

def faceWords :
    ((Boundary input → Domain d) × (Visit input → Domain d)) ≃
      ((f : CheckerboardNativeFace (graph input) input.seed) →
        Fin (checkerboardNativeFaceWidth (graph input) input.seed f) → Domain d) where
  toFun a
    | none => a.1 ∘ (publicCheckerboardBoundaryIndex (graph input) input.success input.seed).symm
    | some f => fun j => a.2 ⟨f,j⟩
  invFun a := (a none ∘ publicCheckerboardBoundaryIndex (graph input) input.success input.seed,
    fun j => a (some j.1) j.2)
  left_inv a := by
    refine Prod.ext ?_ rfl
    funext j
    let order := publicCheckerboardBoundaryIndex (graph input) input.success input.seed
    change a.1 (order.symm (order j)) = a.1 j
    rw [Equiv.symm_apply_apply]
  right_inv a := by
    funext f j
    rcases f with _ | f
    · let order : Boundary input ≃ Fin (checkerboardNativeFaceWidth (graph input) input.seed none) :=
        publicCheckerboardBoundaryIndex (graph input) input.success input.seed
      change a none (order (order.symm j)) = a none j
      exact congrArg (a none) (order.apply_symm_apply j)
    · rfl

/-- The three original rail families have independent finite
coordinates, including the two distinct endpoints of each signed edge. -/
def checkerboardNativeFineCoordinates :
    CheckerboardNativeNamedColours input ≃ CheckerboardFineRailColours (d := d) input :=
  (typedCoordinates input basis).trans ((Equiv.refl _).prodCongr (faceWords input))

end SymPlGH.Record
