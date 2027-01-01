module

public import SymPlGH.Problem.Spectator.SpectatorTerminalPhase

/-!
# The full-tag spectator palette

The physical colours are original colours paired with a Walsh spin
and a twin choice. Each finite mark index is one admissible pair of
an original label and a full-period tag. The two directions below
keep the graph, ordered ports and individual mark occurrences.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open scoped Classical BigOperators

noncomputable section

/-- The physical Walsh entry: the Walsh entry of the spins, with the twin phases at both ends. -/
def physicalWalsh (x y : PhysicalSpin) : ℚ :=
  twinPhase x.1 x.2 * walsh x.1 y.1 * twinPhase y.1 y.2

/-- A fixed numbering of the original colours and the eight physical
spectator colours. -/
def physicalColourNumber (d : ℕ) : Fin d × PhysicalSpin ≃ Fin (d * 8) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by
    norm_num [PhysicalSpin,Spin,Fintype.card_fun,ZMod.card]))).trans finProdFinEquiv

variable {l r n : ℕ} {P : Presentation l r} (R : ResiduePalette P) (period : ℕ)

/-- Left marks with a tag in the residue class of their grade. -/
abbrev LeftTaggedMark :=
  {a : Fin P.leftFields.length × Fin period // a.2.val ≡ R.left_grade a.1 [MOD R.leftOrder]}

/-- Right marks with a tag in the residue class of their grade. -/
abbrev RightTaggedMark :=
  {a : Fin P.rightFields.length × Fin period // a.2.val ≡ R.right_grade a.1 [MOD R.rightOrder]}

def leftTagEnumeration :
    LeftTaggedMark R period ≃ Fin (Fintype.card (LeftTaggedMark R period)) :=
  Fintype.equivFin _

def rightTagEnumeration :
    RightTaggedMark R period ≃ Fin (Fintype.card (RightTaggedMark R period)) :=
  Fintype.equivFin _

/-- The original block times the physical Walsh spectator. Every
permitted tag has the corresponding zero-one mask in its mark table. -/
def expandedPresentation : Presentation (l * 8) (r * 8) where
  field := P.field
  block x y :=
    let a := (physicalColourNumber l).symm x
    let b := (physicalColourNumber r).symm y
    P.block a.1 b.1 * (physicalWalsh a.2 b.2 : P.field.K)
  leftFields := List.ofFn fun i : Fin (Fintype.card (LeftTaggedMark R period)) =>
    let mark := (leftTagEnumeration R period).symm i
    fun x =>
      let a := (physicalColourNumber l).symm x
      P.leftFields.get mark.val.1 a.1 * (mask (decide (Odd mark.val.2.val)) a.2.1 : P.field.K)
  rightFields := List.ofFn fun i : Fin (Fintype.card (RightTaggedMark R period)) =>
    let mark := (rightTagEnumeration R period).symm i
    fun y =>
      let b := (physicalColourNumber r).symm y
      P.rightFields.get mark.val.1 b.1 * (mask (decide (Odd mark.val.2.val)) b.2.1 : P.field.K)

/-- The numbering of the left tagged marks by the left fields of the expanded presentation. -/
def leftTagNumber : LeftTaggedMark R period ≃ Fin (expandedPresentation R period).leftFields.length :=
  (leftTagEnumeration R period).trans (finCongr (by simp [expandedPresentation]))

/-- The numbering of the right tagged marks by the right fields of the expanded presentation. -/
def rightTagNumber : RightTaggedMark R period ≃ Fin (expandedPresentation R period).rightFields.length :=
  (rightTagEnumeration R period).trans (finCongr (by simp [expandedPresentation]))

/-- The block of the expanded presentation at the colours of `x` and `y` is the block of `P` at
    their base colours times the physical Walsh sign of their spins. -/
@[simp] theorem expanded_block (x : Fin l × PhysicalSpin) (y : Fin r × PhysicalSpin) :
    (expandedPresentation R period).block (physicalColourNumber l x) (physicalColourNumber r y) =
      P.block x.1 y.1 * (physicalWalsh x.2 y.2 : P.field.K) := by
  simp [expandedPresentation]

set_option backward.isDefEq.respectTransparency false in
/-- The left field of the expanded presentation at a tagged mark, evaluated at the colour of `x`,
    is the base left field at `x`'s base colour times the mask of the spin by the parity of the
    tag. -/
@[simp] theorem expanded_left_mark (mark : LeftTaggedMark R period) (x : Fin l × PhysicalSpin) :
    (expandedPresentation R period).leftFields.get (leftTagNumber R period mark) (physicalColourNumber l x) =
      P.leftFields.get mark.val.1 x.1 * (mask (decide (Odd mark.val.2.val)) x.2.1 : P.field.K) := by
  have readNumber : Fin.cast (by simp [expandedPresentation]) (leftTagNumber R period mark) =
      leftTagEnumeration R period mark := Fin.ext rfl
  simp only [expandedPresentation,List.get_ofFn,Equiv.symm_apply_apply]
  exact congrArg
    (fun a : LeftTaggedMark R period => P.leftFields.get a.val.1 x.1 *
      (mask (decide (Odd a.val.2.val)) x.2.1 : P.field.K))
    ((congrArg (leftTagEnumeration R period).symm readNumber).trans ((leftTagEnumeration R period).symm_apply_apply mark))

set_option backward.isDefEq.respectTransparency false in
/-- The right field of the expanded presentation at a tagged mark, evaluated at the colour of `x`,
    is the base right field at `x`'s base colour times the mask of the spin by the parity of the
    tag. -/
@[simp] theorem expanded_right_mark (mark : RightTaggedMark R period) (x : Fin r × PhysicalSpin) :
    (expandedPresentation R period).rightFields.get (rightTagNumber R period mark) (physicalColourNumber r x) =
      P.rightFields.get mark.val.1 x.1 * (mask (decide (Odd mark.val.2.val)) x.2.1 : P.field.K) := by
  have readNumber : Fin.cast (by simp [expandedPresentation]) (rightTagNumber R period mark) =
      rightTagEnumeration R period mark := Fin.ext rfl
  simp only [expandedPresentation,List.get_ofFn,Equiv.symm_apply_apply]
  exact congrArg
    (fun a : RightTaggedMark R period => P.rightFields.get a.val.1 x.1 *
      (mask (decide (Odd a.val.2.val)) x.2.1 : P.field.K))
    ((congrArg (rightTagEnumeration R period).symm readNumber).trans ((rightTagEnumeration R period).symm_apply_apply mark))

/-- The expanded palette uses the full tag itself as its grade on
both shores. -/
def expandedResidue (positive : 0 < period) : ResiduePalette (expandedPresentation R period) where
  leftOrder := period
  rightOrder := period
  leftPositive := positive
  rightPositive := positive
  left_grade := fun mark => ((leftTagNumber R period).symm mark).val.2.val
  right_grade := fun mark => ((rightTagNumber R period).symm mark).val.2.val
  leftGrade_lt := fun mark => ((leftTagNumber R period).symm mark).val.2.isLt
  rightGrade_lt := fun mark => ((rightTagNumber R period).symm mark).val.2.isLt

/-- Number each admissible tagged placement, preserving its position. -/
def encodeTags {A : Type} {valid : A → Prop} {size : ℕ}
    (number : {a // valid a} ≃ Fin size) (row : List A) (legal : ∀ a ∈ row, valid a) : List (Fin size) :=
  (row.attachWith valid legal).map number

/-- Read the labelled tags in their original order. -/
def decodeTags {A : Type} {valid : A → Prop} {size : ℕ}
    (number : {a // valid a} ≃ Fin size) (row : List (Fin size)) : List A :=
  row.map fun i => (number.symm i).val

/-- Decoded tags are legal. -/
theorem decodeTags_legal {A : Type} {valid : A → Prop} {size : ℕ}
    (number : {a // valid a} ≃ Fin size) (row : List (Fin size)) :
    ∀ a ∈ decodeTags number row, valid a := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact (number.symm i).property

/-- Decoding encoded legal tags returns the original row. -/
@[simp] theorem decodeTags_encodeTags {A : Type} {valid : A → Prop} {size : ℕ}
    (number : {a // valid a} ≃ Fin size) (row : List A) (legal : ∀ a ∈ row, valid a) :
    decodeTags number (encodeTags number row legal) = row := by
  simp [decodeTags,encodeTags,List.map_map,Function.comp_def]

/-- Encoding decoded tags returns the original numbered row. -/
@[simp] theorem encodeTags_decodeTags {A : Type} {valid : A → Prop} {size : ℕ}
    (number : {a // valid a} ≃ Fin size) (row : List (Fin size)) :
    encodeTags number (decodeTags number row) (decodeTags_legal number row) = row := by
  apply List.map_injective_iff.mpr ((Subtype.val_injective).comp number.symm.injective)
  change decodeTags number _ = decodeTags number _
  simp

/-- Mapping a function over the decoded values of encoded tags is mapping it over the original row. -/
theorem map_encodeTags {A B : Type} {valid : A → Prop} {size : ℕ}
    (number : {a // valid a} ≃ Fin size) (row : List A) (legal : ∀ a ∈ row, valid a) (f : A → B) :
    (encodeTags number row legal).map (fun i => f (number.symm i).val) = row.map f := by
  simpa only [decodeTags,List.map_map,Function.comp_def] using
    congrArg (List.map f) (decodeTags_encodeTags number row legal)

variable {R period} {word : Fin n → Bool}

def expandFielded (graph : PlaneInput)
    (left : Fin graph.val.leftVertices → List (Fin P.leftFields.length × Fin period))
    (right : Fin graph.val.rightVertices → List (Fin P.rightFields.length × Fin period))
    (leftLift : ∀ v a, a ∈ left v → a.2.val ≡ R.left_grade a.1 [MOD R.leftOrder])
    (rightLift : ∀ v a, a ∈ right v → a.2.val ≡ R.right_grade a.1 [MOD R.rightOrder]) :
    FieldedInput (expandedPresentation R period) where
  graph := graph
  leftMarks v := encodeTags (leftTagNumber R period) (left v) (leftLift v)
  rightMarks v := encodeTags (rightTagNumber R period) (right v) (rightLift v)

namespace CyclicTaggedInput

/-- The closed expanded graph uses the same physical edges and rows. -/
def expand (positive : 0 < period) (input : CyclicTaggedInput R period) :
    ResidueInput (expandedResidue R period positive) :=
  ⟨expandFielded input.graph input.left input.right input.leftLift input.rightLift, by
    simp only [ResiduePalette.Law,expandFielded,expandedResidue]
    constructor
    · intro v
      rw [map_encodeTags (leftTagNumber R period) (input.left v) (input.leftLift v) (fun a => a.2.val)]
      exact input.leftClosed v
    · intro v
      rw [map_encodeTags (rightTagNumber R period) (input.right v) (input.rightLift v) (fun a => a.2.val)]
      exact input.rightClosed v⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every legal expanded input decodes to its original labelled tags. -/
def collapse (positive : 0 < period) (input : ResidueInput (expandedResidue R period positive)) :
    CyclicTaggedInput R period where
  graph := input.val.graph
  left v := decodeTags (leftTagNumber R period) (input.val.leftMarks v)
  right v := decodeTags (rightTagNumber R period) (input.val.rightMarks v)
  leftLift v := decodeTags_legal _ _
  rightLift v := decodeTags_legal _ _
  leftClosed v := by
    rw [decodeTags,List.map_map]
    exact input.property.1 v
  rightClosed v := by
    rw [decodeTags,List.map_map]
    exact input.property.2 v

/-- Collapsing an expanded cyclic tagged input returns the input. -/
theorem collapse_expand (positive : 0 < period) (input : CyclicTaggedInput R period) :
    collapse positive (expand positive input) = input := by
  cases input
  simp [collapse,expand,expandFielded]

/-- Expanding a collapsed residue input returns the input. -/
theorem expand_collapse (positive : 0 < period) (input : ResidueInput (expandedResidue R period positive)) :
    expand positive (collapse positive input) = input := by
  obtain ⟨⟨graph,left,right⟩,legal⟩ := input
  apply Subtype.ext
  simp [collapse,expand,expandFielded]

/-- Closed legal graph data before and after finite label numbering. -/
def expandedEquiv (positive : 0 < period) :
    CyclicTaggedInput R period ≃ ResidueInput (expandedResidue R period positive) :=
  ⟨expand positive,collapse positive,collapse_expand positive,expand_collapse positive⟩

end CyclicTaggedInput

namespace CyclicBoundaryGadget

/-- Number the marked gadget at the same ordered distinct ports. -/
def expand (positive : 0 < period) (G : CyclicBoundaryGadget R period word) :
    ResidueBoundaryGadget (expandedResidue R period positive) word where
  input := expandFielded G.graph G.left G.right G.leftLift G.rightLift
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  legal := by
    simp only [ResiduePalette.LawOffBoundary,expandFielded,expandedResidue]
    constructor
    · intro v off
      rw [map_encodeTags (leftTagNumber R period) (G.left v) (G.leftLift v) (fun a => a.2.val)]
      exact G.leftClosed v off
    · intro v off
      rw [map_encodeTags (rightTagNumber R period) (G.right v) (G.rightLift v) (fun a => a.2.val)]
      exact G.rightClosed v off

set_option backward.isDefEq.respectTransparency false in
/-- Decode every legal expanded gadget, including its actual ports. -/
def collapse (positive : 0 < period)
    (G : ResidueBoundaryGadget (expandedResidue R period positive) word) :
    CyclicBoundaryGadget R period word where
  graph := G.input.graph
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  left v := decodeTags (leftTagNumber R period) (G.input.leftMarks v)
  right v := decodeTags (rightTagNumber R period) (G.input.rightMarks v)
  leftLift v := decodeTags_legal _ _
  rightLift v := decodeTags_legal _ _
  leftClosed v off := by
    rw [decodeTags,List.map_map]
    exact G.legal.1 v off
  rightClosed v off := by
    rw [decodeTags,List.map_map]
    exact G.legal.2 v off

/-- Collapsing an expanded cyclic boundary gadget returns the gadget. -/
theorem collapse_expand (positive : 0 < period) (G : CyclicBoundaryGadget R period word) :
    collapse positive (expand positive G) = G := by
  cases G
  simp [collapse,expand,expandFielded]

/-- Expanding a collapsed residue boundary gadget returns the gadget. -/
theorem expand_collapse (positive : 0 < period)
    (G : ResidueBoundaryGadget (expandedResidue R period positive) word) :
    expand positive (collapse positive G) = G := by
  obtain ⟨⟨graph,left,right⟩,ports,typed,ordered,legal⟩ := G
  simp [collapse,expand,expandFielded]

/-- Every actual expanded gadget is covered by the tagged graph model,
with no added ports or marker resources. -/
def expandedEquiv (positive : 0 < period) :
    CyclicBoundaryGadget R period word ≃ ResidueBoundaryGadget (expandedResidue R period positive) word :=
  ⟨expand positive,collapse positive,collapse_expand positive,expand_collapse positive⟩

end CyclicBoundaryGadget
end
end SymPlGH.TwoSorted.Spectator
