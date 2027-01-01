module

public import SymPlGH.Problem.CompletedOriginalVertexPlate
public import SymPlGH.Problem.Initial.InitialSignedSquareCaps
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketCurrent
public import SymPlGH.Problem.Mixed.MixedEntranceSeams

/-!
# Fit the paid original signed center to its two incoming ribbons

The numbered body uses its right input in reverse order, followed
by its left input in reverse order. The cap's inherited reverse
bits convert those local names to the actual incoming ribbon names.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Bridge.RotationWheel SymPlGH.TwoSorted NativeSourceOneRoster
open SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn PlanarityLRRealization
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical BigOperators

section Word

variable {a b : ℕ}

def incomingWidth (a b : ℕ) : Fin 2 → ℕ := ![b,a]
private abbrev Ports (a b : ℕ) := Σ j : Fin 2, Fin (incomingWidth a b j)

private theorem incomingWidth_sum : a+b = ∑ j, incomingWidth a b j := by
  rw [Fin.sum_univ_two]
  exact Nat.add_comm _ _

private def incomingOrder : Fin (a+b) ≃ Ports a b :=
  (finCongr incomingWidth_sum).trans finSigmaFinEquiv.symm

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {s : Fin a → R.PortCurrent} {t : Fin b → R.PortCurrent}
  (coupon : MarkedRectangularOperator R (Fin.append u v) (Fin.elim0 : Fin 0 → Bool) (Fin.append s t) 0)

private abbrev requested (p : Ports a b) := (incomingOrder (a := a) (b := b)).symm p |>.rev
private abbrev markedShore (p : Ports a b) := Fin.append u v (requested p)

private theorem old_contour : operatorContour (Fin.append u v) (Fin.elim0 : Fin 0 → Bool) =
    (fun p : Ports a b => markedShore (u := u) (v := v) p) ∘ incomingOrder := by
  funext i
  let j : Fin (a+b) := i
  have h : Fin.castAdd 0 j = i := rfl
  nth_rw 1 [← h]
  rw [operatorContour,Fin.append_left]
  change Fin.append u v j.rev = Fin.append u v ((incomingOrder (a := a) (b := b)).symm (incomingOrder i)).rev
  rw [Equiv.symm_apply_apply]

private def originalSquarePiece : NativeOrderedRailPiece R (Ports a b) (markedShore (u := u) (v := v)) where
  width := a+b
  order := incomingOrder (a := a) (b := b)
  gadget := (old_contour (u := u) (v := v)) ▸ coupon.gadget

end Word

variable {q a b : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette)
  (e : PublicNegativeEdge x.val.val.val.val.graph ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run
      x).val.success)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "V" => CheckerboardNativeCoupon graph (run).success (run).seed
local notation "G" => checkerboardNativeRailSkeleton graph (run).success (run).seed
local notation "node" => (.inr (.inl e) : V)
local notation "plate" => (Sum.inl (node))
local notation "Wire" => CheckerboardNativeWire graph (run).success
local notation "caps" => initialSignedSquareCaps D x e

variable {u : Fin a → Bool} {v : Fin b → Bool} {s : Fin a → D.residuePalette.PortCurrent}
  {t : Fin b → D.residuePalette.PortCurrent}
  (coupon : MarkedRectangularOperator D.residuePalette (Fin.append u v) (Fin.elim0 : Fin 0 → Bool) (Fin.append s t) 0)
  (measured : MeasuredPlaneDrawing (initialNativeExchangedRows D x))
  (A : ExactRibbonAtlas measured.drawing.subdivide)
  (Widths : (CheckerboardNativeWire x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success × Bool) → ℕ)

local notation "Port" => EntranceSitePort (G) Widths (plate)
local notation "old" => originalSquarePiece coupon
local notation "piece[" names "]" => namedOriginalVertexPiece (width := Widths) (v := (node))
  (local_width := (incomingWidth a b)) (old) names

section Completed

open EntranceCompletion Set unitInterval

variable {Idx U : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
  {lc rc : Idx ↪ Fin q ⊕ Fin q}
  {source : U → PlacedCheckerboardSource D.residuePalette false true lc rc D.presentation.field.complexEmbedding}
  {one : U}
  {L : NativeUniformCodeModel D.residuePalette false lc D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel D.residuePalette true rc D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)

local notation "disc" => (A.vertex (plate)).rayAligned.disk
local notation "chart" => (A.vertex (plate)).rayAligned.chart
local notation "exterior" => fineRibbonDrawing A.strip A.strips Widths
local notation "oldPoint" => fun p : Port => (exterior).point (p.val,!p.val.1.2)

end Completed

section SharedSeam

variable (signed : ((PublicNegativeEdge x.val.val.val.val.graph
    ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val.success × Bool) × Bool) → ℕ)

local notation "Width" => mixedEntranceWidth (H := PublicBlackDart graph × Fin 2) signed
local notation "SharedPort" => EntranceSitePort (G) (Width) (plate)
local notation "leftWire" => (.inl (e,true) : Wire)
local notation "rightWire" => (.inl (e,false) : Wire)
local notation "leftEnd" => (leftWire,true)
local notation "rightEnd" => (rightWire,true)

variable (target : MixedEntranceRail (H := PublicBlackDart x.val.val.val.val.graph × Fin 2) signed → Bool)
  (widths : ∀ j : Fin 2, mixedEntranceWidth (H := PublicBlackDart x.val.val.val.val.graph × Fin 2) signed
      (initialSignedSquareCaps D x e j).val.1 = incomingWidth a b j)

include widths in
private theorem left_width : (Width) leftEnd = a :=
  (congrArg (Width) (initialSignedSquareCaps_name D x e 1)).symm.trans (widths 1)

include widths in
private theorem right_width : (Width) rightEnd = b :=
  (congrArg (Width) (initialSignedSquareCaps_name D x e 0)).symm.trans (widths 0)

local notation "atLeft" => left_width D x e signed widths
local notation "atRight" => right_width D x e signed widths
local notation "l(" i ")" => (⟨leftEnd,Fin.cast (atLeft).symm i⟩ : EntranceFineLane (Width))
local notation "r(" i ")" => (⟨rightEnd,Fin.cast (atRight).symm i⟩ : EntranceFineLane (Width))
local notation "role" => target ∘ mixedEntranceSeam (G) signed (.inl (node))

attribute [local irreducible] originalSquarePiece initialSignedSquareCaps

end SharedSeam

end SymPlGH.Record
