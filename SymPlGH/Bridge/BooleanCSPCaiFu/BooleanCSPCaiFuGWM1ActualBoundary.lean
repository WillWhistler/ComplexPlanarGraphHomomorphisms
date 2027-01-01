module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2DegreeFourActualBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWM1PortTensor
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterCircleFree
public import SymPlGH.Bridge.OuterPairContractionKernel

/-!
# The physical M₁ planar four-port boundary

An F₂ network supplies the two equality vertices and their parallel paths.
One generator is attached to its first upper port; a second generator caps
the two lower ports. Two copies of this half are placed side by side, with
the second reflected so that the surviving ports occur in grouped order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K]

/-- A host with two-port edges attached, the first stage of half of `M₁`. -/
def guoWilliamsM1HalfAttached (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true)) :=
  (host.attachTwoPortAtFirst (guoWilliamsF2GeneratorBoundary a b)
    (by decide)).juxtapose (guoWilliamsF2GeneratorBoundary a b)

/-- The half-attached host with its first adjacent ports joined. -/
def guoWilliamsM1HalfFirstClosed (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true)) :=
  (guoWilliamsM1HalfAttached a b host).closeAdjacentCanonical
    (3 : Fin 6) (4 : Fin 6) (2 : Fin 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The half of `M₁` before relabelling. -/
def guoWilliamsM1HalfRaw (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true)) :=
  (guoWilliamsM1HalfFirstClosed a b host).closeAdjacentCanonical
    (2 : Fin 4) (3 : Fin 4) (1 : Fin 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Half of `M₁` as a two-port boundary. -/
def guoWilliamsM1Half (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) ![false, true] :=
  (guoWilliamsM1HalfRaw a b host).relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- Half of the degree-three `M₁`. -/
def guoWilliamsM1ThreeHalf (a b : K) :=
  guoWilliamsM1Half a b (guoWilliamsF2ActualBoundary a b)

/-- Half of the degree-four `M₁`. -/
def guoWilliamsM1FourHalf (a b : K) :=
  guoWilliamsM1Half a b (guoWilliamsF2DegreeFourActualBoundary a b)

/-- The four-port `M₁` boundary built from two halves. -/
def guoWilliamsM1Grouped (a b : K)
    (half : PaletteFormalBoundary (guoWilliamsF2Palette a b) ![false,true]) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      ![false,false,true,true] :=
  ((half.juxtapose half.rotate).rotate).relabelColour (by
    funext i
    fin_cases i <;> decide)

/-- The degree-three `M₁` boundary. -/
def guoWilliamsM1ThreeGrouped (a b : K) :=
  guoWilliamsM1Grouped a b (guoWilliamsM1ThreeHalf a b)

/-- The degree-four `M₁` boundary. -/
def guoWilliamsM1FourGrouped (a b : K) :=
  guoWilliamsM1Grouped a b (guoWilliamsM1FourHalf a b)

/-- The first closing of the `M1` half gadget joins ports four and five of the attached gadget: at
    `![t, d, v, q]` it is `∑ w, attached ![t, d, v, w, w, q]`. -/
theorem guoWilliamsM1HalfFirstClosed_value (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true)) (t d v q : Fin 2) :
    (guoWilliamsM1HalfFirstClosed a b host).sourceValue ![t,d,v,q] =
      ∑ w : Fin 2,
        (guoWilliamsM1HalfAttached a b host).sourceValue ![t,d,v,w,w,q] := by
  rw [guoWilliamsM1HalfFirstClosed,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (guoWilliamsM1HalfAttached a b host).sourceValue
    (3 : Fin 6) (4 : Fin 6)
    (![t,d,v,q] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (3 : Fin 6) (4 : Fin 6) (by decide)) = _
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  have h0 : Encoding.FinRemoval.removeTwoEquivOfDistinct
      (3 : Fin 6) (4 : Fin 6) (by decide) ⟨0, by decide⟩ = (0 : Fin 4) :=
    Fin.ext rfl
  have h1 : Encoding.FinRemoval.removeTwoEquivOfDistinct
      (3 : Fin 6) (4 : Fin 6) (by decide) ⟨1, by decide⟩ = (1 : Fin 4) :=
    Fin.ext rfl
  have h2 : Encoding.FinRemoval.removeTwoEquivOfDistinct
      (3 : Fin 6) (4 : Fin 6) (by decide) ⟨2, by decide⟩ = (2 : Fin 4) :=
    Fin.ext rfl
  have h5 : Encoding.FinRemoval.removeTwoEquivOfDistinct
      (3 : Fin 6) (4 : Fin 6) (by decide) ⟨5, by decide⟩ = (3 : Fin 4) :=
    Fin.ext rfl
  funext i
  fin_cases i <;> simp [extendBoundaryAssignment, h0, h1, h2, h5]

/-- The raw `M1` half gadget at `![t, d]` is `∑ v, ∑ w, attached ![t, d, v, w, w, v]`. -/
theorem guoWilliamsM1HalfRaw_value (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true)) (t d : Fin 2) :
    (guoWilliamsM1HalfRaw a b host).sourceValue ![t,d] =
      ∑ v : Fin 2, ∑ w : Fin 2,
        (guoWilliamsM1HalfAttached a b host).sourceValue ![t,d,v,w,w,v] := by
  rw [guoWilliamsM1HalfRaw,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  change contractBoundaryPair (guoWilliamsM1HalfFirstClosed a b host).sourceValue
    (2 : Fin 4) (3 : Fin 4)
    (![t,d] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
      (2 : Fin 4) (3 : Fin 4) (by decide)) = _
  unfold contractBoundaryPair
  have h0 : Encoding.FinRemoval.removeTwoEquivOfDistinct
      (2 : Fin 4) (3 : Fin 4) (by decide) ⟨0, by decide⟩ = (0 : Fin 2) :=
    Fin.ext rfl
  have h1 : Encoding.FinRemoval.removeTwoEquivOfDistinct
      (2 : Fin 4) (3 : Fin 4) (by decide) ⟨1, by decide⟩ = (1 : Fin 2) :=
    Fin.ext rfl
  have houter (v : Fin 2) :
      extendBoundaryAssignment (2 : Fin 4) (3 : Fin 4)
        (![t,d] ∘ Encoding.FinRemoval.removeTwoEquivOfDistinct
          (2 : Fin 4) (3 : Fin 4) (by decide)) v = ![t,d,v,v] := by
    funext i
    fin_cases i <;> simp [extendBoundaryAssignment, h0, h1]
  simp_rw [houter, guoWilliamsM1HalfFirstClosed_value]

/-- The attached `M1` half gadget contracts the host with the generator on two ports. -/
theorem guoWilliamsM1HalfAttached_value (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true)) (t d v w q : Fin 2) :
    (guoWilliamsM1HalfAttached a b host).sourceValue ![t,d,v,w,w,q] =
      (∑ u : Fin 2,
        host.sourceValue ![u,d,v,w] * guoWilliamsGenerator a b u t) *
        guoWilliamsGenerator a b w q := by
  rw [guoWilliamsM1HalfAttached, PaletteFormalBoundary.sourceValue_juxtapose]
  simp only [juxtaposeBoundaryTensor]
  have hleft : (![t,d,v,w,w,q] : Fin 6 → Fin 2) ∘ Fin.castAdd 2 =
      ![t,d,v,w] := by
    funext i
    fin_cases i <;> rfl
  have hright : (![t,d,v,w,w,q] : Fin 6 → Fin 2) ∘ Fin.natAdd 4 =
      ![w,q] := by
    funext i
    fin_cases i <;> rfl
  rw [hleft, hright]
  rw [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [guoWilliamsF2GeneratorBoundary_sourceValue]
  congr 1

/-- The `M1` half gadget at `![t, d]` is `∑ v, ∑ w, (∑ u, host ![u, d, v, w] * G u t) * G w v`,
    where `G` is the Guo–Williams generator. -/
theorem guoWilliamsM1Half_value_of_host (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true)) (t d : Fin 2) :
    (guoWilliamsM1Half a b host).sourceValue ![t,d] =
      ∑ v : Fin 2, ∑ w : Fin 2,
        (∑ u : Fin 2,
          host.sourceValue ![u,d,v,w] * guoWilliamsGenerator a b u t) *
          guoWilliamsGenerator a b w v := by
  rw [guoWilliamsM1Half, PaletteFormalBoundary.sourceValue_relabelColour,
    guoWilliamsM1HalfRaw_value]
  simp_rw [guoWilliamsM1HalfAttached_value]

/-- The degree-four `M1` half gadget has the values of the half port tensor. -/
theorem guoWilliamsM1FourHalf_value (a b : K) (t d : Fin 2) :
    (guoWilliamsM1FourHalf a b).sourceValue ![t,d] =
      guoWilliamsM1HalfPortTensor 4 a b t d := by
  rw [guoWilliamsM1FourHalf, guoWilliamsM1Half_value_of_host]
  simp_rw [guoWilliamsF2DegreeFourActualBoundary_value]
  fin_cases t <;> fin_cases d <;>
    simp [guoWilliamsF2PortTensor, guoWilliamsM1HalfPortTensor,
      guoWilliamsGenerator, Fin.sum_univ_two] <;>
      ring_nf <;> exact Or.inl trivial

/-- The grouped `M1` gadget is the product of two copies of the half gadget. -/
theorem guoWilliamsM1Grouped_value (a b : K)
    (half : PaletteFormalBoundary (guoWilliamsF2Palette a b) ![false,true])
    (t0 t1 d0 d1 : Fin 2) :
    (guoWilliamsM1Grouped a b half).sourceValue ![t1,t0,d0,d1] =
      half.sourceValue ![t0,d0] * half.sourceValue ![t1,d1] := by
  rw [guoWilliamsM1Grouped, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  change (half.juxtapose half.rotate).sourceValue
    (![t1,t0,d0,d1] ∘ finRotate 4) = _
  have hrot4 : ![t1,t0,d0,d1] ∘ finRotate 4 = ![t0,d0,d1,t1] := by
    funext i
    fin_cases i <;> rfl
  rw [hrot4, PaletteFormalBoundary.sourceValue_juxtapose]
  simp only [juxtaposeBoundaryTensor]
  have hleft : (![t0,d0,d1,t1] : Fin 4 → Fin 2) ∘ Fin.castAdd 2 =
      ![t0,d0] := by
    funext i
    fin_cases i <;> rfl
  have hright : (![t0,d0,d1,t1] : Fin 4 → Fin 2) ∘ Fin.natAdd 2 =
      ![d1,t1] := by
    funext i
    fin_cases i <;> rfl
  rw [hleft, hright, PaletteFormalBoundary.sourceValue_rotate]
  change half.sourceValue ![t0,d0] *
    half.sourceValue (![d1,t1] ∘ finRotate 2) = _
  have hrot2 : ![d1,t1] ∘ finRotate 2 = ![t1,d1] := by
    funext i
    fin_cases i <;> rfl
  rw [hrot2]

/-- The grouped degree-four `M1` gadget at `![top 1, top 0, bottom 0, bottom 1]` is the degree-four
    `M1` port tensor at `top` and `bottom`. -/
theorem guoWilliamsM1FourGrouped_value (a b : K)
    (top bottom : Fin 2 → Fin 2) :
    (guoWilliamsM1FourGrouped a b).sourceValue
      ![top 1, top 0, bottom 0, bottom 1] =
      guoWilliamsM1PortTensor 4 a b top bottom := by
  rw [guoWilliamsM1FourGrouped, guoWilliamsM1Grouped_value,
    guoWilliamsM1FourHalf_value, guoWilliamsM1FourHalf_value]
  rfl

/-- Every boundary point of the `M1` half gadget ends at a vertex. -/
theorem guoWilliamsM1Half_boundaryVertexEnded (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true))
    (hhost : host.gadget.shape.BoundaryVertexEnded) :
    (guoWilliamsM1Half a b host).gadget.shape.BoundaryVertexEnded := by
  unfold guoWilliamsM1Half guoWilliamsM1HalfRaw
    guoWilliamsM1HalfFirstClosed guoWilliamsM1HalfAttached
  apply PaletteFormalBoundary.relabelColour_boundaryVertexEnded
  apply PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded
  apply PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded
  apply PaletteFormalBoundary.juxtapose_boundaryVertexEnded
  · exact attachFirst_boundaryVertexEnded _ _ _ _ hhost
      (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded
  · exact (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded

/-- For a host whose boundary vertices are ended, the circle count of the `M1` half gadget is that
    of the host plus twice that of the `F2` generator boundary. -/
theorem guoWilliamsM1Half_circles (a b : K)
    (host : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 4 => true))
    (hhost : host.gadget.shape.BoundaryVertexEnded) :
    (guoWilliamsM1Half a b host).gadget.shape.circles =
      host.gadget.shape.circles +
      (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles +
      (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles := by
  unfold guoWilliamsM1Half guoWilliamsM1HalfRaw
  rw [PaletteFormalBoundary.relabelColour_circles]
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    (hended := by
      unfold guoWilliamsM1HalfFirstClosed
      apply PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded
      unfold guoWilliamsM1HalfAttached
      apply PaletteFormalBoundary.juxtapose_boundaryVertexEnded
      · exact attachFirst_boundaryVertexEnded _ _ _ _ hhost
          (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded
      · exact (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded)]
  unfold guoWilliamsM1HalfFirstClosed
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    (hended := by
      unfold guoWilliamsM1HalfAttached
      apply PaletteFormalBoundary.juxtapose_boundaryVertexEnded
      · exact attachFirst_boundaryVertexEnded _ _ _ _ hhost
          (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded
      · exact (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded)]
  unfold guoWilliamsM1HalfAttached
  rw [PaletteFormalBoundary.juxtapose_circles]
  rw [attachFirst_circles _ _ _ _ hhost
    (guoWilliamsF2GeneratorBoundary a b).uniform_boundaryVertexEnded]

/-- The degree-four `M1` half gadget has no circles. -/
theorem guoWilliamsM1FourHalf_circles_zero (a b : K) :
    (guoWilliamsM1FourHalf a b).gadget.shape.circles = 0 := by
  rw [guoWilliamsM1FourHalf,
    guoWilliamsM1Half_circles a b (guoWilliamsF2DegreeFourActualBoundary a b)
      (guoWilliamsF2DegreeFourActualBoundary a b).uniform_boundaryVertexEnded,
    guoWilliamsF2DegreeFourActualBoundary_circles_zero,
    guoWilliamsF2GeneratorBoundary_circles_zero]

/-- The grouped `M1` gadget has twice the circles of the half gadget. -/
theorem guoWilliamsM1Grouped_circles (a b : K)
    (half : PaletteFormalBoundary (guoWilliamsF2Palette a b) ![false,true]) :
    (guoWilliamsM1Grouped a b half).gadget.shape.circles =
      half.gadget.shape.circles + half.gadget.shape.circles := by
  unfold guoWilliamsM1Grouped
  rw [PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.rotate_circles,
    PaletteFormalBoundary.juxtapose_circles,
    PaletteFormalBoundary.rotate_circles]

/-- The grouped degree-four `M1` gadget has no closed circles. -/
theorem guoWilliamsM1FourGrouped_circles_zero (a b : K) :
    (guoWilliamsM1FourGrouped a b).gadget.shape.circles = 0 := by
  rw [guoWilliamsM1FourGrouped, guoWilliamsM1Grouped_circles,
    guoWilliamsM1FourHalf_circles_zero]

end SymPlGH.Bridge
