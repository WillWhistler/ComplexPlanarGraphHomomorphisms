module

public import SymPlGH.Problem.Marked.MarkedPairedCapReads
public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions
public import SymPlGH.Problem.Ordinary.OrdinaryWordJoinRead

/-!
# Native product-chart provenance under ordinary contractions

A native placement keeps its literal ordered boundary and its
exact supported coefficient tensor. The actual marked joins and
caps carry the product-chart reads, with the scales inherited
from the original placements.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators

variable {l r n m a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {S C K : Type} {Code : S → Type}
  (shore : S → Bool) (coordinates : ∀ s, Code s ↪ C)
  (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)
  [Fintype C] [Field K] (embed : K →+* ℂ)

/-- A whole neutral native placement of a typed exact tensor. -/
structure NativeOrdinaryWordPlacement (word : Fin n → S) (f : (Fin n → C) → K) where
  gadget : ResidueBoundaryGadget D.residuePalette (shore ∘ word)
  neutral : gadget.HasNeutralPorts
  supported : OrdinaryWordSupported coordinates word f
  scale : ℂ
  live : scale ≠ 0
  read : ∀ pins, D.presentation.field.complexEmbedding (gadget.tensor pins) =
    scale * ambientOrdinaryWordRead coordinates chart embed word f pins

namespace NativeOrdinaryWordPlacement

variable {D shore coordinates chart embed}

theorem shore_append (u : Fin a → S) (v : Fin b → S) :
    Fin.append (shore ∘ u) (shore ∘ v) = shore ∘ Fin.append u v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply]

/-- A geometrically certified change of cut reindexes the very
same native graph and the same product chart. -/
def reindex {word : Fin n → S} {f : (Fin n → C) → K}
    (source : NativeOrdinaryWordPlacement D shore coordinates chart embed word f)
    (order : Fin n ≃ Fin m)
    (ordered : source.gadget.input.graph.HasOrderedBoundary (order.symm.toEmbedding.trans source.gadget.ports)) :
    NativeOrdinaryWordPlacement D shore coordinates chart embed (word ∘ order.symm)
      (fun pins => f (pins ∘ order)) where
  gadget := source.gadget.reindexMarkedPorts order.symm ordered
  neutral i := source.neutral (order.symm i)
  supported := ordinaryWordSupported_reindex coordinates order word f source.supported
  scale := source.scale
  live := source.live
  read pins := by
    rw [source.gadget.reindexMarkedPorts_tensor,Equiv.symm_symm,source.read,ambientOrdinaryWordRead_reindex]

/-- The juxtaposition of two placed words. -/
def juxtapose {u : Fin a → S} {v : Fin b → S}
    {f : (Fin a → C) → K} {g : (Fin b → C) → K}
    (left : NativeOrdinaryWordPlacement D shore coordinates chart embed u f)
    (right : NativeOrdinaryWordPlacement D shore coordinates chart embed v g) :
    NativeOrdinaryWordPlacement D shore coordinates chart embed (Fin.append u v) (juxtaposeBoundaryTensors f g) where
  gadget := shore_append u v ▸ left.gadget.disjointMarked right.gadget
  neutral := (left.gadget.disjointMarked right.gadget).hasNeutralPorts_castWord
    (left.gadget.disjointMarked_hasNeutralPorts right.gadget left.neutral right.neutral) (shore_append u v)
  supported := ordinaryWordSupported_juxtapose coordinates u v f g left.supported right.supported
  scale := left.scale * right.scale
  live := mul_ne_zero left.live right.live
  read pins := by
    rw [ResidueBoundaryGadget.castMarkedWord_tensor,left.gadget.disjointMarked_tensor right.gadget,
      map_mul,left.read,right.read,ambientOrdinaryWordRead_juxtapose,juxtaposeBoundaryTensors]
    ring

/-- The actual adjacent cap retains the scale of the placed
state and contracts the exact supported tensor. -/
theorem capInitial (site : S) {word : Fin b → S} {f : (Fin (2+b) → C) → K}
    (source : NativeOrdinaryWordPlacement D shore coordinates chart embed
      (Fin.append (fun _ : Fin 2 => site) word) f)
    (real : ∀ p i, star (chart site p i) = chart site p i) (unit : (chart site)ᴴ * chart site = 1) :
    Nonempty (NativeOrdinaryWordPlacement D shore coordinates chart embed word (capInitialTensor f)) := by
  let tags := (shore_append (shore := shore) (fun _ : Fin 2 => site) word).symm
  let G : ResidueBoundaryGadget D.residuePalette (Fin.append (fun _ : Fin 2 => shore site) (shore ∘ word)) :=
    tags ▸ source.gadget
  obtain ⟨Q,neutral,value⟩ :=
    G.exists_neutralMarkedCapInitial (shore site) (source.gadget.hasNeutralPorts_castWord source.neutral tags)
  refine ⟨⟨Q,neutral,ordinaryWordSupported_capInitial coordinates site word f source.supported,
    source.scale,source.live,?_⟩⟩
  intro pins
  rw [value,capInitialTensor,map_sum]
  have read (p : Fin (2+b) → Fin l ⊕ Fin r) :
      D.presentation.field.complexEmbedding (G.tensor p) = source.scale *
        ambientOrdinaryWordRead coordinates chart embed (Fin.append (fun _ : Fin 2 => site) word) f p :=
    (congrArg D.presentation.field.complexEmbedding (ResidueBoundaryGadget.castMarkedWord_tensor tags source.gadget p)).trans
      (source.read p)
  simp_rw [read]
  rw [← Finset.mul_sum]
  change source.scale * capInitialTensor
      (ambientOrdinaryWordRead coordinates chart embed (Fin.append (fun _ : Fin 2 => site) word) f) pins = _
  rw [ambientOrdinaryWordRead_capInitial coordinates chart embed site word real unit f source.supported]

/-- The physical one-wire seam keeps both original marked graphs.
The right remaining contour is reversed by the ordered join. -/
theorem joinFinal (site : S) {u : Fin a → S} {v : Fin b → S}
    {f : (Fin (a+1) → C) → K} {g : (Fin (b+1) → C) → K}
    (left : NativeOrdinaryWordPlacement D shore coordinates chart embed (Fin.append u (fun _ : Fin 1 => site)) f)
    (right : NativeOrdinaryWordPlacement D shore coordinates chart embed (Fin.append v (fun _ : Fin 1 => site)) g)
    (real : ∀ p i, star (chart site p i) = chart site p i) (unit : (chart site)ᴴ * chart site = 1) :
    Nonempty (NativeOrdinaryWordPlacement D shore coordinates chart embed
      (Fin.append u (v ∘ Fin.rev)) (joinFinalTensor f g)) := by
  let leftTags := (shore_append (shore := shore) u (fun _ : Fin 1 => site)).symm
  let rightTags := (shore_append (shore := shore) v (fun _ : Fin 1 => site)).symm
  let Ug := (leftTags ▸ left.gadget :
    ResidueBoundaryGadget D.residuePalette (Fin.append (shore ∘ u) (fun _ : Fin 1 => shore site)))
  let Vg := (rightTags ▸ right.gadget :
    ResidueBoundaryGadget D.residuePalette (Fin.append (shore ∘ v) (fun _ : Fin 1 => shore site)))
  have tags : (Fin.append (shore ∘ u) (fun _ : Fin 1 => shore site)) (Fin.last a) =
      (Fin.append (shore ∘ v) (fun _ : Fin 1 => shore site)) (Fin.last b) := by
    change (Fin.append (shore ∘ u) (fun _ : Fin 1 => shore site)) (Fin.natAdd a 0) =
      (Fin.append (shore ∘ v) (fun _ : Fin 1 => shore site)) (Fin.natAdd b 0)
    simp only [Fin.append_right]
  obtain ⟨J,neutral,value⟩ := Ug.exists_neutralMarkedJoinOne Vg tags
    (left.gadget.hasNeutralPorts_castWord left.neutral leftTags)
    (right.gadget.hasNeutralPorts_castWord right.neutral rightTags)
  have resultWord :
      boundarySeamWord (Fin.append (shore ∘ u) (fun _ : Fin 1 => shore site))
        (Fin.append (shore ∘ v) (fun _ : Fin 1 => shore site)) =
      shore ∘ Fin.append u (v ∘ Fin.rev) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [boundarySeamWord,Fin.append_left,Fin.append_right,Function.comp_apply]
  refine ⟨⟨resultWord ▸ J,J.hasNeutralPorts_castWord neutral resultWord,
    ordinaryWordSupported_joinFinal coordinates u v site f g left.supported right.supported,
    left.scale * right.scale,mul_ne_zero left.live right.live,?_⟩⟩
  intro pins
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,value,joinFinalTensor,map_sum]
  have leftRead (p : Fin (a+1) → Fin l ⊕ Fin r) :
      D.presentation.field.complexEmbedding (Ug.tensor p) = left.scale *
        ambientOrdinaryWordRead coordinates chart embed (Fin.append u (fun _ : Fin 1 => site)) f p :=
    (congrArg D.presentation.field.complexEmbedding (ResidueBoundaryGadget.castMarkedWord_tensor leftTags left.gadget p)).trans
      (left.read p)
  have rightRead (p : Fin (b+1) → Fin l ⊕ Fin r) :
      D.presentation.field.complexEmbedding (Vg.tensor p) = right.scale *
        ambientOrdinaryWordRead coordinates chart embed (Fin.append v (fun _ : Fin 1 => site)) g p :=
    (congrArg D.presentation.field.complexEmbedding (ResidueBoundaryGadget.castMarkedWord_tensor rightTags right.gadget p)).trans
      (right.read p)
  simp_rw [map_mul,leftRead,rightRead]
  rw [← congrFun (ambientOrdinaryWordRead_joinFinal coordinates chart embed u v site real unit f g left.supported right.supported) pins,
    joinFinalTensor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

end NativeOrdinaryWordPlacement
end SymPlGH.TwoSorted
