module

public import SymPlGH.Problem.Entrance.EntranceSquareBankContraction

/-!
# Contract a selected region with its original exterior colours fixed
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
  (A : NativeSeamGraph P Port Wire) (internal : Set Wire)

/-- The colourings of the wires inside the cut: left wires coloured by `Fin l` and right wires by
    `Fin r`. -/
abbrev CutInterior :=
  ({w : A.TypedWire false // w.val ∈ internal} → Fin l) ×
    ({w : A.TypedWire true // w.val ∈ internal} → Fin r)

/-- The colourings of the wires outside the cut: left wires coloured by `Fin l` and right wires by
    `Fin r`. -/
abbrev CutExterior :=
  ({w : A.TypedWire false // w.val ∉ internal} → Fin l) ×
    ({w : A.TypedWire true // w.val ∉ internal} → Fin r)

/-- Retain the exact colours of every original wire meeting the
exterior. Only the designated internal wires become sum indices. -/
def cutColourChart : A.SharedAssignment ≃ A.CutExterior internal × A.CutInterior internal :=
  ((Equiv.piEquivPiSubtypeProd (fun w : A.TypedWire false => w.val ∈ internal) (fun _ => Fin l)).prodCongr
    (Equiv.piEquivPiSubtypeProd (fun w : A.TypedWire true => w.val ∈ internal) (fun _ => Fin r))).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodComm _ _))

local notation "merge" => Equiv.symm (A.cutColourChart internal)

theorem atExteriorLeft (a : A.CutExterior internal) (p : A.CutInterior internal)
    (w : A.TypedWire false) (outside : w.val ∉ internal) : ((merge) (a,p)).1 w = a.1 ⟨w,outside⟩ := by
  change (if h : w.val ∈ internal then p.1 ⟨w,h⟩ else a.1 ⟨w,h⟩) = _
  exact dite_eq_right outside

theorem atExteriorRight (a : A.CutExterior internal) (p : A.CutInterior internal)
    (w : A.TypedWire true) (outside : w.val ∉ internal) : ((merge) (a,p)).2 w = a.2 ⟨w,outside⟩ := by
  change (if h : w.val ∈ internal then p.2 ⟨w,h⟩ else a.2 ⟨w,h⟩) = _
  exact dite_eq_right outside

theorem localFactor_exterior (c : C) (exterior : ∀ p, A.seam c p ∉ internal)
    (a : A.CutExterior internal) (p q : A.CutInterior internal) (b : A.PrivateAssignment c) :
    A.localFactor ((merge) (a,p)) c b = A.localFactor ((merge) (a,q)) c b := by
  unfold localFactor
  apply congrArg₂ (A.localWeight c)
  · funext v
    unfold readLeft
    split
    · rename_i port
      refine (atExteriorLeft A internal a p _ ?_).trans
        (atExteriorLeft A internal a q _ ?_).symm <;>
        exact exterior (Classical.choose port)
    · rfl
  · funext v
    unfold readRight
    split
    · rename_i port
      refine (atExteriorRight A internal a p _ ?_).trans
        (atExteriorRight A internal a q _ ?_).symm <;>
        exact exterior (Classical.choose port)
    · rfl

variable [Fintype C] [Fintype Wire]
/-- The open tensor of the selected region in the recorded cut colours. -/
def cutInsideTensor (region : Finset C) (a : A.CutExterior internal) : P.field.K :=
  ∑ p : A.CutInterior internal, ∏ c ∈ region, entranceLocalTensor A ((merge) (a,p)) c

/-- Close the two sides of the cut against the same exterior assignment. -/
def cutTensorContraction (region : Finset C) (base : A.CutInterior internal) : P.field.K :=
  ∑ a : A.CutExterior internal,
    (∏ c ∈ Finset.univ \ region, entranceLocalTensor A ((merge) (a,base)) c) *
      A.cutInsideTensor internal region a

/-- The original physical contraction is the sum of local entries
against their unchanged exterior factors. The only incidence
hypothesis is that an internal wire has no port outside the region. -/
theorem tensorContraction_atCut (region : Finset C)
    (closed : ∀ c ∉ region, ∀ p, A.seam c p ∉ internal)
    (base : A.CutInterior internal) :
    A.tensorContraction = A.cutTensorContraction internal region base := by
  unfold cutTensorContraction cutInsideTensor
  let weight (shared : A.SharedAssignment) := ∏ c : C, entranceLocalTensor A shared c
  change (∑ shared, weight shared) = _
  rw [← (merge).sum_comp weight, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [show weight ((merge) (a,p)) =
      (∏ c ∈ Finset.univ \ region, entranceLocalTensor A ((merge) (a,p)) c) *
        ∏ c ∈ region, entranceLocalTensor A ((merge) (a,p)) c from
    (Finset.prod_sdiff (Finset.subset_univ region)).symm]
  apply congrArg (fun z => z * _)
  apply Finset.prod_congr rfl
  intro c on
  unfold entranceLocalTensor
  apply Finset.sum_congr rfl
  intro b _
  exact localFactor_exterior A internal c (closed c (Finset.mem_sdiff.mp on).2) a p base b


end SymPlGH.TwoSorted.NativeSeamGraph
