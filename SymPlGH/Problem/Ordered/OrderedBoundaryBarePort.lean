module

public import SymPlGH.Problem.Ordered.OrderedGraphDisk

/-!
# An isolated first port in an ordered graph

Shift every old port one slot to the right. A bare vertex at
the left of the old boundary carries no interaction or mark.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped Classical

variable {n : ℕ} {V E : Type}

def shiftBarePort : Fin (n+1) ⊕ V → Fin (n+2) ⊕ V :=
  Sum.map Fin.succ id

/-- All old edge identifiers and both of their ends persist. -/
def prependBarePortGraph (G : MultiGraph (Fin (n+1) ⊕ V) E) :
    MultiGraph (Fin (n+2) ⊕ V) E where
  src e := shiftBarePort (G.src e)
  dst e := shiftBarePort (G.dst e)

def barePortPoint {G : MultiGraph (Fin (n+1) ⊕ V) E}
    (D : OrderedBoundaryDrawing G) : (Fin (n+2) ⊕ V) → Plane :=
  Sum.elim (Fin.cases ((D.drawing.point (.inl 0)).1 - 1,0)
    (fun i => D.drawing.point (.inl i))) (fun v => D.drawing.point (.inr v))

/-- The old curves and old point positions are retained exactly. -/
def OrderedBoundaryDrawing.prependBarePort {G : MultiGraph (Fin (n+1) ⊕ V) E}
    (D : OrderedBoundaryDrawing G) : OrderedBoundaryDrawing (prependBarePortGraph G) := by
  let p := barePortPoint D
  have lower (i : Fin (n+1)) : (p (.inl 0)).1 < (D.drawing.point (.inl i)).1 :=
    (sub_lt_self _ zero_lt_one).trans_le (D.boundaryOrder.monotone (Fin.zero_le i))
  have old (v : Fin (n+1) ⊕ V) : p (shiftBarePort v) = D.drawing.point v := by
    cases v <;> rfl
  have injective : Function.Injective p := by
    rintro (i | u) (j | v) same
    · revert same
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun b same => ?_) j
        exact False.elim ((lower b).ne (congrArg Prod.fst same))
      · refine Fin.cases (fun same => ?_) (fun b same => ?_) j
        · exact False.elim ((lower a).ne (congrArg Prod.fst same).symm)
        · exact congrArg (fun i => Sum.inl i.succ) (Sum.inl.inj (D.drawing.point_injective same))
    · revert same
      refine Fin.cases (fun same => ?_) (fun a same => ?_) i
      · exact False.elim ((D.privateVertices v).ne' (congrArg Prod.snd same).symm)
      · exact False.elim (Sum.inl_ne_inr (D.drawing.point_injective same))
    · revert same
      refine Fin.cases (fun same => ?_) (fun b same => ?_) j
      · exact False.elim ((D.privateVertices u).ne' (congrArg Prod.snd same))
      · exact False.elim (Sum.inr_ne_inl (D.drawing.point_injective same))
    · exact congrArg Sum.inr (Sum.inr.inj (D.drawing.point_injective same))
  let draw : PlaneDrawing (prependBarePortGraph G) := {
    point := p
    point_injective := injective
    curve := D.drawing.curve
    curve_zero := fun e => (D.drawing.curve_zero e).trans (old _).symm
    curve_one := fun e => (D.drawing.curve_one e).trans (old _).symm
    interior_injective := D.drawing.interior_injective
    interior_avoids := fun e t ht v => by
      rcases v with i | v
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact fun eq => (D.privateCurves e t ht).ne' (congrArg Prod.snd eq)
        · exact D.drawing.interior_avoids e t ht (.inl j)
      · exact D.drawing.interior_avoids e t ht (.inr v) }
  refine ⟨draw,?_,?_,D.privateVertices,D.privateCurves⟩
  · intro i
    exact Fin.cases rfl D.boundaryAxis i
  · intro i j order
    revert order
    refine Fin.cases ?_ (fun a => ?_) i
    · exact Fin.cases (fun h => (lt_irrefl _ h).elim) (fun b _ => lower b) j
    · exact Fin.cases (fun h => (Fin.not_lt_zero _ h).elim)
        (fun b h => D.boundaryOrder (Fin.succ_lt_succ_iff.mp h)) j

variable {C K : Type} [Fintype V] [Fintype E] [Fintype C] [Field K]

/-- Prepending an isolated port to a boundary graph leaves its value unchanged on the remaining
    pins. -/
theorem boundaryGraphValue_prependBarePort
    (G : MultiGraph (Fin (n+1) ⊕ V) E) (A : E → Matrix C C K) (pins : Fin (n+2) → C) :
    boundaryGraphValue (prependBarePortGraph G) A (fun _ => 1) pins =
      boundaryGraphValue G A (fun _ => 1) (pins ∘ Fin.succ) := by
  unfold boundaryGraphValue
  have shifts (colour : V → C) (v : Fin (n+1) ⊕ V) :
      Sum.elim pins colour (shiftBarePort v) = Sum.elim (pins ∘ Fin.succ) colour v := by
    cases v <;> rfl
  simp only [prependBarePortGraph,shifts]

omit [Fintype V] [Fintype E] in
/-- Prepending a bare port keeps an actual boundary tensor actual. -/
theorem prependBarePort_actual (tables : Set (Matrix C C K))
    (f : (Fin (n+1) → C) → K) (actual : f ∈ orderedBoundaryGraphValues tables (n+1)) :
    (fun x => f (x ∘ Fin.succ)) ∈ orderedBoundaryGraphValues tables (n+2) := by
  rcases actual with ⟨U,F,_,_,H,⟨D⟩,A,hA,rfl⟩
  exact ⟨U,F,inferInstance,inferInstance,prependBarePortGraph H,⟨D.prependBarePort⟩,
    A,hA,funext fun pins => (boundaryGraphValue_prependBarePort H A pins).symm⟩

omit [Fintype V] [Fintype E] in
/-- Inserting a bare boundary variable does not require an identity label. -/
def OrderedGraphDisk.prependBarePort {conjugate : K →+* K} {tables : Set (Matrix C C K)}
    (D : OrderedGraphDisk conjugate tables (n+1)) :
    OrderedGraphDisk conjugate tables (n+2) where
  tensor x := D.tensor (x ∘ Fin.succ)
  actual := prependBarePort_actual tables D.tensor D.actual
  assembled := by
    have unit : OrderedGraphNormAssembly conjugate tables (graphPrimitiveNorms conjugate tables)
        1 (fun _ => (1 : K)) := .primitive (Or.inl (by simp [tensorSquaredNorm]))
    let size : 1+(n+1) = n+2 := by omega
    let ports := (Fin.castOrderIso size).toEquiv.arrowCongr (Equiv.refl C)
    have port (x : Fin (n+2) → C) :
        (ports.symm x) ∘ Fin.natAdd 1 = x ∘ Fin.succ := by
      funext i
      change x (Fin.cast size (Fin.natAdd 1 i)) = x i.succ
      apply congrArg x
      apply Fin.ext
      change 1 + i.val = i.val + 1
      omega
    have read : juxtaposeBoundaryTensors (fun _ : Fin 1 → C => (1 : K)) D.tensor ∘ ports.symm =
        fun x => D.tensor (x ∘ Fin.succ) := by
      funext x
      simp only [Function.comp_apply,juxtaposeBoundaryTensors,one_mul,port]
    rw [← read]
    exact .reindex ports.symm (unit.juxtapose D.assembled)

end SymPlGH
