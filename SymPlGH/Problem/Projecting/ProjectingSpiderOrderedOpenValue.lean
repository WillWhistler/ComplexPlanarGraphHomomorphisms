module

public import SymPlGH.Problem.Projecting.ProjectingSpiderOrderedChain
public import SymPlGH.Problem.Projecting.ProjectingSpiderFiniteChainLocalBridge
public import SymPlGH.Problem.Projecting.ProjectingSpiderRegularRows

/-!
# The ordered open spider comparison

Fix the colours at the chosen row ports in the original incidence and
its geometrically ordered chain. The chain keeps the original row
fields and has no additional fields when the column fields are trivial.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement (toPlanarHomGraph)
open scoped BigOperators Classical Matrix

variable {q n : ℕ} {L R E : Type} [Fintype L] [Fintype R] [Fintype E]
variable {K : Type} [Field K] {I : Incidence L R E}

/-- Sum the original labelled bipartite multigraph with its row ports
pinned. Row fields at both exposed and private vertices are included. -/
def Incidence.rowBoundaryBlockValue (I : Incidence L R E) (ports : Fin n → L)
    (F : Matrix (Fin q) (Fin q) K) (field : L → Fin q → K) (pin : Fin n → Fin q) : K :=
  ∑ x ∈ Finset.univ.filter (fun x : L → Fin q => ∀ i, x (ports i) = pin i),
    (∏ l, field l (x l)) *
      ∑ y : R → Fin q, ∏ e : E, F (x (I.left e)) (y (I.right e))

/-- The open tensor of the exact written chain. Side one of each
triangle carries the conjugate label. All row fields stay at their
original vertices. -/
def ChainLegOrder.rowBoundaryChainValue (order : ChainLegOrder I) (ports : Fin n → L)
    (H Hbar : Matrix (Fin q) (Fin q) K) (field : L → Fin q → K) (pin : Fin n → Fin q) : K :=
  ∑ x ∈ Finset.univ.filter (fun x : L → Fin q => ∀ i, x (ports i) = pin i),
    (∏ l, field l (x l)) *
      ∑ y : (Σ r : R, Fin (chainInternalCount order.legs r)) → Fin q,
        ∏ e : ChainTriangle order.legs × Fin 3,
          (if e.2 = 1 then Hbar else H)
            (Sum.elim x y ((chainGraph I order.legs).src e))
            (Sum.elim x y ((chainGraph I order.legs).dst e))

private theorem ChainLegOrder.sum_chainEdges_eq_spiders
    (order : ChainLegOrder I) (H G : Matrix (Fin q) (Fin q) ℂ)
    (symmetric : ∀ a b, H a b = H b a) (unitary : Gᴴ * G = 1)
    (columns : ∀ c : Fin q, (∑ a : Fin q, G a c) = 1)
    (triangle : TriangleLaw H G) (x : L → Fin q) :
    (∑ y : (Σ r : R, Fin (chainInternalCount order.legs r)) → Fin q,
      ∏ e : ChainTriangle order.legs × Fin 3,
        chainEdgeWeight I order.legs H (Sum.elim x y) e) =
      (q : ℂ) ^ triangleCount I.rightDegrees *
        ∏ r : R, I.spiderAt (BasisPair.ofRegularUnitary G unitary columns) (fun _ _ => 1) x r := by
  calc
    _ = chainFixedLeftValue I order.legs H G (fun _ _ => 1) x := by
      simp [chainFixedLeftValue,transformedUnary_one G unitary columns]
    _ = _ := by
      rw [chainFixedLeftValue_eq_prod_local I order.legs H G symmetric]
      have localRead (r : R) :
          (∑ y : Fin (chainInternalCount order.legs r) → Fin q,
            chainLocalWeight I order.legs H G (fun _ _ => 1) x r y) =
            order.physicalAt H G (fun _ _ => 1) x r := by
        simpa [ChainLegOrder.physicalAt,ChainLegOrder.outputColours] using
          chainLocalSum_eq_physicalChain I order.legs x r H G symmetric unitary columns
            triangle (fun _ _ => 1)
      simp_rw [localRead, order.physicalAt_eq_canonical H G unitary columns triangle,
        I.physicalAt_eq_pow_spiderAt H G unitary columns triangle]
      rw [Finset.prod_mul_distrib, ← I.triangleFactor_eq_pow_count]
      rfl

/-- Compare the original block and the exact chain value before any
of the chosen row colours are summed. This is the ordinary working
field of the block, the half and its conjugate. -/
theorem ChainLegOrder.rowBoundaryValue_cross_mul
    (order : ChainLegOrder I) (ports : Fin n → L)
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ a, embed (conjugate a) = star (embed a))
    (H F : Matrix (Fin q) (Fin q) K) (G : Matrix (Fin q) (Fin q) ℂ) (scale : K)
    (symmetric : ∀ a b, H a b = H b a) (unitary : Gᴴ * G = 1)
    (columns : ∀ c : Fin q, (∑ a : Fin q, G a c) = 1)
    (triangle : TriangleLaw (H.map embed) G) (block : F.map embed = (embed scale) • G)
    (field : L → Fin q → K) (pin : Fin n → Fin q) :
    (q : K) ^ triangleCount I.rightDegrees * I.rowBoundaryBlockValue ports F field pin =
      scale ^ Fintype.card E * order.rowBoundaryChainValue ports H (H.map conjugate) field pin := by
  let B := BasisPair.ofRegularUnitary G unitary columns
  have blockEntry (a b : Fin q) : embed (F a b) = embed scale * G a b := by
    simpa only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul] using
      congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M a b) block
  have oldValue (x : L → Fin q) :
      (∑ y : R → Fin q, ∏ e : E, embed (F (x (I.left e)) (y (I.right e)))) =
        embed scale ^ Fintype.card E * ∏ r : R, I.spiderAt B (fun _ _ => 1) x r := by
    simp_rw [blockEntry]
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    rw [← Finset.mul_sum]
    apply congrArg (_ * ·)
    simpa only [B,BasisPair.ofRegularUnitary,Finset.prod_const_one,mul_one] using
      I.sum_right_eq_prod_spiders B (fun _ _ => 1) x
  have label (x : L → Fin q) (y : (Σ r : R, Fin (chainInternalCount order.legs r)) → Fin q)
      (e : ChainTriangle order.legs × Fin 3) :
      embed ((if e.2 = 1 then H.map conjugate else H)
          (Sum.elim x y ((chainGraph I order.legs).src e))
          (Sum.elim x y ((chainGraph I order.legs).dst e))) =
        chainEdgeWeight I order.legs (H.map embed) (Sum.elim x y) e := by
    by_cases side : e.2 = 1 <;> simp [chainEdgeWeight,side,compatible]
  have planarSymmetric (a b : Fin q) : (H.map embed) a b = (H.map embed) b a :=
    congrArg embed (symmetric a b)
  apply embed.injective
  simp only [Incidence.rowBoundaryBlockValue,ChainLegOrder.rowBoundaryChainValue,
    map_mul,map_sum,map_prod,map_pow,map_natCast]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [label,oldValue,order.sum_chainEdges_eq_spiders (H.map embed) G
    planarSymmetric unitary columns triangle]
  change _ = embed scale ^ Fintype.card E *
    ((∏ l, embed (field l (x l))) * ((q : ℂ) ^ triangleCount I.rightDegrees *
      ∏ r, I.spiderAt B (fun _ _ => 1) x r))
  ac_rfl

/-- The same placed chain witnesses the paid exact tensor at every
assignment to the original ordered row ports. All its degrees are even. -/
theorem Incidence.exists_ordered_chainDrawing_withExactValue
    (I : Incidence L R E) (ports : Fin n ↪ L)
    (D : OrderedPortDrawing I.ordinaryHostGraph (ports.trans ⟨Sum.inl,Sum.inl_injective⟩))
    (centres : ∀ r : R, 0 < (D.drawing.point (.inr r)).2)
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ a, embed (conjugate a) = star (embed a))
    (H F : Matrix (Fin q) (Fin q) K) (G : Matrix (Fin q) (Fin q) ℂ) (scale : K)
    (symmetric : ∀ a b, H a b = H b a) (unitary : Gᴴ * G = 1)
    (columns : ∀ c : Fin q, (∑ a : Fin q, G a c) = 1)
    (triangle : TriangleLaw (H.map embed) G) (block : F.map embed = (embed scale) • G)
    (field : L → Fin q → K) :
    ∃ order : ChainLegOrder I,
      ∃ out : OrderedPortDrawing (toPlanarHomGraph (chainGraph I order.legs))
        (ports.trans ⟨Sum.inl,Sum.inl_injective⟩),
        (∀ i, out.drawing.point (.inl (ports i)) = D.drawing.point (.inl (ports i))) ∧
        (∀ l : L, 0 < (D.drawing.point (.inl l)).2 → 0 < (out.drawing.point (.inl l)).2) ∧
        (∀ v, 0 < (out.drawing.point (.inr v)).2) ∧
        (∀ v, Even ((chainGraph I order.legs).degree v)) ∧
        (∀ pin : Fin n → Fin q,
          (q : K) ^ triangleCount I.rightDegrees * I.rowBoundaryBlockValue ports F field pin =
            scale ^ Fintype.card E * order.rowBoundaryChainValue ports H (H.map conjugate) field pin) := by
  obtain ⟨order,out,fixed,above,privateAbove⟩ := I.exists_ordered_chainDrawing ports D centres
  exact ⟨order,out,fixed,above,privateAbove,chainGraph_degree_even I order.legs,
    order.rowBoundaryValue_cross_mul ports embed conjugate compatible H F G scale
      symmetric unitary columns triangle block field⟩

end SymPlGH.ProjectingSpider
