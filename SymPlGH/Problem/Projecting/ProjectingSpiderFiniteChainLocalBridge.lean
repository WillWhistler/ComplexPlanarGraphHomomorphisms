module

public import SymPlGH.Problem.Projecting.ProjectingSpiderFiniteChainPhysical

/-!
# From the chain graph's leg list to the finite chain

For a nonempty right-vertex fibre, the graph's internal vertices are
indexed by one fewer than its legs. These maps identify its local
colour assignments with the finite chain semantics.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ} {L R E : Type}
variable (I : Incidence L R E) (legs : R → List E)
variable (x : L → Fin q) (r : R)

/-- The outer colours of the finite chain: the colours of the left ends of the legs. -/
def chainFiniteOuter (hpos : 0 < (legs r).length) :
    Fin (((legs r).length - 1) + 1) → Fin q :=
  fun t => x (I.left ((legs r).get
    (Fin.cast (by omega) t)))

/-- The inner colours of the finite chain: the colours of the inner vertices. -/
def chainFiniteInner (hpos : 0 < (legs r).length)
    (yr : Fin (chainInternalCount legs r) → Fin q) :
    Fin ((legs r).length - 1) → Fin q :=
  fun t => yr (Fin.cast (by
    simp [chainInternalCount, Nat.ne_of_gt hpos]) t)

/-- The finite outer colours read the left colours of the legs. -/
theorem chainFiniteOuter_castSucc (hpos : 0 < (legs r).length)
    (t : Fin ((legs r).length - 1)) :
    chainFiniteOuter I legs x r hpos t.castSucc =
      x (I.left ((legs r).get ⟨t.val, by omega⟩)) := by
  unfold chainFiniteOuter
  rfl

/-- The last finite outer colour is the left colour of the last leg. -/
theorem chainFiniteOuter_last (hpos : 0 < (legs r).length) :
    chainFiniteOuter I legs x r hpos
        (Fin.last ((legs r).length - 1)) =
      x (I.left ((legs r).get
        ⟨(legs r).length - 1, by omega⟩)) := by
  unfold chainFiniteOuter
  rfl

/-- The finite inner colours read the internal colours. -/
theorem chainFiniteInner_apply (hpos : 0 < (legs r).length)
    (yr : Fin (chainInternalCount legs r) → Fin q)
    (t : Fin ((legs r).length - 1)) :
    chainFiniteInner legs r hpos yr t =
      yr ⟨t.val, by
        simp [chainInternalCount, Nat.ne_of_gt hpos, t.isLt]⟩ := by
  unfold chainFiniteInner
  rfl

/-- The local triangle factor is the chain row factor. -/
theorem chainLocalTriangle_eq_chainRow
    (hpos : 0 < (legs r).length)
    (H : Matrix (Fin q) (Fin q) ℂ)
    (yr : Fin (chainInternalCount legs r) → Fin q)
    (t : Fin ((legs r).length - 1)) :
    physicalTriangle H
        (chainLocalCornerColour I legs x r yr t 0)
        (chainLocalCornerColour I legs x r yr t 1)
        (chainLocalCornerColour I legs x r yr t 2) =
      chainRow (physicalTriangle H) ((legs r).length - 1)
        (chainFiniteOuter I legs x r hpos)
        (chainFiniteInner legs r hpos yr) t := by
  by_cases hnext : t.val + 1 < (legs r).length - 1
  · simp [chainLocalCornerColour, chainRow, hnext,
      chainFiniteOuter_castSucc, chainFiniteInner_apply]
  · have hv : t.val + 1 = (legs r).length - 1 := by omega
    simp [chainLocalCornerColour, chainRow,
      chainFiniteOuter_castSucc, chainFiniteInner_apply,
      chainFiniteOuter_last, hv]

/-- The local unary factor is the finite chain unary. -/
theorem chainLocalUnary_eq_finiteUnary
    (hpos : 0 < (legs r).length)
    (u : Fin q → ℂ)
    (yr : Fin (chainInternalCount legs r) → Fin q) :
    u (chainLocalUnaryColour I legs x r yr) =
      finiteChainUnary u ((legs r).length - 1)
        (chainFiniteOuter I legs x r hpos)
        (chainFiniteInner legs r hpos yr) := by
  by_cases hsingle : (legs r).length = 1
  · have hzero : (legs r).length - 1 = 0 := by omega
    simp [chainLocalUnaryColour, finiteChainUnary,
      hsingle, chainFiniteOuter]
  · have hnzero : (legs r).length - 1 ≠ 0 := by omega
    simp [chainLocalUnaryColour, finiteChainUnary,
      hsingle, hnzero, chainFiniteInner_apply]

/-- The local chain weight is the finite chain weight. -/
theorem chainLocalWeight_eq_finiteChainWeight
    (hpos : 0 < (legs r).length)
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : R → Fin q → ℂ)
    (yr : Fin (chainInternalCount legs r) → Fin q) :
    chainLocalWeight I legs H G g x r yr =
      finiteChainWeight (physicalTriangle H)
        (transformedUnary G (g r)) ((legs r).length - 1)
        (chainFiniteOuter I legs x r hpos)
        (chainFiniteInner legs r hpos yr) := by
  unfold chainLocalWeight finiteChainWeight
  have hprod :
      (∏ t : Fin ((legs r).length - 1),
        physicalTriangle H
          (chainLocalCornerColour I legs x r yr t 0)
          (chainLocalCornerColour I legs x r yr t 1)
          (chainLocalCornerColour I legs x r yr t 2)) =
        ∏ t : Fin ((legs r).length - 1),
          chainRow (physicalTriangle H) ((legs r).length - 1)
            (chainFiniteOuter I legs x r hpos)
            (chainFiniteInner legs r hpos yr) t := by
    apply Finset.prod_congr rfl
    intro t _
    exact chainLocalTriangle_eq_chainRow I legs x r hpos H yr t
  rw [hprod, chainLocalUnary_eq_finiteUnary I legs x r hpos
    (transformedUnary G (g r)) yr]
  ring

/-- The local chain sum is the finite chain sum. -/
theorem chainLocalSum_eq_finiteChainSum
    (hpos : 0 < (legs r).length)
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : R → Fin q → ℂ) :
    (∑ yr : Fin (chainInternalCount legs r) → Fin q,
      chainLocalWeight I legs H G g x r yr) =
      finiteChainSum (physicalTriangle H)
        (transformedUnary G (g r)) ((legs r).length - 1)
        (chainFiniteOuter I legs x r hpos) := by
  classical
  have hcount : chainInternalCount legs r =
      (legs r).length - 1 := by
    simp [chainInternalCount, Nat.ne_of_gt hpos]
  let e : (Fin (chainInternalCount legs r) → Fin q) ≃
      (Fin ((legs r).length - 1) → Fin q) :=
    Equiv.arrowCongr (Fin.castOrderIso hcount).toEquiv
      (Equiv.refl (Fin q))
  unfold finiteChainSum
  apply Fintype.sum_equiv e
  intro yr
  rw [chainLocalWeight_eq_finiteChainWeight I legs x r hpos H G g yr]
  have he : e yr = chainFiniteInner legs r hpos yr := by
    funext t
    rfl
  rw [he]

/-- The finite outer colours list the left colours of the legs. -/
theorem chainFiniteOuter_toList
    (hpos : 0 < (legs r).length) :
    List.ofFn (chainFiniteOuter I legs x r hpos) =
      (legs r).map (fun e => x (I.left e)) := by
  have hlen : ((legs r).length - 1) + 1 =
      (legs r).length := by omega
  calc
    List.ofFn (chainFiniteOuter I legs x r hpos) =
        List.ofFn (fun i : Fin (legs r).length =>
          chainFiniteOuter I legs x r hpos
            (Fin.cast hlen.symm i)) :=
      List.ofFn_congr hlen _
    _ = List.ofFn (fun i : Fin (legs r).length =>
          x (I.left ((legs r).get i))) := by
      rfl
    _ = _ := by
      simpa using List.ofFn_getElem_eq_map
        (legs r) (fun e => x (I.left e))

/-- The actual local graph sum is the physical chain at every arity,
including zero legs and repeated left neighbours. -/
theorem chainLocalSum_eq_physicalChain
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hsymm : ∀ a b, H a b = H b a)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ c : Fin q, (∑ y : Fin q, G y c) = 1)
    (htriangle : TriangleLaw H G)
    (g : R → Fin q → ℂ) :
    (∑ yr : Fin (chainInternalCount legs r) → Fin q,
      chainLocalWeight I legs H G g x r yr) =
      physicalChain H G (g r)
        ((legs r).map (fun e => x (I.left e))) := by
  classical
  by_cases hnil : legs r = []
  · exact chainLocalValue_nil I legs H G g x r hnil
  · have hpos : 0 < (legs r).length :=
      List.length_pos_of_ne_nil hnil
    rw [chainLocalSum_eq_finiteChainSum I legs x r hpos H G g]
    rw [finiteChainSum_physicalChain H G hsymm
      hunitary hcolumns htriangle]
    rw [chainFiniteOuter_toList I legs x r hpos]

end SymPlGH.ProjectingSpider
