module

public import SymPlGH.Problem.Projecting.ProjectingSpiderChainResources

/-!
# Spider values are independent of the cyclic starting point

The algebraic spider calculation uses a canonical finite enumeration
of each right fibre. The physical plane construction uses the order
seen around the right vertex. These calculations agree for every
ordered enumeration of the same edge occurrences.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators Classical

noncomputable section

variable {q : ℕ} {L R E : Type}
  [Fintype E]
variable {I : Incidence L R E}

/-- The colours at the ordered edge occurrences of one right vertex. -/
def ChainLegOrder.outputColours (order : ChainLegOrder I)
    (x : L → Fin q) (r : R) : List (Fin q) :=
  (order.legs r).map (fun e => x (I.left e))

/-- The ordered physical chain, including its nullary case. -/
def ChainLegOrder.physicalAt (order : ChainLegOrder I)
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : R → Fin q → ℂ) (x : L → Fin q) (r : R) : ℂ :=
  physicalChain H G (g r) (order.outputColours x r)

/-- Every admissible leg list is a permutation of the canonical fibre list. -/
theorem ChainLegOrder.perm_rightFibre
    (order : ChainLegOrder I) (r : R) :
    List.Perm (order.legs r) (I.rightFibre r).toList := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq
    (order.nodup r) (Finset.nodup_toList _)
  simpa using order.toFinset_eq_rightFibre r

/-- The spider value is invariant under permuting the legs. -/
theorem BasisPair.spider_perm {K : Type} [CommSemiring K]
    (B : BasisPair K q) (g : Fin q → K)
    {a b : List (Fin q)} (h : a.Perm b) :
    B.spider g a = B.spider g b := by
  unfold BasisPair.spider
  apply Finset.sum_congr rfl
  intro c _
  rw [(h.map (fun colour => B.forward colour c)).prod_eq]

/-- The physical triangle chain depends only on the multiset of its
outer colours under the regular-unitary triangle law. -/
theorem physicalChain_perm
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ c : Fin q, (∑ y : Fin q, G y c) = 1)
    (htriangle : TriangleLaw H G)
    (g : Fin q → ℂ)
    {a b : List (Fin q)} (h : a.Perm b) :
    physicalChain H G g a = physicalChain H G g b := by
  rw [physicalChain_eq_pow_spider H G hunitary hcolumns htriangle g a,
    physicalChain_eq_pow_spider H G hunitary hcolumns htriangle g b,
    h.length_eq]
  congr 1
  exact BasisPair.spider_perm _ _ h

/-- Cyclic leg orders and the canonical enumeration give the same
local physical value, even for repeated left neighbours. -/
theorem ChainLegOrder.physicalAt_eq_canonical
    (order : ChainLegOrder I)
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ c : Fin q, (∑ y : Fin q, G y c) = 1)
    (htriangle : TriangleLaw H G)
    (g : R → Fin q → ℂ)
    (x : L → Fin q) (r : R) :
    order.physicalAt H G g x r = I.physicalAt H G g x r := by
  unfold ChainLegOrder.physicalAt ChainLegOrder.outputColours
    Incidence.physicalAt Incidence.outputColours
  exact physicalChain_perm H G hunitary hcolumns htriangle (g r)
    ((order.perm_rightFibre r).map (fun e => x (I.left e)))

variable [Fintype L] [Fintype R]

end
end SymPlGH.ProjectingSpider
