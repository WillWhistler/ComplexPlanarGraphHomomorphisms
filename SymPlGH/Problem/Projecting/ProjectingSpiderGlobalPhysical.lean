module

public import SymPlGH.Problem.Projecting.ProjectingSpiderGlobal
public import SymPlGH.Problem.Projecting.ProjectingSpiderUnitary

/-!
# The finite bipartite value and physical triangle-chain value

This is the sum calculation before constructing a
plane drawing. Each right vertex is replaced algebraically by its
physical triangle chain. The displayed identity keeps both scalar
factors on their respective sides, so no nonzero hypothesis is needed.
The list order used here is a finite enumeration; the geometric
compiler must use the cyclic order at each vertex.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators Classical

noncomputable section

variable {q : ℕ} {L R E : Type}
  [Fintype L] [Fintype R] [Fintype E]
variable (I : Incidence L R E)

/-- The colours at the left ends of the edges in the fibre of a right vertex. -/
def Incidence.outputColours
    (x : L → Fin q) (r : R) : List (Fin q) :=
  (I.rightFibre r).toList.map (fun e => x (I.left e))

/-- The physical chain at one right vertex, including the isolated
and degree-one cases. -/
def Incidence.physicalAt
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : R → Fin q → ℂ)
    (x : L → Fin q) (r : R) : ℂ :=
  physicalChain H G (g r) (I.outputColours x r)

/-- Sum over left-vertex colours after all right vertices have been
replaced by physical chains. -/
def Incidence.physicalValue
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (φ : L → Fin q → ℂ)
    (g : R → Fin q → ℂ) : ℂ :=
  ∑ x : L → Fin q,
    (∏ v : L, φ v (x v)) *
      (∏ r : R, I.physicalAt H G g x r)

/-- The product of the physical triangle scalars at all right vertices. -/
def Incidence.triangleFactor (q : ℕ) : ℂ :=
  ∏ r : R, (q : ℂ) ^ ((I.rightFibre r).card - 1)

/-- Degrees of the right vertices, including isolated vertices. -/
def Incidence.rightDegrees : List ℕ :=
  (Finset.univ : Finset R).toList.map
    (fun r => (I.rightFibre r).card)

omit [Fintype L] in
/-- The triangle factor is `q` to the triangle count of the right degrees. -/
theorem Incidence.triangleFactor_eq_pow_count (q : ℕ) :
    I.triangleFactor q =
      (q : ℂ) ^ triangleCount I.rightDegrees := by
  calc
    I.triangleFactor q =
        (I.rightDegrees.map
          (fun degree => (q : ℂ) ^ (degree - 1))).prod := by
      unfold Incidence.triangleFactor Incidence.rightDegrees
      simp only [List.map_map]
      exact (Finset.prod_map_toList (Finset.univ : Finset R)
        (fun r => (q : ℂ) ^ ((I.rightFibre r).card - 1))).symm
    _ = _ := product_triangleScales (q : ℂ) I.rightDegrees

omit [Fintype L] [Fintype R] in
/-- Under the triangle law for a regular unitary `G`, the physical value at a right vertex is
    `q^(degree - 1)` times the spider at that vertex. -/
theorem Incidence.physicalAt_eq_pow_spiderAt
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ c : Fin q,
      (∑ y : Fin q, G y c) = 1)
    (htriangle : TriangleLaw H G)
    (g : R → Fin q → ℂ)
    (x : L → Fin q) (r : R) :
    I.physicalAt H G g x r =
      (q : ℂ) ^ ((I.rightFibre r).card - 1) *
        I.spiderAt (BasisPair.ofRegularUnitary G hunitary hcolumns)
          g x r := by
  unfold Incidence.physicalAt Incidence.outputColours
  rw [physicalChain_eq_pow_spider H G hunitary hcolumns
    htriangle (g r)]
  rw [I.spiderAt_eq_spider]
  simp only [List.length_map, Finset.length_toList]

end
end SymPlGH.ProjectingSpider
