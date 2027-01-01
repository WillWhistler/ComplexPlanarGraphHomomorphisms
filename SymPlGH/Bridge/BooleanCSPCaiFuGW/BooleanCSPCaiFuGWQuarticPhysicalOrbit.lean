module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticPhysicalTransfers
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRealQuarticOrbitSelection

/-!
# Powers of a literal quartic transfer

Each transition consumes the current two right ports. The resulting
two-port tensor is symmetric, and its three distinct entries are the
specified matrix power applied to the right generator.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

open SymPlGH.Statement
open scoped Matrix

variable {K : Type} [Field K]

/-- Right two-port boundaries over the palette. -/
abbrev RightBoundary (a b : K) :=
  PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)

/-- A symmetric weighted transfer with a prescribed equality degree. -/
structure Transfer (a b : K) (degree : ℕ := 4) where
  weight : Matrix (Fin 2) (Fin 2) K
  boundary : TransferBoundary a b
  symmetric : ∀ i j : Fin 2, weight i j = weight j i
  value : ∀ x y u v : Fin 2, boundary.sourceValue ![x,y,v,u] =
    guoWilliamsGenerator a b x u * guoWilliamsGenerator a b y v * weight u v
  vertexEnded : boundary.gadget.shape.BoundaryVertexEnded
  circle_free : boundary.gadget.shape.circles = 0
  labels : ∀ {allowed : Bool × ℕ → Prop}, allowed (false, degree) → allowed (true, 0) →
    boundary.UsesLabels allowed

theorem BooleanCSPCaiFuGWQuarticPhysicalOrbit.generator_symm (a b : K) (i j : Fin 2) :
    guoWilliamsGenerator a b i j = guoWilliamsGenerator a b j i := by
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsGenerator]
open BooleanCSPCaiFuGWQuarticPhysicalOrbit

/-- The first quartic transfer. -/
def firstTransfer (a b : K) : Transfer a b where
  weight := doubledWeight a b
  boundary := m2FourGrouped a b
  symmetric i j := by simp only [doubledWeight, generator_symm a b i j]
  value x y u v := by
    rw [m2FourGrouped_value a b y x v u]
    simp only [guoWilliamsM2PortTensor, doubledWeight, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [generator_symm a b v u]
    ring
  vertexEnded := m2FourGrouped_boundaryVertexEnded a b
  circle_free := m2FourGrouped_circles a b
  labels := m2FourGrouped_usesLabels a b

/-- The fourth quartic transfer. -/
def fourthTransfer (P : Presentation 2) (a b : P.K) : Transfer a b where
  weight := m4Weight a b
  boundary := physicalM4 P a b
  symmetric := m4Weight_symmetric a b
  value := physicalM4_value P a b
  vertexEnded := physicalM4_boundaryVertexEnded P a b
  circle_free := physicalM4_circles P a b
  labels := physicalM4_usesLabels P a b

/-- The fifth quartic transfer. -/
def fifthTransfer (a b : K) : Transfer a b where
  weight := m5Weight a b
  boundary := physicalM5 a b
  symmetric := m5Weight_symmetric a b
  value := physicalM5_value a b
  vertexEnded := physicalM5_boundaryVertexEnded a b
  circle_free := physicalM5_circles a b
  labels := physicalM5_usesLabels a b

variable {a b : K} {degree : ℕ}

/-- The `3 × 3` matrix of a transfer. -/
def Transfer.matrix (operation : Transfer a b degree) : Matrix (Fin 3) (Fin 3) K :=
  weightedTransfer a b operation.weight

/-- A transfer acts on a binary boundary by contracting it with two generators and the transfer
    weight. -/
theorem Transfer.action_value (operation : Transfer a b degree)
    (source : RightBoundary a b) (x y : Fin 2) :
    (operation.boundary.applyLastPair source).sourceValue ![x,y] =
      ∑ u : Fin 2, ∑ v : Fin 2, source.sourceValue ![u,v] *
        (guoWilliamsGenerator a b x u * guoWilliamsGenerator a b y v * operation.weight u v) := by
  rw [PaletteFormalBoundary.sourceValue_applyLastPair]
  simp_rw [operation.value]

/-- A transfer preserves symmetric right boundaries. -/
theorem Transfer.action_symmetric (operation : Transfer a b degree)
    (source : RightBoundary a b)
    (symm : ∀ i j : Fin 2, source.sourceValue ![i,j] = source.sourceValue ![j,i])
    (x y : Fin 2) :
    (operation.boundary.applyLastPair source).sourceValue ![x,y] =
      (operation.boundary.applyLastPair source).sourceValue ![y,x] := by
  simp only [operation.action_value]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [symm v u, operation.symmetric v u]
  ring

/-- The coordinates of a transfer applied to a symmetric right boundary are the transfer matrix
    times the coordinates of the boundary. -/
theorem Transfer.action_coordinates (operation : Transfer a b degree)
    (source : RightBoundary a b)
    (symm : ∀ i j : Fin 2, source.sourceValue ![i,j] = source.sourceValue ![j,i]) :
    guoWilliamsBoundaryCoordinates (operation.boundary.applyLastPair source) =
      operation.matrix *ᵥ guoWilliamsBoundaryCoordinates source := by
  funext i
  fin_cases i <;>
    simp [guoWilliamsBoundaryCoordinates, operation.action_value, symm 1 0,
      operation.symmetric 1 0, Transfer.matrix, weightedTransfer, guoWilliamsGenerator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- The `n`-th iterate of a transfer applied to a boundary. -/
def Transfer.iterate (operation : Transfer a b degree) (source : RightBoundary a b) :
    ℕ → RightBoundary a b
  | 0 => source
  | n + 1 => operation.boundary.applyLastPair (operation.iterate source n)

/-- Iterating a transfer `n` times on its application to `source` is iterating it `n + 1` times on
    `source`. -/
theorem Transfer.iterate_step (operation : Transfer a b degree) (source : RightBoundary a b)
    (n : ℕ) :
    operation.iterate (operation.boundary.applyLastPair source) n = operation.iterate source (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate] at ih ⊢
    rw [ih]

/-- The `n`-th orbit boundary: the iterate applied to the generator boundary. -/
def Transfer.orbit (operation : Transfer a b degree) (n : ℕ) : RightBoundary a b :=
  operation.iterate (guoWilliamsF2GeneratorBoundary a b) n

/-- Every power of a quartic transfer applied to the starter is a symmetric two-port tensor. -/
theorem Transfer.orbit_symmetric (operation : Transfer a b degree) (n : ℕ) (x y : Fin 2) :
    (operation.orbit n).sourceValue ![x,y] = (operation.orbit n).sourceValue ![y,x] := by
  induction n generalizing x y with
  | zero =>
    simp only [orbit, iterate, guoWilliamsF2GeneratorBoundary_sourceValue]
    exact generator_symm a b x y
  | succ n ih => exact operation.action_symmetric (operation.orbit n) ih x y

/-- The orbit coordinates of the `n`-th power are the `n`-th matrix power applied to the starter
    coordinates. -/
theorem Transfer.orbit_coordinates (operation : Transfer a b degree) (n : ℕ) :
    guoWilliamsBoundaryCoordinates (operation.orbit n) = operation.matrix ^ n *ᵥ starter a b := by
  induction n with
  | zero => simp [orbit, iterate, starter, guoWilliamsBoundaryCoordinates,
      guoWilliamsF2GeneratorBoundary_sourceValue, guoWilliamsGenerator]
  | succ n ih =>
    change guoWilliamsBoundaryCoordinates (operation.boundary.applyLastPair (operation.orbit n)) = _
    rw [operation.action_coordinates _ (operation.orbit_symmetric n), ih,
      Matrix.mulVec_mulVec, pow_succ']

/-- Every orbit boundary of a transfer has no closed circles. -/
theorem Transfer.orbit_circles (operation : Transfer a b degree) (n : ℕ) :
    (operation.orbit n).gadget.shape.circles = 0 := by
  induction n with
  | zero =>
    exact PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  | succ n ih =>
    change (operation.boundary.applyLastPair (operation.orbit n)).gadget.shape.circles = 0
    rw [PaletteFormalBoundary.applyLastPair_circles _ _ operation.vertexEnded, ih, operation.circle_free]

/-- Every power of a quartic transfer uses only the copy and generator labels. -/
theorem Transfer.orbit_labels (operation : Transfer a b degree)
    {allowed : Bool × ℕ → Prop} (copy : allowed (false, degree)) (gen : allowed (true, 0)) (n : ℕ) :
    (operation.orbit n).UsesLabels allowed := by
  induction n with
  | zero => exact guoWilliamsF2GeneratorBoundary_usesLabels a b gen
  | succ n ih => exact PaletteFormalBoundary.usesLabels_applyLastPair (operation.labels copy gen) ih

/-- Iterating a transfer `n` times on a source adds at most `n` times the item count of the
    transfer boundary to the item count of the source. -/
theorem Transfer.iterate_itemCount_le (operation : Transfer a b degree)
    (source : RightBoundary a b) (n : ℕ) :
    (operation.iterate source n).gadget.itemCount ≤
      source.gadget.itemCount + n * operation.boundary.gadget.itemCount := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    calc
      _ ≤ (operation.iterate source n).gadget.itemCount + operation.boundary.gadget.itemCount :=
        PaletteFormalBoundary.applyLastPair_itemCount_le _ _
      _ ≤ _ := by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.add_le_add_right ih _

/-- Under the nondegeneracy and reality conditions on `a` and `b`, some physical quartic transfer
    satisfies the orbit conditions at the starter. -/
theorem some_physical_real_orbit (P : Presentation 2) (embed : P.K →+* ℂ) (a b : P.K)
    (nonzero : a * b ≠ 0) (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 4 ≠ b ^ 4)
    (negativeException : ¬ (a * b = -1 ∧ a ^ 4 + b ^ 4 = 0))
    (realProduct : (embed (a * b)).im = 0)
    (realSum : (embed (a ^ 4 + b ^ 4)).im = 0) :
    ∃ operation : Transfer a b, OrbitConditions operation.matrix (starter a b) := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rcases some_real_orbit embed a b nonzero nonRankOne differentPowers negativeException realProduct realSum with
    first | fourth | fifth
  · exact ⟨firstTransfer a b, first⟩
  · exact ⟨fourthTransfer P a b, fourth⟩
  · exact ⟨fifthTransfer a b, fifth⟩

end SymPlGH.Bridge.KowalczykQuartic
