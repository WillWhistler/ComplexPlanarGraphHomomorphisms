module

public import SymPlGH.Core.AffinePolynomialBimap
public import SymPlGH.Problem.Paid.PaidPositiveGridClosure
public import SymPlGH.Problem.Tied.TiedIsingLogParameters
public import PlanarHom.PlaneDrawingEdgeless
public import PlanarHom.PlanarFaces

/-!
# The affine closure of actual ordered grid graphs

The edgeless graph gives the entrywise identity. Literal parallel
and series gluing preserve the graph language before taking
polynomial closure. Scalar normalization can use the full complex
field in the closure, because exact rational multiples are already
dense on each projective line.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom PlanarHom.TwoTerminal SymPlGH MvPolynomial
open scoped Classical BigOperators Matrix

variable {I : Type} [Fintype I] {n : ℕ} (F : ExactFieldPresentation)
    (Y : Fin n → Matrix I I F.K)

/-- The complex coordinates of the actual grid tables. -/
abbrev embeddedGridActualCoordinates : Set (I × I → ℂ) :=
  (fun x : I × I → F.K => fun i => F.complexEmbedding (x i)) '' gridActualBinaryCoordinates Y

/-- The constant one lies in the grid actual coordinates. -/
theorem constOne_mem_embeddedGridActualCoordinates :
    (1 : I × I → ℂ) ∈ embeddedGridActualCoordinates F Y := by
  let G : TwoTerminal Empty Empty := ⟨Empty.elim,Empty.elim⟩
  let D : MultiGraph.PlaneDrawing G := G.edgelessDrawing
  have plane : PlanarEdgeGadget G := by
    refine ⟨D,D.outerCofacial_of_upperHalfPlane ?_ _ _ rfl rfl⟩
    intro p member
    rcases member with ⟨v,rfl⟩ | edges
    · exact le_rfl
    · simp only [Set.mem_iUnion] at edges
      obtain ⟨e,_⟩ := edges
      exact e.elim
  let Z : Matrix I I F.K := fun _ _ => 1
  have actual : PlanarBinaryGraphValue (Set.range Y) Z := by
    refine ⟨Empty,Empty,inferInstance,inferInstance,G,plane,Empty.elim,fun e => e.elim,1,?_⟩
    ext i j
    let _ : Unique (Empty → I) := ⟨⟨Empty.elim⟩,fun f => funext (fun e => e.elim)⟩
    simp [Z,coloredSignature]
  refine ⟨fun p => Z p.1 p.2,⟨⟨Z,actual⟩,rfl⟩,?_⟩
  funext p
  exact map_one _

/-- The actual grid coordinates are closed under entrywise products. -/
theorem mul_mem_embeddedGridActualCoordinates {A B : I × I → ℂ}
    (hA : A ∈ embeddedGridActualCoordinates F Y) (hB : B ∈ embeddedGridActualCoordinates F Y) :
    A * B ∈ embeddedGridActualCoordinates F Y := by
  obtain ⟨_,⟨P,rfl⟩,rfl⟩ := hA
  obtain ⟨_,⟨Q,rfl⟩,rfl⟩ := hB
  let Z : Matrix I I F.K := fun i j => P.val i j * Q.val i j
  refine ⟨fun p => Z p.1 p.2,⟨⟨Z,P.property.hadamard Q.property⟩,rfl⟩,?_⟩
  funext p
  exact map_mul _ _ _

/-- The actual grid coordinates are closed under series composition. -/
theorem series_mem_embeddedGridActualCoordinates {A B : I × I → ℂ}
    (hA : A ∈ embeddedGridActualCoordinates F Y) (hB : B ∈ embeddedGridActualCoordinates F Y) :
    gridTableSeries A B ∈ embeddedGridActualCoordinates F Y := by
  obtain ⟨_,⟨P,rfl⟩,rfl⟩ := hA
  obtain ⟨_,⟨Q,rfl⟩,rfl⟩ := hB
  let Z := P.val * Q.val
  refine ⟨fun p => Z p.1 p.2,⟨⟨Z,P.property.mul Q.property⟩,rfl⟩,?_⟩
  funext p
  simp only [Z,Matrix.mul_apply,map_sum,map_mul,gridTableSeries]

/-- The grid actual closure is closed under products. -/
theorem mul_mem_gridActualClosure {A B : I × I → ℂ}
    (hA : A ∈ polynomialClosure (embeddedGridActualCoordinates F Y))
    (hB : B ∈ polynomialClosure (embeddedGridActualCoordinates F Y)) :
    A * B ∈ polynomialClosure (embeddedGridActualCoordinates F Y) := by
  apply polynomialClosure_binop_mem (· * ·) ?_ ?_
    (fun _ hX _ hY => mul_mem_embeddedGridActualCoordinates F Y hX hY) hA hB
  · intro W
    refine ⟨fun p => X p * C (W p), fun V => ?_⟩
    funext p
    simp only [polynomialTupleMap,Pi.mul_apply,map_mul,eval_X,eval_C]
  · intro V
    refine ⟨fun p => C (V p) * X p, fun W => ?_⟩
    funext p
    simp only [polynomialTupleMap,Pi.mul_apply,map_mul,eval_X,eval_C]

/-- The grid actual closure is closed under series composition. -/
theorem series_mem_gridActualClosure {A B : I × I → ℂ}
    (hA : A ∈ polynomialClosure (embeddedGridActualCoordinates F Y))
    (hB : B ∈ polynomialClosure (embeddedGridActualCoordinates F Y)) :
    gridTableSeries A B ∈ polynomialClosure (embeddedGridActualCoordinates F Y) := by
  apply polynomialClosure_binop_mem gridTableSeries ?_ ?_
    (fun _ hX _ hY => series_mem_embeddedGridActualCoordinates F Y hX hY) hA hB
  · intro W
    refine ⟨fun p => ∑ z : I, X (p.1,z) * C (W (z,p.2)), fun V => ?_⟩
    funext p
    simp only [gridTableSeries,polynomialTupleMap,map_sum,map_mul,eval_X,eval_C]
  · intro V
    refine ⟨fun p => ∑ z : I, C (V (p.1,z)) * X (z,p.2), fun W => ?_⟩
    funext p
    simp only [gridTableSeries,polynomialTupleMap,map_sum,map_mul,eval_X,eval_C]

private theorem scaled_mem_gridActualClosure_of_actual {A : I × I → ℂ}
    (hA : A ∈ embeddedGridActualCoordinates F Y) (c : ℂ) :
    (fun i => c * A i) ∈ polynomialClosure (embeddedGridActualCoordinates F Y) := by
  intro p vanishes
  let along : MvPolynomial (I × I) ℂ →+* Polynomial ℂ :=
    eval₂Hom Polynomial.C (fun i => Polynomial.X * Polynomial.C (A i))
  have evaluate (x : ℂ) : (along p).eval x = eval (fun i => x * A i) p := by
    change Polynomial.evalRingHom x (eval₂Hom Polynomial.C (fun i => Polynomial.X * Polynomial.C (A i)) p) = _
    rw [map_eval₂Hom]
    have coefficients : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℂ :=
      RingHom.ext (fun _ => Polynomial.eval_C)
    have linearVariable (i : I × I) :
        Polynomial.evalRingHom x (Polynomial.X * Polynomial.C (A i)) = x * A i := by
      change Polynomial.eval x (Polynomial.X * Polynomial.C (A i)) = x * A i
      rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    rw [coefficients]
    simp only [linearVariable]
    rfl
  have samples (k : ℕ) : (fun i => ((k+1 : ℕ) : ℂ) * A i) ∈ embeddedGridActualCoordinates F Y := by
    obtain ⟨_,⟨A',rfl⟩,rfl⟩ := hA
    let _ : CharZero F.K := F.charZero
    let u : F.Kˣ := Units.mk0 ((k+1 : ℕ) : F.K) (Nat.cast_ne_zero.mpr k.succ_ne_zero)
    let B : Matrix I I F.K := (u : F.K) • A'.val
    have actual : PlanarBinaryGraphValue (Set.range Y) B := by
      obtain ⟨V,E,hV,hE,G,hG,W,placed,a,read⟩ := A'.property
      refine ⟨V,E,hV,hE,G,hG,W,placed,u*a,?_⟩
      simp only [B,read,Units.val_mul,smul_smul]
    refine ⟨fun i => B i.1 i.2,⟨⟨B,actual⟩,rfl⟩,?_⟩
    funext i
    simp only [B,Matrix.smul_apply,smul_eq_mul,map_mul,u,Units.val_mk0,map_natCast]
  have infinite : { x : ℂ | (along p).eval x = (0 : Polynomial ℂ).eval x }.Infinite := by
    apply (Set.infinite_range_of_injective (f := fun k : ℕ => ((k+1 : ℕ) : ℂ)) ?_).mono
    · rintro x ⟨k,rfl⟩
      rw [Set.mem_ofPred_eq,evaluate,Polynomial.eval_zero]
      exact vanishes _ (samples k)
    · intro x y eq
      have equal := Nat.cast_injective eq
      omega
  have zero := Polynomial.eq_of_infinite_eval_eq _ _ infinite
  rw [← evaluate,zero,Polynomial.eval_zero]

/-- The grid actual closure is closed under scaling. -/
theorem scaled_mem_gridActualClosure {A : I × I → ℂ}
    (hA : A ∈ polynomialClosure (embeddedGridActualCoordinates F Y)) (c : ℂ) :
    (fun i => c * A i) ∈ polynomialClosure (embeddedGridActualCoordinates F Y) := by
  let P (i : I × I) : MvPolynomial (I × I) ℂ := C c * X i
  have read (W : I × I → ℂ) : polynomialTupleMap P W = fun i => c * W i := by
    funext i
    simp only [polynomialTupleMap,P,map_mul,eval_C,eval_X]
  rw [← read A,← polynomialClosure_idempotent (embeddedGridActualCoordinates F Y)]
  apply polynomialClosure_mono _ (polynomialTupleMap_closure_image P _ ⟨A,hA,rfl⟩)
  rintro _ ⟨W,hW,rfl⟩
  rw [read]
  exact scaled_mem_gridActualClosure_of_actual F Y hW c

end SymPlGH.TwoSorted
