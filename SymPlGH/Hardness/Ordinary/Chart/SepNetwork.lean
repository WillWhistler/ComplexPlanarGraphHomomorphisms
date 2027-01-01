module

public import SymPlGH.Problem.Ordered.OrderedTernaryZeroPin
public import SymPlGH.Problem.Ordered.OrderedBoundaryOperations
public import SymPlGH.Problem.Ordered.OrderedBoundaryBarePort
public import SymPlGH.Problem.Ordered.OrderedPortGram
public import SymPlGH.Problem.Mixed.MixedCofacialFrame
public import SymPlGH.Problem.Mixed.MixedFrameFieldMap
public import SymPlGH.Problem.Tied.TiedBinaryKernel
public import SymPlGH.Problem.TernaryTesterSeamGeometry
public import SymPlGH.Problem.ExposedTernaryAdjacentDressing
public import SymPlGH.Problem.TernaryPlacedPhases
public import SymPlGH.Problem.ReflectedTernarySeam
public import SymPlGH.Problem.Ordered.OrderedPortWalshPairing
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import SymPlGH.Problem.Tied.TiedPortWalshAction
public import SymPlGH.Core.LaurentNonvanishing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Fintype
public import SymPlGH.Problem.Four.FourPortTernarySew
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import SymPlGH.Problem.Tied.TiedFrameDiagonalTest
public import SymPlGH.Problem.Placed.PlacedTernaryPinParity
public import SymPlGH.Problem.Mixed.MixedCofacialComposition
public import SymPlGH.Problem.TernaryParityPhaseRatios
public import SymPlGH.Problem.CommonPresentationField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SymPlGH.Problem.Mixed.MixedBinaryFrameInsertion
public import SymPlGH.Problem.Actual.ActualBinaryLabelInsertion
public import SymPlGH.Hardness.Ordinary.GradedLibrary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The plane word gadget of the separation step

See Section 35. The separation of the
middle blocks is read off one plane two-terminal gadget with terminals
`α, α'` and inner vertices `β, μ, λa, λb, λc`, with edges

* `α–β`, `α'–β` (the two arms at the cycle vertex `β`),
* `α–λa`, `λa–λb`, `λb–λc`, `λc–α'` (the last wire),
* `β–μ` (the middle cycle, a double edge merged into one label),
* `β–λa`, `β–λb`, `μ–λb`, `μ–λc` (the four rungs of the word `V P V^* P`).

Its faces are `α λa β`, `β λa λb`, `β λb μ`, `μ λb λc`, `β μ λc α'` and the
outer face `α β α' λc λb λa`. The gadget is built from ordered boundary
tensors: inserting a bare mark, adding an edge between two consecutive
marks, summing the first mark and rotating the marks; every edge is added
between marks that are consecutive at that moment (`wordGadget_mem`).
Arbitrary actual binaries may stand on the edges
(`PlanarBinaryGraphValue.of_actualLabels`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal PlanarHom.Fisher SymPlGH
open scoped Classical Matrix BigOperators

section Primitives

variable {C K : Type} [Fintype C] [Field K] (tables : Set (Matrix C C K))

local notation "OBV" => orderedBoundaryGraphValues tables

private theorem boundaryGraphValue_hideFirst {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin (n+2) ⊕ V) E) (A : E → Matrix C C K)
    (pins : Fin (n+1) → C) :
    boundaryGraphValue (hideFirstPortGraph G) A (fun _ => 1) pins =
      ∑ root : C, boundaryGraphValue G A (fun _ => 1) (Fin.cons root pins) := by
  let _ : DecidableEq Unit := Classical.decEq _
  have read (root : Unit → C) (colour : V → C) (v : Fin (n+2) ⊕ V) :
      Sum.elim pins (Sum.elim root colour) (hideFirstPortIndex v) =
        Sum.elim (Fin.cons (root ()) pins) colour v := by
    rcases v with i | v
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl
  simp only [boundaryGraphValue,Finset.prod_const_one,one_mul,sum_colorings_sum]
  apply Fintype.sum_equiv (Equiv.funUnique Unit C)
  intro root
  refine Finset.sum_congr (by ext colour; simp) (fun colour _ => ?_)
  simp only [hideFirstPortGraph,MultiGraph.reindex,Equiv.refl_symm,Equiv.refl_apply,read]
  rfl

/-- Summing the first mark makes it an inner vertex. -/
theorem obv_sum0 {n : ℕ} {f : (Fin (n+2) → C) → K} (h : f ∈ OBV (n+2)) :
    (fun pins => ∑ root : C, f (Fin.cons root pins)) ∈ OBV (n+1) := by
  rcases h with ⟨V,E,_,_,G,⟨D⟩,A,hA,rfl⟩
  exact ⟨Unit ⊕ V,E,inferInstance,inferInstance,hideFirstPortGraph G,⟨D.hideFirstPort⟩,A,hA,
    funext fun pins => (boundaryGraphValue_hideFirst G A pins).symm⟩

/-- Every table read as a binary is an ordered boundary value. -/
theorem obv_edge (A : Matrix C C K) (hA : A ∈ tables) :
    (fun p : Fin 2 → C => A (p 0) (p 1)) ∈ OBV 2 :=
  boundaryEdgeTensor_actual tables A hA

/-- Multiplying an ordered boundary value by a table between adjacent ports keeps it an ordered
    boundary value. -/
theorem obv_adj {n : ℕ} {f : (Fin n → C) → K} (h : f ∈ OBV n) (i : Fin (n-1))
    (A : Matrix C C K) (hA : A ∈ tables) :
    (fun p => f p * A (p (pathSource i)) (p (pathTarget i))) ∈ OBV n :=
  orderedBoundaryTensor_mul_adjacent_actual tables f h i A hA

/-- Adding a free port to an ordered boundary value keeps it one. -/
theorem obv_bare {n : ℕ} {f : (Fin (n+1) → C) → K} (h : f ∈ OBV (n+1)) :
    (fun p => f (p ∘ Fin.succ)) ∈ OBV (n+2) :=
  prependBarePort_actual tables f h

/-- Rotating an ordered boundary value keeps it one. -/
theorem obv_rot {n : ℕ} {f : (Fin (n+2) → C) → K} (h : f ∈ OBV (n+2)) :
    (fun p => f (p ∘ finRotate (n+2))) ∈ OBV (n+2) :=
  rotateBoundaryTensor_actual tables h

/-- An ordered two-mark tensor is a two-terminal plane gadget value. -/
theorem obv_two {f : (Fin 2 → C) → K} (h : f ∈ OBV 2) :
    PlanarBinaryGraphValue tables (Matrix.of fun x y => f ![x, y]) := by
  obtain ⟨V,E,_,_,T,⟨R⟩,weights,allowed,read⟩ := h
  let labels : Fin 2 ⊕ V ≃ Bool ⊕ V := finTwoEquiv.sumCongr (Equiv.refl V)
  let H := T.reindex labels (Equiv.refl E)
  let compare := T.reindexEquiv labels (Equiv.refl E)
  have upper (p : Plane) (member : p ∈ R.drawing.support) : 0 ≤ p.2 := by
    rcases member with (⟨v,rfl⟩ | onEdge)
    · rcases v with i | v
      · exact (R.boundaryAxis i).ge
      · exact (R.privateVertices v).le
    · simp only [Set.mem_iUnion,Set.mem_range] at onEdge
      obtain ⟨e,t,rfl⟩ := onEdge
      rcases eq_or_ne t 0 with rfl | h0
      · rw [R.drawing.curve_zero]
        rcases T.src e with i | v
        · exact (R.boundaryAxis i).ge
        · exact (R.privateVertices v).le
      rcases eq_or_ne t 1 with rfl | h1
      · rw [R.drawing.curve_one]
        rcases T.dst e with i | v
        · exact (R.boundaryAxis i).ge
        · exact (R.privateVertices v).le
      · exact (R.privateCurves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1)).le
  have outside := R.drawing.outerCofacial_of_upperHalfPlane upper (.inl 0) (.inl 1)
    (R.boundaryAxis 0) (R.boundaryAxis 1)
  have plane : PlanarEdgeGadget H :=
    ⟨R.drawing.transport compare,(R.drawing.outerCofacial_transport_iff compare (.inl 0) (.inl 1)).mpr outside⟩
  refine ⟨V,E,inferInstance,inferInstance,H,plane,weights,allowed,1,?_⟩
  ext x y
  rw [Matrix.of_apply,read,Units.val_one,one_smul]
  unfold boundaryGraphValue coloredSignature
  apply Finset.sum_congr rfl
  intro colour _
  have pins (v : Fin 2 ⊕ V) :
      extend x y colour (labels v) = Sum.elim (![x,y] : Fin 2 → C) colour v := by
    rcases v with i | v
    · fin_cases i <;> rfl
    · rfl
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro e _
  change weights e (Sum.elim ![x,y] colour (T.src e)) (Sum.elim ![x,y] colour (T.dst e)) =
    weights e (extend x y colour (labels (T.src e))) (extend x y colour (labels (T.dst e)))
  rw [pins,pins]

/-! ### Curried states with two to five marks -/

/-- A tensor at two marks, curried. -/
def T2 (F : C → C → K) : (Fin 2 → C) → K := fun p => F (p 0) (p 1)
/-- A tensor at three marks, curried. -/
def T3 (F : C → C → C → K) : (Fin 3 → C) → K := fun p => F (p 0) (p 1) (p 2)
/-- A tensor at four marks, curried. -/
def T4 (F : C → C → C → C → K) : (Fin 4 → C) → K := fun p => F (p 0) (p 1) (p 2) (p 3)
/-- A tensor at five marks, curried. -/
def T5 (F : C → C → C → C → C → K) : (Fin 5 → C) → K := fun p => F (p 0) (p 1) (p 2) (p 3) (p 4)

variable {tables}

/-- Every table is an ordered boundary value of arity two. -/
theorem t2_edge (A : Matrix C C K) (hA : A ∈ tables) : T2 (fun a b => A a b) ∈ OBV 2 :=
  obv_edge tables A hA

/-- Adding a free port to a binary boundary value gives a ternary one. -/
theorem t3_bare {F : C → C → K} (h : T2 F ∈ OBV 2) : T3 (fun _ a b => F a b) ∈ OBV 3 := by
  have := obv_bare tables h; convert this using 1; funext p; rfl
/-- Adding a free port to a ternary boundary value gives a quaternary one. -/
theorem t4_bare {F : C → C → C → K} (h : T3 F ∈ OBV 3) : T4 (fun _ a b c => F a b c) ∈ OBV 4 := by
  have := obv_bare tables h; convert this using 1; funext p; rfl
/-- Adding a free port to a quaternary boundary value gives a quinary one. -/
theorem t5_bare {F : C → C → C → C → K} (h : T4 F ∈ OBV 4) :
    T5 (fun _ a b c d => F a b c d) ∈ OBV 5 := by
  have := obv_bare tables h; convert this using 1; funext p; rfl

/-- Rotating a ternary boundary value keeps it one. -/
theorem t3_rot {F : C → C → C → K} (h : T3 F ∈ OBV 3) : T3 (fun a b c => F b c a) ∈ OBV 3 := by
  have := obv_rot tables h; convert this using 1; funext p; rfl
/-- Rotating a quaternary boundary value keeps it one. -/
theorem t4_rot {F : C → C → C → C → K} (h : T4 F ∈ OBV 4) :
    T4 (fun a b c d => F b c d a) ∈ OBV 4 := by
  have := obv_rot tables h; convert this using 1; funext p; rfl
/-- Rotating a quinary boundary value keeps it one. -/
theorem t5_rot {F : C → C → C → C → C → K} (h : T5 F ∈ OBV 5) :
    T5 (fun a b c d e => F b c d e a) ∈ OBV 5 := by
  have := obv_rot tables h; convert this using 1; funext p; rfl

/-- Summing out the first port of a ternary boundary value gives a binary one. -/
theorem t3_sum {F : C → C → C → K} (h : T3 F ∈ OBV 3) : T2 (fun a b => ∑ c, F c a b) ∈ OBV 2 := by
  have := obv_sum0 tables h; convert this using 1; funext p; rfl
/-- Summing out the first port of a quaternary boundary value gives a ternary one. -/
theorem t4_sum {F : C → C → C → C → K} (h : T4 F ∈ OBV 4) :
    T3 (fun a b c => ∑ d, F d a b c) ∈ OBV 3 := by
  have := obv_sum0 tables h; convert this using 1; funext p; rfl
/-- Summing out the first port of a quinary boundary value gives a quaternary one. -/
theorem t5_sum {F : C → C → C → C → C → K} (h : T5 F ∈ OBV 5) :
    T4 (fun a b c d => ∑ x, F x a b c d) ∈ OBV 4 := by
  have := obv_sum0 tables h; convert this using 1; funext p; rfl

/-- Multiplying a ternary boundary value by a table on its first two ports keeps it one. -/
theorem t3_adj0 {F : C → C → C → K} (h : T3 F ∈ OBV 3) (A : Matrix C C K) (hA : A ∈ tables) :
    T3 (fun a b c => F a b c * A a b) ∈ OBV 3 := by
  have := obv_adj tables h (0 : Fin (3-1)) A hA; convert this using 1; funext p; rfl
/-- Multiplying a ternary boundary value by a table on its last two ports keeps it one. -/
theorem t3_adj1 {F : C → C → C → K} (h : T3 F ∈ OBV 3) (A : Matrix C C K) (hA : A ∈ tables) :
    T3 (fun a b c => F a b c * A b c) ∈ OBV 3 := by
  have := obv_adj tables h (1 : Fin (3-1)) A hA; convert this using 1; funext p; rfl
/-- Multiplying a quaternary boundary value by a table on ports two and three keeps it one. -/
theorem t4_adj1 {F : C → C → C → C → K} (h : T4 F ∈ OBV 4) (A : Matrix C C K) (hA : A ∈ tables) :
    T4 (fun a b c d => F a b c d * A b c) ∈ OBV 4 := by
  have := obv_adj tables h (1 : Fin (4-1)) A hA; convert this using 1; funext p; rfl
/-- Multiplying a quaternary boundary value by a table on ports three and four keeps it one. -/
theorem t4_adj2 {F : C → C → C → C → K} (h : T4 F ∈ OBV 4) (A : Matrix C C K) (hA : A ∈ tables) :
    T4 (fun a b c d => F a b c d * A c d) ∈ OBV 4 := by
  have := obv_adj tables h (2 : Fin (4-1)) A hA; convert this using 1; funext p; rfl
/-- Multiplying a quinary boundary value by a table on ports two and three keeps it one. -/
theorem t5_adj1 {F : C → C → C → C → C → K} (h : T5 F ∈ OBV 5) (A : Matrix C C K)
    (hA : A ∈ tables) : T5 (fun a b c d e => F a b c d e * A b c) ∈ OBV 5 := by
  have := obv_adj tables h (1 : Fin (5-1)) A hA; convert this using 1; funext p; rfl
/-- Multiplying a quinary boundary value by a table on ports three and four keeps it one. -/
theorem t5_adj2 {F : C → C → C → C → C → K} (h : T5 F ∈ OBV 5) (A : Matrix C C K)
    (hA : A ∈ tables) : T5 (fun a b c d e => F a b c d e * A c d) ∈ OBV 5 := by
  have := obv_adj tables h (2 : Fin (5-1)) A hA; convert this using 1; funext p; rfl

end Primitives

section Gadget

variable {C K : Type} [Fintype C] [Field K] {tables : Set (Matrix C C K)}

/-- The value of the word gadget: `Σ_{β,λc,μ,λb,λa}` of the product of its
eleven edge labels. -/
def wordValue (H Q R Hc Rc N Qc : Matrix C C K) (x x' : C) : K :=
  ∑ β, ∑ lc, ∑ μ, ∑ lb, ∑ la, H x β * Q x la * R la β * Hc la lb * R lb β * Rc lb μ *
    N μ β * H lb lc * Rc lc μ * Qc lc x' * Hc x' β

/-- **The word gadget is plane** (for Lemma 35.8): the marks evolve as
`[β,α] → [α,λa,β] → [α,λa,λb,β] → [α,λb,β] → [α,λb,μ,β] → [α,λb,λc,μ,β]
→ [α,λc,β] → [α,λc,α',β] → [α,α']`, every edge joining consecutive marks. -/
theorem wordValue_mem (H Q R Hc Rc N Qc : Matrix C C K) (hH : H ∈ tables) (hHt : Hᵀ ∈ tables)
    (hQ : Q ∈ tables) (hR : R ∈ tables) (hHc : Hc ∈ tables) (hRc : Rc ∈ tables)
    (hN : N ∈ tables) (hQc : Qc ∈ tables) :
    T2 (wordValue H Q R Hc Rc N Qc) ∈ orderedBoundaryGraphValues tables 2 := by
  -- [β, α]
  have h := t2_edge Hᵀ hHt
  -- [λa, β, α] → [α, λa, β]
  have h := t3_rot (t3_bare h)
  have h := t3_adj1 (t3_adj0 h Q hQ) R hR
  -- [β, α, λa] → [λb, β, α, λa] → [α, λa, λb, β]
  have h := t4_rot (t4_rot (t4_bare (t3_rot h)))
  have h := t4_adj2 (t4_adj1 h Hc hHc) R hR
  -- sum λa: [λa, λb, β, α] → [λb, β, α] → [α, λb, β]
  have h := t3_rot (t4_sum (t4_rot (t4_rot (t4_rot h))))
  -- [β, α, λb] → [μ, β, α, λb] → [α, λb, μ, β]
  have h := t4_rot (t4_rot (t4_bare (t3_rot h)))
  have h := t4_adj2 (t4_adj1 h Rc hRc) N hN
  -- [μ, β, α, λb] → [λc, μ, β, α, λb] → [α, λb, λc, μ, β]
  have h := t5_rot (t5_rot (t5_bare (t4_rot (t4_rot h))))
  have h := t5_adj2 (t5_adj1 h H hH) Rc hRc
  -- sum λb: [λb, λc, μ, β, α] → [λc, μ, β, α]
  have h := t5_sum (t5_rot (t5_rot (t5_rot (t5_rot h))))
  -- sum μ: [μ, β, α, λc] → [β, α, λc] → [α, λc, β]
  have h := t3_rot (t3_rot (t4_sum (t4_rot (t4_rot (t4_rot h)))))
  -- [β, α, λc] → [α', β, α, λc] → [α, λc, α', β]
  have h := t4_rot (t4_rot (t4_bare (t3_rot h)))
  have h := t4_adj2 (t4_adj1 h Qc hQc) Hc hHc
  -- sum λc: [λc, α', β, α] → [α', β, α] → [β, α, α'] → [α, α']
  have h := t3_sum (t3_rot (t3_rot (t4_sum (t4_rot (t4_rot (t4_rot h))))))
  convert h using 2
  funext x x'
  simp only [wordValue, Matrix.transpose_apply, Finset.sum_mul]

/-- The word gadget is a two-terminal plane gadget value of its labels. -/
theorem wordValue_planar (H Q R Hc Rc N Qc : Matrix C C K) (hH : H ∈ tables)
    (hHt : Hᵀ ∈ tables) (hQ : Q ∈ tables) (hR : R ∈ tables) (hHc : Hc ∈ tables)
    (hRc : Rc ∈ tables) (hN : N ∈ tables) (hQc : Qc ∈ tables) :
    PlanarBinaryGraphValue tables (Matrix.of (wordValue H Q R Hc Rc N Qc)) := by
  have := obv_two tables (wordValue_mem H Q R Hc Rc N Qc hH hHt hQ hR hHc hRc hN hQc)
  convert this using 2
  funext x y
  rfl

end Gadget

end SymPlGH.Hardness.Ordinary.Chart
