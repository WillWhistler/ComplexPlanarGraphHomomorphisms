module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LineHyps
public import SymPlGH.Decision.Spaces.Pair.BalWordC
public import SymPlGH.Decision.Spaces.Pair.RestrictTuples
public import SymPlGH.Decision.Spaces.Pair.ReferenceProducts
public import SymPlGH.Evaluation.Ordinary.Palette.LibRays

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tuple bound of the ordinary table

Lemma 42.3 (the tuple bound from one reference) and Theorem 43.9.

* **The field of the class library** (`classLibrary_value_rep`, `libRep_fieldRep`): a value of the class library of an
  ordinary lift over a field `K` is a multiple of the image of a function over `K`, its pullback being a boundary value
  of the physical table; so every represented matrix is a multiple of the image of a matrix over `K`.
* **The code crossing of the pair is represented** (`wordCable_rep`, `pairCrossW_rep`): the cable of the four-cycle
  past a word is the reading of a structural diagram, and the pair crosses strand by strand.
* **The restricted tuple** (`stateTuple`, `restSwap`, `resTuple`): the tuple of a state `u` through the aggregate
  passage is its tuple through the code crossing on the range of the aggregate probe plus its Gram scalar times the
  swap on the complement (`sflat_aggLineTuple`), so the normalized tuple is the restricted tuple `τ_u` plus a swap that
  does not depend on `u` (`resTuple_add_rest`). The normalized tuple is unitary (`smul_lineTuple_comp_adjoint`), the
  probe commutes with the crossing and the swap vanishes on its range, so `τ_u^* τ_u = P ⊗ 1` and
  `τ_u τ_u^* = 1 ⊗ P` (`resTuple_gram`); the cup of the pair passes the crossing (`pairCrossW_cup`), so `τ_u` fixes it
  (`resTuple_cup`); and the one-reference products `τ_v^* τ_u` are represented (`resTuple_prod_rep`).
* **The count** (`lineTupleSet_finite_ncard`): read on the trivial bimodule of the pairs (`trivTuple`), the restricted
  tuples of the nonzero expressions satisfy the hypotheses of `BimCat.ncard_le_of_reference` with the cup as insertion
  (`cupTriv`); their one-reference products are represented, hence on finitely many rays (`libRep_rays_finite`,
  `rays_closure_finite`) and over `K` up to scale (`trivTuple_comp_adj_field`).
* **The bound** (`ordLine_tuples`): `lineTuples_of_fullKeys` with one line, one detector, the support `𝟙` and the
  restricted tuples as full keys, read back by adding the swap (`restrict_trivTuple`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Ordinary.Palette PlanarHom SymPlGH SymPlGH.Assembly
  SymPlGH.FiniteType
open scoped BigOperators Kronecker

/-! ### The field of the class library -/

section Field

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **A value of the class library of an ordinary sheet is a multiple of the image of a function over the field of
its matrix**: its pullback is a multiple of a boundary value of the physical table, the image of the value of the
matrix over the field (`boundaryGraphValue_map`). -/
theorem classLibrary_value_rep {m : ℕ} {f : (Fin m → Fin L.order) → ℂ} (hf : f ∈ (classLibrary L).values m) :
    ∃ (f₀ : (Fin m → Fin L.order) → K) (c : ℂ), f = c • fun y => ι (f₀ y) := by
  obtain ⟨g, hg, c, hc, hgc⟩ := hf
  obtain ⟨V, E, _, _, G, -, A, hA, rfl⟩ := hg
  have hA' : A = fun _ => M.map ι := funext fun e => hA e
  subst hA'
  have hsurj := UniformCover.surjective L.row_card L.rowSize_pos
  obtain ⟨s, hs⟩ : ∃ s : Fin L.order → Fin q, ∀ a, L.rowClass (s a) = a :=
    ⟨fun a => (hsurj a).choose, fun a => (hsurj a).choose_spec⟩
  refine ⟨fun y => boundaryGraphValue G (fun _ => M) (fun _ => 1) fun i => s (y i), c⁻¹, ?_⟩
  funext y
  have h := congrFun hgc fun i => s (y i)
  rw [boundaryGraphValue_map G M ι] at h
  have hy : (fun i => L.rowClass (s (y i))) = y := funext fun i => hs (y i)
  change ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) fun i => s (y i)) =
    c * f (fun i => L.rowClass (s (y i))) at h
  rw [hy] at h
  rw [Pi.smul_apply, smul_eq_mul, h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **A represented matrix of the class library is a multiple of the image of a matrix over the field of the lift**
(Section 43: the palette and its products are over the field up to scale). -/
theorem libRep_fieldRep (scale : L.scale = 1) {X Y : Word Unit}
    {N : Matrix (Index (fun _ : Unit => L.order) Y) (Index (fun _ : Unit => L.order) X) ℂ}
    (hN : LibRep (classLibrary L) N) :
    ∃ (W : Matrix (Index (fun _ : Unit => L.order) Y) (Index (fun _ : Unit => L.order) X) K) (c : ℂ),
      N = c • W.map ι := by
  obtain ⟨d, c, rfl⟩ := hN
  obtain ⟨P⟩ := exists_placed_libRead L.order_pos (fun _ _ hf => classLibrary_star L scale hf) (unit_mem L)
    (wire_mem L) d
  obtain ⟨f₀, c', hf⟩ := classLibrary_value_rep L P.actual
  refine ⟨Matrix.of fun y x => f₀ (TwoSorted.operatorContour (flat L.order X x) (flat L.order Y y)),
    c * (P.scale⁻¹ * c'), ?_⟩
  ext y x
  have hread := congrFun (congrFun P.read (flat L.order Y y)) (flat L.order X x)
  have hrect : rectOf L.order (libRead (classLibrary L) d) (flat L.order Y y) (flat L.order X x) =
      libRead (classLibrary L) d y x := by
    simp only [rectOf, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have htab : P.table (flat L.order Y y) (flat L.order X x) =
      c' * ι (f₀ (TwoSorted.operatorContour (flat L.order X x) (flat L.order Y y))) := by
    have h1 := ordinaryRectangularTensor_contour P.table (flat L.order X x) (flat L.order Y y)
    rw [← h1, hf]
    rfl
  have key : P.scale * libRead (classLibrary L) d y x =
      c' * ι (f₀ (TwoSorted.operatorContour (flat L.order X x) (flat L.order Y y))) := by
    rw [← hrect, ← htab]
    exact hread.symm
  have hs := P.nonzero
  have hv : libRead (classLibrary L) d y x =
      P.scale⁻¹ * (c' * ι (f₀ (TwoSorted.operatorContour (flat L.order X x) (flat L.order Y y)))) := by
    rw [← key, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  show c * libRead (classLibrary L) d y x =
    c * (P.scale⁻¹ * c') * ι (f₀ (TwoSorted.operatorContour (flat L.order X x) (flat L.order Y y)))
  rw [hv]
  ring

end Field

/-! ### The code crossing of the pair is represented -/

section Crossing

open SymPlGH.Evaluation.Structural

variable {n : ℕ} {D : TriangleData n} {Lib : OrderedTensorLibrary (Fin n) ℂ} (ok : StructOK D Lib)
  (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
include ok

/-- **The cabled four-cycle of the strand past a word is represented**: the reading of the cable diagram of the
structural alphabet. -/
theorem wordCable_rep (Y : Word Unit) :
    LibRep Lib (X := .tensor (.letter ()) Y) (Y := .tensor Y (.letter ())) (wordCable D PK Y) := by
  let tv : Matrix (Index (fun _ : Unit => n) (.empty : Word Unit)) Unit ℂ := 1
  have hT : Nonempty (PlacedRectangular Lib (RingHom.id ℂ) (rectOf n (X := .empty) (Y := .empty) tv)) :=
    ⟨(idPlace ok.unit ok.wire ok.pos 0).congr (rectOf_one n .empty).symm⟩
  obtain ⟨F⟩ := exists_placed_read_wordState D .empty tv ok.pos ok.conj ok.unit ok.wire ok.copy ok.four hT
    (wordCableDiagram D .empty tv Y)
  have e : (wordStateAlphabet D .empty tv).read' (wordCableDiagram D .empty tv Y) = wordCable D PK Y := by
    rw [read_wordCableDiagram]
    exact wordCableS_eq D .empty tv PK Y
  rw [← e]
  exact LibRep.gen ⟨F⟩

/-- **The code crossing of the pair past a word is represented**: the cable of its two strands. -/
theorem pairCrossW_rep (W : Word Unit) :
    LibRep Lib (X := .tensor pair W) (Y := .tensor W pair) (pairCrossW D PK W) := by
  have hc := wordCable_rep ok PK W
  rw [pairCrossW, crossing_tensor_left_eq, ← ofEquiv_adj]
  simp only [Matrix.mul_assoc]
  exact ((((LibRep.assoc (.letter ()) (.letter ()) W).comp ((LibRep.one (.letter ())).kron hc)).comp
    (LibRep.assoc (.letter ()) W (.letter ())).adj).comp (hc.kron (LibRep.one (.letter ())))).comp
    (LibRep.assoc W (.letter ()) (.letter ()))

end Crossing

/-! ### The tuple of a state through a split passage -/

section TupleAlgebra

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The swap on the complement of a projection, read from the input to the output of a tuple. -/
def restSwap (E : Matrix α α ℂ) : Matrix (Unit × α) (α × Unit) ℂ := Matrix.of fun p q => (1 - E) p.2 q.1

/-- **The tuple of a state through a passage**: `(t* ⊗ 1) a (1 ⊗ t)`. -/
def stateTuple (t : Matrix β Unit ℂ) (a : Matrix (β × α) (α × β) ℂ) : Matrix (Unit × α) (α × Unit) ℂ :=
  (tᴴ ⊗ₖ (1 : Matrix α α ℂ)) * a * ((1 : Matrix α α ℂ) ⊗ₖ t)

/-- The state tuple is additive in the cable matrix. -/
theorem stateTuple_add (t : Matrix β Unit ℂ) (a b : Matrix (β × α) (α × β) ℂ) :
    stateTuple t (a + b) = stateTuple t a + stateTuple t b := by
  simp only [stateTuple, Matrix.mul_add, Matrix.add_mul]

/-- **The tuple through the swap on the complement of `E`** is the squared norm of the state times the swap of the
complement. -/
theorem stateTuple_swap (t : Matrix β Unit ℂ) (E : Matrix α α ℂ) :
    stateTuple t (ofEquiv (Equiv.prodComm α β) * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ))) =
      (tᴴ * t) () () • restSwap E := by
  ext ⟨u, k⟩ ⟨k', u'⟩
  simp only [stateTuple, restSwap, Matrix.mul_apply, Matrix.kroneckerMap_apply, ofEquiv_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

variable {E : Matrix α α ℂ}

/-- The rest swap vanishes on the range of `E ⊗ 1`. -/
theorem restSwap_cutIn (hE : E * E = E) : restSwap E * (E ⊗ₖ (1 : Matrix Unit Unit ℂ)) = 0 := by
  have h0 : (1 - E) * E = 0 := by rw [Matrix.sub_mul, hE, Matrix.one_mul, sub_self]
  ext ⟨u, k⟩ ⟨k', u'⟩
  have h := congrFun (congrFun h0 k) k'
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h
  simp only [restSwap, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.zero_apply]
  simpa using h

/-- The rest swap is killed by `1 ⊗ E` on the left. -/
theorem restSwap_cutOut (hE : E * E = E) : ((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * restSwap E = 0 := by
  have h0 : E * (1 - E) = 0 := by rw [Matrix.mul_sub, hE, Matrix.mul_one, sub_self]
  ext ⟨u, k⟩ ⟨k', u'⟩
  have h := congrFun (congrFun h0 k) k'
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h
  simp only [restSwap, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.zero_apply]
  simpa using h

/-- The state tuple of `c (E ⊗ 1)` is fixed by `E ⊗ 1` on the right. -/
theorem stateTuple_cutIn (hE : E * E = E) (t : Matrix β Unit ℂ) (c : Matrix (β × α) (α × β) ℂ) :
    stateTuple t (c * (E ⊗ₖ (1 : Matrix β β ℂ))) * (E ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      stateTuple t (c * (E ⊗ₖ (1 : Matrix β β ℂ))) := by
  have e : ((1 : Matrix α α ℂ) ⊗ₖ t) * (E ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      (E ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ t) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  simp only [stateTuple, Matrix.mul_assoc]
  rw [e, ← Matrix.mul_assoc (E ⊗ₖ (1 : Matrix β β ℂ)) (E ⊗ₖ (1 : Matrix β β ℂ)), kron_one_idem hE]

/-- When `c` intertwines `E ⊗ 1` and `1 ⊗ E`, the state tuple of `c (E ⊗ 1)` is fixed by `1 ⊗ E` on
    the left. -/
theorem stateTuple_cutOut (hE : E * E = E) (t : Matrix β Unit ℂ) {c : Matrix (β × α) (α × β) ℂ}
    (hc : c * (E ⊗ₖ (1 : Matrix β β ℂ)) = ((1 : Matrix β β ℂ) ⊗ₖ E) * c) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * stateTuple t (c * (E ⊗ₖ (1 : Matrix β β ℂ))) =
      stateTuple t (c * (E ⊗ₖ (1 : Matrix β β ℂ))) := by
  have e : ((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * (tᴴ ⊗ₖ (1 : Matrix α α ℂ)) =
      (tᴴ ⊗ₖ (1 : Matrix α α ℂ)) * ((1 : Matrix β β ℂ) ⊗ₖ E) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  simp only [stateTuple, ← Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc (tᴴ ⊗ₖ (1 : Matrix α α ℂ)) ((1 : Matrix β β ℂ) ⊗ₖ E) c, ← hc]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E ⊗ₖ (1 : Matrix β β ℂ)) (E ⊗ₖ (1 : Matrix β β ℂ)), kron_one_idem hE]

/-- **The Gram of the restricted tuple**: if `τ + R` is unitary, `τ` is fixed by `E` on both sides and `R` vanishes
there, then `τ* τ = E ⊗ 1` and `τ τ* = 1 ⊗ E`. -/
theorem tuple_gram_of_unitary (hE : E * E = E) (hEs : Eᴴ = E) {τ R : Matrix (Unit × α) (α × Unit) ℂ}
    (hu1 : (τ + R)ᴴ * (τ + R) = 1) (hu2 : (τ + R) * (τ + R)ᴴ = 1)
    (h1 : τ * (E ⊗ₖ (1 : Matrix Unit Unit ℂ)) = τ) (h2 : ((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * τ = τ)
    (h3 : R * (E ⊗ₖ (1 : Matrix Unit Unit ℂ)) = 0) (h4 : ((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * R = 0) :
    τᴴ * τ = E ⊗ₖ (1 : Matrix Unit Unit ℂ) ∧ τ * τᴴ = (1 : Matrix Unit Unit ℂ) ⊗ₖ E := by
  have hin : (τ + R) * (E ⊗ₖ (1 : Matrix Unit Unit ℂ)) = τ := by rw [Matrix.add_mul, h1, h3, add_zero]
  have hout : ((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * (τ + R) = τ := by rw [Matrix.mul_add, h2, h4, add_zero]
  have hEk : (E ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ = E ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    rw [conjTranspose_kronecker, hEs, conjTranspose_one]
  have hEk' : ((1 : Matrix Unit Unit ℂ) ⊗ₖ E)ᴴ = (1 : Matrix Unit Unit ℂ) ⊗ₖ E := by
    rw [conjTranspose_kronecker, hEs, conjTranspose_one]
  constructor
  · have e1 : τᴴ * τ = ((τ + R) * (E ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ * ((τ + R) * (E ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by
      rw [hin]
    rw [e1, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (τ + R)ᴴ, hu1, Matrix.one_mul, hEk,
      kron_one_idem hE]
  · have e2 : τ * τᴴ = (((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * (τ + R)) * (((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * (τ + R))ᴴ := by
      rw [hout]
    rw [e2, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (τ + R), hu2, Matrix.one_mul, hEk',
      ← mul_kronecker_mul, hE, Matrix.one_mul]

/-- A column on the input of a tuple. -/
def colIn (ω : α → ℂ) : Matrix (α × Unit) Unit ℂ := Matrix.of fun p _ => ω p.1

/-- A column on the output of a tuple. -/
def colOut (ω : α → ℂ) : Matrix (Unit × α) Unit ℂ := Matrix.of fun p _ => ω p.2

/-- **A cup passing the crossing goes through the tuple**: for `E ω = ω` and a crossing passing `ω`, the tuple of a
state through the crossing on the range of `E` sends `ω` to the squared norm of the state times `ω`. -/
theorem stateTuple_cup (t : Matrix β Unit ℂ) {c : Matrix (β × α) (α × β) ℂ} {ω : α → ℂ} (hEω : E *ᵥ ω = ω)
    (hcup : ∀ y x' y₀, ∑ k, c (y, x') (k, y₀) * ω k = if y = y₀ then ω x' else 0) :
    stateTuple t (c * (E ⊗ₖ (1 : Matrix β β ℂ))) * colIn ω = (tᴴ * t) () () • colOut ω := by
  let m₁ : Matrix (α × β) Unit ℂ := Matrix.of fun p _ => ω p.1 * t p.2 ()
  let m₂ : Matrix (β × α) Unit ℂ := Matrix.of fun p _ => t p.1 () * ω p.2
  have e1 : ((1 : Matrix α α ℂ) ⊗ₖ t) * colIn ω = m₁ := by
    ext ⟨k, y⟩ u
    simp only [m₁, colIn, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Fintype.sum_unique, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact mul_comm _ _
  have e2 : (E ⊗ₖ (1 : Matrix β β ℂ)) * m₁ = m₁ := by
    ext ⟨k, y⟩ u
    have h := congrFun hEω k
    simp only [Matrix.mulVec, dotProduct] at h
    simp only [m₁, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [← h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : c * m₁ = m₂ := by
    ext ⟨y, x'⟩ u
    simp only [m₁, m₂, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have : ∀ y₀, ∑ k, c (y, x') (k, y₀) * (ω k * t y₀ ()) = (if y = y₀ then ω x' else 0) * t y₀ () := by
      intro y₀
      rw [← hcup y x' y₀, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have e4 : (tᴴ ⊗ₖ (1 : Matrix α α ℂ)) * m₂ = (tᴴ * t) () () • colOut ω := by
    ext ⟨⟨⟩, x'⟩ ⟨⟩
    simp only [m₂, colOut, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [stateTuple, Matrix.mul_assoc]
  rw [e1, e2, e3, e4]

/-- **A normalized tuple through the crossing fixes the cup**: the tuple times the inverse of the squared norm of the
state sends the cup on the input to the cup on the output. -/
theorem smul_stateTuple_cup (t : Matrix β Unit ℂ) {c : Matrix (β × α) (α × β) ℂ} {ω : α → ℂ} (hEω : E *ᵥ ω = ω)
    (hcup : ∀ y x' y₀, ∑ k, c (y, x') (k, y₀) * ω k = if y = y₀ then ω x' else 0) {γ : ℂ}
    (hγ : γ * (tᴴ * t) () () = 1) :
    (γ • stateTuple t (c * (E ⊗ₖ (1 : Matrix β β ℂ)))) * colIn ω = colOut ω := by
  rw [Matrix.smul_mul, stateTuple_cup t hEω hcup, smul_smul, hγ, one_smul]

/-- The normalized tuple is the restricted part plus the swap on the complement. -/
theorem inv_smul_add_smul {γ : ℂ} (h : γ ≠ 0) (A R : Matrix (Unit × α) (α × Unit) ℂ) :
    γ⁻¹ • (A + γ • R) = γ⁻¹ • A + R := by
  rw [smul_add, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- A projection on the input of a tuple acts on a column through its vector. -/
theorem kron_one_mul_colIn (F : Matrix α α ℂ) (ω : α → ℂ) :
    (F ⊗ₖ (1 : Matrix Unit Unit ℂ)) * colIn ω = colIn (F *ᵥ ω) := by
  ext ⟨k, ⟨⟩⟩ ⟨⟩
  simp [colIn, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

end TupleAlgebra

/-! ### Finitely many rays of a closure -/

section Rays

variable {γ δ : Type*} [Fintype γ] [Fintype δ]

/-- **Finitely many rays of a closure by reindexing**: if the reindexed generators satisfy a property closed under
products whose matrices lie on finitely many rays, the closure lies on finitely many rays. -/
theorem rays_closure_finite (e : γ ≃ δ) {P : Matrix δ δ ℂ → Prop}
    (hP : (SymPlGH.projectiveRay ℂ '' {N | P N}).Finite) (hmul : ∀ a b, P a → P b → P (a * b))
    {S : Set (Matrix γ γ ℂ)} (hS : ∀ s ∈ S, P (s.submatrix e.symm e.symm)) :
    (SymPlGH.projectiveRay ℂ '' (Subsemigroup.closure S : Set (Matrix γ γ ℂ))).Finite := by
  refine SymPlGH.finite_projectiveRay_of_injective_linear_image ℂ (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap
    (Matrix.reindexLinearEquiv ℂ ℂ e e).injective _ (hP.subset (Set.image_mono ?_))
  rintro _ ⟨y, hy, rfl⟩
  exact Subsemigroup.closure_induction (p := fun y _ => P (y.submatrix e.symm e.symm)) (fun y hy => hS y hy)
    (fun a b _ _ ha hb => by
      rw [← Matrix.submatrix_mul_equiv a b e.symm e.symm e.symm]
      exact hmul _ _ ha hb) hy

end Rays


/-! ### The cup of the pair passes the code crossing -/

section CupPass

open SymPlGH.Evaluation.Structural

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- **The cup of the pair passes the code crossing of the pair past every word** (Section 17; Section 43, the
transparent vector `Ω_A`), letter by letter (`crossing_cup`). -/
theorem pairCrossW_cup : ∀ (Y : Word Unit) (y : Index (fun _ : Unit => n) Y) (x' : Fin n × Fin n)
    (y₀ : Index (fun _ : Unit => n) Y),
    ∑ k : Fin n × Fin n, pairCrossW D PK Y (y, x') (k, y₀) * cupVec k = if y = y₀ then cupVec x' else 0
  | .empty, u, x', u' => by
    have e : ∀ k : Fin n × Fin n, pairCrossW D PK .empty (u, x') (k, u') = if x' = k then 1 else 0 :=
      fun k => crossing_right_empty_apply (codeAlphabet D PK) (codeCross D PK) pair u x' k u'
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | .letter (), y, x', y₀ => by
    have h := congrFun (crossing_cup D PK (Pi.single y₀ 1)) (y, x')
    simp only [Matrix.mulVec, dotProduct, SymPlGH.Evaluation.Frames.tensorVec] at h
    rw [Fintype.sum_prod_type] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    refine h.trans ?_
    split_ifs <;> simp
  | .tensor Y₁ Y₂, (y₁, y₂), x', (y₁₀, y₂₀) => by
    have e : ∀ k : Fin n × Fin n, pairCrossW D PK (.tensor Y₁ Y₂) ((y₁, y₂), x') (k, (y₁₀, y₂₀)) =
        ∑ x'' : Fin n × Fin n, pairCrossW D PK Y₁ (y₁, x'') (k, y₁₀) * pairCrossW D PK Y₂ (y₂, x') (x'', y₂₀) :=
      fun k => cpair_tensor D PK Y₁ Y₂ y₁ y₂ x' k y₁₀ y₂₀
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ x'' : Fin n × Fin n, ∑ k : Fin n × Fin n,
        pairCrossW D PK Y₁ (y₁, x'') (k, y₁₀) * pairCrossW D PK Y₂ (y₂, x') (x'', y₂₀) * cupVec k =
          (if y₁ = y₁₀ then cupVec x'' else 0) * pairCrossW D PK Y₂ (y₂, x') (x'', y₂₀) := by
      intro x''
      rw [← pairCrossW_cup Y₁ y₁ x'' y₁₀, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h1]
    by_cases hy : y₁ = y₁₀
    · simp only [hy, ite_true]
      have h2 := pairCrossW_cup Y₂ y₂ x' y₂₀
      rw [show (fun x'' => cupVec x'' * pairCrossW D PK Y₂ (y₂, x') (x'', y₂₀)) =
        fun x'' => pairCrossW D PK Y₂ (y₂, x') (x'', y₂₀) * cupVec x'' from funext fun _ => mul_comm _ _, h2]
      simp [Prod.mk.injEq]
    · simp [hy, Prod.mk.injEq]

end CupPass

/-! ### The tuples of the aggregate detector on the scalar line -/

section AggTuple

open SymPlGH.Evaluation.Structural CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Ordinary.Palette
open scoped ComplexOrder

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

/-- The Gram scalar of a state of the scalar line. -/
def stateGram {n : ℕ} {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨Y⟩) : ℂ :=
  ((sflat u)ᴴ * sflat u) () ()

/-- **The restricted tuple of a state**: its normalized tuple through the code crossing on the range of the aggregate
probe. -/
def resTuple {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) :
    Matrix (Unit × (Fin L.order × Fin L.order)) ((Fin L.order × Fin L.order) × Unit) ℂ :=
  (stateGram u)⁻¹ • stateTuple (sflat u : Matrix (Index (fun _ : Unit => L.order) Y) Unit ℂ)
    (pairCrossW (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Y *
      (pinchChannel (liftAtoms L frt) ⊗ₖ
        (1 : Matrix (Index (fun _ : Unit => L.order) Y) (Index (fun _ : Unit => L.order) Y) ℂ)))

/-- **The flat tuple of the aggregate detector** is the tuple through the code crossing on the range of the aggregate
probe plus the Gram scalar times the swap on its complement. -/
theorem sflat_aggLineTuple {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) :
    sflat ((liftAggDetector L hdiag scale frt).lineTuple u) =
      stateTuple (sflat u : Matrix (Index (fun _ : Unit => L.order) Y) Unit ℂ)
        (pairCrossW (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Y *
          (pinchChannel (liftAtoms L frt) ⊗ₖ
            (1 : Matrix (Index (fun _ : Unit => L.order) Y) (Index (fun _ : Unit => L.order) Y) ℂ))) +
        stateGram u • restSwap (pinchChannel (liftAtoms L frt)) := by
  have e1 : sflat ((liftAggDetector L hdiag scale frt).lineTuple u) =
      stateTuple (sflat u : Matrix (Index (fun _ : Unit => L.order) Y) Unit ℂ)
        (aggPassM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt)) Y) := by
    unfold DetectorPassage.lineTuple
    rw [sflat_comp, sflat_comp, sflat_whiskerRight, sflat_adjoint, sflat_whiskerLeft,
      show sflat ((liftAggDetector L hdiag scale frt).pass ⟨Y⟩) =
        aggPassM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt)) Y from
        sflat_aggDetector_pass _ _ _ Y]
    rfl
  rw [e1, aggPassM, splitM, stateTuple_add, pairSwapW, stateTuple_swap]
  rfl

/-- The Gram scalar of a state is real. -/
theorem stateGram_real {n : ℕ} {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨Y⟩) :
    (starRingEnd ℂ) (stateGram u) = stateGram u :=
  (Matrix.isHermitian_conjTranspose_mul_self (sflat u)).apply () ()

/-- A state times its adjoint is its Gram scalar times the identity. -/
theorem gram_eq_stateGram {n : ℕ} {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨Y⟩) :
    u ≫ (BalObj.monoidalDagger (scalarLetter n)).adjoint u = stateGram u • 𝟙 _ := by
  have h := scalarUnit_endo (u ≫ (BalObj.monoidalDagger (scalarLetter n)).adjoint u)
  rw [h]
  congr 1
  rw [sflat_comp, sflat_adjoint]
  rfl

/-- A nonzero state has nonzero Gram scalar. -/
theorem stateGram_ne_zero {n : ℕ} {Y : Word Unit} {u : 𝟙_ (BalObj (scalarLetter n)) ⟶ ⟨Y⟩} (hu : u ≠ 0) :
    stateGram u ≠ 0 := by
  intro h0
  apply hu
  apply sflat_injective
  rw [sflat_zero]
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  ext a b
  have ha : a = () := rfl
  have hb : b = () := rfl
  subst ha hb
  exact h0

/-- The normalized line tuple of a state is its residual tuple plus the rest swap of the pinch
    channel. -/
theorem resTuple_add_rest {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) (h0 : stateGram u ≠ 0) :
    sflat ((stateGram u)⁻¹ • (liftAggDetector L hdiag scale frt).lineTuple u) =
      resTuple L hdiag frt u + restSwap (pinchChannel (liftAtoms L frt)) := by
  rw [sflat_smul, sflat_aggLineTuple]
  exact inv_smul_add_smul h0 _ _

include scale in
/-- The residual tuple is fixed by `1 ⊗ E` on the left, for the pinch channel `E`. -/
theorem resTuple_cutOut {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ pinchChannel (liftAtoms L frt)) * resTuple L hdiag frt u = resTuple L hdiag frt u := by
  rw [resTuple, Matrix.mul_smul, stateTuple_cutOut (pinch_idem L frt) _
    (pairCrossW_comm (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (pinch_natE L hdiag scale frt Y))]

include scale in
/-- **The restricted tuple of a represented nonzero state is a partial isometry from the range of the aggregate probe
to itself** (Lemma 42.3: `τ* τ = P ⊗ 1` and `τ τ* = 1 ⊗ P`). -/
theorem resTuple_gram {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩)
    (hu : LibRep (classLibrary L) (X := .empty) (Y := Y) (sflat u)) (h0 : stateGram u ≠ 0) :
    (resTuple L hdiag frt u)ᴴ * resTuple L hdiag frt u = pinchChannel (liftAtoms L frt) ⊗ₖ (1 : Matrix Unit Unit ℂ) ∧
      resTuple L hdiag frt u * (resTuple L hdiag frt u)ᴴ =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ pinchChannel (liftAtoms L frt) := by
  have hn := natural_of_libRep L hdiag scale frt u hu
  have h1 := DetectorPassage.smul_lineTuple_comp_adjoint (X := liftAggDetector L hdiag scale frt)
    (gram_eq_stateGram u) (Category.id_comp _) h0 (stateGram_real u) hn
  have h2 := DetectorPassage.adjoint_comp_smul_lineTuple (X := liftAggDetector L hdiag scale frt)
    (gram_eq_stateGram u) (Category.id_comp _) h0 (stateGram_real u) hn
  rw [MonoidalCategory.whiskerLeft_id] at h1
  rw [MonoidalCategory.id_whiskerRight] at h2
  have u1 := congrArg sflat h1
  have u2 := congrArg sflat h2
  rw [sflat_comp, sflat_adjoint, sflat_id, resTuple_add_rest L hdiag scale frt u h0] at u1 u2
  refine tuple_gram_of_unitary (pinch_idem L frt) (pinch_orth (liftAtoms L frt)).hermitian u1 u2 ?_
    (resTuple_cutOut L hdiag scale frt u) (restSwap_cutIn (pinch_idem L frt)) (restSwap_cutOut (pinch_idem L frt))
  rw [resTuple, Matrix.smul_mul, stateTuple_cutIn (pinch_idem L frt)]

/-- **The restricted tuple fixes the cup of the pair** (Section 43: the transparent vector). -/
theorem resTuple_cup {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) (h0 : stateGram u ≠ 0) :
    resTuple L hdiag frt u * colIn (cupVec (n := L.order)) = colOut cupVec :=
  smul_stateTuple_cup _ (pinch_cupVec (liftAtoms L frt)) (pairCrossW_cup _ _ Y) (inv_mul_cancel₀ h0)

include scale in
/-- **The restricted tuple of a represented state is represented, up to its Gram scalar.** -/
theorem stateTuple_cross_rep {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩)
    (hu : LibRep (classLibrary L) (X := .empty) (Y := Y) (sflat u)) :
    LibRep (classLibrary L) (X := .tensor pair .empty) (Y := .tensor .empty pair)
      (stateTuple (sflat u : Matrix (Index (fun _ : Unit => L.order) Y) Unit ℂ)
        (pairCrossW (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Y *
          (pinchChannel (liftAtoms L frt) ⊗ₖ
            (1 : Matrix (Index (fun _ : Unit => L.order) Y) (Index (fun _ : Unit => L.order) Y) ℂ)))) := by
  have ok := class_struct_ok L hdiag scale
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have hP := pinch_rep (liftAtoms L frt) FK
  have hc := pairCrossW_rep ok (codePK (liftAtoms L frt)) Y
  simp only [stateTuple, Matrix.mul_assoc]
  exact ((((LibRep.one pair).kron hu).comp (hP.kron (LibRep.one Y))).comp hc).comp (hu.adj.kron (LibRep.one pair))

end AggTuple

/-! ### The tuples on the trivial bimodule of the pairs -/

section Count

open CategoryTheory SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Structural

variable (n : ℕ)

/-- The input coordinates of the tuples of the pair on the trivial bimodule of its coordinates. -/
def tupleIn : (trivBim (n * n)).bim.ι ≃ (Fin n × Fin n) × Unit :=
  (finProdFinEquiv (m := n) (n := n)).symm.trans (Equiv.prodPUnit (Fin n × Fin n)).symm

/-- The output coordinates of the tuples of the pair on the trivial bimodule of its coordinates. -/
def tupleOut : (trivBim (n * n)).bim.ι ≃ Unit × (Fin n × Fin n) :=
  (finProdFinEquiv (m := n) (n := n)).symm.trans (Equiv.punitProd (Fin n × Fin n)).symm

/-- **The cup of the pair** as a map from the trivial bimodule of one coordinate. -/
def cupTriv : trivBim 1 ⟶ trivBim (n * n) :=
  ofMatC ((colIn (cupVec (n := n))).submatrix (tupleIn n) fun _ => ())

/-- The projection `E ⊗ 1` on the input of the tuples. -/
def tupleInProj (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : trivBim (n * n) ⟶ trivBim (n * n) :=
  ofMatC ((E ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix (tupleIn n) (tupleIn n))

/-- The projection `1 ⊗ E` on the output of the tuples. -/
def tupleOutProj (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : trivBim (n * n) ⟶ trivBim (n * n) :=
  ofMatC (((1 : Matrix Unit Unit ℂ) ⊗ₖ E).submatrix (tupleOut n) (tupleOut n))

variable {n}

/-- **A tuple of the pair as a map of the trivial bimodule of its coordinates.** -/
def trivTuple (τ : Matrix (Unit × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ) :
    trivBim (n * n) ⟶ trivBim (n * n) :=
  ofMatC (τ.submatrix (tupleOut n) (tupleIn n))

/-- The matrix of the trivial-bimodule tuple map is the tuple matrix reindexed. -/
theorem mat_trivTuple (τ : Matrix (Unit × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ) :
    BimCat.mat (trivTuple τ) = τ.submatrix (tupleOut n) (tupleIn n) :=
  rfl

/-- The matrix of the trivial cup map is the reindexed cup vector. -/
theorem mat_cupTriv : BimCat.mat (cupTriv n) = (colIn (cupVec (n := n))).submatrix (tupleIn n) fun _ => () :=
  rfl

/-- The matrix of the output tuple projection is `1 ⊗ E` reindexed. -/
theorem mat_tupleOutProj (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    BimCat.mat (tupleOutProj n E) = ((1 : Matrix Unit Unit ℂ) ⊗ₖ E).submatrix (tupleOut n) (tupleOut n) :=
  rfl

/-- The tuple is read back from its map. -/
theorem mat_trivTuple_submatrix_symm (τ : Matrix (Unit × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ) :
    (BimCat.mat (trivTuple τ)).submatrix (tupleOut n).symm (tupleIn n).symm = τ := by
  rw [mat_trivTuple, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- **The one-reference product of two tuples** is the product `σ* τ` on the input coordinates. -/
theorem mat_trivTuple_comp_adj (τ σ : Matrix (Unit × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ) :
    BimCat.mat (trivTuple τ ≫ BimCat.adj (trivTuple σ)) = (σᴴ * τ).submatrix (tupleIn n) (tupleIn n) := by
  rw [BimCat.mat_comp, BimCat.mat_adj, mat_trivTuple, mat_trivTuple, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]

/-- The matrix of the adjoint of a tuple map followed by the map is `τ τᴴ` reindexed. -/
theorem mat_adj_comp_trivTuple (τ : Matrix (Unit × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ) :
    BimCat.mat (BimCat.adj (trivTuple τ) ≫ trivTuple τ) = (τ * τᴴ).submatrix (tupleOut n) (tupleOut n) := by
  rw [BimCat.mat_comp, BimCat.mat_adj, mat_trivTuple, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

variable {τ : Matrix (Unit × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ}
  {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- When `τᴴ τ = E ⊗ 1`, the tuple map times its adjoint is the input tuple projection. -/
theorem trivTuple_gram_in (h : τᴴ * τ = E ⊗ₖ (1 : Matrix Unit Unit ℂ)) :
    trivTuple τ ≫ BimCat.adj (trivTuple τ) = tupleInProj n E :=
  BimCat.mat_injective (by rw [mat_trivTuple_comp_adj, h]; rfl)

/-- When `τ τᴴ = 1 ⊗ E`, the adjoint of the tuple map times the map is the output tuple projection. -/
theorem trivTuple_gram_out (h : τ * τᴴ = (1 : Matrix Unit Unit ℂ) ⊗ₖ E) :
    BimCat.adj (trivTuple τ) ≫ trivTuple τ = tupleOutProj n E :=
  BimCat.mat_injective (by rw [mat_adj_comp_trivTuple, h]; rfl)

/-- When `(1 ⊗ E) τ = τ`, the tuple map followed by the output projection is the tuple map. -/
theorem trivTuple_comp_tupleOutProj (h : ((1 : Matrix Unit Unit ℂ) ⊗ₖ E) * τ = τ) :
    trivTuple τ ≫ tupleOutProj n E = trivTuple τ :=
  BimCat.mat_injective (by rw [BimCat.mat_comp, mat_tupleOutProj, mat_trivTuple, Matrix.submatrix_mul_equiv, h])

/-- **The cup is fixed by the one-reference products** of tuples sending it to the cup on the output, the reference
fixing it under `ρ* ρ`. -/
theorem cupTriv_fix {ρ : Matrix (Unit × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ}
    (hτ : τ * colIn (cupVec (n := n)) = colOut cupVec) (hρ : ρ * colIn (cupVec (n := n)) = colOut cupVec)
    (hρρ : ρᴴ * ρ * colIn (cupVec (n := n)) = colIn cupVec) :
    cupTriv n ≫ trivTuple τ ≫ BimCat.adj (trivTuple ρ) = cupTriv n :=
  BimCat.mat_injective (by
    rw [BimCat.mat_comp, mat_trivTuple_comp_adj, mat_cupTriv, Matrix.submatrix_mul_equiv, Matrix.mul_assoc, hτ, ← hρ,
      ← Matrix.mul_assoc, hρρ])

/-- The trivial cup map is nonzero for positive `n`. -/
theorem cupTriv_ne_zero (hn : 0 < n) : cupTriv n ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (congrArg BimCat.mat h) ((tupleIn n).symm ((⟨0, hn⟩, ⟨0, hn⟩), ())))
    ((0 : Fin 1) : (trivBim 1).bim.ι)
  change cupVec (tupleIn n ((tupleIn n).symm ((⟨0, hn⟩, ⟨0, hn⟩), ()))).1 = 0 at h1
  rw [Equiv.apply_symm_apply] at h1
  simp [cupVec] at h1

/-- **The cup is over every field**: its matrix is the image of a matrix of zeros and ones. -/
theorem mat_cupTriv_field {K : Type*} [Field K] (φ : K →+* ℂ) :
    BimCat.mat (cupTriv n) = (1 : ℂ) • (Matrix.of fun (i : (trivBim (n * n)).bim.ι) (_ : (trivBim 1).bim.ι) =>
      if (tupleIn n i).1.1 = (tupleIn n i).1.2 then (1 : K) else 0).map φ := by
  ext i j
  rw [mat_cupTriv, one_smul, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, apply_ite φ, map_one,
    map_zero]
  rfl

/-- A product over a field up to scale gives the one-reference product over the field up to scale. -/
theorem trivTuple_comp_adj_field {K : Type*} [Field K] (φ : K →+* ℂ)
    {σ : Matrix (Unit × (Fin n × Fin n)) ((Fin n × Fin n) × Unit) ℂ}
    {W : Matrix ((Fin n × Fin n) × Unit) ((Fin n × Fin n) × Unit) K} {c : ℂ} (h : σᴴ * τ = c • W.map φ) :
    BimCat.mat (trivTuple τ ≫ BimCat.adj (trivTuple σ)) = c • (W.submatrix (tupleIn n) (tupleIn n)).map φ := by
  rw [mat_trivTuple_comp_adj, h]
  ext i j
  rfl

end Count

/-! ### The tuple bound of the ordinary table -/

section Bound

open SymPlGH.Evaluation.Structural CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains Module

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ}
  {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : OrdinaryFRT M)

include scale frt in
/-- The represented matrices of the class library between two words lie on finitely many rays. -/
theorem libRep_rays_finite (X Y : Word Unit) :
    (SymPlGH.projectiveRay ℂ ''
      {N : Matrix (Index (fun _ : Unit => L.order) Y) (Index (fun _ : Unit => L.order) X) ℂ |
        LibRep (classLibrary L) N}).Finite := by
  refine ((classLibAlphabet_finiteType L scale frt X Y).union (Set.finite_singleton ⊥)).subset ?_
  rintro _ ⟨N, ⟨d, c, rfl⟩, rfl⟩
  by_cases hc : c = 0
  · right
    rw [hc, zero_smul]
    exact SymPlGH.projectiveRay_zero ℂ
  · left
    exact ⟨libRead (classLibrary L) d, ⟨d, rfl⟩, (SymPlGH.projectiveRay_smul_nonzero ℂ c hc _).symm⟩

include scale in
/-- The one-reference product of two restricted tuples of represented states is represented. -/
theorem resTuple_prod_rep {Y Y' : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩)
    (v : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y'⟩)
    (hu : LibRep (classLibrary L) (X := .empty) (Y := Y) (sflat u))
    (hv : LibRep (classLibrary L) (X := .empty) (Y := Y') (sflat v)) :
    LibRep (classLibrary L) (X := .tensor pair .empty) (Y := .tensor pair .empty)
      ((resTuple L hdiag frt v)ᴴ * resTuple L hdiag frt u) := by
  unfold resTuple
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact ((stateTuple_cross_rep L hdiag scale frt u hu).comp (stateTuple_cross_rep L hdiag scale frt v hv).adj).smul _

include scale in
/-- **The normalized tuple of a nonzero state is read back from its restricted tuple** by adding the swap on the
complement of the aggregate probe. -/
theorem restrict_trivTuple {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) (h0 : stateGram u ≠ 0) :
    ofSflat (X := (liftAggDetector L hdiag scale frt).obj ⊗ 𝟙_ (BalObj (scalarLetter L.order)))
        (Y := 𝟙_ (BalObj (scalarLetter L.order)) ⊗ (liftAggDetector L hdiag scale frt).obj)
        ((BimCat.mat (trivTuple (resTuple L hdiag frt u))).submatrix (tupleOut L.order).symm
          (tupleIn L.order).symm + restSwap (pinchChannel (liftAtoms L frt))) =
      (stateGram u)⁻¹ • (liftAggDetector L hdiag scale frt).lineTuple u := by
  apply sflat_injective
  refine (sflat_ofSflat _).trans ?_
  rw [resTuple_add_rest L hdiag scale frt u h0, mat_trivTuple_submatrix_symm]

/-- The pinch channel fixes the cup vector. -/
theorem pinch_cupIn {n : ℕ} (C : CodeAtoms (Fin n)) :
    (pinchChannel C ⊗ₖ (1 : Matrix Unit Unit ℂ)) * colIn (cupVec (n := n)) = colIn cupVec := by
  rw [kron_one_mul_colIn, pinch_cupVec]

variable [CharZero K] [FiniteDimensional ℚ K] (N : ℕ) (pw : ℕ → Word Unit)
  (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ())))

/-- **The restricted tuples of the nonzero expressions of the line**, as maps of the trivial bimodule of the pairs. -/
def lineTupleSet : Set (trivBim (L.order * L.order) ⟶ trivBim (L.order * L.order)) :=
  {t | ∃ (g : Unit) (e : LineExpr (leafLineData N pw pv cup) g), e.ev ≠ 0 ∧
    t = trivTuple (resTuple L hdiag frt e.ev)}

/-- Every listed line tuple is the trivial tuple map of the residual tuple of a represented nonzero
    state. -/
theorem lineTupleSet_facts (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    {t : trivBim (L.order * L.order) ⟶ trivBim (L.order * L.order)} (ht : t ∈ lineTupleSet L hdiag frt N pw pv cup) :
    ∃ (Y : Word Unit) (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩),
      LibRep (classLibrary L) (X := .empty) (Y := Y) (sflat u) ∧ stateGram u ≠ 0 ∧
        t = trivTuple (resTuple L hdiag frt u) := by
  obtain ⟨g, e, he, rfl⟩ := ht
  exact ⟨e.wd, e.ev, lineEval_libRep N pw pv cup hpv hcup e, stateGram_ne_zero he, rfl⟩

include scale in
/-- **The restricted tuples of the line are at most `3^(b t²)`** (Lemma 42.3 and Theorem 43.9;
`BimCat.ncard_le_of_reference`):
partial isometries of the range of the aggregate probe fixing the cup, whose one-reference products are represented
in the class library, hence on finitely many rays and over the field of the lift up to scale. -/
theorem lineTupleSet_finite_ncard (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup) :
    (lineTupleSet L hdiag frt N pw pv cup).Finite ∧
      (lineTupleSet L hdiag frt N pw pv cup).ncard ≤ 3 ^ (finrank ℚ K * (L.order * L.order) ^ 2) := by
  have facts := fun {t} (ht : t ∈ lineTupleSet L hdiag frt N pw pv cup) =>
    lineTupleSet_facts L hdiag frt N pw pv cup hpv hcup ht
  have key := BimCat.ncard_le_of_reference ι (lineTupleSet L hdiag frt N pw pv cup)
    (e := tupleInProj L.order (pinchChannel (liftAtoms L frt)))
    (fun t ht => by
      obtain ⟨Y, u, hu, h0, rfl⟩ := facts ht
      exact trivTuple_gram_in (resTuple_gram L hdiag scale frt u hu h0).1)
    (f := tupleOutProj L.order (pinchChannel (liftAtoms L frt)))
    (fun t ht => by
      obtain ⟨Y, u, hu, h0, rfl⟩ := facts ht
      exact trivTuple_gram_out (resTuple_gram L hdiag scale frt u hu h0).2)
    (fun t ht => by
      obtain ⟨Y, u, hu, h0, rfl⟩ := facts ht
      exact trivTuple_comp_tupleOutProj (resTuple_cutOut L hdiag scale frt u))
    (cupTriv L.order)
    (fun hne => by
      obtain ⟨r, hr⟩ := hne
      obtain ⟨Y', v, hv, hv0, rfl⟩ := facts hr
      have hvv : (resTuple L hdiag frt v)ᴴ * resTuple L hdiag frt v * colIn (cupVec (n := L.order)) =
          colIn cupVec := by
        rw [(resTuple_gram L hdiag scale frt v hv hv0).1, pinch_cupIn]
      refine ⟨cupTriv_ne_zero L.order_pos, ⟨_, 1, mat_cupTriv_field ι⟩, trivTuple (resTuple L hdiag frt v), hr,
        fun t ht => ?_, ?_, fun t ht => ?_⟩
      · obtain ⟨Y, u, hu, h0, rfl⟩ := facts ht
        exact cupTriv_fix (resTuple_cup L hdiag frt u h0) (resTuple_cup L hdiag frt v hv0) hvv
      · refine rays_closure_finite (tupleIn L.order)
          (P := fun N => LibRep (classLibrary L) (X := .tensor pair .empty) (Y := .tensor pair .empty) N)
          (libRep_rays_finite L scale frt (.tensor pair .empty) (.tensor pair .empty))
          (fun a b ha hb => LibRep.comp hb ha) ?_
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨Y, u, hu, h0, rfl⟩ := facts ht
        dsimp only
        rw [mat_trivTuple_comp_adj, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
        exact resTuple_prod_rep L hdiag scale frt u v hu hv
      · obtain ⟨Y, u, hu, h0, rfl⟩ := facts ht
        obtain ⟨W, c, hW⟩ := libRep_fieldRep L scale (resTuple_prod_rep L hdiag scale frt u v hu hv)
        exact ⟨_, c, trivTuple_comp_adj_field ι hW⟩)
  refine ⟨key.1, ?_⟩
  have hc : Fintype.card (trivBim (L.order * L.order)).bim.ι = L.order * L.order := Fintype.card_fin _
  have h2 := key.2
  rwa [hc] at h2

/-- **The tuple bound of the ordinary table** (Lemma 42.3 and Theorem 43.9: the tuple count is at
most `n = 3^{φ(l) q^4}`):
on
the scalar line with one detector, the keys of the nonzero expressions lie in a list of length at most
`2 · 3^(b t²)`, `b` the degree of the field of the lift and `t` the square of its order, through
`lineTuples_of_fullKeys` with one line, one detector, the support `𝟙` and the restricted tuples counted on the
trivial bimodule of the pairs. -/
theorem ordLine_tuples (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup) :
    LineTuples (fun _ : Unit => liftAggDetector L hdiag scale frt) (leafLineData N pw pv cup)
      (2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) := by
  obtain ⟨hfin, hcard⟩ := lineTupleSet_finite_ncard L hdiag scale frt N pw pv cup hpv hcup
  let _instS : Fintype ↥(lineTupleSet L hdiag frt N pw pv cup) := hfin.fintype
  let _instG : Fintype (leafLineData N pw pv cup).Gl := inferInstanceAs (Fintype Unit)
  have h := lineTuples_of_fullKeys (fun _ : Unit => liftAggDetector L hdiag scale frt) (leafLineData N pw pv cup)
    (a := 1) (k := 1) (j := 1) (B := 3 ^ (finrank ℚ K * (L.order * L.order) ^ 2))
    Fintype.card_unit.le Fintype.card_unit.le (Nat.one_le_pow _ _ (by norm_num))
    (fun _ => Unit) (fun _ _ _ => ↥(lineTupleSet L hdiag frt N pw pv cup))
    (fun _ => Fintype.card_unit.trans_lt (by norm_num))
    (fun _ _ _ => Fintype.card_eq_nat_card.trans_le ((Nat.card_coe_set_eq _).trans_le hcard))
    (fun _ _ => 𝟙 _)
    (fun _ _ _ t => ofSflat ((BimCat.mat t.1).submatrix (tupleOut L.order).symm (tupleIn L.order).symm +
      restSwap (pinchChannel (liftAtoms L frt))))
    (fun g e he => ⟨(), stateGram e.ev, gram_eq_stateGram e.ev, Category.id_comp _, fun _ =>
      ⟨⟨trivTuple (resTuple L hdiag frt e.ev), g, e, he, rfl⟩,
        restrict_trivTuple L hdiag scale frt e.ev (stateGram_ne_zero he)⟩⟩)
  have e : 1 * 2 ^ 1 * (3 ^ (finrank ℚ K * (L.order * L.order) ^ 2)) ^ 1 =
      2 * 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) := by
    rw [sq L.order]
    ring
  rw [e] at h
  exact h

end Bound

end SymPlGH.Decision.Compile.Bal.OrdPal
