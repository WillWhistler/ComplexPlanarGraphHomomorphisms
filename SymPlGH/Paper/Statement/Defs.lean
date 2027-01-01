module

public import SymPlGH.Statement.GHDecision

@[expose] public section

noncomputable section

/-!
# The vocabulary of the lettered theorems

Definitions behind the paper's Theorems B, C and D, in the vocabulary of the
public statement (`SymPlGH.GHStatement`, `SymPlGH.Decision`): twinned Hadamard
matrices, the bipartite double of a rectangular block, plane gadgets with
ordered terminals and finite type.

A twinned Hadamard matrix is `M x y = c θ x θ y H (a x) (a y)`: a complex
Hadamard matrix `H` with root-of-unity entries, each row and column repeated
as a class of twins of one common size, each twin with a root-of-unity phase,
and one nonzero scalar `c`. The entries are algebraic numbers. Since the
entries of `H` are roots of unity, the Hadamard condition `H H* = m I` reads
`∑ k, H a k * (H b k)⁻¹ = m δ a b`, and no complex embedding enters.

A gadget with `n` terminals is a plane multigraph whose terminals lie on the
horizontal axis in their order and whose other vertices and edge interiors
lie in the open upper half-plane, so the terminals are cofacial on the outer
face. Its value at a colouring of the terminals sums over the colourings of
the other vertices. A matrix has finite type when at every boundary, with
terminals possibly repeated, the gadget values span finitely many lines
(the zero value included).
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement

/-! ### Twinned Hadamard matrices -/

/-- An algebraic number is a root of unity. -/
def IsRootOfUnity (z : Qbar) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = 1

/-- A root of unity is nonzero. -/
theorem IsRootOfUnity.ne_zero {z : Qbar} (h : IsRootOfUnity z) : z ≠ 0 := by
  obtain ⟨n, hn, hz⟩ := h
  rintro rfl
  rw [zero_pow hn.ne'] at hz
  exact zero_ne_one hz

theorem IsRootOfUnity.isOfFinOrder {z : Qbar} (h : IsRootOfUnity z) : IsOfFinOrder z := by
  obtain ⟨n, hn, h⟩ := h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩

theorem IsRootOfUnity.mul {z w : Qbar} (hz : IsRootOfUnity z) (hw : IsRootOfUnity w) :
    IsRootOfUnity (z * w) := by
  obtain ⟨n, hn, hzn⟩ := hz
  obtain ⟨k, hk, hwk⟩ := hw
  refine ⟨n * k, Nat.mul_pos hn hk, ?_⟩
  rw [mul_pow, pow_mul, hzn, one_pow, mul_comm n k, pow_mul, hwk, one_pow, one_mul]

theorem IsRootOfUnity.inv {z : Qbar} (hz : IsRootOfUnity z) : IsRootOfUnity z⁻¹ := by
  obtain ⟨n, hn, hzn⟩ := hz
  exact ⟨n, hn, by rw [inv_pow, hzn, inv_one]⟩

theorem IsRootOfUnity.div {z w : Qbar} (hz : IsRootOfUnity z) (hw : IsRootOfUnity w) :
    IsRootOfUnity (z / w) := by
  rw [div_eq_mul_inv]
  exact hz.mul hw.inv

theorem IsRootOfUnity.map (φ : Qbar →+* ℂ) {z : Qbar} (h : IsRootOfUnity z) :
    ∃ n, 0 < n ∧ φ z ^ n = 1 := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, by rw [← map_pow, h, map_one]⟩

theorem IsRootOfUnity.map_qbar (τ : Qbar →+* Qbar) {z : Qbar} (h : IsRootOfUnity z) :
    IsRootOfUnity (τ z) := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, by rw [← map_pow, h, map_one]⟩

/-- A complex Hadamard matrix of order `m` with root-of-unity entries:
`H H* = m I`, where the conjugate of a root of unity is its inverse. -/
def IsButsonHadamard {m : ℕ} (H : Matrix (Fin m) (Fin m) Qbar) : Prop :=
  (∀ a b, IsRootOfUnity (H a b)) ∧
    ∀ a b, ∑ k, H a k * (H b k)⁻¹ = if a = b then (m : Qbar) else 0

/-- **A twinned Hadamard matrix** (symmetric form):
`M x y = c θ x θ y H (a x) (a y)` with `H` a symmetric complex Hadamard matrix
of order `m ≥ 1` with root-of-unity entries, classes of twins `a⁻¹ (k)` of one
common positive size, root-of-unity phases `θ` and a nonzero scalar `c`. -/
structure TwinnedHadamard {q : ℕ} (M : Fin q → Fin q → Qbar) where
  order : ℕ
  order_pos : 0 < order
  core : Matrix (Fin order) (Fin order) Qbar
  core_hadamard : IsButsonHadamard core
  core_symmetric : ∀ a b, core a b = core b a
  twinClass : Fin q → Fin order
  twinSize : ℕ
  twinSize_pos : 0 < twinSize
  twinClass_card : ∀ k, Fintype.card {x // twinClass x = k} = twinSize
  scale : Qbar
  scale_ne_zero : scale ≠ 0
  phase : Fin q → Qbar
  phase_root : ∀ x, IsRootOfUnity (phase x)
  entry : ∀ x y, M x y = scale * phase x * phase y * core (twinClass x) (twinClass y)

/-- **A twinned Hadamard block** (rectangular form):
`B x y = c α x β y H (a x) (b y)` with `H` a complex Hadamard matrix of order
`m ≥ 1` with root-of-unity entries, twin classes of one positive size on each
shore (the two sizes may differ), root-of-unity phases on both shores and a
nonzero scalar `c`. -/
structure TwinnedHadamardBlock {l r : ℕ} (B : Fin l → Fin r → Qbar) where
  order : ℕ
  order_pos : 0 < order
  core : Matrix (Fin order) (Fin order) Qbar
  core_hadamard : IsButsonHadamard core
  rowClass : Fin l → Fin order
  colClass : Fin r → Fin order
  rowSize : ℕ
  colSize : ℕ
  rowSize_pos : 0 < rowSize
  colSize_pos : 0 < colSize
  rowClass_card : ∀ k, Fintype.card {x // rowClass x = k} = rowSize
  colClass_card : ∀ k, Fintype.card {y // colClass y = k} = colSize
  scale : Qbar
  scale_ne_zero : scale ≠ 0
  rowPhase : Fin l → Qbar
  colPhase : Fin r → Qbar
  rowPhase_root : ∀ x, IsRootOfUnity (rowPhase x)
  colPhase_root : ∀ y, IsRootOfUnity (colPhase y)
  entry : ∀ x y, B x y = scale * rowPhase x * colPhase y * core (rowClass x) (colClass y)

/-- The matrix of a presentation is a twinned Hadamard matrix. -/
def IsTwinnedHadamard {q : ℕ} (P : Presentation q) : Prop :=
  Nonempty (TwinnedHadamard P.denotation.table)

/-- A rectangular block over an exact field is a twinned Hadamard block. -/
def IsTwinnedHadamardBlock {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) : Prop :=
  Nonempty (TwinnedHadamardBlock fun x y => F.intoQbar (B x y))

/-! ### Bipartite blocks -/

/-- A rectangular block read in either orientation on the colours of its two
shores, zero between colours of one shore. -/
def blockTable {K L R : Type} [Zero K] (B : Matrix L R K) : Matrix (L ⊕ R) (L ⊕ R) K :=
  Matrix.fromBlocks 0 B B.transpose 0

theorem blockTable_symmetric {K L R : Type} [Zero K] (B : Matrix L R K) (i j : L ⊕ R) :
    blockTable B i j = blockTable B j i := by
  cases i <;> cases j <;> rfl

/-- **The bipartite double** of a rectangular block: the symmetric matrix on
the `l + r` colours of both shores, the first `l` being the rows. Its problem
is the problem of a bipartite block. -/
def bipartiteDouble {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    Presentation (l + r) where
  field := F
  interaction :=
    { table := fun i j => blockTable (Matrix.of B) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      symmetric := fun _ _ => blockTable_symmetric _ _ _ }

/-! ### Gadgets and finite type -/

/-- A drawing of a gadget with `n` ordered terminals: a crossing-free plane
drawing with the terminals on the horizontal axis in increasing order and
every other vertex and every edge interior in the open upper half-plane. -/
structure TerminalDrawing {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) where
  drawing : PlaneDrawing G
  terminal_axis : ∀ i : Fin n, (drawing.point (.inl i)).2 = 0
  terminal_order : StrictMono fun i : Fin n => (drawing.point (.inl i)).1
  inner_above : ∀ v : V, 0 < (drawing.point (.inr v)).2
  curve_above : ∀ e t, Inside t → 0 < (drawing.curve e t).2

open scoped Classical in
/-- The value of a gadget at a colouring `x` of its terminals: the sum over
the colourings of the other vertices of the product of one matrix entry per
edge occurrence. -/
noncomputable def gadgetValue {K C : Type} [CommRing K] [Fintype C] {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (M : Matrix C C K) (G : MultiGraph (Fin n ⊕ V) E)
    (x : Fin n → C) : K :=
  ∑ σ : V → C, ∏ e, M (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e))

/-- The values of all gadgets with `n` ordered terminals. -/
def gadgetValues {K C : Type} [CommRing K] [Fintype C] (M : Matrix C C K) (n : ℕ) :
    Set ((Fin n → C) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ f = gadgetValue M G}

/-- The shore of a colour of a bipartite block: `0` for a row, `1` for a
column. -/
def shore {L R : Type} : L ⊕ R → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

open scoped Classical in
/-- The value of a gadget of a bipartite block, with a shore declared at every
vertex: the sum over the colourings of all vertices that respect the declared
shores and agree with `x` at the terminals, of the product of one entry of the
block per edge occurrence (zero between colours of one shore). -/
noncomputable def blockGadgetValue {K L R : Type} [CommRing K] [Fintype L] [Fintype R] {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (B : Matrix L R K) (G : MultiGraph (Fin n ⊕ V) E)
    (sort : Fin n ⊕ V → Fin 2) (x : Fin n → L ⊕ R) : K :=
  ∑ f : {f : Fin n ⊕ V → L ⊕ R // ∀ v, shore (f v) = sort v},
    (∏ i, if f.val (.inl i) = x i then (1 : K) else 0) *
      ∏ e, blockTable B (f.val (G.src e)) (f.val (G.dst e))

/-- The values of all gadgets of a bipartite block with `n` ordered terminals
of shores `word`. -/
def blockGadgetValues {K L R : Type} [CommRing K] [Fintype L] [Fintype R] (B : Matrix L R K)
    {n : ℕ} (word : Fin n → Fin 2) : Set ((Fin n → L ⊕ R) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ ∃ sort : V → Fin 2,
      f = blockGadgetValue B G (Sum.elim word sort)}

open scoped Classical in
/-- Repeated terminals: slot `i` of a boundary of `n` slots reads terminal
`occ i` of a gadget with `m` terminals. -/
noncomputable def identifyTerminals {K : Type} [CommRing K] {D : Type} [Fintype D] {n m : ℕ}
    (occ : Fin n → Fin m) (T : (Fin m → D) → K) : (Fin n → D) → K :=
  fun x => ∑ y, T y * ∏ i, if x i = y (occ i) then (1 : K) else 0

/-- **Finite type** of a matrix: at every boundary, with `m` distinct
terminals read by `n ≥ m` slots, the gadget values span finitely many lines
(the line of the zero value included). -/
def FiniteType {K C : Type} [Field K] [Fintype C] (M : Matrix C C K) : Prop :=
  ∀ (n m : ℕ) (occ : Fin n → Fin m), Function.Surjective occ →
    ((fun T => Submodule.span K {T}) '' (identifyTerminals occ '' gadgetValues M m)).Finite

/-- **Finite type of a bipartite block**: the same, at every boundary word of
shores, for the gadgets with a shore declared at every vertex. -/
def FiniteTypeBlock {K L R : Type} [Field K] [Fintype L] [Fintype R] (B : Matrix L R K) : Prop :=
  ∀ (n m : ℕ) (occ : Fin n → Fin m), Function.Surjective occ → ∀ word : Fin m → Fin 2,
    ((fun T => Submodule.span K {T}) '' (identifyTerminals occ '' blockGadgetValues B word)).Finite

/-- The matrix of a presentation has finite type, over its field. -/
def HasFiniteType {q : ℕ} (P : Presentation q) : Prop :=
  FiniteType (Matrix.of P.interaction.table)

/-- A rectangular block over an exact field has finite type, over that field. -/
def HasFiniteTypeBlock {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) : Prop :=
  FiniteTypeBlock (Matrix.of B)

end SymPlGH.Paper
