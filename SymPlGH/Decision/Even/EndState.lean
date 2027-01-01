module

public import SymPlGH.Decision.Even.Interval
public import SymPlGH.Decision.Even.UnitBlocks
public import SymPlGH.Decision.Even.Flat
public import Mathlib.Algebra.Module.Submodule.Bilinear

@[expose] public section

noncomputable section

/-!
# The end of the even reduction and the tested space

Section 42 (the interval spans `U_i`, `R_i`, `R_{ij}` as the closure of finite
multilinear rules, and the output space), Theorem 42.1 (the end of the reduction: one or two marked
trees joined to allowed old content) and Theorem 42.2 (at each type a list of vectors is taken, all rule values
on tuples from the lists lie in the receiving span, and the zero tests are required on those lists, with all pairs
for the last contraction of the output space).

* `IntervalFrame`: the types of the interval calculation of Section 42 (the subtree types with an open
  parent leg and the output types), with the readings of the output types `R_i ⊆ A_L H_i` and
  `R_{ij} ⊆ A_L H_i A_L H_j` as matrices; `IntervalFrame.reqR`, `reqRR` are the required spans.
* `NameData`: the names, the name zero with `H_0` one-dimensional, and the decompositions
  `d_{ij}` of the name products; `NameData.dstar` are the `(d^{0,a}_{ij})^*`.
* `EndReading`: the two readings of Theorem 42.1 (one tree with both marks and two regions, two trees and one
  region), with interval components in the required spans and region maps passing the block tests.
* `EndReading.mem_TLL`: every end reading lies in the tested space `T_LL` of the required spans.
* `testVectors`, `TLL_le_span_testVectors`: when the required spans lie in the spans of given lists,
  `T_LL` lies in the span of the finitely many test vectors: the `R_{00}` list read on the marks and
  all contractions of pairs from the `R_i` lists.
-/

namespace SymPlGH.Decision.Even

open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {ι : Type} (M : Type) [Fintype M] [DecidableEq M]
  (Hc : ι → Type) [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]

/-- **The types of the interval calculation** (Section 42: a proper subtree has the physical leg to
its parent open, and keeps its parent leg, any mark, and one name per word): a type index with a
space at each type, two families of output types `R_i` (one mark) and `R_{ij}` (two marks), and
the readings of their vectors as matrices on the mark colours and names. -/
structure IntervalFrame where
  /-- The types. -/
  τ : Type
  /-- The space at a type. -/
  V : τ → Type
  [grp : ∀ t, AddCommGroup (V t)]
  [mod : ∀ t, Module K (V t)]
  /-- The type of `R_i`. -/
  r : ι → τ
  /-- The type of `R_{ij}`. -/
  rr : ι → ι → τ
  /-- A vector of `R_i` as a matrix `M × H_i`. -/
  readR : ∀ i, V (r i) →ₗ[K] Matrix M (Hc i) K
  /-- A vector of `R_{ij}` as a matrix `(M × H_i) × (M × H_j)`. -/
  readRR : ∀ i j, V (rr i j) →ₗ[K] Matrix (M × Hc i) (M × Hc j) K

attribute [instance] IntervalFrame.grp IntervalFrame.mod

/-- The names of an even certificate: the name zero with `H_0` one-dimensional, and a decomposition
of every product `H_i H_j` into names (Section 42: a unitary decomposition of every
product of two remainders into names). -/
structure NameData where
  /-- The name of the unit. -/
  zero : ι
  /-- `H_0` is one-dimensional. -/
  [unique : Unique (Hc zero)]
  /-- The decomposition `d_{ij}` of `H_i H_j`. -/
  dec : ∀ i j, Decomposition (K := K) Hc (Hc i × Hc j)

attribute [instance] NameData.unique

variable {M Hc}

/-- The required span `R_i` of Section 42, as matrices. -/
def IntervalFrame.reqR (F : IntervalFrame (K := K) M Hc) (R : ∀ t, Set (Rule K F.V t)) (i : ι) :
    Submodule K (Matrix M (Hc i) K) :=
  (closure R (F.r i)).map (F.readR i)

/-- The required span `R_{ij}` of Section 42, as matrices. -/
def IntervalFrame.reqRR (F : IntervalFrame (K := K) M Hc) (R : ∀ t, Set (Rule K F.V t)) (i j : ι) :
    Submodule K (Matrix (M × Hc i) (M × Hc j) K) :=
  (closure R (F.rr i j)).map (F.readRR i j)

/-- The index of the `(d^{0,a}_{ij})^*`: summands of name zero of `d_{ij}` with a colour. -/
def NameData.DIdx (N : NameData (K := K) Hc) (i j : ι) : Type :=
  {p : Σ b : (N.dec i j).β, Hc ((N.dec i j).name b) // (N.dec i j).name p.1 = N.zero}

/-- The maps `(d^{0,a}_{ij})^*` as matrices `H_i × H_j`. -/
def NameData.dstar (N : NameData (K := K) Hc) (i j : ι) (a : N.DIdx i j) :
    Matrix (Hc i) (Hc j) K :=
  Matrix.of fun h h' => (N.dec i j).row a.1.1 a.1.2 (h, h')

/-- The unit rows of a pair decomposition lie in the range of its dual star. -/
theorem NameData.unitRows_subset (N : NameData (K := K) Hc) (i j : ι) :
    unitRows N.zero (N.dec i j) ⊆ Set.range (N.dstar i j) := by
  rintro _ ⟨b, hb, x, rfl⟩
  exact ⟨⟨⟨b, x⟩, hb⟩, rfl⟩

variable (N : NameData (K := K) Hc) (F : IntervalFrame (K := K) M Hc)

/-- **The end of the reduction** (for Theorem 42.1). `oneTree`: a state on `A_L Y₁ A_L Y₂` whose decomposed
components lie in the required spans `R_{ij}`, each interval closed by a map to the unit vanishing
on every summand of nonzero name; the table is read at the two marks. `twoTrees`: states on
`A_L Y₁` and `A_L Y₂` with decomposed components in the `R_i`, closed by one map from the two
intervals (in either contour order) whose decomposed blocks vanish on every summand of nonzero name of
the `d_{ij}` (the block test at the unit). -/
inductive EndReading (R : ∀ t, Set (Rule K F.V t)) :
    Matrix M M K → Prop
  | oneTree {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      (Δ₁ : Decomposition (K := K) Hc Y₁) (Δ₂ : Decomposition (K := K) Hc Y₂)
      (S : Matrix (M × Y₁) (M × Y₂) K) (g₁ : Matrix Unit Y₁ K) (g₂ : Matrix Unit Y₂ K)
      (hS : ∀ b c, comp₂ Δ₁ Δ₂ S b c ∈ F.reqRR R (Δ₁.name b) (Δ₂.name c))
      (hg₁ : ∀ b, Δ₁.name b ≠ N.zero → g₁ * Δ₁.col b = 0)
      (hg₂ : ∀ c, Δ₂.name c ≠ N.zero → g₂ * Δ₂.col c = 0) :
      EndReading R (Matrix.of fun m m' =>
        (((1 : Matrix M M K) ⊗ₖ g₁) * S * ((1 : Matrix M M K) ⊗ₖ g₂)ᵀ) (m, ()) (m', ()))
  | twoTrees {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      (Δ₁ : Decomposition (K := K) Hc Y₁) (Δ₂ : Decomposition (K := K) Hc Y₂)
      (S₁ : Matrix M Y₁ K) (S₂ : Matrix M Y₂ K) (g : Matrix Y₁ Y₂ K)
      (h₁ : ∀ b, S₁ * (Δ₁.row b)ᵀ ∈ F.reqR R (Δ₁.name b))
      (h₂ : ∀ c, S₂ * (Δ₂.row c)ᵀ ∈ F.reqR R (Δ₂.name c))
      (hg : ∀ b c, ∀ e, (N.dec (Δ₁.name b) (Δ₂.name c)).name e ≠ N.zero → ∀ x,
        ∑ p, ((Δ₁.col b)ᵀ * g * Δ₂.col c) p.1 p.2 * (N.dec _ _).col e p x = 0) :
      EndReading R (S₁ * g * S₂ᵀ)
  | twoTreesSwap {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      (Δ₁ : Decomposition (K := K) Hc Y₁) (Δ₂ : Decomposition (K := K) Hc Y₂)
      (S₁ : Matrix M Y₁ K) (S₂ : Matrix M Y₂ K) (g : Matrix Y₂ Y₁ K)
      (h₁ : ∀ b, S₁ * (Δ₁.row b)ᵀ ∈ F.reqR R (Δ₁.name b))
      (h₂ : ∀ c, S₂ * (Δ₂.row c)ᵀ ∈ F.reqR R (Δ₂.name c))
      (hg : ∀ c b, ∀ e, (N.dec (Δ₂.name c) (Δ₁.name b)).name e ≠ N.zero → ∀ x,
        ∑ p, ((Δ₂.col c)ᵀ * g * Δ₁.col b) p.1 p.2 * (N.dec _ _).col e p x = 0) :
      EndReading R (S₁ * gᵀ * S₂ᵀ)

variable {N F}

/-- The tested space `T_LL` of the required spans. -/
def requiredTLL (R : ∀ t, Set (Rule K F.V t)) : Submodule K (Matrix M M K) :=
  TLL N.zero (F.reqR R) (F.reqRR R) N.DIdx N.dstar

/-- **Every end reading lies in `T_LL`** (Theorem 42.1: the scalars at the end give exactly the two
forms of the output space). -/
theorem EndReading.mem_TLL {R : ∀ t, Set (Rule K F.V t)}
    {t : Matrix M M K} (h : EndReading N F R t) : t ∈ requiredTLL (N := N) (F := F) R := by
  cases h with
  | oneTree Δ₁ Δ₂ S g₁ g₂ hS hg₁ hg₂ =>
    exact oneTree_mem_TLL N.zero _ _ N.DIdx N.dstar Δ₁ Δ₂ S g₁ g₂ hS hg₁ hg₂
  | twoTrees Δ₁ Δ₂ S₁ S₂ g h₁ h₂ hg =>
    refine twoTrees_mem_TLL N.zero _ _ N.DIdx N.dstar Δ₁ Δ₂ S₁ S₂ g h₁ h₂ fun b c => ?_
    exact Submodule.span_mono (N.unitRows_subset _ _) (mem_span_unitRows N.zero _ _ (hg b c))
  | twoTreesSwap Δ₁ Δ₂ S₁ S₂ g h₁ h₂ hg =>
    refine twoTrees_swap_mem_TLL N.zero _ _ N.DIdx N.dstar Δ₁ Δ₂ S₁ S₂ g h₁ h₂ fun c b => ?_
    exact Submodule.span_mono (N.unitRows_subset _ _) (mem_span_unitRows N.zero _ _ (hg c b))

/-- **The test vectors** (for Theorem 42.1): the `R_{00}` list read on the marks, and the contractions
of all pairs from the `R_i` lists by the `(d^{0,a})^*`, in both contour orders. -/
def testVectors (L : ∀ t, Set (F.V t)) : Set (Matrix M M K) :=
  {t | ∃ s ∈ L (F.rr N.zero N.zero), t = Matrix.of fun m m' =>
      F.readRR N.zero N.zero s (m, default) (m', default)} ∪
    {t | ∃ i j a, ∃ x ∈ L (F.r i), ∃ y ∈ L (F.r j),
      t = F.readR i x * N.dstar i j a * (F.readR j y)ᵀ} ∪
    {t | ∃ i j a, ∃ x ∈ L (F.r i), ∃ y ∈ L (F.r j),
      t = F.readR i x * (N.dstar j i a)ᵀ * (F.readR j y)ᵀ}

/-- The contraction `x · D · yᵀ` of matrices as a bilinear map. -/
def contractBil {A B : Type} [Fintype A] [Fintype B] (D : Matrix A B K) :
    Matrix M A K →ₗ[K] Matrix M B K →ₗ[K] Matrix M M K :=
  LinearMap.mk₂ K (fun x y => x * D * yᵀ)
    (fun x x' y => by rw [Matrix.add_mul, Matrix.add_mul])
    (fun c x y => by rw [Matrix.smul_mul, Matrix.smul_mul])
    (fun x y y' => by rw [transpose_add, Matrix.mul_add])
    (fun c x y => by rw [transpose_smul, Matrix.mul_smul])

/-- Reading an `R_{00}` matrix on the marks, as a linear map. -/
def readZero : Matrix (M × Hc N.zero) (M × Hc N.zero) K →ₗ[K] Matrix M M K where
  toFun s := Matrix.of fun m m' => s (m, default) (m', default)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A bilinear map sends spans to the span of the image of the generators. -/
theorem bil_mem_span {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] (f : A →ₗ[K] B →ₗ[K] C) {S : Set A} {T : Set B} {x : A} {y : B}
    (hx : x ∈ Submodule.span K S) (hy : y ∈ Submodule.span K T) :
    f x y ∈ Submodule.span K (Set.image2 (fun a b => f a b) S T) := by
  rw [← Submodule.map₂_span_span]
  exact Submodule.apply_mem_map₂ f hx hy

omit [Fintype M] [DecidableEq M] in
/-- **The tested space lies in the span of the test vectors** (Section 42): if every rule value on a
tuple from the lists lies in the span of the receiving list, `T_LL` of the required spans lies in
the span of the finitely many test vectors. -/
theorem TLL_le_span_testVectors {R : ∀ t, Set (Rule K F.V t)} (L : ∀ t, Set (F.V t))
    (hL : ∀ t, ∀ r ∈ R t, ∀ x : ∀ i, F.V (r.input i),
      (∀ i, x i ∈ L (r.input i)) → r.map x ∈ Submodule.span K (L t)) :
    requiredTLL (N := N) (F := F) R ≤ Submodule.span K (testVectors (N := N) (F := F) L) := by
  have cl := closure_le_span_of_lists L hL
  have mapR : ∀ i, F.reqR R i ≤ Submodule.span K (F.readR i '' L (F.r i)) := fun i => by
    rw [← Submodule.map_span]; exact Submodule.map_mono (cl _)
  have mapRR : ∀ i j, F.reqRR R i j ≤ Submodule.span K (F.readRR i j '' L (F.rr i j)) := fun i j => by
    rw [← Submodule.map_span]; exact Submodule.map_mono (cl _)
  refine Submodule.span_le.mpr ?_
  rintro t ((⟨s, hs, rfl⟩ | ⟨i, j, a, x, hx, y, hy, rfl⟩) | ⟨i, j, a, x, hx, y, hy, rfl⟩)
  · have : readZero (N := N) s ∈ Submodule.map (readZero (N := N))
        (Submodule.span K (F.readRR N.zero N.zero '' L (F.rr N.zero N.zero))) :=
      Submodule.mem_map_of_mem (mapRR _ _ hs)
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    exact Or.inl (Or.inl ⟨s', hs', rfl⟩)
  · have := bil_mem_span (contractBil (M := M) (N.dstar i j a)) (mapR _ hx) (mapR _ hy)
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
    exact Or.inl (Or.inr ⟨i, j, a, x', hx', y', hy', rfl⟩)
  · have := bil_mem_span (contractBil (M := M) (N.dstar j i a)ᵀ) (mapR _ hx) (mapR _ hy)
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
    exact Or.inr ⟨i, j, a, x', hx', y', hy', rfl⟩

end SymPlGH.Decision.Even
