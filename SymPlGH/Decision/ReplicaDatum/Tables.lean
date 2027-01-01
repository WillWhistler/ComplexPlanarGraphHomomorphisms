module

public import SymPlGH.Decision.Replica
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductWordWitness
public import SymPlGH.Problem.PinnedTwinMoments
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Replicated tables, blocks and weighted sums

Section 41: the synchronized replica of order `d` replaces each colour by an ordered
`d`-tuple of colours and each generator by its grouped `d`-fold tensor power. The replica colours
over `q` colours are numbered by `Fin (q ^ d)` through their base-`q` digits (`digits`, the
numbering `finFunctionFinEquiv` of the replica colours of the even certificate, `markEquiv`).

* `repTable d f`: the table `f^{⊗d}`, the product of `f` over the digits of a replica colour.
* `repBlock d B`: the matrix `B^{⊗d}`.
* `gradedProductTable_of_rep`: products of replicated fields are replicated products.
* `mem_framedProductTableFinset_map_repTable`: the finite framed families of the replicated fields
  are the replicas of the framed families of the fields, at the same residues.
* `weightedBaseValue_pi`: separating the sums over the `d` coordinates, a weighted graph sum whose
  kernel and vertex weights are products over the coordinates is the product of the coordinate
  sums (Lemma 41.2).
* `pinIndicator_pi`: a colour pin on a replica colour is the product of the pins of its digits.
* `repMatrix_mem_unitary`: the `d`-fold tensor power of a unitary matrix is unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted SymPlGH.Decision.Replica
open scoped BigOperators

/-- **The digits of a replica colour.** The replica colours of order `d` over `q` colours are the
`d`-tuples of colours, numbered in base `q` with the position `0` least significant. -/
abbrev digits (q d : ℕ) : Fin (q ^ d) ≃ (Fin d → Fin q) := finFunctionFinEquiv.symm

section Tables

variable {K : Type*} {q : ℕ} (d : ℕ)

/-- **The replica table** `f^{⊗d}` (Section 41): at a replica colour, the product of `f` over
its digits. -/
def repTable [CommMonoid K] (f : Fin q → K) : Fin (q ^ d) → K :=
  fun x => replica f d (digits q d x)

/-- The replica table at `x` is the product over the digits of `x` of the entries. -/
theorem repTable_apply [CommMonoid K] (f : Fin q → K) (x : Fin (q ^ d)) :
    repTable d f x = ∏ i, f (digits q d x i) := rfl

/-- The replicated constant one table is one. -/
@[simp] theorem repTable_one [CommMonoid K] : repTable d (1 : Fin q → K) = 1 := by
  funext x
  simp [repTable, replica]

/-- Replicating tables is multiplicative. -/
theorem repTable_mul [CommMonoid K] (f g : Fin q → K) :
    repTable d (f * g) = repTable d f * repTable d g := by
  funext x
  simp [repTable, replica, Finset.prod_mul_distrib]

/-- Gauge normalization commutes with replication through a field homomorphism. -/
theorem repTable_framedNormalizedTable {K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (gauge f : Fin q → K) (degree : ℕ) :
    framedNormalizedTable (repTable d fun z => φ (gauge z)) (repTable d fun z => φ (f z)) degree =
      repTable d (fun z => φ (framedNormalizedTable gauge f degree z)) := by
  funext x
  simp only [framedNormalizedTable, repTable, replica, map_mul, map_pow, map_inv₀,
    Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib]

/-- A field homomorphism keeps a value zero or a root of the same order. -/
theorem rootOrZero_map {K' : Type*} [Field K] [Field K'] (φ : K →+* K') {a : K} {order : ℕ}
    (h : a = 0 ∨ a ^ order = 1) : φ a = 0 ∨ φ a ^ order = 1 := by
  rcases h with h | h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rw [← map_pow, h, map_one])

/-- The entries of a replicated root-or-zero table are zero or roots of the same order: they are
products of `d` original values. -/
theorem repTable_rootOrZero [Field K] {f : Fin q → K} {order : ℕ}
    (hf : ∀ x, f x = 0 ∨ f x ^ order = 1) (x : Fin (q ^ d)) :
    repTable d f x = 0 ∨ repTable d f x ^ order = 1 := by
  rw [repTable_apply]
  refine Finset.prod_induction _ (fun a : K => a = 0 ∨ a ^ order = 1) (fun a b ha hb => ?_) ?_ ?_
  · exact rootOrZeroValues_mul order ha hb
  · exact Or.inr (one_pow _)
  · intro i _
    exact hf _

/-- A replicated table of finite-order gauge entries has the same period. -/
theorem repTable_pow_eq_one [CommMonoid K] {f : Fin q → K} {period : ℕ}
    (hf : ∀ x, f x ^ period = 1) (x : Fin (q ^ d)) : repTable d f x ^ period = 1 := by
  rw [repTable_apply, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => hf _

/-- **Products of replicated fields are replicated products.** If every field of `fields'` is the
replica, read through `φ`, of the field of `fields` at the label `σ μ`, the product table of a word
of `fields'` is the replica of the product table of the image word. -/
theorem gradedProductTable_of_rep {K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    {fields : List (Fin q → K)} {fields' : List (Fin (q ^ d) → K')}
    (σ : Fin fields'.length → Fin fields.length)
    (h : ∀ μ, fields'.get μ = repTable d (fun z => φ (fields.get (σ μ) z)))
    (word : List (Fin fields'.length)) :
    gradedProductTable fields' word =
      repTable d (fun z => φ (gradedProductTable fields (word.map σ) z)) := by
  induction word with
  | nil =>
    funext x
    simp [gradedProductTable, repTable, replica]
  | cons μ rest ih =>
    change fields'.get μ * gradedProductTable fields' rest =
      repTable d (fun z => φ ((fields.get (σ μ) * gradedProductTable fields (rest.map σ)) z))
    rw [ih, h, ← repTable_mul]
    congr 1
    funext z
    simp only [Pi.mul_apply, map_mul]

/-- The graded product families of the replicated fields are the replicas of the graded product
families of the fields, at the same residues. -/
theorem mem_gradedProductTableFinset_map_repTable {K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (fields : List (Fin q → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (grade' : Fin (fields.map fun f => repTable d fun z => φ (f z)).length → Fin order)
    (hgrade : ∀ μ, grade' μ = grade (Fin.cast (List.length_map _) μ))
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (hfields' : ∀ mark : Fin (fields.map fun f => repTable d fun z => φ (f z)).length, ∀ x,
      (fields.map fun f => repTable d fun z => φ (f z)).get mark x = 0 ∨
        (fields.map fun f => repTable d fun z => φ (f z)).get mark x ^ rootOrder = 1)
    (residue : Fin order) (t : Fin (q ^ d) → K') :
    t ∈ gradedProductTableFinset (fields.map fun f => repTable d fun z => φ (f z)) order horder
        grade' rootOrder hrootOrder hfields' residue ↔
      ∃ s ∈ gradedProductTableFinset fields order horder grade rootOrder hrootOrder hfields residue,
        t = repTable d fun z => φ (s z) := by
  have hget : ∀ μ, (fields.map fun f => repTable d fun z => φ (f z)).get μ =
      repTable d (fun z => φ (fields.get (Fin.cast (List.length_map _) μ) z)) := by
    intro μ
    simp [List.get_eq_getElem]
  simp only [mem_gradedProductTableFinset_iff]
  constructor
  · rintro ⟨word, hres, rfl⟩
    refine ⟨_, ⟨word.map (Fin.cast (List.length_map _)), ?_, rfl⟩,
      gradedProductTable_of_rep d φ _ hget word⟩
    rw [← hres]
    apply Fin.ext
    simp only [gradedProductResidue, List.map_map]
    congr 2
    exact List.map_congr_left fun μ _ => by simp [hgrade]
  · rintro ⟨_, ⟨word, hres, rfl⟩, rfl⟩
    refine ⟨word.map (Fin.cast (List.length_map _).symm), ?_, ?_⟩
    · rw [← hres]
      apply Fin.ext
      simp only [gradedProductResidue, List.map_map]
      congr 2
      exact List.map_congr_left fun μ _ => by simp [hgrade]
    · have hw : ∀ (n m : ℕ) (h : n = m) (h' : m = n) (l : List (Fin m)),
          l.map (Fin.cast h ∘ Fin.cast h') = l :=
        fun _ _ _ _ l => (List.map_congr_left fun μ _ => Fin.ext rfl).trans (List.map_id l)
      rw [gradedProductTable_of_rep d φ _ hget, List.map_map, hw]

/-- **The framed families of the replicated fields** (Section 42: its field sets consist of
the powers `f^{⊗d}` with the original labels): under the replicated gauge, the finite framed family
of the replicated fields at each residue consists of the replicas of the framed family of the fields
at that residue. -/
theorem mem_framedProductTableFinset_map_repTable {K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (fields : List (Fin q → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (grade' : Fin (fields.map fun f => repTable d fun z => φ (f z)).length → Fin order)
    (hgrade : ∀ μ, grade' μ = grade (Fin.cast (List.length_map _) μ))
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (hfields' : ∀ mark : Fin (fields.map fun f => repTable d fun z => φ (f z)).length, ∀ x,
      (fields.map fun f => repTable d fun z => φ (f z)).get mark x = 0 ∨
        (fields.map fun f => repTable d fun z => φ (f z)).get mark x ^ rootOrder = 1)
    (gauge : Fin q → K) (period framedOrder : ℕ) (residue : Fin framedOrder)
    (t : Fin (q ^ d) → K') :
    t ∈ framedProductTableFinset (fields.map fun f => repTable d fun z => φ (f z)) order horder
        grade' rootOrder hrootOrder hfields' (repTable d fun z => φ (gauge z)) period framedOrder
        residue ↔
      ∃ s ∈ framedProductTableFinset fields order horder grade rootOrder hrootOrder hfields gauge
        period framedOrder residue, t = repTable d fun z => φ (s z) := by
  unfold framedProductTableFinset
  rw [mem_framedResidueTables_iff]
  constructor
  · rintro ⟨degree, hdegree, original, horiginal, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (mem_gradedProductTableFinset_map_repTable d φ fields order horder grade
      grade' hgrade rootOrder hrootOrder hfields hfields' _ original).mp horiginal
    refine ⟨framedNormalizedTable gauge s degree.val,
      (mem_framedResidueTables_iff _ _ _ _ _ _ _ _).mpr ⟨degree, hdegree, s, hs, rfl⟩, ?_⟩
    exact repTable_framedNormalizedTable d φ gauge s degree.val
  · rintro ⟨_, hmem, rfl⟩
    obtain ⟨degree, hdegree, s, hs, rfl⟩ := (mem_framedResidueTables_iff _ _ _ _ _ _ _ _).mp hmem
    refine ⟨degree, hdegree, repTable d fun z => φ (s z), ?_,
      (repTable_framedNormalizedTable d φ gauge s degree.val).symm⟩
    exact (mem_gradedProductTableFinset_map_repTable d φ fields order horder grade grade' hgrade
      rootOrder hrootOrder hfields hfields' _ _).mpr ⟨s, hs, rfl⟩

end Tables

section Blocks

variable {K : Type*} [CommMonoid K] (d : ℕ) {l r : ℕ}

/-- **The replica matrix** `B^{⊗d}` (Section 41): the product of `B` over the digits of both
replica colours. -/
def repBlock (B : Fin l → Fin r → K) : Fin (l ^ d) → Fin (r ^ d) → K :=
  fun x y => ∏ i, B (digits l d x i) (digits r d y i)

/-- The replica block at `(x, y)` is the product over the digit pairs of the block entries. -/
theorem repBlock_apply (B : Fin l → Fin r → K) (x : Fin (l ^ d)) (y : Fin (r ^ d)) :
    repBlock d B x y = ∏ i, B (digits l d x i) (digits r d y i) := rfl

/-- The diagonally gauged replica block is the replica of the gauged block. -/
theorem repTable_mul_repBlock_mul (B : Fin l → Fin r → K) (g : Fin l → K) (h : Fin r → K)
    (x : Fin (l ^ d)) (y : Fin (r ^ d)) :
    repTable d g x * repBlock d B x y * repTable d h y =
      repBlock d (fun a b => g a * B a b * h b) x y := by
  simp only [repTable, replica, repBlock, Finset.prod_mul_distrib]

end Blocks

section Sums

variable {K : Type*} [CommSemiring K] {d : ℕ}

/-- **Separating the sums over the `d` coordinates** (Lemma 41.2): a weighted graph sum over
colour sets equivalent to `d`-tuples, whose kernel and vertex weights are products over the
coordinates, is the product over the coordinates of the weighted graph sums. -/
theorem weightedBaseValue_pi {L₀ R₀ L R : Type*} [Fintype L₀] [Fintype R₀] [Fintype L] [Fintype R]
    (g : GraphCode) (valid : g.Valid) (eL : L ≃ (Fin d → L₀)) (eR : R ≃ (Fin d → R₀))
    (kernel : L₀ → R₀ → K) (left : Fin d → Fin g.leftVertices → L₀ → K)
    (right : Fin d → Fin g.rightVertices → R₀ → K) :
    g.weightedBaseValue valid (fun x y => ∏ i, kernel (eL x i) (eR y i))
        (fun v x => ∏ i, left i v (eL x i)) (fun w y => ∏ i, right i w (eR y i)) =
      ∏ i, g.weightedBaseValue valid kernel (left i) (right i) := by
  classical
  let EL : (Fin d → Fin g.leftVertices → L₀) ≃ (Fin g.leftVertices → L) :=
    (Equiv.piComm fun (_ : Fin d) (_ : Fin g.leftVertices) => L₀).trans
      (Equiv.arrowCongr (Equiv.refl _) eL.symm)
  let ER : (Fin d → Fin g.rightVertices → R₀) ≃ (Fin g.rightVertices → R) :=
    (Equiv.piComm fun (_ : Fin d) (_ : Fin g.rightVertices) => R₀).trans
      (Equiv.arrowCongr (Equiv.refl _) eR.symm)
  have readL (F : Fin d → Fin g.leftVertices → L₀) (v : Fin g.leftVertices) :
      eL (EL F v) = fun i => F i v := by
    simp [EL, Equiv.arrowCongr, Equiv.piComm]
  have readR (F : Fin d → Fin g.rightVertices → R₀) (v : Fin g.rightVertices) :
      eR (ER F v) = fun i => F i v := by
    simp [ER, Equiv.arrowCongr, Equiv.piComm]
  unfold GraphCode.weightedBaseValue
  rw [← EL.sum_comp]
  simp_rw [← ER.sum_comp]
  simp only [readL, readR]
  simp_rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.sum_congr rfl
  intro G _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  · congr 1
    · exact Finset.prod_comm
    · exact Finset.prod_comm
  · exact Finset.prod_comm

/-- **A colour pin on a replica colour** is the product of the pins of its digits. -/
theorem pinIndicator_pi {X X₀ : Type*} [DecidableEq X] [DecidableEq X₀] (e : X ≃ (Fin d → X₀))
    (pin : Option X) (x : X) :
    (pinIndicator pin x : K) = ∏ i, pinIndicator (pin.map fun c => e c i) (e x i) := by
  cases pin with
  | none => simp [pinIndicator]
  | some c =>
    simp only [pinIndicator, Option.map_some]
    rw [Fintype.prod_boole]
    congr 1
    apply propext
    constructor
    · rintro rfl i
      rfl
    · intro h
      exact e.injective (funext h)

/-- A ring homomorphism fixes a colour pin. -/
theorem map_pinIndicator {L : Type*} [CommSemiring L] {X : Type*} [DecidableEq X] (φ : K →+* L)
    (pin : Option X) (x : X) : φ (pinIndicator pin x) = pinIndicator pin x := by
  cases pin with
  | none => simp [pinIndicator]
  | some c =>
    by_cases h : x = c <;> simp [pinIndicator, h]

/-- A ring homomorphism commutes with a weighted graph sum. -/
theorem map_weightedBaseValue {L : Type*} [CommSemiring L] {L₀ R₀ : Type*} [Fintype L₀] [Fintype R₀]
    (φ : K →+* L) (g : GraphCode) (valid : g.Valid) (kernel : L₀ → R₀ → K)
    (left : Fin g.leftVertices → L₀ → K) (right : Fin g.rightVertices → R₀ → K) :
    φ (g.weightedBaseValue valid kernel left right) =
      g.weightedBaseValue valid (fun x y => φ (kernel x y)) (fun v x => φ (left v x))
        (fun w y => φ (right w y)) := by
  unfold GraphCode.weightedBaseValue
  simp only [map_sum, map_mul, map_prod]

end Sums

section Unitary

/-- The positive square root of a power of a natural number is the power of its square root. -/
theorem sqrt_natCast_pow (q d : ℕ) : Real.sqrt ((q ^ d : ℕ) : ℝ) = Real.sqrt q ^ d := by
  rw [Nat.cast_pow, show ((q : ℝ) ^ d) = (Real.sqrt q ^ d) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q)]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)

/-- **The tensor power of a unitary matrix is unitary** (Section 41: the normalized source
becomes `U^{⊗d}`), on the replica colours numbered by their digits. -/
theorem repMatrix_mem_unitary {q : ℕ} (d : ℕ) {U : Fin q → Fin q → ℂ}
    (hU : (show Matrix (Fin q) (Fin q) ℂ from U) ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) :
    (show Matrix (Fin (q ^ d)) (Fin (q ^ d)) ℂ from fun x y => ∏ i, U (digits q d x i) (digits q d y i)) ∈
      unitary (Matrix (Fin (q ^ d)) (Fin (q ^ d)) ℂ) := by
  have hU' : Matrix.of U * star (Matrix.of U) = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have row (a b : Fin q) : ∑ m, U a m * star (U b m) = if a = b then 1 else 0 := by
    have := congrFun (congrFun hU' a) b
    rw [Matrix.mul_apply] at this
    simpa [Matrix.star_apply, Matrix.one_apply] using this
  change Matrix.of (fun x y => ∏ i, U (digits q d x i) (digits q d y i)) ∈
    Matrix.unitaryGroup (Fin (q ^ d)) ℂ
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, Matrix.of_apply, star_prod]
  rw [← (digits q d).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i m => U (digits q d x i) m * star (U (digits q d z i) m))]
  simp only [row]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact (digits q d).injective (funext h)
  · rintro rfl i
    rfl

end Unitary

end SymPlGH.Decision.ReplicaDatum
