module

public import SymPlGH.Decision.ReplicaDatum.Tables
public import SymPlGH.Decision.Mixed.Replica

/-!
# Replicated tables, blocks and weighted sums through digit maps

Section 41, the synchronised power: each colour is replaced by a `d`-tuple and each generator `G` over
`K = ℚ(ζ_N)` by the grouped product `⊗_i σ_{λ_i}(G)`, so that the table of a diagram is
`R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))`: the sum over internal tuples separates into `d` sums and each embedding
preserves sums and products. On roots of unity and zero, digit `i` reads `z ↦ z^{λ_i}`, a monoid-with-zero map
that is not a ring map on arbitrary field elements; the sums are identified with the twists of the original sums in
`ℚ(ζ_N)`.

* `repTableBy ψ f`, `repBlockBy ψ B`: the replica table and block through digit maps `ψ : Fin d → (K →*₀ K')`;
  products, inverses, normalizations by gauges, roots of unity, graded products and framed families pass to the
  replica as for one homomorphism (`gradedProductTable_of_repBy`, `mem_framedProductTableFinset_map_repTableBy`).
* `weightedBaseValue_piBy`: a weighted graph sum whose kernel and vertex weights are digit-indexed products is the
  product over the digits of the weighted sums.
* `weightedBaseValue_twist`: at a kernel and weights in `μ_N ∪ {0}`, the weighted sum of the `a`-th powers is the
  twist `σ_a` of the weighted sum, read in `ℚ(ζ_N)`.
* `digitProduct_mem_unitary`: the digit product of unitary matrices is unitary, over any numbering of the replica
  colours by digit tuples (`repMatrixBy_mem_unitary` at the digits); `unitary_pow_of_unitary`: a
  normalized Hadamard matrix with entries in `μ_N` stays unitary after the entrywise `a`-th power, `a` coprime to `N`
  (Section 41: each factor of `H_λ` has entries in `μ_h` and satisfies the image of `HH^*=qI`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted SymPlGH.Decision.Arithmetic
open scoped BigOperators

/-! ### Tables -/

section Tables

variable {K K' : Type*} {q d : ℕ}

/-- **The replica table through digit maps**: at a replica colour, the product over the digits of the digit map of
the value at the digit. -/
def repTableBy [MonoidWithZero K] [CommMonoidWithZero K'] (ψ : Fin d → K →*₀ K') (f : Fin q → K) :
    Fin (q ^ d) → K' :=
  fun x => ∏ i, ψ i (f (digits q d x i))

/-- The mixed replica table at `x` is the product over the digits of `x` of the twisted entries. -/
theorem repTableBy_apply [MonoidWithZero K] [CommMonoidWithZero K'] (ψ : Fin d → K →*₀ K') (f : Fin q → K)
    (x : Fin (q ^ d)) : repTableBy ψ f x = ∏ i, ψ i (f (digits q d x i)) := rfl

/-- The replicated constant one table is one. -/
@[simp] theorem repTableBy_one [MonoidWithZero K] [CommMonoidWithZero K'] (ψ : Fin d → K →*₀ K') :
    repTableBy ψ (1 : Fin q → K) = 1 := by
  funext x
  simp [repTableBy]

/-- The mixed replica table is multiplicative. -/
theorem repTableBy_mul [CommMonoidWithZero K] [CommMonoidWithZero K'] (ψ : Fin d → K →*₀ K')
    (f g : Fin q → K) : repTableBy ψ (f * g) = repTableBy ψ f * repTableBy ψ g := by
  funext x
  simp [repTableBy, Finset.prod_mul_distrib]

/-- A zero table stays zero at a positive number of digits. -/
theorem repTableBy_zero [MonoidWithZero K] [CommMonoidWithZero K'] (ψ : Fin d → K →*₀ K') (hd : 0 < d) :
    repTableBy ψ (0 : Fin q → K) = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp)

/-- Gauge normalization commutes with replication through digit maps. -/
theorem repTableBy_framedNormalizedTable [Field K] [Field K'] (ψ : Fin d → K →*₀ K') (gauge f : Fin q → K)
    (degree : ℕ) :
    framedNormalizedTable (repTableBy ψ gauge) (repTableBy ψ f) degree =
      repTableBy ψ (framedNormalizedTable gauge f degree) := by
  funext x
  simp only [framedNormalizedTable, repTableBy, map_mul, map_pow, map_inv₀, Finset.prod_mul_distrib,
    Finset.prod_pow, Finset.prod_inv_distrib]

/-- A monoid-with-zero map keeps a value zero or a root of the same order. -/
theorem rootOrZero_mapBy [MonoidWithZero K] [MonoidWithZero K'] (ψ : K →*₀ K') {a : K} {order : ℕ}
    (h : a = 0 ∨ a ^ order = 1) : ψ a = 0 ∨ ψ a ^ order = 1 := by
  rcases h with h | h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rw [← map_pow, h, map_one])

/-- The entries of a replicated root-or-zero table are zero or roots of the same order. -/
theorem repTableBy_rootOrZero [Field K] [Field K'] (ψ : Fin d → K →*₀ K') {f : Fin q → K} {order : ℕ}
    (hf : ∀ x, f x = 0 ∨ f x ^ order = 1) (x : Fin (q ^ d)) :
    repTableBy ψ f x = 0 ∨ repTableBy ψ f x ^ order = 1 := by
  rw [repTableBy_apply]
  refine Finset.prod_induction _ (fun a : K' => a = 0 ∨ a ^ order = 1) (fun a b ha hb => ?_) ?_ ?_
  · exact rootOrZeroValues_mul order ha hb
  · exact Or.inr (one_pow _)
  · intro i _
    exact rootOrZero_mapBy (ψ i) (hf _)

/-- A replicated table of finite-order gauge entries has the same period. -/
theorem repTableBy_pow_eq_one [MonoidWithZero K] [CommMonoidWithZero K'] (ψ : Fin d → K →*₀ K')
    {f : Fin q → K} {period : ℕ} (hf : ∀ x, f x ^ period = 1) (x : Fin (q ^ d)) :
    repTableBy ψ f x ^ period = 1 := by
  rw [repTableBy_apply, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by rw [← map_pow, hf, map_one]

/-- **Products of replicated fields are replicated products**, through digit maps. -/
theorem gradedProductTable_of_repBy [Field K] [Field K'] (ψ : Fin d → K →*₀ K')
    {fields : List (Fin q → K)} {fields' : List (Fin (q ^ d) → K')}
    (σ : Fin fields'.length → Fin fields.length) (h : ∀ μ, fields'.get μ = repTableBy ψ (fields.get (σ μ)))
    (word : List (Fin fields'.length)) :
    gradedProductTable fields' word = repTableBy ψ (gradedProductTable fields (word.map σ)) := by
  induction word with
  | nil =>
    funext x
    simp [gradedProductTable, repTableBy]
  | cons μ rest ih =>
    change fields'.get μ * gradedProductTable fields' rest =
      repTableBy ψ (fields.get (σ μ) * gradedProductTable fields (rest.map σ))
    rw [ih, h, ← repTableBy_mul]

/-- The graded product families of the replicated fields are the replicas of the graded product families of the
fields, at the same residues. -/
theorem mem_gradedProductTableFinset_map_repTableBy [Field K] [Field K'] (ψ : Fin d → K →*₀ K')
    (fields : List (Fin q → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (grade' : Fin (fields.map (repTableBy ψ)).length → Fin order)
    (hgrade : ∀ μ, grade' μ = grade (Fin.cast (List.length_map _) μ))
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (hfields' : ∀ mark : Fin (fields.map (repTableBy ψ)).length, ∀ x,
      (fields.map (repTableBy ψ)).get mark x = 0 ∨ (fields.map (repTableBy ψ)).get mark x ^ rootOrder = 1)
    (residue : Fin order) (t : Fin (q ^ d) → K') :
    t ∈ gradedProductTableFinset (fields.map (repTableBy ψ)) order horder grade' rootOrder hrootOrder hfields'
        residue ↔
      ∃ s ∈ gradedProductTableFinset fields order horder grade rootOrder hrootOrder hfields residue,
        t = repTableBy ψ s := by
  have hget : ∀ μ, (fields.map (repTableBy ψ)).get μ =
      repTableBy ψ (fields.get (Fin.cast (List.length_map _) μ)) := by
    intro μ
    simp [List.get_eq_getElem]
  simp only [mem_gradedProductTableFinset_iff]
  constructor
  · rintro ⟨word, hres, rfl⟩
    refine ⟨_, ⟨word.map (Fin.cast (List.length_map _)), ?_, rfl⟩,
      gradedProductTable_of_repBy ψ _ hget word⟩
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
      rw [gradedProductTable_of_repBy ψ _ hget, List.map_map, hw]

/-- **The framed families of the replicated fields** (Section 42: there is one original label, including field
choice, placement and charge, at each occurrence): under the replicated gauge, the finite framed family of the
replicated fields at each residue consists of the replicas of the framed family of the fields at that residue. -/
theorem mem_framedProductTableFinset_map_repTableBy [Field K] [Field K'] (ψ : Fin d → K →*₀ K')
    (fields : List (Fin q → K)) (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (grade' : Fin (fields.map (repTableBy ψ)).length → Fin order)
    (hgrade : ∀ μ, grade' μ = grade (Fin.cast (List.length_map _) μ))
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (hfields' : ∀ mark : Fin (fields.map (repTableBy ψ)).length, ∀ x,
      (fields.map (repTableBy ψ)).get mark x = 0 ∨ (fields.map (repTableBy ψ)).get mark x ^ rootOrder = 1)
    (gauge : Fin q → K) (period framedOrder : ℕ) (residue : Fin framedOrder) (t : Fin (q ^ d) → K') :
    t ∈ framedProductTableFinset (fields.map (repTableBy ψ)) order horder grade' rootOrder hrootOrder hfields'
        (repTableBy ψ gauge) period framedOrder residue ↔
      ∃ s ∈ framedProductTableFinset fields order horder grade rootOrder hrootOrder hfields gauge
        period framedOrder residue, t = repTableBy ψ s := by
  unfold framedProductTableFinset
  rw [mem_framedResidueTables_iff]
  constructor
  · rintro ⟨degree, hdegree, original, horiginal, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (mem_gradedProductTableFinset_map_repTableBy ψ fields order horder grade
      grade' hgrade rootOrder hrootOrder hfields hfields' _ original).mp horiginal
    refine ⟨framedNormalizedTable gauge s degree.val,
      (mem_framedResidueTables_iff _ _ _ _ _ _ _ _).mpr ⟨degree, hdegree, s, hs, rfl⟩, ?_⟩
    exact repTableBy_framedNormalizedTable ψ gauge s degree.val
  · rintro ⟨_, hmem, rfl⟩
    obtain ⟨degree, hdegree, s, hs, rfl⟩ := (mem_framedResidueTables_iff _ _ _ _ _ _ _ _).mp hmem
    refine ⟨degree, hdegree, repTableBy ψ s, ?_, (repTableBy_framedNormalizedTable ψ gauge s degree.val).symm⟩
    exact (mem_gradedProductTableFinset_map_repTableBy ψ fields order horder grade grade' hgrade
      rootOrder hrootOrder hfields hfields' _ _).mpr ⟨s, hs, rfl⟩

end Tables

/-! ### Blocks -/

section Blocks

variable {K K' : Type*} {d l r : ℕ}

/-- **The replica block through digit maps**: the product over the digits of the digit map of the block at the
digits of both replica colours. -/
def repBlockBy [MonoidWithZero K] [CommMonoidWithZero K'] (ψ : Fin d → K →*₀ K') (B : Fin l → Fin r → K) :
    Fin (l ^ d) → Fin (r ^ d) → K' :=
  fun x y => ∏ i, ψ i (B (digits l d x i) (digits r d y i))

/-- The diagonally gauged replica block is the replica of the gauged block. -/
theorem repTableBy_mul_repBlockBy_mul [CommMonoidWithZero K] [CommMonoidWithZero K'] (ψ : Fin d → K →*₀ K')
    (B : Fin l → Fin r → K) (g : Fin l → K) (h : Fin r → K) (x : Fin (l ^ d)) (y : Fin (r ^ d)) :
    repTableBy ψ g x * repBlockBy ψ B x y * repTableBy ψ h y =
      repBlockBy ψ (fun a b => g a * B a b * h b) x y := by
  simp only [repTableBy, repBlockBy, map_mul, Finset.prod_mul_distrib]

end Blocks

/-! ### Weighted sums -/

section Sums

variable {K : Type*} [CommSemiring K] {d : ℕ}

/-- **Separating the sums over the `d` coordinates** with digit-indexed tables (for Theorem 41.3): a weighted graph sum
over colour sets equivalent to `d`-tuples, whose kernel and vertex weights are products over the digits of
digit-indexed tables, is the product over the digits of the weighted graph sums. -/
theorem weightedBaseValue_piBy {L₀ R₀ L R : Type*} [Fintype L₀] [Fintype R₀] [Fintype L] [Fintype R]
    (g : GraphCode) (valid : g.Valid) (eL : L ≃ (Fin d → L₀)) (eR : R ≃ (Fin d → R₀))
    (kernel : Fin d → L₀ → R₀ → K) (left : Fin d → Fin g.leftVertices → L₀ → K)
    (right : Fin d → Fin g.rightVertices → R₀ → K) :
    g.weightedBaseValue valid (fun x y => ∏ i, kernel i (eL x i) (eR y i))
        (fun v x => ∏ i, left i v (eL x i)) (fun w y => ∏ i, right i w (eR y i)) =
      ∏ i, g.weightedBaseValue valid (kernel i) (left i) (right i) := by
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

variable {N : ℕ}

/-- The values of a weighted graph sum with kernel and weights in `ℚ(ζ_N)` lie in `ℚ(ζ_N)`. -/
theorem weightedBaseValue_mem_cycField {L₀ R₀ : Type*} [Fintype L₀] [Fintype R₀] (g : GraphCode)
    (valid : g.Valid) (kernel : L₀ → R₀ → ℂ) (left : Fin g.leftVertices → L₀ → ℂ)
    (right : Fin g.rightVertices → R₀ → ℂ) (hk : ∀ x y, kernel x y ∈ cycField N)
    (hl : ∀ v x, left v x ∈ cycField N) (hr : ∀ w y, right w y ∈ cycField N) :
    g.weightedBaseValue valid kernel left right ∈ cycField N := by
  unfold GraphCode.weightedBaseValue
  exact sum_mem fun _ _ => sum_mem fun _ _ =>
    mul_mem (mul_mem (prod_mem fun _ _ => hk _ _) (prod_mem fun _ _ => hl _ _)) (prod_mem fun _ _ => hr _ _)

/-- **The weighted sum of the `a`-th powers is the twist of the weighted sum** (Section 41: each embedding
preserves sums and products; on roots, including a zero option, digit `i` reads `z^{λ_i}`): at a kernel and weights
in `μ_N ∪ {0}`, any element `w` of `ℚ(ζ_N)` reading the weighted sum has `σ_a(w)` reading the weighted sum of the
`a`-th powers. -/
theorem weightedBaseValue_twist (hN : 0 < N) {a : ℕ} (ha : a.Coprime N) (ha0 : 0 < a) {L₀ R₀ : Type*}
    [Fintype L₀] [Fintype R₀] (g : GraphCode) (valid : g.Valid) (kernel : L₀ → R₀ → ℂ)
    (left : Fin g.leftVertices → L₀ → ℂ) (right : Fin g.rightVertices → R₀ → ℂ)
    (hk : ∀ x y, kernel x y = 0 ∨ kernel x y ^ N = 1) (hl : ∀ v x, left v x = 0 ∨ left v x ^ N = 1)
    (hr : ∀ w y, right w y = 0 ∨ right w y ^ N = 1) (w : cycField N)
    (hw : (w : ℂ) = g.weightedBaseValue valid kernel left right) :
    ((cycTwist N a w : cycField N) : ℂ) =
      g.weightedBaseValue valid (fun x y => kernel x y ^ a) (fun v x => left v x ^ a)
        (fun v y => right v y ^ a) := by
  let lift : ∀ z : ℂ, z = 0 ∨ z ^ N = 1 → cycField N := fun z hz => ⟨z, mem_cycField_of_rootOrZero hN hz⟩
  let k₀ : L₀ → R₀ → cycField N := fun x y => lift _ (hk x y)
  let l₀ : Fin g.leftVertices → L₀ → cycField N := fun v x => lift _ (hl v x)
  let r₀ : Fin g.rightVertices → R₀ → cycField N := fun v y => lift _ (hr v y)
  have root : ∀ (z : ℂ) (hz : z = 0 ∨ z ^ N = 1), lift z hz = 0 ∨ lift z hz ^ N = 1 := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr (Subtype.ext (by simpa using hz))
  have hcoe : ((g.weightedBaseValue valid k₀ l₀ r₀ : cycField N) : ℂ) =
      g.weightedBaseValue valid kernel left right :=
    map_weightedBaseValue (cycField N).val.toRingHom g valid k₀ l₀ r₀
  have hw' : w = g.weightedBaseValue valid k₀ l₀ r₀ := Subtype.ext (hw.trans hcoe.symm)
  rw [hw']
  have htw := map_weightedBaseValue (cycTwist N a).toRingHom g valid k₀ l₀ r₀
  change cycTwist N a (g.weightedBaseValue valid k₀ l₀ r₀) = _ at htw
  rw [htw]
  have hpow : ∀ (z : ℂ) (hz : z = 0 ∨ z ^ N = 1), (cycTwist N a).toRingHom (lift z hz) = lift z hz ^ a :=
    fun z hz => cycTwist_rootOrZero hN ha ha0 (root z hz)
  simp only [k₀, l₀, r₀, hpow]
  exact map_weightedBaseValue (cycField N).val.toRingHom g valid _ _ _

end Sums

/-! ### Unitarity -/

section Unitary

/-- **The digit product of unitary matrices is unitary**, over any numbering `e` of the replica colours by digit
tuples (Section 41: the grouped product of the digit generators). -/
theorem digitProduct_mem_unitary {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] {d : ℕ}
    (e : C' ≃ (Fin d → C)) {U : Fin d → Matrix C C ℂ} (hU : ∀ t, U t ∈ unitary (Matrix C C ℂ)) :
    (Matrix.of fun X Y : C' => ∏ t, U t (e X t) (e Y t)) ∈ unitary (Matrix C' C' ℂ) := by
  have row (t : Fin d) (a b : C) : ∑ m, U t a m * star (U t b m) = if a = b then 1 else 0 := by
    have hU' : U t * star (U t) = 1 := Matrix.mem_unitaryGroup_iff.mp (hU t)
    have h := congrFun (congrFun hU' a) b
    rw [Matrix.mul_apply] at h
    simpa [Matrix.star_apply, Matrix.one_apply] using h
  change Matrix.of (fun X Y : C' => ∏ t, U t (e X t) (e Y t)) ∈ Matrix.unitaryGroup C' ℂ
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext X Z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, Matrix.of_apply, star_prod]
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t m => U t (e X t) m * star (U t (e Z t) m))]
  simp only [row]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact e.injective (funext h)
  · rintro rfl t
    rfl

/-- **The digit product of unitary matrices is unitary**, on the replica colours numbered by their digits. -/
theorem repMatrixBy_mem_unitary {q d : ℕ} {U : Fin d → Fin q → Fin q → ℂ}
    (hU : ∀ i, (show Matrix (Fin q) (Fin q) ℂ from U i) ∈ unitary (Matrix (Fin q) (Fin q) ℂ)) :
    (show Matrix (Fin (q ^ d)) (Fin (q ^ d)) ℂ from
      fun x y => ∏ i, U i (digits q d x i) (digits q d y i)) ∈ unitary (Matrix (Fin (q ^ d)) (Fin (q ^ d)) ℂ) :=
  digitProduct_mem_unitary (digits q d) hU

/-- **A twisted normalized Hadamard matrix is unitary** (Section 41: each factor of `H_λ` has entries in `μ_h`
and satisfies the image of `HH^*=qI`): if `(√q)⁻¹ H` is unitary and the entries of `H` are `N`-th roots of unity,
then `(√q)⁻¹ H^{∘a}` is unitary for `a` coprime to `N`. -/
theorem unitary_pow_of_unitary {q N : ℕ} (hN : 0 < N) {a : ℕ} (ha : a.Coprime N)
    {H : Fin q → Fin q → ℂ} (hH : ∀ x y, H x y ^ N = 1)
    (hU : (show Matrix (Fin q) (Fin q) ℂ from fun x y => (Real.sqrt q : ℂ)⁻¹ * H x y) ∈
      unitary (Matrix (Fin q) (Fin q) ℂ)) :
    (show Matrix (Fin q) (Fin q) ℂ from fun x y => (Real.sqrt q : ℂ)⁻¹ * H x y ^ a) ∈
      unitary (Matrix (Fin q) (Fin q) ℂ) := by
  have hs : ((Real.sqrt q : ℂ)⁻¹) * star ((Real.sqrt q : ℂ)⁻¹) = (q : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  have hq : (q : ℂ) ≠ 0 ∨ IsEmpty (Fin q) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact Or.inr inferInstance
    · exact Or.inl (Nat.cast_ne_zero.mpr hq.ne')
  -- the Gram of `H` is `q I`
  have gram : ∀ x z, ∑ y, H x y * star (H z y) = if x = z then (q : ℂ) else 0 := by
    intro x z
    have hU' : Matrix.of (fun x y => (Real.sqrt q : ℂ)⁻¹ * H x y) *
        star (Matrix.of (fun x y => (Real.sqrt q : ℂ)⁻¹ * H x y)) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hU
    have e := congrFun (congrFun hU' x) z
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, star_mul', Matrix.one_apply] at e
    have e' : (q : ℂ)⁻¹ * ∑ y, H x y * star (H z y) = if x = z then 1 else 0 := by
      rw [← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hs]
      ring
    rcases hq with hq | hq
    · have e'' := congrArg (fun t => (q : ℂ) * t) e'
      simp only [← mul_assoc, mul_inv_cancel₀ hq, one_mul] at e''
      rw [e'']
      split_ifs <;> simp
    · exact (IsEmpty.false x).elim
  -- the terms are roots of unity, so the twist raises them to the power `a`
  have term : ∀ x z y, (H x y * star (H z y)) ^ N = 1 := by
    intro x z y
    rw [mul_pow, ← star_pow, hH, hH, star_one, one_mul]
  have gram' : ∀ x z, ∑ y, (H x y * star (H z y)) ^ a = if x = z then (q : ℂ) else 0 := by
    intro x z
    let t : Fin q → cycField N := fun y => ⟨_, mem_cycField hN (term x z y)⟩
    have hsum : ((∑ y, t y : cycField N) : ℂ) = if x = z then (q : ℂ) else 0 := by
      rw [← gram x z]
      exact map_sum (cycField N).val.toRingHom _ _
    have hsum' : (∑ y, t y : cycField N) = algebraMap ℚ (cycField N) (if x = z then (q : ℚ) else 0) := by
      apply Subtype.ext
      rw [hsum]
      split_ifs <;> simp
    have htw := congrArg (fun u : cycField N => ((cycTwist N a u : cycField N) : ℂ)) hsum'
    simp only [AlgHom.commutes, map_sum] at htw
    rw [show (∑ y, (H x y * star (H z y)) ^ a) = ((∑ y, (t y) ^ a : cycField N) : ℂ) by
      rw [show ((∑ y, (t y) ^ a : cycField N) : ℂ) = ∑ y, (((t y) ^ a : cycField N) : ℂ) from
        map_sum (cycField N).val.toRingHom _ _]
      rfl]
    have hpow : ∀ y, cycTwist N a (t y) = t y ^ a := fun y =>
      cycTwist_root hN ha (Subtype.ext (by simpa [t] using term x z y))
    simp only [hpow] at htw
    rw [htw]
    split_ifs <;> simp
  change Matrix.of (fun x y => (Real.sqrt q : ℂ)⁻¹ * H x y ^ a) ∈ Matrix.unitaryGroup (Fin q) ℂ
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext x z
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
  have e : ∀ y, (Real.sqrt q : ℂ)⁻¹ * H x y ^ a * star ((Real.sqrt q : ℂ)⁻¹ * H z y ^ a) =
      (q : ℂ)⁻¹ * (H x y * star (H z y)) ^ a := by
    intro y
    rw [star_mul', ← hs, mul_pow, star_pow]
    ring
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, gram' x z]
  rcases hq with hq | hq
  · split_ifs
    · exact inv_mul_cancel₀ hq
    · exact mul_zero _
  · exact (IsEmpty.false x).elim

end Unitary

end SymPlGH.Decision.ReplicaDatum
