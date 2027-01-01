module

public import SymPlGH.Paper.OrderEight.PlanarStrandsPlane

/-!
# The family `Q_g` of order `4^r`: values on plane multigraphs

Colours are pairs `x = (a, k)` of vectors in `𝔽₂^r`. For a function `g : 𝔽₂^r → 𝔽₂` the matrix

  `Q_g((a, k), (b, l)) = (-1)^((a + b)·(k + l) + g(k + l))`

is a real symmetric Hadamard matrix of order `4^r`.

On every multigraph, summing the vectors `a` at the vertices leaves `2^(r|V|)` times a signed count
of the labellings `k : V → 𝔽₂^r` whose coordinates are harmonic (in the kernel of the Laplacian
over `𝔽₂`); the sign of `k` is `(-1)^(∑ₑ g(k(src e) + k(dst e)))`. For `g = 0` every sign is `1`.
For `g(0) = 0` and a plane multigraph every sign is `1` as well: for each nonzero `w ∈ 𝔽₂^r`
the number of edges `e` with `k(src e) + k(dst e) = w` is even. This count is obtained from the
numbers of edges in all the cuts of a nonempty family of harmonic vectors, which are even on a
plane multigraph, by removing coordinates one at a time. So `Q_g` and `Q_0` take the same value
on every plane multigraph, the value `2^(r|V|)` times the number of labellings with harmonic
coordinates.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight Finset

/-- The colours of the family `Q_g`: pairs `(a, k)` of vectors in `𝔽₂^r`. -/
abbrev TwistedQuad.Col (r : ℕ) := (Fin r → ZMod 2) × (Fin r → ZMod 2)

/-- **The matrix `Q_g` of order `4^r`**: `Q_g((a, k), (b, l)) = (-1)^((a + b)·(k + l) + g(k + l))`
on `𝔽₂^r × 𝔽₂^r`. -/
def twistedQuad (r : ℕ) (g : (Fin r → ZMod 2) → ZMod 2) :
    Matrix (TwistedQuad.Col r) (TwistedQuad.Col r) ℤ :=
  fun x y => (-1) ^ (((x.1 + y.1) ⬝ᵥ (x.2 + y.2)) + g (x.2 + y.2)).val

namespace TwistedQuad

/-- The sign `(-1)^z` of a bit. -/
def bitSign (z : ZMod 2) : ℤ := (-1) ^ z.val

theorem bitSign_zero : bitSign 0 = 1 := rfl

theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  revert a b; decide

theorem bitSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, bitSign_add, ih]

theorem bitSign_injective : Function.Injective bitSign := by
  intro a b; revert a b; decide

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- The exponent `(a + b)·(k + l) + g(k + l)` of an entry of `Q_g`. -/
def entryExp {r : ℕ} (g : (Fin r → ZMod 2) → ZMod 2) (x y : Col r) : ZMod 2 :=
  ((x.1 + y.1) ⬝ᵥ (x.2 + y.2)) + g (x.2 + y.2)

theorem twistedQuad_apply {r : ℕ} (g : (Fin r → ZMod 2) → ZMod 2) (x y : Col r) :
    twistedQuad r g x y = bitSign (entryExp g x y) := rfl

theorem exponent_symm {r : ℕ} (g : (Fin r → ZMod 2) → ZMod 2) (x y : Col r) :
    entryExp g x y = entryExp g y x := by
  simp only [entryExp, add_comm x.1, add_comm x.2]

/-- `Q_g` is symmetric. -/
theorem twistedQuad_symm {r : ℕ} (g : (Fin r → ZMod 2) → ZMod 2) (x y : Col r) :
    twistedQuad r g x y = twistedQuad r g y x := by
  rw [twistedQuad_apply, twistedQuad_apply, exponent_symm]

/-- The character sum over `𝔽₂`. -/
theorem sum_sign_mul (s : ZMod 2) : ∑ t : ZMod 2, bitSign (t * s) = if s = 0 then 2 else 0 := by
  revert s; decide

/-- **The character sum over `𝔽₂^r`**: `∑_α (-1)^(α·w)` is `2^r` at `w = 0` and `0` otherwise. -/
theorem sum_sign_dotProduct {r : ℕ} (w : Fin r → ZMod 2) :
    ∑ α : Fin r → ZMod 2, bitSign (α ⬝ᵥ w) = if w = 0 then 2 ^ r else 0 := by
  classical
  have h : ∀ α : Fin r → ZMod 2, bitSign (α ⬝ᵥ w) = ∏ i, bitSign (α i * w i) := fun α => by
    rw [dotProduct, bitSign_sum]
  simp only [h]
  rw [← Fintype.prod_sum (fun i t => bitSign (t * w i))]
  simp only [sum_sign_mul]
  rw [prod_ite_zero, prod_const, card_univ, Fintype.card_fin]
  by_cases hw : w = 0
  · rw [ite_eq_left fun i _ => by rw [hw]; rfl, ite_eq_left hw]
  · rw [ite_eq_right, ite_eq_right hw]
    intro hall
    exact hw (funext fun i => hall i (mem_univ i))

end TwistedQuad

open TwistedQuad

section Values

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- A cut meets a cut as the Laplacian pairing: `∑ₑ (b(src e) + b(dst e)) (a(src e) + a(dst e)) =
∑ᵥ b(v) (L a)(v)`. -/
theorem TwistedQuad.sum_cutVec_mul_cutVec (G : MultiGraph V E) (a b : V → ZMod 2) :
    ∑ e, cutVec G b e * cutVec G a e = ∑ v, b v * laplacian G a v := by
  have h1 : ∀ w : V, ∑ v, b v * (if w = v then (1 : ZMod 2) else 0) = b w := by
    intro w; simp
  simp only [laplacian, ends, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : ∀ v, b v * (((if G.src e = v then (1 : ZMod 2) else 0) +
      (if G.dst e = v then 1 else 0)) * (a (G.src e) + a (G.dst e))) =
      (b v * (if G.src e = v then (1 : ZMod 2) else 0) +
        b v * (if G.dst e = v then 1 else 0)) * (a (G.src e) + a (G.dst e)) := fun v => by ring
  rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.sum_mul, Finset.sum_add_distrib, h1, h1]
  rfl

/-- The Laplacian of a labelling `k : V → 𝔽₂^r`, coordinate by coordinate. -/
def TwistedQuad.laplacianVec {r : ℕ} (G : MultiGraph V E) (k : V → Fin r → ZMod 2) (v : V) :
    Fin r → ZMod 2 :=
  fun i => laplacian G (fun u => k u i) v

theorem TwistedQuad.sum_dotProduct_eq {r : ℕ} (G : MultiGraph V E) (a k : V → Fin r → ZMod 2) :
    ∑ e, (a (G.src e) + a (G.dst e)) ⬝ᵥ (k (G.src e) + k (G.dst e)) =
      ∑ v, a v ⬝ᵥ laplacianVec G k v := by
  simp only [dotProduct, laplacianVec]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v i => a v i * laplacian G (fun u => k u i) v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TwistedQuad.sum_cutVec_mul_cutVec G (fun u => k u i) (fun u => a u i)]
  rfl

omit [Fintype V] in
theorem TwistedQuad.laplacianVec_eq_zero_iff {r : ℕ} (G : MultiGraph V E)
    (k : V → Fin r → ZMod 2) :
    (∀ v, laplacianVec G k v = 0) ↔ ∀ i, IsHarmonic G (fun v => k v i) := by
  constructor
  · intro h i
    funext v
    exact congrFun (h v) i
  · intro h v
    funext i
    exact congrFun (h i) v

open scoped Classical in
/-- **Summing the vectors `a`.** On any multigraph, the value of `Q_g` is `2^(r|V|)` times the
sum, over the labellings `k : V → 𝔽₂^r` with harmonic coordinates, of
`(-1)^(∑ₑ g(k(src e) + k(dst e)))`. -/
theorem partitionFunction_twistedQuad_eq_sum {r : ℕ} (G : MultiGraph V E)
    (g : (Fin r → ZMod 2) → ZMod 2) :
    partitionFunction G (twistedQuad r g) = ∑ k : V → Fin r → ZMod 2,
      if ∀ i, IsHarmonic G (fun v => k v i) then
        2 ^ (r * Fintype.card V) * bitSign (∑ e, g (k (G.src e) + k (G.dst e))) else 0 := by
  rw [partitionFunction, ← (Equiv.arrowProdEquivProdArrow V _ _).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm (a : V → Fin r → ZMod 2) :
      ∏ e, twistedQuad r g ((Equiv.arrowProdEquivProdArrow V _ _).symm (a, k) (G.src e))
          ((Equiv.arrowProdEquivProdArrow V _ _).symm (a, k) (G.dst e)) =
        (∏ v, bitSign (a v ⬝ᵥ laplacianVec G k v)) *
          bitSign (∑ e, g (k (G.src e) + k (G.dst e))) := by
    simp only [twistedQuad_apply, entryExp, Equiv.arrowProdEquivProdArrow,
      Equiv.coe_fn_symm_mk]
    rw [← bitSign_sum, ← bitSign_sum, ← bitSign_add, ← TwistedQuad.sum_dotProduct_eq G a k,
      ← Finset.sum_add_distrib]
  simp only [hterm, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun v α => bitSign (α ⬝ᵥ laplacianVec G k v))]
  simp only [sum_sign_dotProduct]
  rw [prod_ite_zero, prod_const, card_univ, ← pow_mul]
  by_cases hk : ∀ i, IsHarmonic G (fun v => k v i)
  · have hv := (TwistedQuad.laplacianVec_eq_zero_iff G k).mpr hk
    rw [ite_eq_left fun v _ => hv v, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right, zero_mul]
    intro hv
    exact hk ((TwistedQuad.laplacianVec_eq_zero_iff G k).mp fun v => hv v (mem_univ v))

/-- **The value of `Q_0`**: on every multigraph, `2^(r|V|)` times the number of labellings
`k : V → 𝔽₂^r` all of whose coordinates are harmonic. -/
theorem partitionFunction_twistedQuad_zero {r : ℕ} (G : MultiGraph V E) :
    partitionFunction G (twistedQuad r 0) =
      2 ^ (r * Fintype.card V) * Nat.card {k : V → Fin r → ZMod 2 // ∀ i,
        IsHarmonic G (fun v => k v i)} := by
  classical
  rw [partitionFunction_twistedQuad_eq_sum]
  simp only [Pi.zero_apply, Finset.sum_const_zero, bitSign_zero, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end Values

/-! ### The parity of the edge labels on plane multigraphs -/

section Plane

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- The label `k(src e) + k(dst e)` of an edge: its coordinates are the cut vectors of the
coordinates of `k`. -/
def TwistedQuad.edgeLabel {r : ℕ} (G : MultiGraph V E) (k : V → Fin r → ZMod 2) (e : E) :
    Fin r → ZMod 2 :=
  fun i => cutVec G (fun v => k v i) e

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem TwistedQuad.edgeLabel_eq {r : ℕ} (G : MultiGraph V E) (k : V → Fin r → ZMod 2) (e : E) :
    edgeLabel G k e = k (G.src e) + k (G.dst e) := rfl

/-- In a plane multigraph with a labelling by harmonic coordinates, the number of edges whose label
is `1` on a nonempty set `S` of coordinates and `0` on a set `Z` disjoint from it is even. -/
theorem TwistedQuad.even_card_edgeLabel {r : ℕ} {G : MultiGraph V E} (hG : G.IsPlane)
    {k : V → Fin r → ZMod 2} (hk : ∀ i, IsHarmonic G (fun v => k v i)) (Z : Finset (Fin r)) :
    ∀ S : Finset (Fin r), S.Nonempty → Disjoint S Z →
      Even (univ.filter fun e => (∀ i ∈ S, edgeLabel G k e i = 1) ∧
        ∀ i ∈ Z, edgeLabel G k e i = 0).card := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro S hS _
    have : Nonempty S := hS.to_subtype
    have h := even_card_cut_all_of_isPlane hG (ι := S) (fun j v => k v j.1) fun j => hk j.1
    convert h using 2
    ext e
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true, edgeLabel, Subtype.forall]
  | insert j Z hj ih =>
    intro S hS hdisj
    have hjS : j ∉ S := fun h => Finset.disjoint_left.mp hdisj h (mem_insert_self j Z)
    have hSZ : Disjoint S Z := Finset.disjoint_of_subset_right (subset_insert j Z) hdisj
    have hSZ' : Disjoint (insert j S) Z := by
      rw [Finset.disjoint_insert_left]; exact ⟨hj, hSZ⟩
    have h1 := ih S hS hSZ
    have h2 := ih (insert j S) (Finset.insert_nonempty j S) hSZ'
    set A := univ.filter fun e => (∀ i ∈ S, edgeLabel G k e i = 1) ∧
      ∀ i ∈ Z, edgeLabel G k e i = 0
    have hsplit := Finset.card_filter_add_card_filter_not (s := A)
      (p := fun e => edgeLabel G k e j = 0)
    have hA0 : A.filter (fun e => edgeLabel G k e j = 0) = univ.filter fun e =>
        (∀ i ∈ S, edgeLabel G k e i = 1) ∧ ∀ i ∈ insert j Z, edgeLabel G k e i = 0 := by
      ext e
      simp only [A, mem_filter, mem_univ, true_and, Finset.forall_mem_insert]
      tauto
    have hA1 : A.filter (fun e => ¬ edgeLabel G k e j = 0) = univ.filter fun e =>
        (∀ i ∈ insert j S, edgeLabel G k e i = 1) ∧ ∀ i ∈ Z, edgeLabel G k e i = 0 := by
      ext e
      simp only [A, mem_filter, mem_univ, true_and, Finset.forall_mem_insert]
      have hc := zmod2_cases (edgeLabel G k e j)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨hc.resolve_left h3, h1⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h2, h3⟩, by rw [h1]; decide⟩
    rw [hA0, hA1] at hsplit
    rw [← hsplit] at h1
    exact (Nat.even_add.mp h1).mpr h2

/-- In a plane multigraph with a labelling by harmonic coordinates, every nonzero label is carried
by an even number of edges. -/
theorem TwistedQuad.even_card_edgeLabel_eq {r : ℕ} {G : MultiGraph V E} (hG : G.IsPlane)
    {k : V → Fin r → ZMod 2} (hk : ∀ i, IsHarmonic G (fun v => k v i)) {w : Fin r → ZMod 2}
    (hw : w ≠ 0) : Even (univ.filter fun e => edgeLabel G k e = w).card := by
  classical
  have hS : (univ.filter fun i => w i = 1).Nonempty := by
    by_contra h
    apply hw
    funext i
    have := zmod2_cases (w i)
    rcases this with h0 | h1
    · exact h0
    · exact absurd ⟨i, by simp [h1]⟩ h
  have hdisj : Disjoint (univ.filter fun i => w i = 1) (univ.filter fun i => w i = 0) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h0
    rw [h1] at h0
    exact one_ne_zero h0
  have h := even_card_edgeLabel hG hk _ _ hS hdisj
  convert h using 2
  ext e
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl
    exact ⟨fun i hi => hi, fun i hi => hi⟩
  · rintro ⟨h1, h0⟩
    funext i
    rcases zmod2_cases (w i) with hi | hi
    · rw [hi]; exact h0 i hi
    · rw [hi]; exact h1 i hi

/-- **The planar parity for `Q_g`.** In a plane multigraph with a labelling `k` by harmonic
coordinates, `∑ₑ g(k(src e) + k(dst e)) = 0` for every `g` with `g(0) = 0`. -/
theorem TwistedQuad.sum_edgeLabel_eq_zero {r : ℕ} {G : MultiGraph V E} (hG : G.IsPlane)
    {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0)
    {k : V → Fin r → ZMod 2} (hk : ∀ i, IsHarmonic G (fun v => k v i)) :
    ∑ e, g (k (G.src e) + k (G.dst e)) = 0 := by
  classical
  simp only [← edgeLabel_eq]
  rw [← Finset.sum_fiberwise (s := univ) (g := edgeLabel G k)]
  refine Finset.sum_eq_zero fun w _ => ?_
  have hc : ∑ e ∈ univ.filter (fun e => edgeLabel G k e = w), g (edgeLabel G k e) =
      ∑ e ∈ univ.filter (fun e => edgeLabel G k e = w), g w :=
    Finset.sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
  rw [hc, Finset.sum_const]
  by_cases hw : w = 0
  · rw [hw, hg, smul_zero]
  · obtain ⟨m, hm⟩ := even_card_edgeLabel_eq hG hk hw
    rw [hm, add_smul]
    exact CharTwo.add_self_eq_zero _

/-- **Planar values of `Q_g`.** For `g(0) = 0`, `Q_g` and `Q_0` take the same value on every plane
multigraph. -/
theorem partitionFunction_twistedQuad_eq_of_isPlane {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hg : g 0 = 0) (G : MultiGraph V E) (hG : G.IsPlane) :
    partitionFunction G (twistedQuad r g) = partitionFunction G (twistedQuad r 0) := by
  classical
  rw [partitionFunction_twistedQuad_eq_sum, partitionFunction_twistedQuad_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [TwistedQuad.sum_edgeLabel_eq_zero hG hg hk]
    simp
  · rfl

/-- **Planar values of `Q_g`, closed form.** For `g(0) = 0`, the value of `Q_g` on a plane
multigraph is `2^(r|V|)` times the number of labellings `k : V → 𝔽₂^r` all of whose coordinates
are harmonic. -/
theorem partitionFunction_twistedQuad_of_isPlane {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hg : g 0 = 0) (G : MultiGraph V E) (hG : G.IsPlane) :
    partitionFunction G (twistedQuad r g) =
      2 ^ (r * Fintype.card V) * Nat.card {k : V → Fin r → ZMod 2 // ∀ i,
        IsHarmonic G (fun v => k v i)} := by
  rw [partitionFunction_twistedQuad_eq_of_isPlane hg G hG, partitionFunction_twistedQuad_zero]

end Plane

end SymPlGH.Paper
