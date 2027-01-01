module

public import SymPlGH.Decision.Spaces.Pair.EmbeddedTuples
public import SymPlGH.Decision.Spaces.Pair.ReferenceProducts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tuple bound from one reference with representatives through an embedding (Lemma 42.3 and Theorem 44.4)

Lemma 42.3 (the all-pairs product conditions reduced to joins with one reference and the insertion) and
Theorem 44.4 (`T_0^*T_u` is drawn by joining the full maps at their common output support …, and the
single joins and the insertion have representatives over `ℚ(ζ_h)`).

The two reductions combine: the all-pairs closure of a family of supported partial isometries is the closure of the
one-reference joins `t ≫ adj r` (`tupleClosure_eq_referenceWords`), and the conjugation by a matrix `E` isometric on
the common support is multiplicative there (`conj_mul_of`). So representatives through `E` are needed only for the
one-reference joins, and for one column of the insertion.

* `BimCat.ncard_le_of_reference_emb`: **a family of full transports with representatives through `E` of its joins
  with one reference and of one nonzero column of the insertion is finite, of size at most `3^(b t²)`**;
* `WordPassages.rowTuples_finite_ncard_ref_emb`: the same for the normalized tuples of a row of the table;
* `WordPassages.lineTuples_of_supports_ref_emb`: **the tuple bound of the table `a · 2^k · (3^(b t²))^j`** with these
  data at every line, supporting projection and passage.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.GroupBound

open Module
open scoped Matrix ComplexOrder

variable {n N m : Type*} [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m]
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

/-- The conjugation by a matrix isometric up to a scalar on the range of an idempotent is multiplicative up to the
scalar on the matrices supported by it. -/
theorem conj_mul_of_scaled {E : Matrix N n ℂ} {e : Matrix n n ℂ} {c : ℂ} (hE : Eᴴ * E * e = c • e)
    (hee : e * e = e) {x y : Matrix n n ℂ} (hx : x * e = x) (hy : e * y = y) :
    E * x * Eᴴ * (E * y * Eᴴ) = c • (E * (x * y) * Eᴴ) := by
  have h1 : e * (Eᴴ * E) * e = c • e := by rw [Matrix.mul_assoc, hE, Matrix.mul_smul, hee]
  calc E * x * Eᴴ * (E * y * Eᴴ) = E * (x * e) * Eᴴ * (E * (e * y) * Eᴴ) := by rw [hx, hy]
    _ = E * x * (e * (Eᴴ * E) * e) * y * Eᴴ := by simp only [Matrix.mul_assoc]
    _ = c • (E * (x * e * y) * Eᴴ) := by
        rw [h1]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = c • (E * (x * y) * Eᴴ) := by rw [hx]

/-- **A matrix isometric up to a scalar on the range of a nonzero projection has a positive scalar**: `(E e)ᴴ (E e)`
is the scalar times `e`, and both have positive traces. -/
theorem scale_pos_of_conj (E : Matrix N n ℂ) {e : Matrix n n ℂ} (he0 : e ≠ 0) (heh : eᴴ = e) (hee : e * e = e)
    {c : ℂ} (hc : c ≠ 0) (hE : Eᴴ * E * e = c • e) : 0 < c := by
  have h1 : (E * e)ᴴ * (E * e) = c • e := by
    rw [Matrix.conjTranspose_mul, heh, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.mul_smul, hee]
  have ht1 : 0 ≤ ((E * e)ᴴ * (E * e)).trace := (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hee' : eᴴ * e = e := by rw [heh, hee]
  have ht2 : 0 < e.trace := by
    have hnn : 0 ≤ (eᴴ * e).trace := (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
    have hne : (eᴴ * e).trace ≠ 0 := fun h => he0 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
    rw [hee'] at hnn hne
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hct : ((E * e)ᴴ * (E * e)).trace = c * e.trace := by rw [h1, Matrix.trace_smul, smul_eq_mul]
  have hc' : c = ((E * e)ᴴ * (E * e)).trace / e.trace := by rw [hct, mul_div_assoc, div_self ht2.ne', mul_one]
  rw [hc'] at hc ⊢
  exact lt_of_le_of_ne (div_nonneg ht1 ht2.le) (Ne.symm hc)

/-- **The finite group bound with representatives through a matrix isometric up to a nonzero scalar on the range of
the identity**: as `card_le_of_fixed_rays_emb`, the scalar being positive (`scale_pos_of_conj`) and removed by
rescaling the matrix. -/
theorem card_le_of_fixed_rays_emb_scaled (φ : K₀ →+* ℂ) {S : Set (Matrix n n ℂ)} {e : Matrix n n ℂ} (he : e ∈ S)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hleft : ∀ x ∈ S, e * x = x) (hright : ∀ x ∈ S, x * e = x)
    (hinv : ∀ x ∈ S, ∃ y ∈ S, x * y = e) (hfin : (projectiveRay ℂ '' S).Finite)
    {V : Matrix n m ℂ} (hV : V ≠ 0) (hfix : ∀ x ∈ S, x * V = V)
    (E : Matrix N n ℂ) {c : ℂ} (hc : c ≠ 0) (hE : Eᴴ * E * e = c • e) (heh : eᴴ = e)
    (hrep : ∀ x ∈ S, ∃ (y : Matrix N N K₀) (c' : ℂ), E * x * Eᴴ = c' • y.map φ)
    {W : Matrix N m K₀} {μ : ℂ} (hVW : E * V = μ • W.map φ) :
    Nat.card S ≤ 3 ^ (finrank ℚ K₀ * Fintype.card n ^ 2) := by
  have he0 : e ≠ 0 := fun h => hV (by rw [← hfix e he, h, Matrix.zero_mul])
  have hpos := scale_pos_of_conj E he0 heh (hleft e he) hc hE
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hpos
  have hcr : c = (c.re : ℂ) := Complex.ext rfl (by simp [← him])
  set s : ℂ := (((Real.sqrt c.re)⁻¹ : ℝ) : ℂ) with hs
  have hss : s * s = (c.re : ℂ)⁻¹ := by
    rw [hs, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hre.le, Complex.ofReal_inv]
  have hstar : star s = s := Complex.conj_ofReal _
  refine card_le_of_fixed_rays_emb φ he hmul hleft hright hinv hfin hV hfix (s • E) ?_ heh ?_ (W := W) (μ := s * μ) ?_
  · rw [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, hE, smul_smul,
      hss, ← hcr, inv_mul_cancel₀ hc, one_smul]
  · intro x hx
    obtain ⟨y, c', hy⟩ := hrep x hx
    refine ⟨y, s * s * c', ?_⟩
    rw [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hy, smul_smul]
  · rw [Matrix.smul_mul, hVW, smul_smul]

end SymPlGH.Decision.GroupBound

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Module SymPlGH.Decision.GroupBound
open scoped Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

/-- The one-reference words fix an insertion fixed by every one-reference join. -/
theorem referenceWords_fix' {A B I : BimCat F} (𝒯 : Set (A ⟶ B)) (r : A ⟶ B) (ι : I ⟶ A)
    (hι : ∀ t ∈ 𝒯, ι ≫ t ≫ adj r = ι) : ∀ y ∈ referenceWords 𝒯 r, y * mat ι = mat ι := by
  intro y hy
  induction hy using Subsemigroup.closure_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    rw [← mat_comp, hι t ht]
  | mul x y _ _ hx hy => rw [Matrix.mul_assoc, hy, hx]

/-- **The tuple bound from one reference, with representatives through an embedding** (Lemma 42.3 and Theorem 44.4): a
family
of maps `t` with `t t^* = e`, `t^* t = f`, `t f = t`, whose joins with one reference fix an insertion, lie on finitely
many rays, and have representatives over a number field `K₀` of degree `b` after a fixed matrix `E` isometric on the
range of `e`, as has one nonzero column of the insertion, has at most `3^(b t²)` members, `t` the size of `A`. -/
theorem ncard_le_of_reference_emb (φ : K₀ →+* ℂ) {A B I : BimCat F} (𝒯 : Set (A ⟶ B)) {e : A ⟶ A}
    (he : ∀ t ∈ 𝒯, t ≫ adj t = e) {f : B ⟶ B} (hf : ∀ t ∈ 𝒯, adj t ≫ t = f) (htf : ∀ t ∈ 𝒯, t ≫ f = t)
    (ι : I ⟶ A) {N : Type} [Fintype N] [DecidableEq N] (E : Matrix N A.bim.ι ℂ) {c : ℂ} (hc : c ≠ 0)
    (hE : Eᴴ * E * mat e = c • mat e)
    (hdata : 𝒯.Nonempty →
      ∃ r ∈ 𝒯, (∀ t ∈ 𝒯, ι ≫ t ≫ adj r = ι) ∧
        (projectiveRay ℂ '' (referenceWords 𝒯 r : Set (Matrix A.bim.ι A.bim.ι ℂ))).Finite ∧
        (∀ t ∈ 𝒯, ∃ (W : Matrix N N K₀) (c : ℂ), E * mat (t ≫ adj r) * Eᴴ = c • W.map φ) ∧
        ∃ C : Matrix I.bim.ι Unit ℂ, mat ι * C ≠ 0 ∧
          ∃ (W : Matrix N Unit K₀) (μ : ℂ), E * (mat ι * C) = μ • W.map φ) :
    𝒯.Finite ∧ 𝒯.ncard ≤ 3 ^ (finrank ℚ K₀ * Fintype.card A.bim.ι ^ 2) := by
  classical
  rcases Set.eq_empty_or_nonempty 𝒯 with h0 | hne
  · rw [h0, Set.ncard_empty]
    exact ⟨Set.finite_empty, Nat.zero_le _⟩
  obtain ⟨r, hr, hι, hfin, hgen, C, hC0, Wι, μ, hWι⟩ := hdata hne
  have hn : ι ≠ 0 := fun h => hC0 (by rw [h, mat_zero, Matrix.zero_mul])
  have heq := tupleClosure_eq_referenceWords 𝒯 hr he hf htf ι hι hn hfin
  set S := (Subsemigroup.closure (tupleProducts 𝒯) : Set (Matrix A.bim.ι A.bim.ι ℂ)) with hSdef
  have hSref : S = (referenceWords 𝒯 r : Set (Matrix A.bim.ι A.bim.ι ℂ)) := by rw [hSdef, heq]
  have heτ : ∀ t ∈ 𝒯, e ≫ t = t := by
    intro t ht
    rw [← he t ht, Category.assoc, hf t ht, htf t ht]
  have hadj_e : adj e = e := by rw [← he r hr, adj_comp_bim', adj_adj_host]
  have heh : (mat e)ᴴ = mat e := by rw [← mat_adj, hadj_e]
  have hτe : ∀ t ∈ 𝒯, adj t ≫ e = adj t := by
    intro t ht
    rw [← hadj_e, ← adj_comp_bim', heτ t ht]
  have hgen' : ∀ s ∈ 𝒯, ∀ t ∈ 𝒯, mat (s ≫ adj t) ∈ S := fun s hs t ht =>
    Subsemigroup.subset_closure ⟨s, hs, t, ht, rfl⟩
  have hmulS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := fun x hx y hy => Subsemigroup.mul_mem _ hx hy
  have hleft : ∀ x ∈ S, mat e * x = x := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hx
      rw [← mat_comp, Category.assoc, hτe t ht]
    | mul x y _ _ hx _ => rw [← Matrix.mul_assoc, hx]
  have hright : ∀ x ∈ S, x * mat e = x := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hx
      rw [← mat_comp, ← Category.assoc, heτ s hs]
    | mul x y _ _ _ hy => rw [Matrix.mul_assoc, hy]
  have hfix : ∀ x ∈ S, x * mat ι = mat ι := by
    intro x hx
    rw [hSref] at hx
    exact referenceWords_fix' 𝒯 r ι hι x hx
  have hstar : ∀ x ∈ S, xᴴ ∈ S ∧ x * xᴴ = mat e := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hx
      refine ⟨?_, ?_⟩
      · rw [← mat_adj, adj_comp_bim', adj_adj_host]
        exact hgen' t ht s hs
      · rw [← mat_adj, ← mat_comp, adj_comp_bim', adj_adj_host]
        rw [Category.assoc, ← Category.assoc (adj s), hf s hs, ← Category.assoc, htf t ht, he t ht]
    | mul x y hx' _ hx hy =>
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_mul]
        exact hmulS _ hy.1 _ hx.1
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc y, hy.2, ← Matrix.mul_assoc,
          hright x hx', hx.2]
  have heS : mat e ∈ S := by
    rw [← he r hr]
    exact hgen' r hr r hr
  have hee : mat e * mat e = mat e := hleft _ heS
  -- the representatives of the words, from those of the one-reference joins
  have hrepS : ∀ x ∈ S, ∃ (y : Matrix N N K₀) (c : ℂ), E * x * Eᴴ = c • y.map φ := by
    intro x hx
    have hxS := hx
    rw [hSref] at hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact hgen t ht
    | mul x y hx' hy' hx hy =>
      have hxS' : x ∈ S := by rw [hSref]; exact hx'
      have hyS' : y ∈ S := by rw [hSref]; exact hy'
      obtain ⟨a, c₁, ha⟩ := hx hxS'
      obtain ⟨b, c₂, hb⟩ := hy hyS'
      refine ⟨a * b, c⁻¹ * (c₁ * c₂), ?_⟩
      have hm := conj_mul_of_scaled hE hee (hright x hxS') (hleft y hyS')
      rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul] at hm
      calc E * (x * y) * Eᴴ = c⁻¹ • (c • (E * (x * y) * Eᴴ)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = (c⁻¹ * (c₁ * c₂)) • (a * b).map φ := by rw [← hm, smul_smul]
  have hfin' : (projectiveRay ℂ '' S).Finite := by rw [hSref]; exact hfin
  have hfixC : ∀ x ∈ S, x * (mat ι * C) = mat ι * C := fun x hx => by rw [← Matrix.mul_assoc, hfix x hx]
  have hSfin : S.Finite := finite_of_fixed_rays hfin' hC0 hfixC
  have hcard := card_le_of_fixed_rays_emb_scaled φ heS hmulS hleft hright
    (fun x hx => ⟨xᴴ, (hstar x hx).1, (hstar x hx).2⟩) hfin' hC0 hfixC E hc hE heh hrepS hWι
  rw [Nat.card_coe_set_eq] at hcard
  have hinj : Set.InjOn (fun t => mat (t ≫ adj r)) 𝒯 := by
    intro s hs t ht h
    have h' : s ≫ adj r = t ≫ adj r := mat_injective h
    have h2 := congrArg (· ≫ r) h'
    simp only [Category.assoc, hf r hr, htf s hs, htf t ht] at h2
    exact h2
  refine ⟨Set.Finite.of_finite_image (hSfin.subset ?_) hinj, le_trans (Set.ncard_le_ncard_of_injOn
    (fun t => mat (t ≫ adj r)) (fun t ht => hgen' t ht r hr) hinj hSfin) hcard⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hgen' t ht r hr

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Module SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd (Structure.Passage)
open scoped Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

namespace WordPassages

variable {Ξ : Type} {T : LineData (BimCat F)} {Xs : Ξ → WordPassages (BimCat.bimMonoidalDagger (F := F)) T}

/-- **The data of a row of the table from one reference** at a nonzero supporting projection `h`, a line `g` and a
passage `x`: a matrix `E` isometric up to a nonzero scalar on the range of `X ◁ h`, a reference tuple whose
one-reference words lie on finitely many rays, the representatives through `E` of the joins with it and of one nonzero
column of the insertion `h λ⁻¹ (ξ ▷ L)`. -/
def RefRowData (φ : K₀ →+* ℂ) (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ) (ξ : 𝟙_ (BimCat F) ⟶ (Xs x).obj) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (E : Matrix N ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ) (c : ℂ), c ≠ 0 ∧
    Eᴴ * E * BimCat.mat ((Xs x).obj ◁ h) = c • BimCat.mat ((Xs x).obj ◁ h) ∧
    ∃ r ∈ rowTuples Xs g h x,
      (projectiveRay ℂ '' (BimCat.referenceWords (rowTuples Xs g h x) r :
        Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite ∧
      (∀ t ∈ rowTuples Xs g h x, ∃ (W : Matrix N N K₀) (c' : ℂ),
        E * BimCat.mat (t ≫ BimCat.adj r) * Eᴴ = c' • W.map φ) ∧
      ∃ C : Matrix (T.Lo g).bim.ι Unit ℂ, BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g) * C ≠ 0 ∧
        ∃ (W : Matrix N Unit K₀) (μ : ℂ), E * (BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g) * C) = μ • W.map φ

/-- **The tuples at a projection are finitely many, at most `3^(b t²)`, from one reference with representatives
through an embedding** (Lemma 42.3 and Theorem 44.4): as `rowTuples_finite_ncard_emb`, with the representatives of
the joins
with one reference and of one column of the insertion only. -/
theorem rowTuples_finite_ncard_ref_emb (φ : K₀ →+* ℂ) (proj : LineProj Xs) (g : T.Gl) (h : T.Lo g ⟶ T.Lo g)
    (x : Ξ) (hhh : h ≫ h = h) (hsa : BimCat.adj h = h) (ξ : 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ w : T.W, ξ ▷ T.ob w ≫ ((Xs x).pass w).map = (λ_ (T.ob w)).hom ≫ (ρ_ (T.ob w)).inv ≫ T.ob w ◁ ξ)
    (hdata : h ≠ 0 → RefRowData φ g h x ξ) :
    (rowTuples Xs g h x).Finite ∧
      (rowTuples Xs g h x).ncard ≤ 3 ^ (finrank ℚ K₀ * Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ^ 2) := by
  classical
  by_cases h0 : h = 0
  · have hsub : rowTuples Xs g h x ⊆ {0} := by
      rintro τ ⟨e, c, hU, -, -, rfl⟩
      rw [h0, smul_zero] at hU
      have hz : e.ev = 0 := BimCat.eq_zero_of_gram e.ev (c := 0) (h := 0) (by rw [hU, zero_smul]) rfl
      simp [WordPassages.lineTuple, passTuple, hz]
    refine ⟨(Set.finite_singleton 0).subset hsub, ?_⟩
    calc (rowTuples Xs g h x).ncard ≤ ({0} : Set ((Xs x).obj ⊗ T.Lo g ⟶ T.Lo g ⊗ (Xs x).obj)).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_singleton 0)
      _ = 1 := Set.ncard_singleton 0
      _ ≤ _ := Nat.one_le_pow _ _ (by norm_num)
  · have hfacts : ∀ τ ∈ rowTuples Xs g h x, ∃ (e : LineExpr T g) (c : ℂ),
        e.ev ≫ BimCat.adj e.ev = c • h ∧ h ≫ e.ev = e.ev ∧ c ≠ 0 ∧ (starRingEnd ℂ) c = c ∧
          τ = c⁻¹ • (Xs x).lineTuple e.ev := by
      rintro τ ⟨e, c, hU, hh, hc, rfl⟩
      exact ⟨e, c, hU, hh, hc, star_eq_of_gram hU hsa h0, rfl⟩
    obtain ⟨N, _, _, E, c₀, hc₀, hE, r, hr, hfin, hgen, C, hC0, Wι, μ, hWι⟩ := hdata h0
    refine BimCat.ncard_le_of_reference_emb φ (rowTuples Xs g h x) (e := (Xs x).obj ◁ h) ?_ (f := h ▷ (Xs x).obj)
      ?_ ?_ (h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g) E hc₀ hE fun _ => ⟨r, hr, ?_, hfin, hgen, C, hC0, Wι, μ, hWι⟩
    · intro τ hτ
      obtain ⟨e, c, hU, -, hc, hcr, rfl⟩ := hfacts τ hτ
      have h1 := smul_passTuple_comp_adjoint (p := (Xs x).pass e.wd)
        (by rw [bimMonoidalDagger_adjoint]; exact hU) hhh hc hcr (proj g e x)
      rwa [bimMonoidalDagger_adjoint] at h1
    · intro τ hτ
      obtain ⟨e, c, hU, -, hc, hcr, rfl⟩ := hfacts τ hτ
      have h1 := adjoint_comp_smul_passTuple (p := (Xs x).pass e.wd)
        (by rw [bimMonoidalDagger_adjoint]; exact hU) hhh hc hcr (proj g e x)
      rwa [bimMonoidalDagger_adjoint] at h1
    · intro τ hτ
      obtain ⟨e, c, -, hh, -, -, rfl⟩ := hfacts τ hτ
      have hu' : (BimCat.bimMonoidalDagger (F := F)).adjoint e.ev ≫ h =
          (BimCat.bimMonoidalDagger (F := F)).adjoint e.ev := by
        rw [bimMonoidalDagger_adjoint, ← hsa, ← BimCat.adj_comp_bim', hh]
      rw [Linear.smul_comp]
      congr 1
      unfold WordPassages.lineTuple passTuple
      simp only [Category.assoc]
      rw [← comp_whiskerRight, hu']
    · intro τ hτ
      obtain ⟨e, c, hU, -, hc, hcr, rfl⟩ := hfacts τ hτ
      obtain ⟨e', c', hU', -, hc', hcr', hr'⟩ := hfacts r hr
      rw [hr']
      have h1 := insert_comp_passTuple_product (p := (Xs x).pass e.wd) (p₀ := (Xs x).pass e'.wd)
        (by rw [bimMonoidalDagger_adjoint]; exact hU) hhh hc hcr
        (by rw [bimMonoidalDagger_adjoint]; exact hU') hc' hcr' (proj g e' x) (hξ _) (hξ _)
      rwa [bimMonoidalDagger_adjoint] at h1

open Classical in
/-- **The tuple bound of the table from one reference with representatives through embeddings** (Lemma 42.3 and
Theorem 44.4): when every line has at most `2^k` supporting projections, the keys of the nonzero expressions lie in
a list
of length at most `a · 2^k · (3^(b t²))^j`, given at every nonzero supporting projection, line and passage a reference
with the representatives of its joins and of one column of the insertion through a matrix isometric on the range of
the projection. -/
theorem lineTuples_of_supports_ref_emb [Fintype Ξ] [Fintype T.Gl] (φ : K₀ →+* ℂ) (proj : LineProj Xs)
    {a k j t : ℕ} (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j)
    (hk : ∀ g : T.Gl, {h | LineSupport T g h}.Finite ∧ {h | LineSupport T g h}.ncard ≤ 2 ^ k)
    (ht : ∀ (g : T.Gl) (x : Ξ), Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ≤ t)
    (ξ : ∀ x, 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ x (w : T.W), ξ x ▷ T.ob w ≫ ((Xs x).pass w).map = (λ_ (T.ob w)).hom ≫ (ρ_ (T.ob w)).inv ≫ T.ob w ◁ ξ x)
    (hdata : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h → h ≠ 0 → RefRowData φ g h x (ξ x)) :
    LineTuples Xs (a * 2 ^ k * (3 ^ (finrank ℚ K₀ * t ^ 2)) ^ j) := by
  set B := 3 ^ (finrank ℚ K₀ * t ^ 2) with hB
  have hrow : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      (rowTuples Xs g h x).Finite ∧ (rowTuples Xs g h x).ncard ≤ B := by
    intro g h x hs
    have hs' := hs
    obtain ⟨e, c, hU, hh, hsa, hc⟩ := hs
    obtain ⟨hf, hcard⟩ := rowTuples_finite_ncard_ref_emb φ proj g h x (idem_of_gram hU hh hc) hsa (ξ x) (hξ x)
      (hdata g h x hs')
    refine ⟨hf, hcard.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ?_))⟩
    exact Nat.pow_le_pow_left (ht g x) 2
  let projF : ∀ g : T.Gl, Finset (T.Lo g ⟶ T.Lo g) := fun g => (hk g).1.toFinset
  let tupF : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), Finset ((Xs x).obj ⊗ T.Lo g ⟶ T.Lo g ⊗ (Xs x).obj) :=
    fun g h x => if hf : (rowTuples Xs g h x).Finite then hf.toFinset else ∅
  let keysF : Finset (Σ g' : T.Gl, (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj) :=
    Finset.univ.biUnion fun g => (projF g).biUnion fun h =>
      (Fintype.piFinset fun x => tupF g h x).image fun τ => ⟨g, h, τ⟩
  refine ⟨keysF.toList, ?_, ?_⟩
  · rw [Finset.length_toList]
    have hproj : ∀ g, (projF g).card ≤ 2 ^ k := fun g => by
      rw [← Set.ncard_eq_toFinset_card _ (hk g).1]
      exact (hk g).2
    have htup : ∀ g, ∀ h ∈ projF g, ∀ x, (tupF g h x).card ≤ B := by
      intro g h hh x
      rw [Set.Finite.mem_toFinset] at hh
      obtain ⟨hf, hc⟩ := hrow g h x hh
      simp only [tupF, hf, ↓reduceDIte]
      rw [← Set.ncard_eq_toFinset_card _ hf]
      exact hc
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by norm_num)
    calc keysF.card
        ≤ ∑ g : T.Gl, ((projF g).biUnion fun h =>
            (Fintype.piFinset fun x => tupF g h x).image fun τ => (⟨g, h, τ⟩ : Σ g' : T.Gl,
              (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ g : T.Gl, ∑ h ∈ projF g, (Fintype.piFinset fun x => tupF g h x).card := by
          refine Finset.sum_le_sum fun g _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum fun h _ => ?_)
          exact Finset.card_image_le
      _ ≤ ∑ g : T.Gl, ∑ _h ∈ projF g, B ^ j := by
          refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h hh => ?_
          rw [Fintype.card_piFinset]
          calc ∏ x, (tupF g h x).card ≤ ∏ _x : Ξ, B :=
                Finset.prod_le_prod fun x _ => htup g h hh x
            _ = B ^ Fintype.card Ξ := by rw [Finset.prod_const, Finset.card_univ]
            _ ≤ B ^ j := Nat.pow_le_pow_right hB1 hj
      _ ≤ ∑ _g : T.Gl, 2 ^ k * B ^ j := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hproj g)
      _ = Fintype.card T.Gl * (2 ^ k * B ^ j) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
      _ ≤ a * 2 ^ k * B ^ j := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ ha
  · intro g e c h hU hh hsa hc
    rw [Finset.mem_toList]
    have hsa' : BimCat.adj h = h := by rw [← bimMonoidalDagger_adjoint]; exact hsa
    have hU' : e.ev ≫ BimCat.adj e.ev = c • h := by rw [← bimMonoidalDagger_adjoint]; exact hU
    have hs : LineSupport T g h := ⟨e, c, hU', hh, hsa', hc⟩
    simp only [keysF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨g, h, ?_, fun x => c⁻¹ • (Xs x).lineTuple e.ev, ?_, rfl⟩
    · rw [Set.Finite.mem_toFinset]
      exact hs
    · rw [Fintype.mem_piFinset]
      intro x
      obtain ⟨hf, -⟩ := hrow g h x hs
      simp only [tupF, hf, ↓reduceDIte, Set.Finite.mem_toFinset]
      exact ⟨e, c, hU', hh, hc, rfl⟩

end WordPassages

end SymPlGH.Decision.Spaces.Pair
