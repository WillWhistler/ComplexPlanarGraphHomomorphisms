module

public import SymPlGH.Evaluation.Odd.Detectors.ColumnTuples
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Detectors.ColumnRules

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tuple bound of the table of columns (Section 44)

See Section 44.

At bimodules, the keys (line `g`, projection `h`, normalized tuples `c⁻¹ t_X(U)`) of the nonzero expressions of a
table lie in a list of length at most `a · 2^k · (3^(b t²))^j` (`lineTuples_of_supports`), when

* the lines are at most `a`, the detectors at most `j`, every line has at most `2^k` supporting projections (the
  projections `h` of the Grams `U U^* = c h`, `c ≠ 0`, `h U = U`, of its expressions: `LineSupport`), and every
  `X ⊗ L_g` has dimension at most `t`;
* every range projection `U^* U` is natural for every detector (`LineProj`);
* every detector has an insertion `ξ_X : 1 → X` passing every object literally, with `h (ξ_X 1_{L_g}) ≠ 0` for every
  nonzero projection `h` of the line and a multiple of a matrix over the number field `K₀` (Section 43);
* at every line, projection and detector, the products `τ τ'^*` of the normalized tuples (`rowTuples`) generate a
  semigroup of matrices on finitely many rays, each with a representative over `K₀` (the finite type of the products,
  Lemma 42.3).

At a nonzero projection the tuples are at most `3^(b t²)` (`Chains.BimCat.ncard_le_of_tuples`); at the zero projection
the only tuple is zero. The bound holds in particular when the line has at most `2^k` projections at all
(`lineTuples_of_bounds`).

**The dimension form** (Theorem 44.4: `k` bounds the dimension of every line `L_g`). Pairwise orthogonal nonzero
idempotents of a bimodule of dimension at most `k` are at most `k` (`BimCat.card_le_of_orthogonal`: a nonzero vector in
the range of each, the vectors independent). So when every supporting projection of a line of dimension at most `k` is
a sum of some of finitely many pairwise orthogonal nonzero idempotents of the line (the minimal actual projections of
the line, which commute), the line has at most `2^k` supporting projections (`supports_finite_ncard_of_dim`), and the
tuple bound follows (`lineTuples_of_dims`).

**Passages through the words.** The bounds hold for passages through the words of the table only, with the insertion
passing the words literally (`WordPassages.rowTuples_finite_ncard`, `WordPassages.lineTuples_of_supports`,
`WordPassages.lineTuples_of_bounds`, `WordPassages.lineTuples_of_dims`); the forms at detectors are their instances.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory
open scoped Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Pairwise orthogonal nonzero idempotents of a bimodule are at most its dimension**: a nonzero vector in the range
of each, the vectors linearly independent since each idempotent fixes its own vector and kills the others. -/
theorem card_le_of_orthogonal {L : BimCat F} (M : Finset (L ⟶ L)) (h0 : ∀ m ∈ M, m ≠ 0)
    (hi : ∀ m ∈ M, m ≫ m = m) (ho : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → m ≫ m' = 0) :
    M.card ≤ Fintype.card L.bim.ι := by
  classical
  have hv : ∀ m : M, ∃ w : L.bim.ι → ℂ, mat m.1 *ᵥ w ≠ 0 := by
    intro m
    by_contra hcon
    push Not at hcon
    apply h0 m.1 m.2
    apply mat_injective
    rw [mat_zero]
    ext i j
    have := congrFun (hcon (Pi.single j 1)) i
    rwa [Matrix.mulVec_single_one] at this
  choose w hw using hv
  let v : M → (L.bim.ι → ℂ) := fun m => mat m.1 *ᵥ w m
  have hfix : ∀ m : M, mat m.1 *ᵥ v m = v m := by
    intro m
    simp only [v, Matrix.mulVec_mulVec, ← mat_comp, hi m.1 m.2]
  have hkill : ∀ m m' : M, m ≠ m' → mat m'.1 *ᵥ v m = 0 := by
    intro m m' hne
    simp only [v, Matrix.mulVec_mulVec, ← mat_comp, ho m.1 m.2 m'.1 m'.2 fun h => hne (Subtype.ext h), mat_zero,
      Matrix.zero_mulVec]
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s c hs i his
    have e := congrArg (fun x => mat i.1 *ᵥ x) hs
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] at e
    rw [Finset.sum_eq_single i (fun b _ hb => by rw [hkill b i hb, smul_zero]) (fun h => absurd his h), hfix] at e
    exact (smul_eq_zero.mp e).resolve_right (hw i)
  have hc := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hc

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Module SymPlGH.Evaluation.Odd.Chains

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]
  {Ξ : Type} (Xs : Ξ → DetectorPassage (BimCat.bimMonoidalDagger (F := F))) (T : LineData (BimCat F))

/-- **The normalized tuples at a line, a projection and a detector** (Lemma 42.3): `c⁻¹ t_X(U)` for the expressions `U`
on the line with Gram `c h`, `c ≠ 0`, `h U = U`. -/
def rowTuples (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ) : Set ((Xs x).obj ⊗ T.Lo g ⟶ T.Lo g ⊗ (Xs x).obj) :=
  {τ | ∃ (e : LineExpr T g) (c : ℂ), e.ev ≫ BimCat.adj e.ev = c • h ∧ h ≫ e.ev = e.ev ∧ c ≠ 0 ∧
    τ = c⁻¹ • (Xs x).lineTuple e.ev}

/-- **A supporting projection of a line** (Lemma 42.3 and Theorem 44.4): the self-adjoint `h` of the Gram `U U^* = c h`,
`c ≠ 0`,
of an expression `U` on the line `g` with `h U = U`. -/
def LineSupport (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) : Prop :=
  ∃ (e : LineExpr T g) (c : ℂ), e.ev ≫ BimCat.adj e.ev = c • h ∧ h ≫ e.ev = e.ev ∧ BimCat.adj h = h ∧ c ≠ 0

variable {Xs T}

/-- The adjoint of the monoidal dagger of bimodules is the adjoint of bimodule maps. -/
theorem bimMonoidalDagger_adjoint {X Y : BimCat F} (f : X ⟶ Y) :
    (BimCat.bimMonoidalDagger (F := F)).adjoint f = BimCat.adj f := rfl

/-- A Gram `c h` of a nonzero map with `h` self-adjoint and nonzero has `c` real. -/
theorem star_eq_of_gram {L W : BimCat F} {U : L ⟶ W} {c : ℂ} {h : L ⟶ L} (hU : U ≫ BimCat.adj U = c • h)
    (hsa : BimCat.adj h = h) (h0 : h ≠ 0) : (starRingEnd ℂ) c = c := by
  have e1 : BimCat.adj (U ≫ BimCat.adj U) = U ≫ BimCat.adj U := by
    rw [BimCat.adj_comp_bim', BimCat.adj_adj_host]
  rw [hU] at e1
  have e2 : BimCat.adj (c • h) = (starRingEnd ℂ) c • h := by
    apply BimCat.mat_injective
    rw [BimCat.mat_adj, BimCat.mat_smul, BimCat.mat_smul, Matrix.conjTranspose_smul, ← BimCat.mat_adj, hsa]
    rfl
  rw [e2] at e1
  have e3 : ((starRingEnd ℂ) c - c) • h = 0 := by rw [sub_smul, e1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e3).resolve_right h0)

/-- A Gram `c h` with `c ≠ 0` and `h U = U` has `h` idempotent. -/
theorem idem_of_gram {L W : BimCat F} {U : L ⟶ W} {c : ℂ} {h : L ⟶ L} (hU : U ≫ BimCat.adj U = c • h)
    (hh : h ≫ U = U) (hc : c ≠ 0) : h ≫ h = h := by
  have e : c • (h ≫ h) = c • h := by
    rw [← Linear.comp_smul, ← hU, ← Category.assoc, hh]
  exact smul_right_injective _ hc e

/-- **A line of dimension at most `k` has at most `2^k` supporting projections** (Section 44) when every supporting
projection is a sum of some of finitely many pairwise orthogonal nonzero idempotents of the line: these are at most
`k` (`BimCat.card_le_of_orthogonal`), so their sums at most `2^k`. -/
theorem supports_finite_ncard_of_dim (g : T.Gl) {k : ℕ} (hdim : Fintype.card (T.Lo g).bim.ι ≤ k)
    (M : Finset (T.Lo g ⟶ T.Lo g)) (h0 : ∀ m ∈ M, m ≠ 0) (hi : ∀ m ∈ M, m ≫ m = m)
    (ho : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → m ≫ m' = 0) (hsum : ∀ h, LineSupport T g h → ∃ S ⊆ M, h = ∑ m ∈ S, m) :
    {h | LineSupport T g h}.Finite ∧ {h | LineSupport T g h}.ncard ≤ 2 ^ k := by
  classical
  have hsub : {h | LineSupport T g h} ⊆ ↑(M.powerset.image fun S => ∑ m ∈ S, m) := by
    intro h hs
    obtain ⟨S, hS, rfl⟩ := hsum h hs
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨S, Finset.mem_powerset.2 hS, rfl⟩)
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc {h | LineSupport T g h}.ncard
      ≤ (↑(M.powerset.image fun S => ∑ m ∈ S, m) : Set (T.Lo g ⟶ T.Lo g)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (M.powerset.image fun S => ∑ m ∈ S, m).card := Set.ncard_coe_finset _
    _ ≤ M.powerset.card := Finset.card_image_le
    _ = 2 ^ M.card := Finset.card_powerset M
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) ((BimCat.card_le_of_orthogonal M h0 hi ho).trans hdim)

namespace WordPassages

variable {T : LineData (BimCat F)} (Xs : Ξ → WordPassages (BimCat.bimMonoidalDagger (F := F)) T)

/-- **The normalized tuples at a line, a projection and a passage through the words** (Lemma 42.3): `c⁻¹ t_X(U)` for the
expressions `U` on the line with Gram `c h`, `c ≠ 0`, `h U = U`. -/
def rowTuples (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ) : Set ((Xs x).obj ⊗ T.Lo g ⟶ T.Lo g ⊗ (Xs x).obj) :=
  {τ | ∃ (e : LineExpr T g) (c : ℂ), e.ev ≫ BimCat.adj e.ev = c • h ∧ h ≫ e.ev = e.ev ∧ c ≠ 0 ∧
    τ = c⁻¹ • (Xs x).lineTuple e.ev}

variable {Xs}

/-- **The tuples at a nonzero projection are finitely many, at most `3^(b t²)`** (Lemma 42.3), at passages through the
words, the insertion passing the words literally. -/
theorem rowTuples_finite_ncard (φ : K₀ →+* ℂ) (proj : LineProj Xs) (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ)
    (hhh : h ≫ h = h) (hsa : BimCat.adj h = h) (ξ : 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ w : T.W, ξ ▷ T.ob w ≫ ((Xs x).pass w).map = (λ_ (T.ob w)).hom ≫ (ρ_ (T.ob w)).inv ≫ T.ob w ◁ ξ)
    (hι0 : h ≠ 0 → h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g ≠ 0)
    (hιrep : ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι (T.Lo g).bim.ι K₀) (μ : ℂ),
      BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g) = μ • W.map φ)
    (hfin : (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)) :
      Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite)
    (hrep : ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)),
      ∃ (y' : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • y'.map φ) :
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
  · -- the facts of each tuple
    have hfacts : ∀ τ ∈ rowTuples Xs g h x, ∃ (e : LineExpr T g) (c : ℂ),
        e.ev ≫ BimCat.adj e.ev = c • h ∧ h ≫ e.ev = e.ev ∧ c ≠ 0 ∧ (starRingEnd ℂ) c = c ∧
          τ = c⁻¹ • (Xs x).lineTuple e.ev := by
      rintro τ ⟨e, c, hU, hh, hc, rfl⟩
      exact ⟨e, c, hU, hh, hc, star_eq_of_gram hU hsa h0, rfl⟩
    obtain ⟨W, μ, hW⟩ := hιrep
    refine BimCat.ncard_le_of_tuples φ (rowTuples Xs g h x) ((Xs x).obj ◁ h) (h ▷ (Xs x).obj) ?_ ?_ ?_ ?_
      (h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g) ?_ (hι0 h0) hfin hrep hW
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
      obtain ⟨e, c, -, hh, -, -, rfl⟩ := hfacts τ hτ
      rw [Linear.comp_smul]
      congr 1
      unfold WordPassages.lineTuple passTuple
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hh]
    · intro τ hτ τ' hτ'
      obtain ⟨e, c, hU, -, hc, hcr, rfl⟩ := hfacts τ hτ
      obtain ⟨e', c', hU', -, hc', hcr', rfl⟩ := hfacts τ' hτ'
      have h1 := insert_comp_passTuple_product (p := (Xs x).pass e.wd) (p₀ := (Xs x).pass e'.wd)
        (by rw [bimMonoidalDagger_adjoint]; exact hU) hhh hc hcr
        (by rw [bimMonoidalDagger_adjoint]; exact hU') hc' hcr' (proj g e' x) (hξ _) (hξ _)
      rwa [bimMonoidalDagger_adjoint] at h1

open Classical in
/-- **The tuple bound of the table at passages through the words** (Lemma 42.3 and Theorem 44.4): when every line has at
most
`2^k` supporting projections, the keys of the nonzero expressions lie in a list of length at most
`a · 2^k · (3^(b t²))^j`. -/
theorem lineTuples_of_supports [Fintype Ξ] [Fintype T.Gl] (φ : K₀ →+* ℂ) (proj : LineProj Xs) {a k j t : ℕ}
    (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j)
    (hk : ∀ g : T.Gl, {h | LineSupport T g h}.Finite ∧ {h | LineSupport T g h}.ncard ≤ 2 ^ k)
    (ht : ∀ (g : T.Gl) (x : Ξ), Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ≤ t)
    (ξ : ∀ x, 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ x (w : T.W), ξ x ▷ T.ob w ≫ ((Xs x).pass w).map = (λ_ (T.ob w)).hom ≫ (ρ_ (T.ob w)).inv ≫ T.ob w ◁ ξ x)
    (hι0 : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h → h ≠ 0 →
      h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g ≠ 0)
    (hιrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι (T.Lo g).bim.ι K₀) (μ : ℂ),
        BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g) = μ • W.map φ)
    (hfin : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)) :
        Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite)
    (hrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)),
        ∃ (y' : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • y'.map φ) :
    LineTuples Xs (a * 2 ^ k * (3 ^ (finrank ℚ K₀ * t ^ 2)) ^ j) := by
  set B := 3 ^ (finrank ℚ K₀ * t ^ 2) with hB
  have hrow : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      (rowTuples Xs g h x).Finite ∧ (rowTuples Xs g h x).ncard ≤ B := by
    intro g h x hs
    obtain ⟨e, c, hU, hh, hsa, hc⟩ := hs
    obtain ⟨hf, hcard⟩ := rowTuples_finite_ncard φ proj g h x (idem_of_gram hU hh hc) hsa (ξ x) (hξ x)
      (hι0 g h x ⟨e, c, hU, hh, hsa, hc⟩) (hιrep g h x ⟨e, c, hU, hh, hsa, hc⟩) (hfin g h x ⟨e, c, hU, hh, hsa, hc⟩)
      (hrep g h x ⟨e, c, hU, hh, hsa, hc⟩)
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

/-- **The tuple bound of the table at passages through the words when every line has at most `2^k` projections**
(Lemma 42.3 and Theorem 44.4). -/
theorem lineTuples_of_bounds [Fintype Ξ] [Fintype T.Gl] (φ : K₀ →+* ℂ) (proj : LineProj Xs) {a k j t : ℕ}
    (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j)
    (hk : ∀ g : T.Gl, {h : T.Lo g ⟶ T.Lo g | h ≫ h = h ∧ BimCat.adj h = h}.Finite ∧
      {h : T.Lo g ⟶ T.Lo g | h ≫ h = h ∧ BimCat.adj h = h}.ncard ≤ 2 ^ k)
    (ht : ∀ (g : T.Gl) (x : Ξ), Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ≤ t)
    (ξ : ∀ x, 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ x (w : T.W), ξ x ▷ T.ob w ≫ ((Xs x).pass w).map = (λ_ (T.ob w)).hom ≫ (ρ_ (T.ob w)).inv ≫ T.ob w ◁ ξ x)
    (hι0 : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), h ≫ h = h → BimCat.adj h = h → h ≠ 0 →
      h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g ≠ 0)
    (hιrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ),
      ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι (T.Lo g).bim.ι K₀) (μ : ℂ),
        BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g) = μ • W.map φ)
    (hfin : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ),
      (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)) :
        Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite)
    (hrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ),
      ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)),
        ∃ (y' : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • y'.map φ) :
    LineTuples Xs (a * 2 ^ k * (3 ^ (finrank ℚ K₀ * t ^ 2)) ^ j) := by
  refine lineTuples_of_supports φ proj ha hj (fun g => ?_) ht ξ hξ (fun g h x hs => ?_)
    (fun g h x _ => hιrep g h x) (fun g h x _ => hfin g h x) (fun g h x _ => hrep g h x)
  · have hsub : {h | LineSupport T g h} ⊆ {h : T.Lo g ⟶ T.Lo g | h ≫ h = h ∧ BimCat.adj h = h} := by
      rintro h ⟨e, c, hU, hh, hsa, hc⟩
      exact ⟨idem_of_gram hU hh hc, hsa⟩
    exact ⟨(hk g).1.subset hsub, (Set.ncard_le_ncard hsub (hk g).1).trans (hk g).2⟩
  · obtain ⟨e, c, hU, hh, hsa, hc⟩ := hs
    exact hι0 g h x (idem_of_gram hU hh hc) hsa

/-- **The tuple bound of the table at passages through the words, dimension form** (Lemma 42.3 and Theorem 44.4). -/
theorem lineTuples_of_dims [Fintype Ξ] [Fintype T.Gl] (φ : K₀ →+* ℂ) (proj : LineProj Xs) {a k j t : ℕ}
    (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j) (hdim : ∀ g : T.Gl, Fintype.card (T.Lo g).bim.ι ≤ k)
    (M : ∀ g : T.Gl, Finset (T.Lo g ⟶ T.Lo g)) (h0 : ∀ g, ∀ m ∈ M g, m ≠ 0) (hi : ∀ g, ∀ m ∈ M g, m ≫ m = m)
    (ho : ∀ g, ∀ m ∈ M g, ∀ m' ∈ M g, m ≠ m' → m ≫ m' = 0)
    (hsum : ∀ g h, LineSupport T g h → ∃ S ⊆ M g, h = ∑ m ∈ S, m)
    (ht : ∀ (g : T.Gl) (x : Ξ), Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ≤ t)
    (ξ : ∀ x, 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ x (w : T.W), ξ x ▷ T.ob w ≫ ((Xs x).pass w).map = (λ_ (T.ob w)).hom ≫ (ρ_ (T.ob w)).inv ≫ T.ob w ◁ ξ x)
    (hι0 : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h → h ≠ 0 →
      h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g ≠ 0)
    (hιrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι (T.Lo g).bim.ι K₀) (μ : ℂ),
        BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g) = μ • W.map φ)
    (hfin : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)) :
        Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite)
    (hrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)),
        ∃ (y' : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • y'.map φ) :
    LineTuples Xs (a * 2 ^ k * (3 ^ (finrank ℚ K₀ * t ^ 2)) ^ j) :=
  lineTuples_of_supports φ proj ha hj
    (fun g => supports_finite_ncard_of_dim g (hdim g) (M g) (h0 g) (hi g) (ho g) (hsum g)) ht ξ hξ hι0 hιrep hfin
    hrep

end WordPassages

/-- **The tuples at a nonzero projection are finitely many, at most `3^(b t²)`** (Lemma 42.3). -/
theorem rowTuples_finite_ncard (φ : K₀ →+* ℂ) (proj : LineProj Xs T) (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ)
    (hhh : h ≫ h = h) (hsa : BimCat.adj h = h) (ξ : 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ W : BimCat F, ξ ▷ W ≫ (Xs x).pass W = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ ξ)
    (hι0 : h ≠ 0 → h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g ≠ 0)
    (hιrep : ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι (T.Lo g).bim.ι K₀) (μ : ℂ),
      BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g) = μ • W.map φ)
    (hfin : (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)) :
      Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite)
    (hrep : ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)),
      ∃ (y' : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • y'.map φ) :
    (rowTuples Xs T g h x).Finite ∧
      (rowTuples Xs T g h x).ncard ≤ 3 ^ (finrank ℚ K₀ * Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ^ 2) :=
  WordPassages.rowTuples_finite_ncard (Xs := fun x => (Xs x).atWords T) φ proj g h x hhh hsa ξ (fun w => hξ (T.ob w))
    hι0 hιrep hfin hrep

open Classical in
/-- **The tuple bound of the table** (Lemma 42.3 and Theorem 44.4): when every line has at most `2^k` supporting
projections,
the keys of the nonzero expressions lie in a list of length at most `a · 2^k · (3^(b t²))^j`. -/
theorem lineTuples_of_supports [Fintype Ξ] [Fintype T.Gl] (φ : K₀ →+* ℂ) (proj : LineProj Xs T) {a k j t : ℕ}
    (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j)
    (hk : ∀ g : T.Gl, {h | LineSupport T g h}.Finite ∧ {h | LineSupport T g h}.ncard ≤ 2 ^ k)
    (ht : ∀ (g : T.Gl) (x : Ξ), Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ≤ t)
    (ξ : ∀ x, 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ x (W : BimCat F), ξ x ▷ W ≫ (Xs x).pass W = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ ξ x)
    (hι0 : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h → h ≠ 0 →
      h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g ≠ 0)
    (hιrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι (T.Lo g).bim.ι K₀) (μ : ℂ),
        BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g) = μ • W.map φ)
    (hfin : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)) :
        Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite)
    (hrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)),
        ∃ (y' : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • y'.map φ) :
    LineTuples Xs T (a * 2 ^ k * (3 ^ (finrank ℚ K₀ * t ^ 2)) ^ j) :=
  WordPassages.lineTuples_of_supports (Xs := fun x => (Xs x).atWords T) φ proj ha hj hk ht ξ
    (fun x w => hξ x (T.ob w)) hι0 hιrep hfin hrep

/-- **The tuple bound of the table when every line has at most `2^k` projections** (Lemma 42.3 and Theorem 44.4): the
keys of
the nonzero expressions lie in a list of length at most `a · 2^k · (3^(b t²))^j`. -/
theorem lineTuples_of_bounds [Fintype Ξ] [Fintype T.Gl] (φ : K₀ →+* ℂ) (proj : LineProj Xs T) {a k j t : ℕ}
    (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j)
    (hk : ∀ g : T.Gl, {h : T.Lo g ⟶ T.Lo g | h ≫ h = h ∧ BimCat.adj h = h}.Finite ∧
      {h : T.Lo g ⟶ T.Lo g | h ≫ h = h ∧ BimCat.adj h = h}.ncard ≤ 2 ^ k)
    (ht : ∀ (g : T.Gl) (x : Ξ), Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ≤ t)
    (ξ : ∀ x, 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ x (W : BimCat F), ξ x ▷ W ≫ (Xs x).pass W = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ ξ x)
    (hι0 : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), h ≫ h = h → BimCat.adj h = h → h ≠ 0 →
      h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g ≠ 0)
    (hιrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ),
      ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι (T.Lo g).bim.ι K₀) (μ : ℂ),
        BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g) = μ • W.map φ)
    (hfin : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ),
      (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)) :
        Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite)
    (hrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ),
      ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)),
        ∃ (y' : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • y'.map φ) :
    LineTuples Xs T (a * 2 ^ k * (3 ^ (finrank ℚ K₀ * t ^ 2)) ^ j) :=
  WordPassages.lineTuples_of_bounds (Xs := fun x => (Xs x).atWords T) φ proj ha hj hk ht ξ
    (fun x w => hξ x (T.ob w)) hι0 hιrep hfin hrep

/-- **The tuple bound of the table, dimension form** (Lemma 42.3 and Theorem 44.4: `k` bounds the
dimension of every line):
the keys of the nonzero expressions lie in a list of length at most `a · 2^k · (3^(b t²))^j` when every line has
dimension at most `k` and every supporting projection is a sum of some of finitely many pairwise orthogonal nonzero
idempotents of its line (the minimal actual projections of the line). -/
theorem lineTuples_of_dims [Fintype Ξ] [Fintype T.Gl] (φ : K₀ →+* ℂ) (proj : LineProj Xs T) {a k j t : ℕ}
    (ha : Fintype.card T.Gl ≤ a) (hj : Fintype.card Ξ ≤ j) (hdim : ∀ g : T.Gl, Fintype.card (T.Lo g).bim.ι ≤ k)
    (M : ∀ g : T.Gl, Finset (T.Lo g ⟶ T.Lo g)) (h0 : ∀ g, ∀ m ∈ M g, m ≠ 0) (hi : ∀ g, ∀ m ∈ M g, m ≫ m = m)
    (ho : ∀ g, ∀ m ∈ M g, ∀ m' ∈ M g, m ≠ m' → m ≫ m' = 0)
    (hsum : ∀ g h, LineSupport T g h → ∃ S ⊆ M g, h = ∑ m ∈ S, m)
    (ht : ∀ (g : T.Gl) (x : Ξ), Fintype.card ((Xs x).obj ⊗ T.Lo g).bim.ι ≤ t)
    (ξ : ∀ x, 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ x (W : BimCat F), ξ x ▷ W ≫ (Xs x).pass W = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ ξ x)
    (hι0 : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h → h ≠ 0 →
      h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g ≠ 0)
    (hιrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι (T.Lo g).bim.ι K₀) (μ : ℂ),
        BimCat.mat (h ≫ (λ_ (T.Lo g)).inv ≫ ξ x ▷ T.Lo g) = μ • W.map φ)
    (hfin : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)) :
        Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite)
    (hrep : ∀ (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ), LineSupport T g h →
      ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)),
        ∃ (y' : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • y'.map φ) :
    LineTuples Xs T (a * 2 ^ k * (3 ^ (finrank ℚ K₀ * t ^ 2)) ^ j) :=
  WordPassages.lineTuples_of_dims (Xs := fun x => (Xs x).atWords T) φ proj ha hj hdim M h0 hi ho hsum ht ξ
    (fun x w => hξ x (T.ob w)) hι0 hιrep hfin hrep

end SymPlGH.Decision.Spaces.Pair
