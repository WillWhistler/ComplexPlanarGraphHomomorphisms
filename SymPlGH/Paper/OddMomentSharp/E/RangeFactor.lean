module

public import SymPlGH.Decision.Bounded.FactorAt
public import SymPlGH.Paper.OddMomentSharp.C.StableIndex

/-!
# The listed maps chosen by range (Theorem 43.9, Lemma 43.7)

For a pair of remainders `(i, j)`, the maps of the family from short strings into `R̄_i R_j` span a space whose
ranges have dimension `Q_(ij)`, the contribution of the pair to `Q_l`. The listed maps of the pair are chosen so
that the maps `v_α` to which they bend satisfy `∑ v_α v_α* = Π`, the projection onto that span of ranges; there
are at most `Q_(ij)` of them.

`exists_factorization_of_le_range` is the factorization behind this choice, stated for the endomorphisms of an
object `X` with a faithful matrix representation: maps from objects of a class `Q` into `X` factor as
`x = ∑ (x ≫ h_l) ≫ g_l` through at most `rangeDim` objects of a class `P` whose maps span at least those of `Q`.
The `g_l` are chosen from maps whose ranges form a basis of the span of the ranges; the left unit is
`e = c ≫ ∑ g_l† ≫ g_l` with `c` a polynomial in `A = ∑ g_l† ≫ g_l` absorbing `A` (`exists_absorb`), and
the faithfulness of the states on `X` shows that `e` fixes every map of the span.

`exists_remainderMaps_at_range` is the resulting choice of the maps `b`, at most
`rangeDim (J_(ij)(m))` of them for each pair.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory Polynomial
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Bounded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Matrix

universe u v

section Factor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

/-- **A sum of adjoint squares out of `X` vanishes only if every term does**, for a faithful state on `X`. -/
theorem eq_zero_of_sum_comp_adjoint {X : C} (st : d.RowState X) {N : ℕ} {Y : Fin N → C}
    (f : ∀ l, X ⟶ Y l) (h : ∑ l, f l ≫ d.adjoint (f l) = 0) (l : Fin N) : f l = 0 := by
  apply st.faithful (Y l) (f l)
  have hre : ∀ m, 0 ≤ (st.functional (f m ≫ d.adjoint (f m))).re := fun m => st.positive _ (f m)
  have him : ∀ m, (st.functional (f m ≫ d.adjoint (f m))).im = 0 := by
    intro m
    have h1 := st.hermitian (f m ≫ d.adjoint (f m))
    rw [d.adjoint_comp, d.adjoint_adjoint] at h1
    have h2 := congrArg Complex.im h1
    rw [Complex.star_def, Complex.conj_im] at h2
    linarith
  have hsum : ∑ m, (st.functional (f m ≫ d.adjoint (f m))).re = 0 := by
    have h1 := congrArg (fun z => (st.functional z).re) h
    simp only [map_sum, Complex.re_sum, map_zero, Complex.zero_re] at h1
    exact h1
  have hl : (st.functional (f l ≫ d.adjoint (f l))).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hre m)).1 hsum l (Finset.mem_univ _)
  exact Complex.ext hl (him l)

/-- The matrices of a polynomial in an endomorphism are the polynomial in its matrix. -/
theorem EndMatRep.exists_aeval {X : C} (Rp : EndMatRep d X) (hid : Rp.ρ (𝟙 X) = 1) (A : X ⟶ X)
    (q : ℂ[X]) : ∃ c : X ⟶ X, Rp.ρ c = aeval (Rp.ρ A) q := by
  have hpow : ∀ n : ℕ, ∃ c : X ⟶ X, Rp.ρ c = Rp.ρ A ^ n := by
    intro n
    induction n with
    | zero => exact ⟨𝟙 X, by rw [hid, pow_zero]⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c ≫ A, by rw [Rp.map_comp, hc, pow_succ']⟩
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c₁, h₁⟩ := hp
    obtain ⟨c₂, h₂⟩ := hq
    exact ⟨c₁ + c₂, by rw [map_add, h₁, h₂, map_add]⟩
  | monomial n a =>
    obtain ⟨c, hc⟩ := hpow n
    exact ⟨a • c, by rw [map_smul, hc, aeval_monomial, Algebra.smul_def]⟩

/-- **Factoring through at most `rangeDim` objects** (the listed maps of Lemma 43.7, chosen by range): if the
maps through the objects of a class `Q` lie in the span `I` of those through a class `P`, then every map from an
object of `Q` into `X` factors as `x = ∑ (x ≫ h_l) ≫ g_l` through at most `rangeDim I` objects of `P`, the
dimension of the span of the ranges of the matrices of `I`. -/
theorem exists_factorization_of_le_range (rows : ∀ X : C, d.RowState X) {X : C} (Rp : EndMatRep d X)
    (hid : Rp.ρ (𝟙 X) = 1) {ι : Type*} (O : ι → C) (P Q : ι → Prop)
    (hspan : throughSpan O Q X ≤ throughSpan O P X) :
    ∃ (N : ℕ) (k : Fin N → ι) (h : ∀ l, X ⟶ O (k l)) (g : ∀ l, O (k l) ⟶ X),
      N ≤ Rp.rangeDim (throughSpan O P X) ∧ (∀ l, P (k l)) ∧
        ∀ w, Q w → ∀ x : O w ⟶ X, x = ∑ l, (x ≫ h l) ≫ g l := by
  classical
  set I := throughSpan O P X with hIdef
  set W := rangeSpan (I.map Rp.ρ) with hWdef
  let S0 : Set (Rp.ι → ℂ) :=
    {v | ∃ t ∈ throughSet (fun w : {w // P w} => O w) X, ∃ u, Rp.ρ t *ᵥ u = v}
  have hS0 : Submodule.span ℂ S0 = W := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro v ⟨t, ht, u, rfl⟩
      exact mulVec_mem_rangeSpan _ (Submodule.mem_map_of_mem (Submodule.subset_span ht)) u
    · refine Submodule.span_le.2 ?_
      rintro v ⟨B, hB, u, rfl⟩
      obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hB
      clear hB
      show Rp.ρ f *ᵥ u ∈ Submodule.span ℂ S0
      induction hf using Submodule.span_induction with
      | mem t ht => exact Submodule.subset_span ⟨t, ht, u, rfl⟩
      | zero => rw [map_zero, Matrix.zero_mulVec]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add, Matrix.add_mulVec]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul, Matrix.smul_mulVec]; exact Submodule.smul_mem _ c hx
  obtain ⟨b, hbS, hbspan, hli⟩ := exists_linearIndependent ℂ S0
  have hfin : b.Finite := hli.set_finite_of_isNoetherian
  let _ : Fintype b := hfin.fintype
  have hcard : Fintype.card b = Module.finrank ℂ W := by
    rw [← hS0, ← hbspan, ← finrank_span_eq_card hli, Subtype.range_coe]
  let σ : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  choose t ht u hu using fun m : Fin (Fintype.card b) => hbS (σ m).2
  choose w h' g ht' using fun m => ht m
  -- the positive map `A` and the left unit `e`
  set A : X ⟶ X := ∑ m, d.adjoint (g m) ≫ g m with hA
  have hAsa : d.adjoint A = A := by
    simp only [A, map_sum, d.adjoint_comp, d.adjoint_adjoint]
  set M := Rp.ρ A with hM
  have hMh : Mᴴ = M := by rw [hM, ← Rp.map_adjoint, hAsa]
  obtain ⟨q, hq⟩ := exists_absorb hMh
  obtain ⟨c, hc⟩ := Rp.exists_aeval hid A q
  have hcomm : aeval M q * M = M * aeval M q := by
    have h1 := map_mul (aeval M) q Polynomial.X
    have h2 := map_mul (aeval M) Polynomial.X q
    rw [aeval_X] at h1 h2
    rw [← h1, ← h2, mul_comm]
  set e : X ⟶ X := c ≫ A with he
  have hρe : Rp.ρ e = M * aeval M q := by rw [he, Rp.map_comp, hc]
  have hAe : A ≫ e = A := by
    apply Rp.injective
    rw [Rp.map_comp, hρe, ← hM, Matrix.mul_assoc, hcomm, hq]
  -- `e` fixes every `g_m`
  have hge : ∀ m, g m ≫ e = g m := by
    have hz : ∑ m, (d.adjoint (𝟙 X - e) ≫ d.adjoint (g m)) ≫ d.adjoint (d.adjoint (𝟙 X - e) ≫ d.adjoint (g m)) = 0 := by
      simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
      rw [← Preadditive.comp_sum]
      have : ∑ m, d.adjoint (g m) ≫ g m ≫ (𝟙 X - e) = A ≫ (𝟙 X - e) := by
        rw [hA, Preadditive.sum_comp]; simp only [Category.assoc]
      rw [this, Preadditive.comp_sub, Category.comp_id, hAe, sub_self, Limits.comp_zero]
    intro m
    have h0 := eq_zero_of_sum_comp_adjoint (rows X) _ hz m
    have h1 := congrArg d.adjoint h0
    rw [d.adjoint_comp, d.adjoint_adjoint, d.adjoint_adjoint, map_zero, Preadditive.comp_sub,
      Category.comp_id, sub_eq_zero] at h1
    exact h1.symm
  -- `e` fixes the span of the ranges
  have hEb : ∀ m, Rp.ρ e *ᵥ (σ m : Rp.ι → ℂ) = σ m := by
    intro m
    rw [← hu m, Matrix.mulVec_mulVec, ← Rp.map_comp, ht' m, Category.assoc, hge m]
  have hEW : ∀ v ∈ W, Rp.ρ e *ᵥ v = v := by
    intro v hv
    rw [← hS0, ← hbspan] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      have := hEb (σ.symm ⟨v, hv⟩)
      rwa [Equiv.apply_symm_apply] at this
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy]
    | smul a x _ hx => rw [Matrix.mulVec_smul, hx]
  have hI : ∀ f ∈ I, f ≫ e = f := by
    intro f hf
    apply Rp.injective
    rw [Rp.map_comp]
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
      hEW _ (mulVec_mem_rangeSpan _ (Submodule.mem_map_of_mem hf) x)]
  -- the factorization
  refine ⟨Fintype.card b, fun m => (w m).1, fun m => c ≫ d.adjoint (g m), g,
    (hcard.trans rfl).le, fun m => (w m).2, ?_⟩
  intro w₀ hw₀ x
  have hxx : d.adjoint x ≫ x ∈ I :=
    hspan (Submodule.subset_span ⟨⟨w₀, hw₀⟩, d.adjoint x, x, rfl⟩)
  have hxe : x ≫ e = x := by
    have h1 := hI _ hxx
    have hz : d.adjoint (x ≫ (𝟙 X - e)) ≫ d.adjoint (d.adjoint (x ≫ (𝟙 X - e))) = 0 := by
      rw [d.adjoint_adjoint, d.adjoint_comp, Category.assoc, ← Category.assoc (d.adjoint x),
        Preadditive.comp_sub, Category.comp_id, h1, sub_self, Limits.comp_zero]
    have h0 := (rows X).faithful _ _ (by rw [hz, map_zero])
    have h2 := congrArg d.adjoint h0
    rw [d.adjoint_adjoint, map_zero, Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h2
    exact h2.symm
  conv_lhs => rw [← hxe]
  rw [he, hA, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Category.assoc]

end Factor

/-! ### The maps `b` chosen by range -/

section Remainders

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Right-nested words of at most `m` letters have length at most `m`. -/
theorem throughSpan_canon_le (X : C) (m : ℕ) :
    throughSpan (real D) (fun w => ∃ l : List Λ, w = canonL l ∧ l.length ≤ m) X ≤
      throughSpan (real D) (fun w => wlen w ≤ m) X :=
  throughSpan_mono (real D) (fun w ⟨l, e, hl⟩ => by rw [e, wlen_canonL]; exact hl) X

/-- **The maps `b` at a stable length, chosen by range** (Lemma 43.7 and the listed maps of Theorem 43.9): as
`exists_remainderMaps_at_card`, with at most `rangeDim (J_(ij)(m))` maps for the pair `(i, j)`, the dimension
of the span of the ranges of the maps through words of length at most `m` into `R̄_i R_j`, that is the
contribution of the pair to `Q_m`. -/
theorem exists_remainderMaps_at_range (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (dR : Option κ → C)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (dw : Word Λ → Word Λ)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (hdw : ∀ V, wlen (dw V) = wlen V)
    (Rp : ∀ i j, EndMatRep d.toComplexDagger (dR i ⊗ rem R j)) (hid : ∀ i j, (Rp i j).ρ (𝟙 _) = 1)
    {m G : ℕ}
    (hst : ∀ i j, throughSpan (real D) (fun w => wlen w ≤ G) (dR i ⊗ rem R j) ≤
      throughSpan (real D) (fun w => wlen w ≤ m) (dR i ⊗ rem R j)) :
    ∃ bs : RemainderMaps κ Λ R D, (∀ i j, Finite (bs.idx i j)) ∧
      (∀ i j, Nat.card (bs.idx i j) ≤
        (Rp i j).rangeDim (throughSpan (real D) (fun w => wlen w ≤ m) (dR i ⊗ rem R j))) ∧
      (∀ i j (x : bs.idx i j), ∃ l : List Λ, bs.word x = canonL l ∧ l.length ≤ m) ∧
      (∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ m) ∧
      ∀ 𝒮 : SymmetricSpaces D d,
        (∀ U' V' : Word Λ, wlen U' + wlen V' ≤ G + m → 𝒮.S U' V' = ⊤) →
        ∀ i U j V, wlen U + wlen V ≤ G → H 𝒮 bs i U j V = ⊤ := by
  classical
  have fac := fun (i j : Option κ) =>
    exists_factorization_of_le_range (d := d.toComplexDagger) rows (Rp i j) (hid i j) (real D)
      (fun w => ∃ l : List Λ, w = canonL l ∧ l.length ≤ m) (fun w => wlen w ≤ G)
      ((hst i j).trans (throughSpan_le_canon _ m))
  choose N k h g hN hP hfac using fac
  have hP' : ∀ i j l, wlen (k i j l) ≤ m := fun i j l => by
    obtain ⟨l', e, hl'⟩ := hP i j l
    rw [e, wlen_canonL]; exact hl'
  let bs : RemainderMaps κ Λ R D :=
    { idx := fun i j => Fin (N i j)
      word := fun {i j} l => k i j l
      map := fun {i j} l =>
        letI := pairR i
        (tensorLeftHomEquiv (real D (k i j l)) (dR i) (rem R i) (rem R j)).symm (g i j l) }
  refine ⟨bs, fun i j => inferInstanceAs (Finite (Fin (N i j))),
    fun i j => (Nat.card_eq_fintype_card.trans (Fintype.card_fin _)).trans_le
      ((hN i j).trans ((Rp i j).rangeDim_mono (throughSpan_canon_le _ m))),
    fun i j l => hP i j l, fun i j l => hP' i j l, ?_⟩
  intro 𝒮 h𝒮 i U j V hUV
  refine eq_top_iff.mpr fun f _ => ?_
  let _ := pairR i
  let _ := pairW V
  set f₁ := (tensorRightHomEquiv (rem R i ⊗ real D U) (real D (dw V)) (real D V) (rem R j)).symm f
  set f₂ : rem R i ⊗ real D (.tensor U (dw V)) ⟶ rem R j := (α_ _ _ _).inv ≫ f₁
  set f₃ := tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i) (rem R j) f₂
  have hw : wlen (Word.tensor U (dw V)) ≤ G := by simp only [wlen, hdw]; exact hUV
  have e1 : f = tensorRightHomEquiv _ _ _ _ f₁ := (Equiv.apply_symm_apply _ f).symm
  have e2 : f₁ = (α_ _ _ _).hom ≫ f₂ := by simp [f₂]
  have e3 : f₂ = ∑ l, rem R i ◁ (f₃ ≫ h i j l) ≫ bs.map l := by
    have e3a : f₂ = (tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i)
        (rem R j)).symm (∑ l, (f₃ ≫ h i j l) ≫ g i j l) := by
      rw [← hfac i j _ hw f₃]; exact (Equiv.symm_apply_apply _ _).symm
    rw [e3a, tensorLeftHomEquiv_symm_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tensorLeftHomEquiv_symm_naturality]
  rw [e1, e2, e3, Preadditive.comp_sum, tensorRightHomEquiv_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [unbend_term]
  refine term_mem (𝒮 := 𝒮) (bs := bs) l ?_
  have hlen : wlen U + wlen (Word.tensor (bs.word l) V) ≤ G + m := by
    have h1 : wlen (k i j l) ≤ m := hP' i j l
    show wlen U + (wlen (k i j l) + wlen V) ≤ G + m
    omega
  rw [h𝒮 _ _ hlen]
  exact Submodule.mem_top

end Remainders

/-! ### The representation in bimodules is unital -/

section Bim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

theorem EndMatRep.ofBimFunctor_id (G : BimFunctor d F) (X : C) :
    (EndMatRep.ofBimFunctor G X).ρ (𝟙 X) = 1 := by
  change mat (G.map (𝟙 X)) = 1
  rw [G.map_id]; rfl

end Bim

end SymPlGH.Paper.OddMomentSharp
