module

public import SymPlGH.Decision.Bounded.Stable
public import SymPlGH.Decision.Spaces.Sharp.Bend
public import SymPlGH.Decision.Spaces.Fibres.Statement

/-!
# Finitely many maps `b` on short words (Theorem 43.9)

Theorem 43.9, the selection of the maps on the remainders. For a pair `i, j` the endomorphisms of
`R̄_i R_j` factoring through symmetric words of length at most `m` span a subspace `J_{ij}(m)`, increasing
in `m` (the ideal whose support projection is `Q_{ij}(m)` of the text). Along `m_0`, `m_{a+1} = g(m_a)`
some `a` at most the total dimension `r` of these endomorphism spaces has `J(m_a) = J(g(m_a))` for all pairs
(`exists_stable`). Factoring through the words of length at most `m_a` then expresses every target map
`R_i U → R_j V` with `|U| + |V| ≤ g(m_a)` as `∑ (b 1_V)(1_i f_α)` with `|B_α| ≤ m_a`
(`exists_boundedRemainderMaps`): the spaces `H` of the word lemma are all maps at those lengths as soon as the
symmetric maps contain all target maps between symmetric words of total length at most `g(m_a) + m_a`.

The text bounds the number of maps by the rank `r = (∑ dim R_i)²`; the Lean bound on the index `a` is the
total dimension of the endomorphism spaces `End(R̄_i R_j)`, which serves the same purpose (a computable
bound from the dimensions).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Spaces

universe u v

section Factor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

/-- The span of the endomorphisms of `X` factoring through the objects `O w` with `P w`. -/
def throughSpan {ι : Type*} (O : ι → C) (P : ι → Prop) (X : C) : Submodule ℂ (X ⟶ X) :=
  Submodule.span ℂ (throughSet (fun w : {w // P w} => O w) X)

/-- The span of maps factoring through words satisfying `P` grows when `P` is weakened. -/
theorem throughSpan_mono {ι : Type*} (O : ι → C) {P P' : ι → Prop} (h : ∀ w, P w → P' w) (X : C) :
    throughSpan O P X ≤ throughSpan O P' X := by
  refine Submodule.span_mono ?_
  rintro k ⟨w, hk, gk, rfl⟩
  exact ⟨⟨w.1, h _ w.2⟩, hk, gk, rfl⟩

/-- **Factoring through a smaller class with the same span** (Theorem 43.9: maps from words of length up to
`L + 2m` factor through words of length at most `m` once the projections agree), with at most
`dim End(X)` factors: the factors come from a linearly independent part of the spanning set. -/
theorem exists_factorization_of_le_card (rows : ∀ X : C, d.RowState X) (X : C)
    [FiniteDimensional ℂ (X ⟶ X)] {ι : Type*} (O : ι → C) (P Q : ι → Prop)
    (hspan : throughSpan O Q X ≤ throughSpan O P X) :
    ∃ (N : ℕ) (k : Fin N → ι) (h : ∀ l, X ⟶ O (k l)) (g : ∀ l, O (k l) ⟶ X),
      N ≤ Module.finrank ℂ (X ⟶ X) ∧ (∀ l, P (k l)) ∧ ∀ w, Q w → ∀ x : O w ⟶ X, x = ∑ l, (x ≫ h l) ≫ g l := by
  classical
  obtain ⟨N, k, h, g, hfac⟩ := exists_factorization rows X (fun w : {w // Q w} => O w)
  set e : X ⟶ X := ∑ l, h l ≫ g l with he_def
  have he : e ∈ throughSpan O Q X :=
    Submodule.sum_mem _ fun l _ => Submodule.subset_span ⟨k l, h l, g l, rfl⟩
  have hx : ∀ w (hw : Q w) (x : O w ⟶ X), x = x ≫ e := fun w hw x => by
    rw [he_def, Preadditive.comp_sum]
    conv_lhs => rw [hfac ⟨w, hw⟩ x]
    simp only [Category.assoc]
  obtain ⟨b, hbS, hbspan, hli⟩ := exists_linearIndependent ℂ (throughSet (fun w : {w // P w} => O w) X)
  have hfin : b.Finite := hli.set_finite_of_isNoetherian
  let _ : Fintype b := hfin.fintype
  have he' : e ∈ Submodule.span ℂ b := by
    rw [hbspan]; exact hspan he
  obtain ⟨c, hc⟩ := Submodule.mem_span_iff_of_fintype.1 he'
  let σ : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  choose w h' g' hk using fun m : Fin (Fintype.card b) => hbS (σ m).2
  refine ⟨Fintype.card b, fun m => (w m).1, fun m => c (σ m) • h' m, g', hli.fintype_card_le_finrank,
    fun m => (w m).2, fun v hv x => ?_⟩
  have hc' : ∑ m, c (σ m) • ((σ m : b) : X ⟶ X) = e := by
    rw [← hc]; exact Equiv.sum_comp σ (fun a => c a • (a : X ⟶ X))
  conv_lhs => rw [hx v hv x, ← hc']
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hk m, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, Category.assoc]

/-- When the span of maps through the objects `O w` with `Q w` is contained in the span for `P`,
    there are finitely many maps through objects `O k` with `P k` such that every map `x : O w ⟶ X`
    with `Q w` is the sum of `(x ≫ h l) ≫ g l`. -/
theorem exists_factorization_of_le (rows : ∀ X : C, d.RowState X) (X : C) [FiniteDimensional ℂ (X ⟶ X)]
    {ι : Type*} (O : ι → C) (P Q : ι → Prop) (hspan : throughSpan O Q X ≤ throughSpan O P X) :
    ∃ (N : ℕ) (k : Fin N → ι) (h : ∀ l, X ⟶ O (k l)) (g : ∀ l, O (k l) ⟶ X),
      (∀ l, P (k l)) ∧ ∀ w, Q w → ∀ x : O w ⟶ X, x = ∑ l, (x ≫ h l) ≫ g l := by
  obtain ⟨N, k, h, g, -, hP, hfac⟩ := exists_factorization_of_le_card rows X O P Q hspan
  exact ⟨N, k, h, g, hP, hfac⟩

end Factor

section Remainders

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

/-- **Finitely many `b` on words of length at most `m_a` make the spaces all maps at the lengths
`|U| + |V| ≤ g(m_a)`** (Theorem 43.9). -/
theorem exists_boundedRemainderMaps [Fintype κ] (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (dR : Option κ → C)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (dw : Word Λ → Word Λ)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (hdw : ∀ V, wlen (dw V) = wlen V)
    (gr : ℕ → ℕ) (hgr : ∀ m, m ≤ gr m) (m₀ : ℕ) :
    ∃ a ≤ ∑ t : Option κ × Option κ, Module.finrank ℂ (dR t.1 ⊗ rem R t.2 ⟶ dR t.1 ⊗ rem R t.2),
      ∃ bs : RemainderMaps κ Λ R D, (∀ i j, Finite (bs.idx i j)) ∧
        (∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ mseq gr m₀ a) ∧
        ∀ 𝒮 : SymmetricSpaces D d,
          (∀ U' V' : Word Λ, wlen U' + wlen V' ≤ gr (mseq gr m₀ a) + mseq gr m₀ a → 𝒮.S U' V' = ⊤) →
          ∀ i U j V, wlen U + wlen V ≤ gr (mseq gr m₀ a) → H 𝒮 bs i U j V = ⊤ := by
  classical
  let X : Option κ × Option κ → C := fun t => dR t.1 ⊗ rem R t.2
  have : ∀ t, FiniteDimensional ℂ (X t ⟶ X t) := fun t => fin _ _
  let J : ∀ t, ℕ → Submodule ℂ (X t ⟶ X t) := fun t m => throughSpan (real D) (fun w => wlen w ≤ m) (X t)
  have hmono : ∀ t, Monotone (J t) := fun t m m' hm =>
    throughSpan_mono (real D) (fun w hw => hw.trans hm) (X t)
  obtain ⟨a, ha, hst⟩ := exists_stable J hmono gr hgr m₀
  set ma := mseq gr m₀ a
  have fac := fun (i j : Option κ) =>
    exists_factorization_of_le (d := d.toComplexDagger) rows (X (i, j)) (real D)
      (fun w => wlen w ≤ ma) (fun w => wlen w ≤ gr ma) (hst (i, j)).le
  choose N k h g hP hfac using fac
  let bs : RemainderMaps κ Λ R D :=
    { idx := fun i j => Fin (N i j)
      word := fun {i j} l => k i j l
      map := fun {i j} l =>
        letI := pairR i
        (tensorLeftHomEquiv (real D (k i j l)) (dR i) (rem R i) (rem R j)).symm (g i j l) }
  refine ⟨a, ha, bs, fun i j => inferInstanceAs (Finite (Fin (N i j))), fun i j l => hP i j l, ?_⟩
  intro 𝒮 h𝒮 i U j V hUV
  refine eq_top_iff.mpr fun f _ => ?_
  let _ := pairR i
  let _ := pairW V
  set f₁ := (tensorRightHomEquiv (rem R i ⊗ real D U) (real D (dw V)) (real D V) (rem R j)).symm f
  set f₂ : rem R i ⊗ real D (.tensor U (dw V)) ⟶ rem R j := (α_ _ _ _).inv ≫ f₁
  set f₃ := tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i) (rem R j) f₂
  have hw : wlen (Word.tensor U (dw V)) ≤ gr ma := by simp only [wlen, hdw]; exact hUV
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
  have hlen : wlen U + wlen (Word.tensor (bs.word l) V) ≤ gr ma + ma := by
    have h1 : wlen (k i j l) ≤ ma := hP i j l
    have h2 : wlen U + wlen V ≤ gr ma := hUV
    show wlen U + (wlen (k i j l) + wlen V) ≤ gr ma + ma
    omega
  rw [h𝒮 _ _ hlen]
  exact Submodule.mem_top

end Remainders

end SymPlGH.Decision.Bounded
