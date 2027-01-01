module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AssemblySteps
public import SymPlGH.Evaluation.Parity.EvenField

/-!
# Reading complex terminal data in a number field

Theorem 15.22 (the spinors have algebraic coordinates in the fixed
coordinates of the sites; the terminal identifications are made once, over a fixed number
field).

Complex terminal data (`ComplexTerminal`) involve finitely many algebraic numbers: the
identifications on valid index lists, the spinor coordinates on valid lists, the scalars, the
constants of the labelled shapes, and roots of unity of order dividing the modulus.
`exists_commonConjugateField` puts them in one number field `L'` with a conjugation compatible with
the complex embedding; the data read there satisfy the identities of `TerminalOutput` because the
complex embedding of `L'` is injective (`pullback_statement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S S' : SiteAlphabet}

/-- The transport of a refinement read through a ring homomorphism. -/
theorem transport_map {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (R : Refinement S S' K)
    (R' : Refinement S S' K') (hw : R'.width = R.width) (hiso : ∀ t a y, R'.iso t a y = φ (R.iso t a y)) :
    ∀ (w : List (Fin S.types)) (ℓ y : List ℕ), R'.transport w ℓ y = φ (R.transport w ℓ y)
  | [], [], _ => by simp [Refinement.transport]
  | [], _ :: _, _ => by simp [Refinement.transport]
  | _ :: _, [], _ => by simp [Refinement.transport]
  | t :: ts, a :: as, y => by
    simp only [Refinement.transport, hw, map_mul]
    rw [transport_map φ R R' hw hiso ts as (y.drop R.width)]
    congr 1
    split_ifs with h
    · exact hiso t ⟨a, h⟩ _
    · simp

/-- A root of unity is algebraic. -/
theorem root_isAlgebraic {M : ℕ} (hM : 0 < M) {z : ℂ} (hz : z ^ M = 1) : IsAlgebraic ℚ z := by
  have : IsIntegral ℚ (z ^ M) := by rw [hz]; exact isIntegral_one
  exact (IsIntegral.of_pow hM this).isAlgebraic
/-- A quadratic phase of roots of unity read through an injective homomorphism. -/
theorem rootQuadratic_pull {G K : Type} [AddCommGroup G] [Field K] {M : ℕ} (φ : K →+* ℂ)
    (hM : 0 < M) (J : AddSubgroup G) (q : G → ℂ) (q' : G → K)
    (hq : IsRootQuadratic M (fun j : J => q j.val))
    (he : ∀ j ∈ J, φ (q' j) = q j) : IsRootQuadratic M (fun j : J => q' j.val) := by
  have inj := φ.injective
  have hne : ∀ j : J, q j.val ≠ 0 := by
    intro j h
    have := hq.pow j
    rw [h, zero_pow hM.ne'] at this
    exact zero_ne_one this
  obtain ⟨b, hbs, hbm, hbq⟩ := hq.polar
  have hb : ∀ s t : J, b s t = q (s + t).val / (q s.val * q t.val) := by
    intro s t
    rw [hbq s t]
    field_simp [hne s, hne t]
  refine ⟨fun s => inj (by rw [map_pow, he _ s.2, map_one]; exact hq.pow s),
    inj (by rw [he _ (0 : J).2, map_one]; exact hq.zero), ?_⟩
  refine ⟨fun s t => q' (s + t).val / (q' s.val * q' t.val), fun s t => ?_, fun s t u => ?_,
    fun s t => ?_⟩
  · apply inj
    simp only [map_div₀, map_mul, he _ (s + t).2, he _ (t + s).2, he _ s.2, he _ t.2]
    rw [← hb, ← hb, hbs]
  · apply inj
    simp only [map_div₀, map_mul, he _ (s + t + u).2, he _ (s + t).2, he _ u.2, he _ s.2,
      he _ t.2, he _ (s + u).2, he _ (t + u).2]
    rw [← hb, ← hb, ← hb, hbm]
  · apply inj
    simp only [map_div₀, map_mul, he _ (s + t).2, he _ s.2, he _ t.2]
    rw [← hb]
    exact hbq s t

/-- **Reading complex terminal data in a number field.** -/
theorem pullback_statement : PullbackStatement := by
  intro L S conj spinors hconjL T
  classical
  obtain ⟨S', R, sp, hiso, hev, isoAlg, isoZero, cAlg, cZero, blocks, scalar, scAlg, cover, law,
    form⟩ := T
  set M := form.modulus
  -- the constants of the labelled shapes
  let Lab : Fin sp.size → Prop := fun k => (∀ f ∈ sp.sites k, form.paired f = false) ∧
    ∃ (c : ℂ) (o : ℕ → ZMod M) (J : AddSubgroup (ℕ → ZMod M)) (q : (ℕ → ZMod M) → ℂ),
      c ≠ 0 ∧ IsAlgebraic ℚ c ∧ IsRootQuadratic M (fun j : J => q j.val) ∧
      ∀ ℓ ∈ indexLists S' (sp.sites k), sp.coeff k ℓ = open Classical in
        if concatCoords form.rank form.coord (sp.sites k) ℓ ∈ (fun j => o + j) '' (J : Set _) then
          c * q (concatCoords form.rank form.coord (sp.sites k) ℓ - o)
        else 0
  let cst : Fin sp.size → ℂ := fun k => if h : Lab k then Classical.choose h.2 else 1
  let roots : Finset ℂ := (Polynomial.nthRoots M (1 : ℂ)).toFinset
  let A := (Σ t : Fin S.types, Fin (S.spin t) × (indexLists S' (R.factors t))) ⊕
    ((Σ k : Fin sp.size, (indexLists S' (sp.sites k))) ⊕ (Fin spinors.size ⊕ (Fin sp.size ⊕ roots)))
  let v : A → ℂ := Sum.elim (fun p => R.iso p.1 p.2.1 p.2.2.1)
    (Sum.elim (fun p => sp.coeff p.1 p.2.1) (Sum.elim scalar (Sum.elim cst (fun z => z.1))))
  have hM : 0 < M := form.modulus_pos
  have alg : ∀ a, IsAlgebraic ℚ (v a) := by
    rintro (⟨t, a, y⟩ | ⟨k, ℓ⟩ | k | k | z)
    · exact isoAlg t a y.1 y.2
    · exact cAlg k ℓ.1 ℓ.2
    · exact scAlg k
    · simp only [v, Sum.elim_inr, Sum.elim_inl, cst]
      split_ifs with h
      · exact (Classical.choose_spec h.2).choose_spec.choose_spec.choose_spec.2.1
      · exact isAlgebraic_one
    · have hz : z.1 ^ M = 1 := by
        have := z.2
        simp only [roots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hM] at this
        exact this
      exact root_isAlgebraic hM hz
  obtain ⟨E, ι₁, -, w, conj', h1, -, hw, hconj⟩ :=
    Parity.exists_commonConjugateField L L v alg
  let ι : L.K →+* E.K := ι₁.toRingHom
  have hemb : ∀ x, E.complexEmbedding (ι x) = L.complexEmbedding x := h1
  have inj := E.complexEmbedding.injective
  have hconj' : ∀ x, E.complexEmbedding (conj' x) = starRingEnd ℂ (E.complexEmbedding x) :=
    fun x => hconj x
  have hι : ∀ x, ι (conj x) = conj' (ι x) := fun x =>
    inj (by rw [hconj', hemb, hemb, hconjL])
  -- the data in `E`
  let isoE : (t : Fin S.types) → Fin (S.spin t) → List ℕ → E.K := fun t a y =>
    if h : y ∈ indexLists S' (R.factors t) then w (Sum.inl ⟨t, a, ⟨y, h⟩⟩) else 0
  have eIso : ∀ t a y, E.complexEmbedding (isoE t a y) = R.iso t a y := by
    intro t a y
    simp only [isoE]
    split_ifs with h
    · rw [hw]; rfl
    · rw [map_zero, isoZero t a y h]
  let R' : Refinement S S' E.K := ⟨R.width, R.factor, isoE⟩
  let coeffE : Fin sp.size → List ℕ → E.K := fun k ℓ =>
    if h : ℓ ∈ indexLists S' (sp.sites k) then w (Sum.inr (Sum.inl ⟨k, ⟨ℓ, h⟩⟩)) else 0
  have eCoeff : ∀ k ℓ, E.complexEmbedding (coeffE k ℓ) = sp.coeff k ℓ := by
    intro k ℓ
    simp only [coeffE]
    split_ifs with h
    · rw [hw]; rfl
    · rw [map_zero, cZero k ℓ h]
  let spinors' : SpinorList E S' := ⟨sp.size, sp.sites, coeffE⟩
  let scalarE : Fin spinors.size → E.K := fun k => w (Sum.inr (Sum.inr (Sum.inl k)))
  have eScalar : ∀ k, E.complexEmbedding (scalarE k) = scalar k := fun k => hw _
  let rootE : ℂ → E.K := fun z => if h : z ∈ roots then w (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨z, h⟩))))
    else 0
  have eRoot : ∀ z : ℂ, z ^ M = 1 → E.complexEmbedding (rootE z) = z := by
    intro z hz
    have hmem : z ∈ roots := by
      simp only [roots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hM]; exact hz
    simp only [rootE, hmem, ↓reduceDIte]
    rw [hw]; rfl
  have eSign : ∀ e : ZMod 2, E.complexEmbedding (signOf E e) = sgn ℂ e := by
    intro e; unfold signOf sgn; split_ifs <;> simp
  refine ⟨E, ι, conj', S', R', spinors', hι, hconj', ?_, ?_, ⟨?_⟩, ⟨?_⟩⟩
  · -- isometry
    intro t a b
    apply inj
    rw [map_sum]
    have := hiso t a b
    have eIso' : ∀ t a y, E.complexEmbedding (R'.iso t a y) = R.iso t a y := eIso
    simp only [map_mul, hconj', eIso']
    convert this using 1
    all_goals first | rfl | (split_ifs <;> simp)
  · -- evenness
    intro t a y h
    apply hev t a y
    intro h0
    apply h
    apply inj
    rw [eIso, h0, map_zero]
  · -- the law
    refine ⟨blocks, scalarE, fun k => ⟨⟨(cover k).1, (cover k).2.1⟩, (cover k).2.2⟩, fun k x => ?_⟩
    apply inj
    have htr : ∀ (wd : List (Fin S.types)) (ℓ y : List ℕ),
        E.complexEmbedding (R'.transport wd ℓ y) = R.transport wd ℓ y :=
      fun wd ℓ y => (transport_map E.complexEmbedding R' R rfl (fun t a y => (eIso t a y).symm)
        wd ℓ y).symm
    rw [map_sum, map_mul]
    simp only [map_mul, hemb, htr]
    have hpv : E.complexEmbedding (productValue spinors' (blocks k) x) =
        cProductValue sp (blocks k) x := by
      unfold productValue cProductValue
      rw [map_mul, eSign, map_list_prod, List.map_map]
      congr 2
      refine List.map_congr_left fun b _ => ?_
      exact eCoeff b.1 _
    rw [hpv, eScalar]
    exact law k x
  · -- the terminal form
    refine ⟨form.paired, M, form.modulus_even, hM, form.rank, form.coord, form.coord_injective,
      form.coord_subgroup, form.parity_affine, ?_, fun k => ?_⟩
    · intro k ℓ ℓ' hv hv' h1' h2'
      refine form.homogeneous k ℓ ℓ' hv hv' ?_ ?_
      · intro h0; apply h1'; apply inj; rw [map_zero]; exact (eCoeff k ℓ).trans h0
      · intro h0; apply h2'; apply inj; rw [map_zero]; exact (eCoeff k ℓ').trans h0
    · rcases form.shape k with h0 | hpair | ⟨hlab, hex⟩
      · left
        intro ℓ
        apply inj
        rw [map_zero, eCoeff]
        by_cases hℓ : ℓ ∈ indexLists S' (sp.sites k)
        · exact h0 ℓ hℓ
        · exact cZero k ℓ hℓ
      · exact Or.inr (Or.inl hpair)
      · right; right
        have hL : Lab k := ⟨hlab, hex⟩
        obtain ⟨o, J, q, hc0, -, hq, heq⟩ := Classical.choose_spec hex
        set c := Classical.choose hex with hcdef
        have hcst : cst k = c := by simp [cst, hL, hcdef]
        let cE : E.K := w (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        have ecE : E.complexEmbedding cE = c := (hw _).trans hcst
        let qE : (ℕ → ZMod M) → E.K := fun u => if u ∈ J then rootE (q u) else 0
        have eq : ∀ j ∈ J, E.complexEmbedding (qE j) = q j := by
          intro j hj
          simp only [qE, hj, ite_true]
          exact eRoot _ (hq.pow ⟨j, hj⟩)
        refine ⟨hlab, cE, o, J, qE, ?_, rootQuadratic_pull E.complexEmbedding hM J q qE hq eq, ?_⟩
        · intro h; apply hc0; rw [← ecE, h, map_zero]
        · intro ℓ hℓ
          apply inj
          change E.complexEmbedding (coeffE k ℓ) = _
          rw [eCoeff, heq ℓ hℓ]
          split_ifs with hin
          · obtain ⟨j, hj, hjeq⟩ := hin
            have hmem : concatCoords form.rank form.coord (sp.sites k) ℓ - o ∈ J := by
              rw [← hjeq, add_sub_cancel_left]; exact hj
            rw [map_mul, ecE, eq _ hmem]
          · rw [map_zero]

end Structure

end SymPlGH.Evaluation.Odd.Overlap
