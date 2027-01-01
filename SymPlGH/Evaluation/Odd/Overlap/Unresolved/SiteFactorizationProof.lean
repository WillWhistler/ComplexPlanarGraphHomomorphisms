module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.FactorSplit

/-!
# The site factorization (Lemma 15.21, first half)

See Section 15.

`FactorList C t X`: graded-simple factors of `X`, minimal for projections, with actual projections,
pairwise supercommuting, whose ordered products span `X`, with the product of the dimensions equal
to `dim X`. It exists for every graded-simple `X` with an actual projection (`exists_factorList`),
by strong induction on `dim X`: if `X` is not minimal, an actual unital range `U ⊊ X` of least
dimension is graded-simple (`gradedSimple_of_unresolved`) and minimal for projections, and
`X = U · V` with `V` the graded commutant of `U` in `X` (`split_facts`, `commutantIn_simple`,
`commutantIn_proj`); the list of `X` is `U` followed by the list of `V`. Applied to the whole site
algebra this proves `SiteFactorizationStatement` (`siteFactorizationStatement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {S : SiteAlphabet}

/-- A graded `*`-subalgebra of the site is minimal for projections: every actual projection onto a
subspace of it fixing the unit projects onto the unit line or is the identity on it. -/
def MinimalFor {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    (t : Fin S.types) (X : Algebra.Super.GradedStarSub (sitePar S t)) : Prop :=
  ∀ Q ∈ CActual C [t] [t], Q * Q = Q → Qᴴ = Q →
    (∀ x, actOn Q x ∈ X.carrier) → actOn Q 1 = 1 →
    (∀ x, ∃ c : ℂ, actOn Q x = c • 1) ∨ ∀ x ∈ X.carrier, actOn Q x = x

/-- **A factorization of a graded-simple subalgebra of the site.** -/
structure FactorList {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    (t : Fin S.types) (X : Algebra.Super.GradedStarSub (sitePar S t)) where
  m : ℕ
  factor : Fin m → Algebra.Super.GradedStarSub (sitePar S t)
  simple : ∀ i, Algebra.Super.GradedSimple (factor i)
  nontrivial : ∀ i, 1 < Module.finrank ℂ (factor i).carrier
  sub : ∀ i, (factor i).carrier ≤ X.carrier
  supercommute : ∀ i j, i ≠ j → ∀ x ∈ (factor i).carrier, ∀ y ∈ (factor j).carrier,
    Algebra.Super.Supercommutes (sitePar S t) x y
  span : Submodule.span ℂ {x : SiteMat S t | ∃ f : Fin m → SiteMat S t,
    (∀ i, f i ∈ (factor i).carrier) ∧ x = (List.ofFn f).prod} = Subalgebra.toSubmodule X.carrier
  dim : ∏ i, Module.finrank ℂ (factor i).carrier = Module.finrank ℂ X.carrier
  proj : ∀ i, ∃ Q ∈ CActual C [t] [t], ProjectsOnto Q (Subalgebra.toSubmodule (factor i).carrier)
  minimal : ∀ i, MinimalFor C t (factor i)

/-- An actual unital projection projects onto its range subalgebra. -/
theorem rangeSub_proj {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} (hQ : Q ∈ CActual C [t] [t]) (idem : Q * Q = Q)
    (herm : Qᴴ = Q) (one : actOn Q 1 = 1) :
    ProjectsOnto Q (Subalgebra.toSubmodule (rangeSub C hQ idem herm one).carrier) := by
  refine ⟨idem, herm, fun x => ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  change actOn Q (actOn Q y) = actOn Q y
  rw [← actOn_mul, idem]

/-- A subspace of dimension at most one containing the unit is the unit line. -/
theorem eq_unitLine {t : Fin S.types} (hn : 0 < S.spin t) {W : Submodule ℂ (SiteMat S t)}
    (h1 : (1 : SiteMat S t) ∈ W) (hd : Module.finrank ℂ W ≤ 1) :
    W = Submodule.span ℂ {(1 : SiteMat S t)} := by
  have hne : (1 : SiteMat S t) ≠ 0 := by
    intro h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  have hle : Submodule.span ℂ {(1 : SiteMat S t)} ≤ W := by
    rw [Submodule.span_le]; simpa using h1
  have h1' : Module.finrank ℂ (Submodule.span ℂ {(1 : SiteMat S t)}) = 1 := finrank_span_singleton hne
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-- The identity of a site of positive spin is nonzero. -/
theorem one_ne_zero_site {t : Fin S.types} (hn : 0 < S.spin t) : (1 : SiteMat S t) ≠ 0 := by
  intro h
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simp at this

/-- Every graded star subalgebra of a site of positive spin has positive dimension. -/
theorem finrank_pos_of_one {t : Fin S.types} (hn : 0 < S.spin t)
    (X : Algebra.Super.GradedStarSub (sitePar S t)) : 0 < Module.finrank ℂ X.carrier := by
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1, X.carrier.one_mem⟩, by
    intro h; exact one_ne_zero_site hn (congrArg Subtype.val h)⟩
/-- A factor minimal for projections is its own factorization (or the empty one, at dimension one). -/
theorem factorList_minimal {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} (hn : 0 < S.spin t)
    (X : Algebra.Super.GradedStarSub (sitePar S t)) (hX : Algebra.Super.GradedSimple X)
    {QX : SiteMatrix ℂ S [t] [t]} (hQX : QX ∈ CActual C [t] [t])
    (hPX : ProjectsOnto QX (Subalgebra.toSubmodule X.carrier)) (hmin : MinimalFor C t X) :
    Nonempty (FactorList C t X) := by
  by_cases hd : Module.finrank ℂ X.carrier ≤ 1
  · have hpos := finrank_pos_of_one hn X
    refine ⟨⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
    · have hset : {x : SiteMat S t | ∃ f : Fin 0 → SiteMat S t,
          (∀ i, f i ∈ (Fin.elim0 i : Algebra.Super.GradedStarSub (sitePar S t)).carrier) ∧
            x = (List.ofFn f).prod} = {1} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.ofFn_zero, List.prod_nil]
        constructor
        · rintro ⟨f, -, rfl⟩; rfl
        · rintro rfl; exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
      rw [hset]
      exact (eq_unitLine hn X.carrier.one_mem (by rwa [Subalgebra.finrank_toSubmodule])).symm
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]; omega
  · refine ⟨⟨1, fun _ => X, fun _ => hX, fun _ => (by omega), fun _ => le_rfl,
      fun i j hij => absurd (Subsingleton.elim i j) hij, ?_, (by simp), fun _ => ⟨QX, hQX, hPX⟩,
      fun _ => hmin⟩⟩
    have hset : {x : SiteMat S t | ∃ f : Fin 1 → SiteMat S t, (∀ i, f i ∈ X.carrier) ∧
        x = (List.ofFn f).prod} = (X.carrier : Set (SiteMat S t)) := by
      ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
      constructor
      · rintro ⟨f, hf, rfl⟩; simpa using hf 0
      · intro hx; exact ⟨fun _ => x, fun _ => hx, by simp⟩
    rw [hset]
    exact Submodule.span_eq (Subalgebra.toSubmodule X.carrier)

/-- The product of `n + 1` values is the first value times the product of the rest. -/
theorem prod_ofFn_succ {m : ℕ} {M : Type} [Monoid M] (f : Fin (m + 1) → M) :
    (List.ofFn f).prod = f 0 * (List.ofFn fun j => f j.succ).prod := by
  rw [List.ofFn_succ, List.prod_cons]
/-- **The factorization step**: `U` followed by a factorization of the commutant of `U` in `X`. -/
theorem factorList_cons {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} (hn : 0 < S.spin t)
    {U X : Algebra.Super.GradedStarSub (sitePar S t)} {Q : SiteMatrix ℂ S [t] [t]}
    (hU : Algebra.Super.GradedSimple U) (hQ : Q ∈ CActual C [t] [t])
    (hPU : ProjectsOnto Q (Subalgebra.toSubmodule U.carrier)) (hUX : U.carrier ≤ X.carrier)
    (hUdim : 1 < Module.finrank ℂ U.carrier) (hUmin : MinimalFor C t U)
    (FL : FactorList C t (commutantIn U X)) : Nonempty (FactorList C t X) := by
  classical
  have split := split_facts C hU hQ hPU hUX hn
  set V := commutantIn U X with hV
  let factor : Fin (FL.m + 1) → Algebra.Super.GradedStarSub (sitePar S t) := Fin.cons U FL.factor
  have f0 : factor 0 = U := rfl
  have fs : ∀ j, factor j.succ = FL.factor j := fun j => rfl
  have VX : V.carrier ≤ X.carrier := fun x hx => (mem_commutantIn.mp hx).2
  refine ⟨⟨FL.m + 1, factor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact hU
    · exact FL.simple j
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact hUdim
    · exact FL.nontrivial j
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact hUX
    · exact (FL.sub j).trans VX
  · intro i j hij x hx y hy
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        exact gC_symm (A := U) (B := FL.factor j)
          (fun y hy => (mem_commutantIn.mp (FL.sub j hy)).1) x hx y hy
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (mem_commutantIn.mp (FL.sub i hx)).1 y hy
      | succ j => exact FL.supercommute i j (fun h => hij (by rw [h])) x hx y hy
  · -- the ordered products
    have hVspan := FL.span
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨f, hf, rfl⟩
      rw [prod_ofFn_succ]
      have hp : (List.ofFn fun j => f j.succ).prod ∈ Subalgebra.toSubmodule V.carrier := by
        rw [← hVspan]
        exact Submodule.subset_span ⟨fun j => f j.succ, fun j => hf j.succ, rfl⟩
      exact X.carrier.mul_mem (hUX (hf 0)) (VX hp)
    · intro x hx
      have hspan := split.1 x hx
      clear hx
      induction hspan using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, hu, w, hw, rfl⟩ := hy
        have hw' : w ∈ Submodule.span ℂ {x : SiteMat S t | ∃ f : Fin FL.m → SiteMat S t,
            (∀ i, f i ∈ (FL.factor i).carrier) ∧ x = (List.ofFn f).prod} := by
          rw [hVspan]; exact hw
        clear hw
        induction hw' using Submodule.span_induction with
        | mem p hp =>
          obtain ⟨g, hg, rfl⟩ := hp
          refine Submodule.subset_span ⟨Fin.cons u g, fun i => ?_, ?_⟩
          · refine Fin.cases ?_ (fun j => ?_) i
            · exact hu
            · exact hg j
          · rw [prod_ofFn_succ]; rfl
        | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
        | add a b _ _ ha hb => rw [Matrix.mul_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ha
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c a _ ha => exact Submodule.smul_mem _ _ ha
  · rw [Fin.prod_univ_succ]
    change Module.finrank ℂ U.carrier * ∏ j, Module.finrank ℂ (FL.factor j).carrier = _
    rw [FL.dim, split.2]
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Q, hQ, hPU⟩
    · exact FL.proj j
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact hUmin
    · exact FL.minimal j
/-- The actual projections onto a proper unital subspace of `X` larger than the unit line. -/
def GoodProj {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    {t : Fin S.types} (X : Algebra.Super.GradedStarSub (sitePar S t)) (Q : SiteMatrix ℂ S [t] [t]) :
    Prop :=
  Q ∈ CActual C [t] [t] ∧ Q * Q = Q ∧ Qᴴ = Q ∧ (∀ x, actOn Q x ∈ X.carrier) ∧ actOn Q 1 = 1 ∧
    (∃ x, ∀ c : ℂ, actOn Q x ≠ c • 1) ∧ ∃ x ∈ X.carrier, actOn Q x ≠ x

/-- **Every graded-simple subalgebra of an unresolved site with an actual projection has a
factorization** (Theorem 15.22: the splitting is repeated until every factor is minimal for projections). -/
theorem exists_factorList {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} (hunres : GeometricallyUnresolved C t)
    (hn : 0 < S.spin t) :
    ∀ k (X : Algebra.Super.GradedStarSub (sitePar S t)), Module.finrank ℂ X.carrier = k →
      Algebra.Super.GradedSimple X →
      (∃ QX ∈ CActual C [t] [t], ProjectsOnto QX (Subalgebra.toSubmodule X.carrier)) →
      Nonempty (FactorList C t X) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X hk hX ⟨QX, hQX, hPX⟩
  by_cases hmin : MinimalFor C t X
  · exact factorList_minimal C hn X hX hQX hPX hmin
  have hex : ∃ k', ∃ Q, GoodProj C X Q ∧ Module.finrank ℂ (LinearMap.range (actLin Q)) = k' := by
    unfold MinimalFor at hmin
    push Not at hmin
    obtain ⟨Q, hQ, idem, herm, into, one, h1, h2⟩ := hmin
    exact ⟨_, Q, ⟨hQ, idem, herm, into, one, h1, h2⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, idem, herm, into, one, hns, hnid⟩, hk0⟩ := Nat.find_spec hex
  set U := rangeSub C hQ idem herm one with hUdef
  have hPU := rangeSub_proj C hQ idem herm one
  have memU : ∀ x, x ∈ U.carrier ↔ x ∈ LinearMap.range (actLin Q) := fun x => Iff.rfl
  have hUX : U.carrier ≤ X.carrier := by
    intro x hx
    obtain ⟨y, rfl⟩ := (memU x).mp hx
    exact into y
  have hU : Algebra.Super.GradedSimple U := gradedSimple_of_unresolved C hunres U hQ hPU
  have hUdim : 1 < Module.finrank ℂ U.carrier := by
    by_contra h
    push Not at h
    have hline := eq_unitLine hn (W := Subalgebra.toSubmodule U.carrier) U.carrier.one_mem
      (by rwa [Subalgebra.finrank_toSubmodule])
    obtain ⟨x, hx⟩ := hns
    have : actOn Q x ∈ Submodule.span ℂ {(1 : SiteMat S t)} := by
      rw [← hline]; exact ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    exact hx c hc.symm
  have hUmin : MinimalFor C t U := by
    intro Q2 hQ2 idem2 herm2 into2 one2
    by_contra hc
    push Not at hc
    obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2U, hx2⟩⟩ := hc
    have good : GoodProj C X Q2 :=
      ⟨hQ2, idem2, herm2, fun x => hUX (into2 x), one2, ⟨x1, hx1⟩, ⟨x2, hUX hx2U, hx2⟩⟩
    have hle := Nat.find_min' hex ⟨Q2, good, rfl⟩
    have hlt : LinearMap.range (actLin Q2) < LinearMap.range (actLin Q) := by
      refine lt_of_le_of_ne ?_ ?_
      · rintro _ ⟨y, rfl⟩; exact (memU _).mp (into2 y)
      · intro heq
        apply hx2
        have : x2 ∈ LinearMap.range (actLin Q2) := by rw [heq]; exact (memU x2).mp hx2U
        obtain ⟨y, rfl⟩ := this
        change actOn Q2 (actOn Q2 y) = actOn Q2 y
        rw [← actOn_mul, idem2]
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  set V := commutantIn U X with hV
  have split := split_facts C hU hQ hPU hUX hn
  have hVs : Algebra.Super.GradedSimple V := commutantIn_simple C hX hU hQ hPU hUX hn
  have hVp := commutantIn_proj C hU hQ hPU hQX hPX hUX
  have hVpos := finrank_pos_of_one hn V
  have hlt : Module.finrank ℂ V.carrier < k := by
    rw [← hk, split.2]
    calc Module.finrank ℂ V.carrier < 2 * Module.finrank ℂ V.carrier := by omega
      _ ≤ Module.finrank ℂ U.carrier * Module.finrank ℂ V.carrier :=
        Nat.mul_le_mul_right _ hUdim
  obtain ⟨FL⟩ := ih _ hlt V rfl hVs hVp
  exact factorList_cons C hn hU hQ hPU hUX hUdim hUmin FL

/-- **(Lemma 15.21), first half: every geometrically unresolved site has a factorization.** -/
theorem siteFactorizationStatement : SiteFactorizationStatement := by
  intro L S conj C hunres t
  classical
  rcases Nat.eq_zero_or_pos (S.spin t) with hn | hn
  · have sub : Subsingleton (SiteMat S t) := by
      constructor; intro x y; ext a; exact absurd a.2 (by omega)
    refine ⟨⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      ?_, fun h => absurd h (by omega), fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩⟩
    exact Subsingleton.elim _ _
  · have hP : ProjectsOnto (1 : SiteMatrix ℂ S [t] [t])
        (Subalgebra.toSubmodule (topSub (sitePar S t)).carrier) :=
      ⟨Matrix.one_mul 1, conjTranspose_one,
        fun x => show actOn 1 x ∈ (⊤ : Subalgebra ℂ (SiteMat S t)) from Algebra.mem_top,
        fun x _ => actOn_one x⟩
    obtain ⟨FL⟩ := exists_factorList C (hunres t) hn _ (topSub (sitePar S t)) rfl topSub_simple
      ⟨1, CActual.one_mem C [t], hP⟩
    refine ⟨⟨FL.m, FL.factor, FL.simple, FL.nontrivial, FL.supercommute, ?_, ?_, FL.proj, ?_,
      FL.minimal⟩⟩
    · rw [FL.span]; exact Algebra.toSubmodule_eq_top.mpr rfl
    · intro _
      rw [FL.dim]
      change Module.finrank ℂ (⊤ : Subalgebra ℂ (SiteMat S t)) = _
      rw [← Subalgebra.finrank_toSubmodule, Algebra.top_toSubmodule, finrank_top,
        Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
      ring
    · intro i
      obtain ⟨Q, hQ, hPQ⟩ := FL.proj i
      exact commutant_projection C (FL.factor i) (FL.simple i) hQ hPQ

end Structure

end SymPlGH.Evaluation.Odd.Overlap
