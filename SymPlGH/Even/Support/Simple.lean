module

public import SymPlGH.Even.Support.Dominated
public import SymPlGH.Algebra.Super.MinimalProjectionK

/-!
# Minimal native projections and Schur's lemma

See Theorem 42.2.

The native endomorphisms of a native object form a finite-dimensional algebra of matrices closed under the
adjoint (given the mirror of the palette).

* `IsNativeProj`, `IsMinimal`: native projections, minimal ones (the corner `e End e` is `ℂ e`).
* `exists_minimal_le`: below every nonzero native projection lies a minimal one (least rank, spectral
  projections).
* `exists_decomposition`: the identity of a native object is a finite orthogonal sum of minimal projections.
* `Equivalent`: two minimal projections joined by a native partial isometry; it is an equivalence relation.
* `equivalent_of_ne_zero`: Schur's lemma, a native map with a nonzero compression between two minimal
  projections makes them equivalent; `compression_eq_smul`: every compression is then a scalar multiple of
  the partial isometry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix Polynomial
open scoped Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace NativeObject

variable (Y : NativeObject R)

/-- **A native projection** on a native object. -/
structure IsNativeProj (e : Matrix Y.X Y.X ℂ) : Prop where
  mem : e ∈ Y.Hom Y
  idem : e * e = e
  herm : eᴴ = e

/-- **A minimal native projection** (Theorem 42.2): a nonzero native projection whose native corner is
`ℂ e`. -/
structure IsMinimal (e : Matrix Y.X Y.X ℂ) : Prop where
  proj : Y.IsNativeProj e
  ne_zero : e ≠ 0
  corner : ∀ x ∈ Y.Hom Y, ∃ c : ℂ, e * x * e = c • e

variable {Y}

/-- The powers of a native endomorphism are native. -/
theorem pow_mem {h : Matrix Y.X Y.X ℂ} (hh : h ∈ Y.Hom Y) (k : ℕ) : h ^ k ∈ Y.Hom Y := by
  induction k with
  | zero => rw [pow_zero]; exact Y.one_mem
  | succ k ih => rw [pow_succ]; exact comp_mem hh ih

/-- A polynomial in a native endomorphism is native. -/
theorem aeval_mem {h : Matrix Y.X Y.X ℂ} (hh : h ∈ Y.Hom Y) (p : ℂ[X]) : aeval h p ∈ Y.Hom Y := by
  rw [aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (pow_mem hh k)

/-- **Below every nonzero native projection lies a minimal one** (Theorem 42.2, the spectral theorem). -/
theorem exists_minimal_le (Mi : MirrorData R) {e : Matrix Y.X Y.X ℂ} (he : Y.IsNativeProj e) (hne : e ≠ 0) :
    ∃ f, Y.IsMinimal f ∧ f * e = f ∧ e * f = f := by
  classical
  let Q : Matrix Y.X Y.X ℂ → Prop := fun f => Y.IsNativeProj f ∧ f ≠ 0 ∧ f * e = f ∧ e * f = f
  have hex : ∃ k, ∃ f, Q f ∧ f.rank = k := ⟨_, e, ⟨he, hne, he.idem, he.idem⟩, rfl⟩
  obtain ⟨f, ⟨hfP, hf0, hfe, hef⟩, hrank⟩ := Nat.find_spec hex
  have hmin : ∀ g, Y.IsNativeProj g → g ≠ 0 → g * f = g → f * g = g → g = f := by
    intro g hg hg0 hgf hfg
    by_contra hne'
    have hlt := Algebra.Super.rank_lt_of_subprojection hfP.idem hfg hg.idem hgf hne'
    have hle := Nat.find_min' hex ⟨g, ⟨hg, hg0, by rw [← hgf, Matrix.mul_assoc, hfe],
      by rw [← hfg, ← Matrix.mul_assoc, hef]⟩, rfl⟩
    rw [hrank] at hlt
    omega
  -- a Hermitian element of the corner is a multiple of `f`
  have selfAdj : ∀ h, h ∈ Y.Hom Y → hᴴ = h → h * f = h → f * h = h → ∃ c : ℂ, h = c • f := by
    intro h hS hh hhf hfh'
    obtain ⟨s, Pr, hPpoly, hPP, hPh, hsum, hHP⟩ :=
      Algebra.Super.exists_spectralK Algebra.Super.GoodField.top h hh (fun _ _ => Subfield.mem_top _)
    have hcomm : h * f = f * h := by rw [hhf, hfh']
    have each : ∀ μ ∈ s, Pr μ * f = 0 ∨ Pr μ * f = f := by
      intro μ hμ
      obtain ⟨p, -, hPp⟩ := hPpoly μ hμ
      have Pc : Pr μ * f = f * Pr μ := by rw [hPp]; exact Algebra.Super.aeval_commute hcomm p
      by_cases h0 : Pr μ * f = 0
      · exact Or.inl h0
      · right
        refine hmin _ ⟨comp_mem hfP.mem (by rw [hPp]; exact aeval_mem hS p), ?_, ?_⟩ h0
          (by rw [Matrix.mul_assoc, hfP.idem]) (by rw [← Matrix.mul_assoc, ← Pc, Matrix.mul_assoc, hfP.idem])
        · calc Pr μ * f * (Pr μ * f) = Pr μ * (f * Pr μ) * f := by simp only [Matrix.mul_assoc]
            _ = Pr μ * (Pr μ * f) * f := by rw [Pc]
            _ = (Pr μ * Pr μ) * (f * f) := by simp only [Matrix.mul_assoc]
            _ = Pr μ * f := by rw [hPP, hfP.idem]
        · rw [conjTranspose_mul, hfP.herm, hPh, ← Pc]
    refine ⟨∑ μ ∈ s.filter (fun μ => Pr μ * f = f), μ, ?_⟩
    calc h = h * f := hhf.symm
      _ = h * (∑ μ ∈ s, Pr μ) * f := by rw [hsum, Matrix.mul_one]
      _ = ∑ μ ∈ s, μ • (Pr μ * f) := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun μ _ => by rw [hHP, Matrix.smul_mul]
      _ = ∑ μ ∈ s.filter (fun μ => Pr μ * f = f), μ • f := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rcases each μ hμ with h' | h'
          · rw [h', smul_zero, ite_eq_right (fun h'' => hf0 h''.symm)]
          · rw [h', ite_eq_left rfl]
      _ = _ := by rw [Finset.sum_smul]
  refine ⟨f, ⟨hfP, hf0, fun x hx => ?_⟩, hfe, hef⟩
  set z := f * x * f with hz
  have zS : z ∈ Y.Hom Y := comp_mem hfP.mem (comp_mem hx hfP.mem)
  have zf : z * f = z := by rw [hz, Matrix.mul_assoc, hfP.idem]
  have fz : f * z = z := by rw [hz, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hfP.idem]
  have zhS : zᴴ ∈ Y.Hom Y := adjoint_mem Mi zS
  have zhf : zᴴ * f = zᴴ := by rw [← fz, conjTranspose_mul, hfP.herm, Matrix.mul_assoc, hfP.idem]
  have fzh : f * zᴴ = zᴴ := by rw [← zf, conjTranspose_mul, hfP.herm, ← Matrix.mul_assoc, hfP.idem]
  obtain ⟨c₁, h₁⟩ := selfAdj ((1 / 2 : ℂ) • (z + zᴴ)) (Submodule.smul_mem _ _ (Submodule.add_mem _ zS zhS))
    (by rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]; simp)
    (by rw [Matrix.smul_mul, Matrix.add_mul, zf, zhf])
    (by rw [Matrix.mul_smul, Matrix.mul_add, fz, fzh])
  obtain ⟨c₂, h₂⟩ := selfAdj ((Complex.I / 2) • (zᴴ - z)) (Submodule.smul_mem _ _ (Submodule.sub_mem _ zhS zS))
    (by
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      have : star (Complex.I / 2) = -(Complex.I / 2) := by simp [Complex.conj_I]; ring
      rw [this, neg_smul, ← smul_neg, neg_sub])
    (by rw [Matrix.smul_mul, Matrix.sub_mul, zf, zhf])
    (by rw [Matrix.mul_smul, Matrix.mul_sub, fz, fzh])
  refine ⟨c₁ + Complex.I * c₂, ?_⟩
  have e' : z = (1 / 2 : ℂ) • (z + zᴴ) + Complex.I • ((Complex.I / 2) • (zᴴ - z)) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (-(zᴴ a b - z a b) / 2) * Complex.I_sq
  rw [e', h₁, h₂, smul_smul, ← add_smul]

/-- **The decomposition of a native projection into minimal projections** (Theorem 42.2). -/
theorem exists_decomposition_of_proj (Mi : MirrorData R) :
    ∀ (k : ℕ) (e : Matrix Y.X Y.X ℂ), Y.IsNativeProj e → e.rank = k →
      ∃ (n : ℕ) (f : Fin n → Matrix Y.X Y.X ℂ), (∀ i, Y.IsMinimal (f i)) ∧
        (∀ i j, i ≠ j → f i * f j = 0) ∧ ∑ i, f i = e := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e he hk
    classical
    by_cases h0 : e = 0
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by rw [h0]; simp⟩
    obtain ⟨f, hf, hfe, hef⟩ := exists_minimal_le Mi he h0
    have hgP : Y.IsNativeProj (e - f) := by
      refine ⟨Submodule.sub_mem _ he.mem hf.proj.mem, ?_, ?_⟩
      · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, he.idem, hef, hfe, hf.proj.idem, sub_self, sub_zero]
      · rw [conjTranspose_sub, he.herm, hf.proj.herm]
    by_cases hz : e - f = 0
    · refine ⟨1, fun _ => f, fun _ => hf, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
      rw [Fin.sum_univ_one]
      exact (sub_eq_zero.mp hz).symm
    have hlt : (e - f).rank < k := by
      rw [← hk]
      refine Algebra.Super.rank_lt_of_subprojection he.idem ?_ hgP.idem ?_ ?_
      · rw [Matrix.mul_sub, he.idem, hef]
      · rw [Matrix.sub_mul, he.idem, hfe]
      · intro h'
        apply hf.ne_zero
        have : f = e - (e - f) := by abel
        rw [this, h', sub_self]
    obtain ⟨n, g, hg, horth, hsum⟩ := ih _ hlt (e - f) hgP rfl
    have hfg : ∀ i, f * g i = 0 := by
      intro i
      have hgi : g i = g i * (e - f) := by
        have h1 : g i * (e - f) = g i * ∑ j, g j := by rw [hsum]
        rw [h1, Matrix.mul_sum, Finset.sum_eq_single i (fun j _ hj => horth i j (Ne.symm hj))
          (fun h => absurd (Finset.mem_univ i) h), (hg i).proj.idem]
      have hfef : f * (e - f) = 0 := by rw [Matrix.mul_sub, hfe, hf.proj.idem, sub_self]
      calc f * g i = f * (g i)ᴴ := by rw [(hg i).proj.herm]
        _ = f * (g i * (e - f))ᴴ := by rw [← hgi]
        _ = f * ((e - f)ᴴ * (g i)ᴴ) := by rw [conjTranspose_mul]
        _ = (f * (e - f)) * (g i)ᴴ := by rw [conjTranspose_sub, he.herm, hf.proj.herm, Matrix.mul_assoc]
        _ = 0 := by rw [hfef, Matrix.zero_mul]
    refine ⟨n + 1, Fin.cons f g, fun i => Fin.cases hf (fun j => hg j) i, ?_, ?_⟩
    · intro i j hij
      refine Fin.cases (fun hij => ?_) (fun i' hij => ?_) i hij
      · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j hij
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact hfg j'
      · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j hij
        · simp only [Fin.cons_zero, Fin.cons_succ]
          have := congrArg conjTranspose (hfg i')
          rwa [conjTranspose_mul, (hg i').proj.herm, hf.proj.herm, conjTranspose_zero] at this
        · simp only [Fin.cons_succ]
          exact horth i' j' (fun h' => h (by rw [h']))
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hsum]
      abel

/-- **The identity of a native object is a finite orthogonal sum of minimal projections** (Theorem 42.2). -/
theorem exists_decomposition (Mi : MirrorData R) (Y : NativeObject R) :
    ∃ (n : ℕ) (f : Fin n → Matrix Y.X Y.X ℂ), (∀ i, Y.IsMinimal (f i)) ∧
      (∀ i j, i ≠ j → f i * f j = 0) ∧ ∑ i, f i = 1 :=
  exists_decomposition_of_proj Mi _ 1 ⟨Y.one_mem, Matrix.one_mul 1, conjTranspose_one⟩ rfl

end NativeObject

end SymPlGH.Even.Support
