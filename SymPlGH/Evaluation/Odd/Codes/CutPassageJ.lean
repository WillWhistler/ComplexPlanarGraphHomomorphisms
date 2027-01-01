module

public import SymPlGH.Evaluation.Odd.Codes.CutPassage
public import SymPlGH.Core.ProbeCopyBlocks

/-!
# The passage of the comparison code `J` (Lemma 15.17)

See Lemma 15.17.

In the coordinates `pairVec` of `C ⊗ C`, `J` is spanned by `x ⊗ x'` with `x` a loop of grade `g` on the blocks and
`x'` one of grade `-g` (`pairLoops`), the loops of grade `g` being `C_g ∩ Z' ∩ B^gc`: the elements of `C_g`
commuting with the block units and supercommuting with the vacuum (`loopsAt`). For a passage `ρ` of `C`
(`CutPassage`):

* the loops of every grade are kept by `ρ` (`comp_loops`): the grades by naturality, the commutant of `Z` and the
  graded commutant of the vacuum as annihilators of the super commutator (`annBy_comp`), against the range of
  `Z` and of the vacuum;
* so `J` is kept by the cable of `ρ` (`jInvariant`), and the passage of `J` is the restriction of the cable
  (`jPass`), natural for the inclusion of `J` in `C ⊗ C` (`jPass_incl`) and unitary;
* the cable of a vector of `J` has central components (`central_cable`): even outputs come from blocks of even
  total parity, odd outputs vanish because `J` is kept and even;
* the product of `End(S^v ⊗ S)` in the coordinates of `C ⊗ C` (`pairMul`, `pairVec_mul`) passes the cable on `J`
  (`cable_pairMul`): from the naturality of the product of `C` (`vecPass_mul`) and the centrality, the middle
  passage of Lemma 15.17 acting on the central components as the identity;
* hence the blocks of the passage of `J` at one output point are orthogonal projections summing to `1`
  (`jPass_rowProduct`, `jPass_rowSum`): the passage of `J` is a magic array (`jPass_magic`), and its blocks commute
  with every block of `ρ` (`jPass_central`), with each other and with those of `Z` (`jPass_comm`, `zPass_jPass_comm`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Algebra.Super SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

section PairCoords

variable {A : SuperCutAlgebra}

/-- **The product of `End(S^v ⊗ S)` in the coordinates of `C ⊗ C`**, with values in any semiring. -/
def pairMul {R : Type} [Semiring R] (M N : (A.ι × A.ι) × (A.ι × A.ι) → R) : (A.ι × A.ι) × (A.ι × A.ι) → R :=
  fun q => ∑ e, ∑ f, M ((e, q.1.2), (q.2.1, f)) * N ((q.1.1, e), (f, q.2.2))

theorem pairVec_mul (M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :
    pairVec A (M * N) = pairMul (pairVec A M) (pairVec A N) := by
  funext q
  simp only [pairVec, pairMul, Matrix.mul_apply, Fintype.sum_prod_type]

theorem pairVec_kron (x x' : Matrix A.ι A.ι ℂ) : pairVec A (xᵀ ⊗ₖ x') = vec2 A x x' := by
  funext q
  simp [pairVec, vec2, kroneckerMap_apply, transpose_apply]

theorem pairVec_one : pairVec A (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) = vec2 A 1 1 := by
  rw [← pairVec_kron, transpose_one, one_kronecker_one]

theorem pairVec_add (M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :
    pairVec A (M + N) = pairVec A M + pairVec A N := rfl

theorem pairVec_smul (c : ℂ) (M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) : pairVec A (c • M) = c • pairVec A M := rfl

theorem pairVec_zero : pairVec A (0 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) = 0 := rfl

theorem pairVec_sum {κ : Type} (s : Finset κ) (f : κ → Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :
    pairVec A (∑ k ∈ s, f k) = ∑ k ∈ s, pairVec A (f k) := by
  funext q
  simp [pairVec, Matrix.sum_apply, Finset.sum_apply]

theorem pairMul_vec2 (x x' y y' : Matrix A.ι A.ι ℂ) :
    pairMul (vec2 A x x') (vec2 A y y') = vec2 A (y * x) (x' * y') := by
  funext q
  simp only [pairMul, vec2, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

theorem pairMul_add_left {R : Type} [Semiring R] (M M' N : (A.ι × A.ι) × (A.ι × A.ι) → R) :
    pairMul (M + M') N = pairMul M N + pairMul M' N := by
  funext q
  simp only [pairMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pairMul_add_right {R : Type} [Semiring R] (M N N' : (A.ι × A.ι) × (A.ι × A.ι) → R) :
    pairMul M (N + N') = pairMul M N + pairMul M N' := by
  funext q
  simp only [pairMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairMul_smul_left (c : ℂ) (M N : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) :
    pairMul (c • M) N = c • pairMul M N := by
  funext q
  simp only [pairMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pairMul_smul_right (c : ℂ) (M N : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) :
    pairMul M (c • N) = c • pairMul M N := by
  funext q
  simp only [pairMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

/-- `Σ_q conj(pairVec M q) pairVec N q = Tr(Mᴴ N)`. -/
theorem pairVec_inner (M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :
    ∑ q, star (pairVec A M q) * pairVec A N q = (Mᴴ * N).trace := by
  let e : ((A.ι × A.ι) × (A.ι × A.ι)) ≃ ((A.ι × A.ι) × (A.ι × A.ι)) :=
    { toFun := fun q => ((q.1.2, q.2.1), (q.1.1, q.2.2))
      invFun := fun p => ((p.2.1, p.1.1), (p.1.2, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end PairCoords

section Loops

variable (A : SuperCutAlgebra)

/-- **The loops of the grade `g` on all blocks** (Lemma 15.17): the elements of `C_g` commuting with the block units
and supercommuting with the vacuum. -/
def loopsAt (g : A.G) : Submodule ℂ (Matrix A.ι A.ι ℂ) where
  carrier := {x | x ∈ A.part g ∧ (∀ a, A.superBlocks.p a * x = x * A.superBlocks.p a) ∧ x ∈ A.gComm}
  add_mem' {x y} hx hy := ⟨(A.part g).add_mem hx.1 hy.1,
    fun a => by rw [Matrix.mul_add, Matrix.add_mul, hx.2.1 a, hy.2.1 a], gC_add hx.2.2 hy.2.2⟩
  zero_mem' := ⟨(A.part g).zero_mem, fun a => by simp, by simpa using gC_smul (S := A.vacuumSub) gC_one 0⟩
  smul_mem' t x hx := ⟨(A.part g).smul_mem t hx.1,
    fun a => by rw [Matrix.mul_smul, Matrix.smul_mul, hx.2.1 a], gC_smul hx.2.2 t⟩

/-- **`J` in the coordinates of `C ⊗ C`** (Lemma 15.17): spanned by `x ⊗ x'`, `x` a loop of grade `g` and `x'` one of
grade `-g`. -/
def pairLoops : Submodule ℂ ((A.ι × A.ι) × (A.ι × A.ι) → ℂ) :=
  Submodule.span ℂ {v | ∃ (g : A.G) (x x' : Matrix A.ι A.ι ℂ), x ∈ loopsAt A g ∧ x' ∈ loopsAt A (-g) ∧
    v = vec2 A x x'}

variable {A}

theorem gloop_mem_loopsAt {a : Fin A.superBlocks.r} {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.gloop a g) :
    x ∈ loopsAt A g := by
  refine ⟨hx.1, fun b => ?_, hx.2.2⟩
  by_cases hb : b = a
  · subst hb
    rw [SuperCutAlgebra.gloop_left hx, SuperCutAlgebra.gloop_right hx]
  · have h1 : A.superBlocks.p b * x = 0 := by
      calc A.superBlocks.p b * x = A.superBlocks.p b * (A.superBlocks.p a * x) := by
            rw [SuperCutAlgebra.gloop_left hx]
        _ = 0 := by rw [← Matrix.mul_assoc, A.superBlocks.orth hb, Matrix.zero_mul]
    have h2 : x * A.superBlocks.p b = 0 := by
      calc x * A.superBlocks.p b = x * A.superBlocks.p a * A.superBlocks.p b := by
            rw [SuperCutAlgebra.gloop_right hx]
        _ = 0 := by rw [Matrix.mul_assoc, A.superBlocks.orth (Ne.symm hb), Matrix.mul_zero]
    rw [h1, h2]

/-- **A loop on all blocks is the sum of its corners**, loops on single blocks. -/
theorem loopsAt_decomp {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ loopsAt A g) :
    x = ∑ a, A.superBlocks.p a * x * A.superBlocks.p a ∧
      ∀ a, A.superBlocks.p a * x * A.superBlocks.p a ∈ A.gloop a g := by
  refine ⟨?_, fun a => ⟨?_, ?_, ?_⟩⟩
  · calc x = (∑ a, A.superBlocks.p a) * x := by rw [A.superBlocks.sum, Matrix.one_mul]
      _ = ∑ a, A.superBlocks.p a * x * A.superBlocks.p a := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_assoc, ← hx.2.1 a, ← Matrix.mul_assoc, A.superBlocks.idem]
  · have h0 := (A.superBlocks.central a).1
    have := A.mul_mem (A.mul_mem h0 hx.1) h0
    rwa [zero_add, add_zero] at this
  · simp only [← Matrix.mul_assoc, A.superBlocks.idem]
    rw [Matrix.mul_assoc _ (A.superBlocks.p a) (A.superBlocks.p a), A.superBlocks.idem]
  · have hp := SuperCutAlgebra.gComm_of_evenCentral (A.superBlocks.p_mem a)
    exact gC_mul (gC_mul hp hx.2.2) hp

/-- **The loops of the grades `g` and `-g` have one parity.** -/
theorem loopsAt_parity (g : A.G) : ∃ d : ZMod 2, (∀ x ∈ loopsAt A g, IsHom A.par d x) ∧
    (∀ x ∈ loopsAt A (-g), IsHom A.par d x) := by
  obtain ⟨d, hd⟩ := SuperCutAlgebra.gloop_parity g
  refine ⟨d, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨e, hpieces⟩ := loopsAt_decomp hx
    rw [e]
    exact IsHom.sum _ _ fun a => hd a _ (hpieces a)
  · obtain ⟨e, hpieces⟩ := loopsAt_decomp hx
    rw [e]
    refine IsHom.sum _ _ fun a => ?_
    have hs := SuperCutAlgebra.gloop_star_mem (hpieces a)
    rw [neg_neg] at hs
    have := (hd a _ hs).conjTranspose
    rwa [conjTranspose_conjTranspose] at this

/-- **`x ⊗ x'` lies in `J`.** -/
theorem kron_mem_comparison {g : A.G} {x x' : Matrix A.ι A.ι ℂ} (hx : x ∈ loopsAt A g)
    (hx' : x' ∈ loopsAt A (-g)) : xᵀ ⊗ₖ x' ∈ A.superComparison := by
  obtain ⟨e, he⟩ := loopsAt_decomp hx
  obtain ⟨e', he'⟩ := loopsAt_decomp hx'
  change xᵀ ⊗ₖ x' ∈ Submodule.span ℂ A.superLoops.pairGenerators
  rw [e, e', transpose_sum, A.sum_kronecker']
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [A.kronecker_sum']
  exact Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨a, b, g, _, _, he a, he' b, rfl⟩

/-- **`J` is even** (Lemma 15.17): its coordinates are supported on pairs of even total parity. -/
theorem pairLoops_even {v : (A.ι × A.ι) × (A.ι × A.ι) → ℂ} (hv : v ∈ pairLoops A) :
    ∀ q, v q ≠ 0 → parC A q.1 + parC A q.2 = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, x, x', hx, hx', rfl⟩ := hv
    obtain ⟨d, h1, h2⟩ := loopsAt_parity (A := A) g
    intro q hq
    have hq' : x q.1.1 q.1.2 * x' q.2.1 q.2.2 ≠ 0 := hq
    have e1 := h1 x hx q.1.1 q.1.2 (left_ne_zero_of_mul hq')
    have e2 := h2 x' hx' q.2.1 q.2.2 (right_ne_zero_of_mul hq')
    simp only [parC]
    rw [e1, e2, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  | zero => intro q hq; exact absurd rfl hq
  | add v w _ _ hv hw =>
    intro q hq
    by_cases h : v q = 0
    · rw [Pi.add_apply, h, zero_add] at hq; exact hw q hq
    · exact hv q h
  | smul c v _ hv =>
    intro q hq
    rw [Pi.smul_apply, smul_eq_mul] at hq
    exact hv q (right_ne_zero_of_mul hq)

end Loops

section Points

variable {A : SuperCutAlgebra} (Q : A.superLoops.Points)

/-- The normalisation `ρ^{-1/2}` of the points of `J` (Lemma 15.17). -/
def pointScale : ℂ := Classical.choose (Classical.choose_spec (Q.copyCode A.factor))

/-- The coordinates in `C ⊗ C` of the normalised points `c P_λ` of `J`. -/
def pointCols : Matrix ((A.ι × A.ι) × (A.ι × A.ι)) (Fin Q.k) ℂ :=
  Matrix.of fun q l => pairVec A (pointScale Q • Q.P l) q

theorem pointScale_props :
    (∀ l l', ((pointScale Q • Q.P l)ᴴ * (pointScale Q • Q.P l')).trace = if l = l' then 1 else 0) ∧
    (∀ l l', (pointScale Q)⁻¹ • ((pointScale Q • Q.P l) * (pointScale Q • Q.P l')) =
      if l = l' then pointScale Q • Q.P l else 0) ∧
    (∑ l, pointScale Q • Q.P l = pointScale Q • (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)) ∧
    (∀ M, M ∈ A.superLoops.comparison ↔ M ∈ Submodule.span ℂ (Set.range fun l => pointScale Q • Q.P l)) := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := Classical.choose_spec (Classical.choose_spec (Q.copyCode A.factor))
  exact ⟨h1, h2, h3, h4⟩

theorem pointScale_ne_zero : pointScale Q ≠ 0 := by
  obtain ⟨hρ, hc, _⟩ := Classical.choose_spec (Classical.choose_spec (Q.copyCode A.factor))
  change Classical.choose (Classical.choose_spec (Q.copyCode A.factor)) ≠ 0
  rw [hc]
  exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hρ).ne'

theorem pointCols_apply (q : (A.ι × A.ι) × (A.ι × A.ι)) (l : Fin Q.k) :
    pointCols Q q l = pairVec A (pointScale Q • Q.P l) q := rfl

/-- The normalised points of `J` are orthonormal. -/
theorem pointCols_iso : (pointCols Q)ᴴ * pointCols Q = 1 := by
  ext l l'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, pointCols_apply]
  rw [pairVec_inner, (pointScale_props Q).1 l l']

/-- **The elements of `J` are fixed by the projection onto the span of the points.** -/
theorem pointCols_fix {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ A.superLoops.comparison) :
    (pointCols Q * (pointCols Q)ᴴ) *ᵥ pairVec A M = pairVec A M := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (((pointScale_props Q).2.2.2 M).mp hM)
  have e : pairVec A (∑ l, t l • (pointScale Q • Q.P l)) = pointCols Q *ᵥ t := by
    funext q
    simp only [pairVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, pointCols,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e, Matrix.mulVec_mulVec, Matrix.mul_assoc, pointCols_iso, Matrix.mul_one]

/-- **The points of `J` lie in `J`.** -/
theorem pointCols_mem (l : Fin Q.k) : (fun q => pointCols Q q l) ∈ pairLoops A := by
  have key : ∀ M, M ∈ A.superLoops.comparison → pairVec A M ∈ pairLoops A := by
    intro M hM
    change M ∈ Submodule.span ℂ A.superLoops.pairGenerators at hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
      rw [pairVec_kron]
      exact Submodule.subset_span ⟨g, x, x', gloop_mem_loopsAt hx, gloop_mem_loopsAt hx', rfl⟩
    | zero => rw [pairVec_zero]; exact Submodule.zero_mem _
    | add M N _ _ hM hN => rw [pairVec_add]; exact Submodule.add_mem _ hM hN
    | smul c M _ hM => rw [pairVec_smul]; exact Submodule.smul_mem _ c hM
  exact key _ (A.superLoops.comparison.smul_mem (Q.mem l) _)

/-- **`J` is fixed by the projection onto the span of its points.** -/
theorem pairLoops_fix {v : (A.ι × A.ι) × (A.ι × A.ι) → ℂ} (hv : v ∈ pairLoops A) :
    (pointCols Q * (pointCols Q)ᴴ) *ᵥ v = v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, x, x', hx, hx', rfl⟩ := hv
    rw [← pairVec_kron]
    exact pointCols_fix Q (kron_mem_comparison hx hx')
  | zero => exact Matrix.mulVec_zero _
  | add v w _ _ hv hw => rw [Matrix.mulVec_add, hv, hw]
  | smul c v _ hv => rw [Matrix.mulVec_smul, hv]

/-- **The product of `J` on its points.** -/
theorem pairMul_pointCols_self (l : Fin Q.k) :
    pairMul (fun q => pointCols Q q l) (fun q => pointCols Q q l) = pointScale Q • (fun q => pointCols Q q l) := by
  have hm : (pointScale Q • Q.P l) * (pointScale Q • Q.P l) = pointScale Q • (pointScale Q • Q.P l) := by
    have := (pointScale_props Q).2.1 l l
    rw [ite_eq_left rfl] at this
    calc (pointScale Q • Q.P l) * (pointScale Q • Q.P l)
        = pointScale Q • ((pointScale Q)⁻¹ • ((pointScale Q • Q.P l) * (pointScale Q • Q.P l))) := by
          rw [smul_smul, mul_inv_cancel₀ (pointScale_ne_zero Q), one_smul]
      _ = pointScale Q • (pointScale Q • Q.P l) := by rw [this]
  have e : pairMul (fun q => pointCols Q q l) (fun q => pointCols Q q l) =
      pairVec A ((pointScale Q • Q.P l) * (pointScale Q • Q.P l)) := by
    rw [pairVec_mul]; rfl
  rw [e, hm, pairVec_smul]
  rfl

theorem pairMul_pointCols_ne {l l' : Fin Q.k} (h : l ≠ l') :
    pairMul (fun q => pointCols Q q l) (fun q => pointCols Q q l') = 0 := by
  have hm : (pointScale Q • Q.P l) * (pointScale Q • Q.P l') = 0 := by
    have := (pointScale_props Q).2.1 l l'
    rw [ite_eq_right h] at this
    rw [← smul_eq_zero_iff_right (inv_ne_zero (pointScale_ne_zero Q)), this]
  have e : pairMul (fun q => pointCols Q q l) (fun q => pointCols Q q l') =
      pairVec A ((pointScale Q • Q.P l) * (pointScale Q • Q.P l')) := by
    rw [pairVec_mul]; rfl
  rw [e, hm, pairVec_zero]

theorem pairMul_pointCols_apply (l l' : Fin Q.k) (q : (A.ι × A.ι) × (A.ι × A.ι)) :
    pairMul (fun u => pointCols Q u l) (fun u => pointCols Q u l') q =
      if l = l' then pointScale Q * pointCols Q q l else 0 := by
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, pairMul_pointCols_self]
    rfl
  · rw [ite_eq_right h, pairMul_pointCols_ne Q h]
    rfl

/-- **The unit of `J` is the sum of its points.** -/
theorem sum_pointCols (q : (A.ι × A.ι) × (A.ι × A.ι)) :
    ∑ l, pointCols Q q l = pointScale Q * vec2 A 1 1 q := by
  have e := congrArg (fun M => pairVec A M q) (pointScale_props Q).2.2.1
  simp only [pairVec_sum, Finset.sum_apply, pairVec_smul, Pi.smul_apply, smul_eq_mul, pairVec_one] at e
  exact e

end Points

namespace CutPassage

variable {A : SuperCutAlgebra} {W : Type} [Fintype W] [DecidableEq W] (X : CutPassage A W)

theorem zPass_adj : MatrixPassNatural X.ρ X.zPass (blockUnitCols A)ᴴ :=
  X.zPass_incl.adjoint X.zPass_coiso X.iso

/-- The projection onto `Z` is natural for the passage of `C`. -/
theorem piZ_natural : MatrixPassNatural X.ρ X.ρ (blockUnitCols A * (blockUnitCols A)ᴴ) :=
  X.zPass_incl.mul X.zPass_adj

/-- The super commutator against an even element is the commutator. -/
theorem scomC_vec2_evenRight {x y : Matrix A.ι A.ι ℂ} (hy : IsHom A.par 0 y) :
    scomC A *ᵥ vec2 A x y = flatVec A (x * y - y * x) := by
  rw [scomC_vec2_gen, hy.evenPart_eq, hy.oddPart_eq]
  simp

/-- **The loops are kept** (Lemma 15.17). -/
theorem comp_loops {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ loopsAt A g) (w w' : W) :
    X.comp (flatVec A x) w w' ∈ loopsAt A g := by
  refine ⟨X.comp_grade hx.1 w w', fun a => ?_, ?_⟩
  · have hann : AnnBy (scomC A) (blockUnitCols A * (blockUnitCols A)ᴴ) (flatVec A x) := by
      intro h z
      rw [annBy_sum]
      set y : Matrix A.ι A.ι ℂ :=
        ∑ b, star (blockUnitCols A z b) • (blockUnitScale A • A.superBlocks.p b) with hy
      have hcol : (fun q => (blockUnitCols A * (blockUnitCols A)ᴴ) q z) = flatVec A y := by
        funext q
        simp only [hy, Matrix.mul_apply, Matrix.conjTranspose_apply, flatVec, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, blockUnitCols, Matrix.of_apply]
        exact Finset.sum_congr rfl fun b _ => by ring
      have hyev : IsHom A.par 0 y := IsHom.sum _ _ fun b =>
        ((isHom_zero_of_conj (A.superBlocks_even b)).smul _).smul _
      have hcomm : x * y = y * x := by
        simp only [hy, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hx.2.1]
      rw [hcol, show vprod (flatVec A x) (flatVec A y) = vec2 A x y from rfl, scomC_vec2_evenRight hyev, hcomm,
        sub_self]
      rfl
    have hann' := X.annBy_comp X.scom_natural X.piZ_natural hann w w'
    have hv : (blockUnitCols A * (blockUnitCols A)ᴴ) *ᵥ flatVec A (blockUnitScale A • A.superBlocks.p a) =
        flatVec A (blockUnitScale A • A.superBlocks.p a) := blockUnitCols_fix (Submodule.subset_span ⟨a, rfl⟩)
    have e := mulVec_vprod_eq_zero hann' hv
    rw [show vprod (flatVec A (X.comp (flatVec A x) w w')) (flatVec A (blockUnitScale A • A.superBlocks.p a)) =
        vec2 A (X.comp (flatVec A x) w w') (blockUnitScale A • A.superBlocks.p a) from rfl,
      scomC_vec2_evenRight ((isHom_zero_of_conj (A.superBlocks_even a)).smul _)] at e
    have e' := flatVec_injective (e.trans flatVec_zero.symm)
    rw [sub_eq_zero, Matrix.mul_smul, Matrix.smul_mul] at e'
    exact (smul_right_injective _ blockUnitScale_ne_zero e').symm
  · have hann : AnnBy (scomC A) (flatMat A (A.gradeProj 0)) (flatVec A x) := by
      intro h z
      rw [annBy_sum]
      have e : vprod (flatVec A x) (fun q => flatMat A (A.gradeProj 0) q z) =
          vec2 A x (A.gradeProj 0 (single z.1 z.2 1)) := rfl
      rw [e, scom_of_gComm hx.2.2 (A.gradeProj_mem 0 _)]
      rfl
    have hann' := X.annBy_comp X.scom_natural (X.grade 0) hann w w'
    exact gComm_of_scom fun b hb => annBy_vacuum_scom hann' hb

theorem vecPass_add (P : Matrix (W × (A.ι × A.ι)) ((A.ι × A.ι) × W) ℂ) (x y : A.ι × A.ι → ℂ) (q : A.ι × A.ι) :
    vecPass P (x + y) q = vecPass P x q + vecPass P y q := by
  simp [vecPass, add_smul, Finset.sum_add_distrib]

/-- The image of an elementary tensor under the cable. -/
theorem vecPass_cable_vec2 (x x' : Matrix A.ι A.ι ℂ) (q : (A.ι × A.ι) × (A.ι × A.ι)) :
    vecPass (successiveCablePassage X.ρ X.ρ) (vec2 A x x') q =
      vecPass X.ρ (flatVec A x) q.1 * vecPass X.ρ (flatVec A x') q.2 := by
  simp only [vecPass]
  rw [Fintype.sum_prod_type, sum_smul_mul_sum]
  exact Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => rfl

/-- The component at `(w, w')` of the image of a vector of `C ⊗ C` under the cable. -/
def compPair (v : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) (w w' : W) : (A.ι × A.ι) × (A.ι × A.ι) → ℂ :=
  fun q => vecPass (successiveCablePassage X.ρ X.ρ) v q w w'

theorem compPair_vec2 (x x' : Matrix A.ι A.ι ℂ) (w w' : W) :
    X.compPair (vec2 A x x') w w' =
      ∑ w'', vec2 A (X.comp (flatVec A x) w w'') (X.comp (flatVec A x') w'' w') := by
  funext q
  simp only [compPair, X.vecPass_cable_vec2, Matrix.mul_apply, Finset.sum_apply]
  rfl

/-- **`J` is kept by the cable** (Lemma 15.17). -/
theorem compPair_mem {v : (A.ι × A.ι) × (A.ι × A.ι) → ℂ} (hv : v ∈ pairLoops A) (w w' : W) :
    X.compPair v w w' ∈ pairLoops A := by
  induction hv using Submodule.span_induction generalizing w w' with
  | mem v hv =>
    obtain ⟨g, x, x', hx, hx', rfl⟩ := hv
    rw [X.compPair_vec2]
    exact Submodule.sum_mem _ fun w'' _ =>
      Submodule.subset_span ⟨g, _, _, X.comp_loops hx w w'', X.comp_loops hx' w'' w', rfl⟩
  | zero =>
    have : X.compPair 0 w w' = 0 := by funext q; simp [compPair, vecPass]
    rw [this]; exact Submodule.zero_mem _
  | add v u _ _ hv hu =>
    have : X.compPair (v + u) w w' = X.compPair v w w' + X.compPair u w w' := by
      funext q; simp [compPair, vecPass, add_smul, Finset.sum_add_distrib]
    rw [this]; exact Submodule.add_mem _ (hv w w') (hu w w')
  | smul c v _ hv =>
    have : X.compPair (c • v) w w' = c • X.compPair v w w' := by
      funext q
      simp only [compPair, vecPass, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
        Finset.mul_sum, mul_assoc]
    rw [this]; exact Submodule.smul_mem _ c (hv w w')

theorem cable_entry (Q : A.superLoops.Points) (l : Fin Q.k) (w w' : W) (y : (A.ι × A.ι) × (A.ι × A.ι)) :
    (successiveCablePassage X.ρ X.ρ * (pointCols Q ⊗ₖ (1 : Matrix W W ℂ))) (w, y) (l, w') =
      vecPass (successiveCablePassage X.ρ X.ρ) (fun q => pointCols Q q l) y w w' := by
  rw [vecPass_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single w']
  · simp [kroneckerMap_apply, mul_comm]
  · intro w₁ _ hw
    rw [kroneckerMap_apply, Matrix.one_apply_ne hw, mul_zero, mul_zero]
  · simp

/-- **`J` is kept by the cable of the passage of `C`** (Lemma 15.17). -/
theorem jInvariant (Q : A.superLoops.Points) :
    ((1 : Matrix W W ℂ) ⊗ₖ (pointCols Q * (pointCols Q)ᴴ)) *
        (successiveCablePassage X.ρ X.ρ * (pointCols Q ⊗ₖ (1 : Matrix W W ℂ))) =
      successiveCablePassage X.ρ X.ρ * (pointCols Q ⊗ₖ (1 : Matrix W W ℂ)) := by
  ext ⟨w, y⟩ ⟨l, w'⟩
  have hent : ∀ y', (successiveCablePassage X.ρ X.ρ * (pointCols Q ⊗ₖ (1 : Matrix W W ℂ))) (w, y') (l, w') =
      X.compPair (fun q => pointCols Q q l) w w' y' := fun y' => X.cable_entry Q l w w' y'
  rw [one_kron_mul_apply]
  simp only [hent]
  exact congrFun (pairLoops_fix Q (X.compPair_mem (pointCols_mem Q l) w w')) y

/-- **The passage of `J`** (Lemma 15.17): the cable of the passage of `C` restricted to `J`. -/
def jPass (Q : A.superLoops.Points) : Matrix (W × Fin Q.k) (Fin Q.k × W) ℂ :=
  ((1 : Matrix W W ℂ) ⊗ₖ (pointCols Q)ᴴ) * successiveCablePassage X.ρ X.ρ * (pointCols Q ⊗ₖ (1 : Matrix W W ℂ))

variable (Q : A.superLoops.Points)

/-- **The inclusion of `J` in `C ⊗ C` is natural for the passages** (Lemma 15.17). -/
theorem jPass_incl : MatrixPassNatural (X.jPass Q) (successiveCablePassage X.ρ X.ρ) (pointCols Q) := by
  unfold MatrixPassNatural jPass
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc,
    X.jInvariant Q]

theorem cable_iso : (successiveCablePassage X.ρ X.ρ)ᴴ * successiveCablePassage X.ρ X.ρ = 1 :=
  (successiveCablePassage_unitary _ _ X.iso X.coiso X.iso X.coiso).1

theorem jPass_iso : (X.jPass Q)ᴴ * X.jPass Q = 1 := by
  have h := X.jPass_incl Q
  unfold MatrixPassNatural at h
  have e1 : ((1 : Matrix W W ℂ) ⊗ₖ pointCols Q)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ pointCols Q) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      pointCols_iso, Matrix.one_kronecker_one]
  have e2 : (pointCols Q ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (pointCols Q ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      pointCols_iso, Matrix.one_kronecker_one]
  calc (X.jPass Q)ᴴ * X.jPass Q
      = (((1 : Matrix W W ℂ) ⊗ₖ pointCols Q) * X.jPass Q)ᴴ * (((1 : Matrix W W ℂ) ⊗ₖ pointCols Q) * X.jPass Q) := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (X.jPass Q), e1, Matrix.one_mul]
    _ = (successiveCablePassage X.ρ X.ρ * (pointCols Q ⊗ₖ (1 : Matrix W W ℂ)))ᴴ *
          (successiveCablePassage X.ρ X.ρ * (pointCols Q ⊗ₖ (1 : Matrix W W ℂ))) := by rw [← h]
    _ = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (successiveCablePassage X.ρ X.ρ)ᴴ,
          X.cable_iso, Matrix.one_mul, e2]

theorem jPass_coiso : X.jPass Q * (X.jPass Q)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp (X.jPass_iso Q)

/-- **The cable on the points of `J` through the passage of `J`.** -/
theorem cable_pointCols (l : Fin Q.k) (q : (A.ι × A.ι) × (A.ι × A.ι)) :
    vecPass (successiveCablePassage X.ρ X.ρ) (fun u => pointCols Q u l) q =
      ∑ m, pointCols Q q m • passageBlock (X.jPass Q) m l := by
  have h := X.jPass_incl Q
  unfold MatrixPassNatural at h
  ext w w'
  have e := congrFun (congrFun h (w, q)) (l, w')
  rw [one_kron_mul_apply, X.cable_entry] at e
  rw [e, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rfl

/-- **The components of the cable of a vector of `J` commute with every block of the passage of `C`.** -/
theorem central_cable {v : (A.ι × A.ι) × (A.ι × A.ι) → ℂ} (hv : v ∈ pairLoops A) (q : (A.ι × A.ι) × (A.ι × A.ι)) :
    X.Central (vecPass (successiveCablePassage X.ρ X.ρ) v q) := by
  by_cases hq : parC A q.1 + parC A q.2 = 0
  · simp only [vecPass]
    refine X.central_sum _ _ fun u => ?_
    by_cases hu : v u = 0
    · rw [hu, zero_smul]; exact X.central_zero
    · rw [passageBlock_successiveCablePassage]
      exact (X.central_pair hq (pairLoops_even hv u hu)).smul X _
  · have h0 : vecPass (successiveCablePassage X.ρ X.ρ) v q = 0 := by
      ext w w'
      by_contra hne
      exact hq (pairLoops_even (X.compPair_mem hv w w') q hne)
    rw [h0]; exact X.central_zero

theorem jPass_block (m l : Fin Q.k) :
    passageBlock (X.jPass Q) m l =
      ∑ v, star (pointCols Q v m) • vecPass (successiveCablePassage X.ρ X.ρ) (fun u => pointCols Q u l) v := by
  rw [jPass, compress_block]
  simp only [vecPass, Finset.smul_sum, smul_smul]

/-- **The blocks of the passage of `J` commute with every block of the passage of `C`.** -/
theorem jPass_central (m l : Fin Q.k) : X.Central (passageBlock (X.jPass Q) m l) := by
  rw [X.jPass_block]
  exact X.central_sum _ _ fun v => (X.central_cable (pointCols_mem Q l) v).smul X _

/-- An operator commuting with every block commutes with every combination of cabled blocks. -/
theorem Central.comm_cable {T : Matrix W W ℂ} (hT : X.Central T)
    (f : (A.ι × A.ι) × (A.ι × A.ι) → (A.ι × A.ι) × (A.ι × A.ι) → ℂ) :
    T * (∑ v, ∑ u, f v u • passageBlock (successiveCablePassage X.ρ X.ρ) v u) =
      (∑ v, ∑ u, f v u • passageBlock (successiveCablePassage X.ρ X.ρ) v u) * T := by
  have hT' : ∀ c d, T * passageBlock X.ρ c d = passageBlock X.ρ c d * T := hT
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  congr 1
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨u₁, u₂⟩ := u
  rw [passageBlock_successiveCablePassage, ← Matrix.mul_assoc, hT', Matrix.mul_assoc, hT', Matrix.mul_assoc]

/-- An operator commuting with every block commutes with the image of every vector. -/
theorem Central.comm_vecPass {T : Matrix W W ℂ} (hT : X.Central T) (x : A.ι × A.ι → ℂ) (p : A.ι × A.ι) :
    vecPass X.ρ x p * T = T * vecPass X.ρ x p := by
  have hT' : ∀ c d, T * passageBlock X.ρ c d = passageBlock X.ρ c d * T := hT
  simp only [vecPass, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hT']

/-- **The blocks of the passage of `J` commute** (Lemma 15.17; `J` crosses itself literally). -/
theorem jPass_comm (y x y' x' : Fin Q.k) :
    passageBlock (X.jPass Q) y x * passageBlock (X.jPass Q) y' x' =
      passageBlock (X.jPass Q) y' x' * passageBlock (X.jPass Q) y x := by
  rw [show passageBlock (X.jPass Q) y' x' = _ from compress_block _ (pointCols Q) y' x']
  exact (X.jPass_central Q y x).comm_cable X _

/-- **The blocks of the passages of `Z` and of `J` commute.** -/
theorem zPass_jPass_comm (y x : Fin A.superBlocks.r) (y' x' : Fin Q.k) :
    passageBlock X.zPass y x * passageBlock (X.jPass Q) y' x' =
      passageBlock (X.jPass Q) y' x' * passageBlock X.zPass y x := by
  rw [show passageBlock (X.jPass Q) y' x' = _ from compress_block _ (pointCols Q) y' x']
  exact (X.zPass_central y x).comm_cable X _

/-- The image of a natural map: `ρ'(M v) = Σ M ρ(v)`. -/
theorem vecPass_natural {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {source : Matrix (W × U) (U × W) ℂ} {target : Matrix (W × V) (V × W) ℂ} {M : Matrix V U ℂ}
    (h : MatrixPassNatural source target M) (v : U → ℂ) (y : V) :
    vecPass target (M *ᵥ v) y = ∑ q, M y q • vecPass source v q := by
  rw [matrixPassNatural_iff_block] at h
  simp only [vecPass, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) Finset.sum_comm
  have hu := h y u
  calc ∑ w, (M w u * v u) • passageBlock target y w = v u • ∑ w, M w u • passageBlock target y w := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [smul_smul, mul_comm]
    _ = ∑ w, (M y w * v u) • passageBlock source w u := by
        rw [hu, Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [smul_smul, mul_comm]

/-- **The product of `C` passes the passage**: `ρ(x y)_(ik) = Σ_j ρ(x)_(ij) ρ(y)_(jk)`. -/
theorem vecPass_mul (x y : Matrix A.ι A.ι ℂ) (i k : A.ι) :
    vecPass X.ρ (flatVec A (x * y)) (i, k) =
      ∑ j, vecPass X.ρ (flatVec A x) (i, j) * vecPass X.ρ (flatVec A y) (j, k) := by
  have h := vecPass_natural X.mul (vec2 A x y) (i, k)
  rw [mulC_vec2] at h
  rw [h]
  have hs : ∀ (F : (A.ι × A.ι) × (A.ι × A.ι) → Matrix W W ℂ),
      ∑ q, mulC A (i, k) q • F q = ∑ j, F ((i, j), (j, k)) := by
    intro F
    simp only [Fintype.sum_prod_type, mulC, Matrix.of_apply, ite_smul, one_smul, zero_smul, ite_and]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => X.vecPass_cable_vec2 x y _

/-- The unit of `C` passes the passage. -/
theorem vecPass_one (i k : A.ι) :
    vecPass X.ρ (flatVec A (1 : Matrix A.ι A.ι ℂ)) (i, k) = if i = k then 1 else 0 := by
  have h := vecPass_natural X.unit (fun _ => 1) (i, k)
  have e : unitC A *ᵥ (fun _ : Unit => (1 : ℂ)) = flatVec A (1 : Matrix A.ι A.ι ℂ) := by
    funext p; simp [unitC, mulVec, dotProduct, flatVec, Matrix.one_apply]
  rw [e] at h
  rw [h, Fintype.sum_unique]
  have hu : vecPass (unitSwap W) (fun _ : Unit => (1 : ℂ)) default = 1 := by
    ext w w'
    simp [vecPass, unitCarrierPassage, passageBlock, Matrix.one_apply]
    split_ifs <;> simp
  rw [hu]
  by_cases hik : i = k
  · simp [unitC, hik]
  · simp [unitC, hik]

/-- **Step of the product of `J`**: the cable of a product with an elementary tensor. -/
theorem cable_pairMul_vec2 {v : (A.ι × A.ι) × (A.ι × A.ι) → ℂ} (hv : v ∈ pairLoops A)
    (y y' : Matrix A.ι A.ι ℂ) (q : (A.ι × A.ι) × (A.ι × A.ι)) :
    vecPass (successiveCablePassage X.ρ X.ρ) (pairMul v (vec2 A y y')) q =
      ∑ e, ∑ f, vecPass X.ρ (flatVec A y) (q.1.1, e) *
        vecPass (successiveCablePassage X.ρ X.ρ) v ((e, q.1.2), (q.2.1, f)) *
          vecPass X.ρ (flatVec A y') (f, q.2.2) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, x, x', _, _, rfl⟩ := hv
    rw [pairMul_vec2, X.vecPass_cable_vec2, X.vecPass_mul, X.vecPass_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [X.vecPass_cable_vec2]
    simp only [Matrix.mul_assoc]
  | zero =>
    have h0 : pairMul (0 : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) (vec2 A y y') = 0 := by
      funext q; simp [pairMul]
    rw [h0]
    simp [vecPass]
  | add v u _ _ hv hu =>
    rw [pairMul_add_left]
    have ea : ∀ (a b : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) (q' : (A.ι × A.ι) × (A.ι × A.ι)),
        vecPass (successiveCablePassage X.ρ X.ρ) (a + b) q' =
          vecPass (successiveCablePassage X.ρ X.ρ) a q' + vecPass (successiveCablePassage X.ρ X.ρ) b q' := by
      intro a b q'; simp [vecPass, add_smul, Finset.sum_add_distrib]
    rw [ea, hv, hu]
    simp only [ea, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  | smul c v _ hv =>
    rw [pairMul_smul_left]
    have es : ∀ (a : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) (q' : (A.ι × A.ι) × (A.ι × A.ι)),
        vecPass (successiveCablePassage X.ρ X.ρ) (c • a) q' = c • vecPass (successiveCablePassage X.ρ X.ρ) a q' := by
      intro a q'; simp [vecPass, smul_smul, Finset.smul_sum]
    rw [es, hv]
    simp only [es, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- **The product of `J` passes the cable** (Lemma 15.17; the product of `J` through the passage of the pair through
the third letter). -/
theorem cable_pairMul {v N : (A.ι × A.ι) × (A.ι × A.ι) → ℂ} (hv : v ∈ pairLoops A) (hN : N ∈ pairLoops A)
    (q : (A.ι × A.ι) × (A.ι × A.ι)) :
    vecPass (successiveCablePassage X.ρ X.ρ) (pairMul v N) q =
      pairMul (fun u => vecPass (successiveCablePassage X.ρ X.ρ) v u)
        (fun u => vecPass (successiveCablePassage X.ρ X.ρ) N u) q := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g, y, y', _, _, rfl⟩ := hN
    rw [X.cable_pairMul_vec2 hv]
    simp only [pairMul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    have hc := X.central_cable hv ((e, q.1.2), (q.2.1, f))
    have hcomm : vecPass X.ρ (flatVec A y) (q.1.1, e) * vecPass (successiveCablePassage X.ρ X.ρ) v ((e, q.1.2), (q.2.1, f)) =
        vecPass (successiveCablePassage X.ρ X.ρ) v ((e, q.1.2), (q.2.1, f)) * vecPass X.ρ (flatVec A y) (q.1.1, e) :=
      hc.comm_vecPass X _ _
    rw [hcomm, X.vecPass_cable_vec2, Matrix.mul_assoc]
  | zero =>
    have h0 : pairMul v (0 : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) = 0 := by funext q; simp [pairMul]
    rw [h0]
    simp [vecPass, pairMul]
  | add N u _ _ hN hu =>
    rw [pairMul_add_right]
    have ea : ∀ (a b : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) (q' : (A.ι × A.ι) × (A.ι × A.ι)),
        vecPass (successiveCablePassage X.ρ X.ρ) (a + b) q' =
          vecPass (successiveCablePassage X.ρ X.ρ) a q' + vecPass (successiveCablePassage X.ρ X.ρ) b q' := by
      intro a b q'; simp [vecPass, add_smul, Finset.sum_add_distrib]
    rw [ea, hN, hu]
    have : (fun u' => vecPass (successiveCablePassage X.ρ X.ρ) (N + u) u') =
        (fun u' => vecPass (successiveCablePassage X.ρ X.ρ) N u') +
          (fun u' => vecPass (successiveCablePassage X.ρ X.ρ) u u') := by
      funext u'; exact ea N u u'
    rw [this, pairMul_add_right]
    rfl
  | smul c N _ hN =>
    rw [pairMul_smul_right]
    have es : ∀ (a : (A.ι × A.ι) × (A.ι × A.ι) → ℂ) (q' : (A.ι × A.ι) × (A.ι × A.ι)),
        vecPass (successiveCablePassage X.ρ X.ρ) (c • a) q' = c • vecPass (successiveCablePassage X.ρ X.ρ) a q' := by
      intro a q'; simp [vecPass, smul_smul, Finset.smul_sum]
    rw [es, hN]
    simp only [pairMul, es, Matrix.mul_smul, Finset.smul_sum]

/-- Coefficients against orthonormal columns vanish. -/
theorem coeff_eq_zero {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] {K : Matrix V U ℂ} (hK : Kᴴ * K = 1)
    {F : U → Matrix W W ℂ} (h : ∀ q, ∑ m, K q m • F m = 0) (m₀ : U) : F m₀ = 0 := by
  calc F m₀ = ∑ m, (Kᴴ * K) m₀ m • F m := by
        rw [hK]; simp [Matrix.one_apply]
    _ = ∑ q, star (K q m₀) • ∑ m, K q m • F m := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [h]

/-- The product of `J` on the cable of two points, in the passage of `J`. -/
theorem pairMul_cable_points (l l' : Fin Q.k) (q : (A.ι × A.ι) × (A.ι × A.ι)) :
    pairMul (fun u => vecPass (successiveCablePassage X.ρ X.ρ) (fun u' => pointCols Q u' l) u)
        (fun u => vecPass (successiveCablePassage X.ρ X.ρ) (fun u' => pointCols Q u' l') u) q =
      ∑ n, pointCols Q q n • (pointScale Q • (passageBlock (X.jPass Q) n l * passageBlock (X.jPass Q) n l')) := by
  simp only [X.cable_pointCols]
  calc pairMul (fun u => ∑ m, pointCols Q u m • passageBlock (X.jPass Q) m l)
        (fun u => ∑ m, pointCols Q u m • passageBlock (X.jPass Q) m l') q
      = ∑ n, ∑ n', pairMul (fun u => pointCols Q u n) (fun u => pointCols Q u n') q •
          (passageBlock (X.jPass Q) n l * passageBlock (X.jPass Q) n' l') := by
        simp only [pairMul, sum_smul_mul_sum]
        rw [sum_swap22]
        simp only [Finset.sum_smul]
    _ = _ := by
        simp only [pairMul_pointCols_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        exact Finset.sum_congr rfl fun n _ => by rw [smul_smul, mul_comm]

/-- **The blocks of the passage of `J` at one output point are idempotent** (Lemma 15.17; the passage is natural for
the product of `J`). -/
theorem jPass_idem (m l : Fin Q.k) :
    passageBlock (X.jPass Q) m l * passageBlock (X.jPass Q) m l = passageBlock (X.jPass Q) m l := by
  have key : ∀ q, ∑ n, pointCols Q q n • (pointScale Q • (passageBlock (X.jPass Q) n l * passageBlock (X.jPass Q) n l -
      passageBlock (X.jPass Q) n l)) = 0 := by
    intro q
    have h := X.cable_pairMul (pointCols_mem Q l) (pointCols_mem Q l) q
    rw [pairMul_pointCols_self, X.pairMul_cable_points] at h
    have hs : vecPass (successiveCablePassage X.ρ X.ρ) (pointScale Q • fun u => pointCols Q u l) q =
        ∑ n, pointCols Q q n • (pointScale Q • passageBlock (X.jPass Q) n l) := by
      rw [show vecPass (successiveCablePassage X.ρ X.ρ) (pointScale Q • fun u => pointCols Q u l) q =
          pointScale Q • vecPass (successiveCablePassage X.ρ X.ρ) (fun u => pointCols Q u l) q by
        simp [vecPass, smul_smul, Finset.smul_sum]]
      rw [X.cable_pointCols, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [smul_comm]
    rw [hs] at h
    simp only [smul_sub, Finset.sum_sub_distrib, h, sub_self]
  have := coeff_eq_zero (pointCols_iso Q) key m
  rcases smul_eq_zero.mp this with hz | hz
  · exact absurd hz (pointScale_ne_zero Q)
  · exact sub_eq_zero.mp hz

/-- **The blocks of the passage of `J` at one output point are orthogonal.** -/
theorem jPass_orth (m : Fin Q.k) {l l' : Fin Q.k} (hl : l ≠ l') :
    passageBlock (X.jPass Q) m l * passageBlock (X.jPass Q) m l' = 0 := by
  have key : ∀ q, ∑ n, pointCols Q q n • (pointScale Q • (passageBlock (X.jPass Q) n l * passageBlock (X.jPass Q) n l')) = 0 := by
    intro q
    have h := X.cable_pairMul (pointCols_mem Q l) (pointCols_mem Q l') q
    rw [pairMul_pointCols_ne Q hl, X.pairMul_cable_points] at h
    rw [← h]
    simp [vecPass]
  have := coeff_eq_zero (pointCols_iso Q) key m
  rcases smul_eq_zero.mp this with hz | hz
  · exact absurd hz (pointScale_ne_zero Q)
  · exact hz

theorem jPass_rowProduct (m l l' : Fin Q.k) :
    passageBlock (X.jPass Q) m l * passageBlock (X.jPass Q) m l' =
      if l = l' then passageBlock (X.jPass Q) m l else 0 := by
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl]
    exact X.jPass_idem Q m l
  · rw [ite_eq_right h]
    exact X.jPass_orth Q m h

/-- **The blocks of the passage of `J` at one output point sum to `1`** (Lemma 15.17; the passage is natural for the
unit of `J`). -/
theorem jPass_rowSum (m : Fin Q.k) : ∑ l, passageBlock (X.jPass Q) m l = 1 := by
  have key : ∀ q, ∑ n, pointCols Q q n • (∑ l, passageBlock (X.jPass Q) n l - 1) = 0 := by
    intro q
    have h1 : ∑ l, vecPass (successiveCablePassage X.ρ X.ρ) (fun u => pointCols Q u l) q =
        ∑ n, pointCols Q q n • ∑ l, passageBlock (X.jPass Q) n l := by
      simp only [X.cable_pointCols, Finset.smul_sum]
      exact Finset.sum_comm
    have h2 : ∑ l, vecPass (successiveCablePassage X.ρ X.ρ) (fun u => pointCols Q u l) q =
        (∑ n, pointCols Q q n) • (1 : Matrix W W ℂ) := by
      have e : (∑ l, fun u => pointCols Q u l) = pointScale Q • vec2 A 1 1 := by
        funext u; simp only [Finset.sum_apply, sum_pointCols, Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ l, vecPass (successiveCablePassage X.ρ X.ρ) (fun u => pointCols Q u l) q =
          vecPass (successiveCablePassage X.ρ X.ρ) (∑ l, fun u => pointCols Q u l) q := by
        simp [vecPass, Finset.sum_apply, Finset.sum_smul]
        exact Finset.sum_comm
      rw [hsum, e]
      have hs : vecPass (successiveCablePassage X.ρ X.ρ) (pointScale Q • vec2 A 1 1) q =
          pointScale Q • vecPass (successiveCablePassage X.ρ X.ρ) (vec2 A 1 1) q := by
        simp [vecPass, smul_smul, Finset.smul_sum]
      rw [hs, X.vecPass_cable_vec2, X.vecPass_one, X.vecPass_one, sum_pointCols]
      by_cases h1 : q.1.1 = q.1.2 <;> by_cases h2 : q.2.1 = q.2.2 <;>
        simp [h1, h2, vec2, Matrix.one_apply]
    rw [Finset.sum_smul] at h2
    simp only [smul_sub, Finset.sum_sub_distrib, ← h1, h2, sub_self]
  exact sub_eq_zero.mp (coeff_eq_zero (pointCols_iso Q) key m)

theorem jPass_copy :
    MatrixPassNatural (successiveCablePassage (X.jPass Q) (X.jPass Q)) (X.jPass Q) (coordinateCopy (C := Fin Q.k))ᴴ :=
  (matrixPassNatural_copyProduct_iff _).mpr fun m l l' => X.jPass_rowProduct Q m l l'

theorem jPass_checker : CheckerboardBlockProjections (X.jPass Q) :=
  checkerboardBlockProjections_of_copyNatural (X.jPass Q) (X.jPass_iso Q) (X.jPass_coiso Q) (X.jPass_copy Q)
    (X.jPass_rowSum Q)

/-- **The passage of `J` is a magic array of projections** (Lemma 15.17). -/
theorem jPass_magic : FibreMagic (fibBlock (X.jPass Q)) := fibreMagic_of_checker (X.jPass_checker Q)

end CutPassage

end SymPlGH.Evaluation.Odd.Codes
