module

public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable
public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage
public import SymPlGH.Core.ProjectiveFrame

/-!
# Members of the palette bank up to a nonzero complex scalar (Theorem 15.22 and Lemma 13.25)

See Theorem 15.22 and Lemma 13.25.

A matrix is a scaled member at two charts when a nonzero complex multiple of it is a member of the
code-map bank there (`ResiduePalette.ScaledMem`). Scaled members are closed under series and parallel
composition, relabelling of the cuts, adjoints (when the bank is closed under adjoints,
`AdjointClosed`) and successive carrier passages (`scaledMem_successiveCarrierPassage`): each operation
multiplies the scalars. Scaled members have the rays of members (`rays_scaledMem_subset`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- **A member up to a nonzero complex scalar.** -/
def ScaledMem {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] (u : Fin a → Bool) (v : Fin b → Bool)
    (p : Fin a → R.PortCurrent) (q : Fin b → R.PortCurrent) (A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)
    (B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ) : Set (Matrix J I ℂ) :=
  {M | ∃ c : ℂ, c ≠ 0 ∧ c • M ∈ R.currentCodeMapBank u v p q A B}

variable {R} {a b c d : ℕ} {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {t : Fin d → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ} {E : Matrix (Fin d → Fin l ⊕ Fin r) L ℂ}

/-- Bank members are scaled members. -/
theorem scaledMem_of_mem {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v p q A B) :
    M ∈ R.ScaledMem u v p q A B :=
  ⟨1, one_ne_zero, by rwa [one_smul]⟩

/-- Nonzero scalar multiples of scaled members are scaled members. -/
theorem scaledMem_smul {M : Matrix J I ℂ} (h : M ∈ R.ScaledMem u v p q A B) {e : ℂ} (he : e ≠ 0) :
    e • M ∈ R.ScaledMem u v p q A B := by
  obtain ⟨c, hc, hm⟩ := h
  exact ⟨c * e⁻¹, mul_ne_zero hc (inv_ne_zero he), by rwa [smul_smul, mul_assoc, inv_mul_cancel₀ he,
    mul_one]⟩

/-- Composites of scaled members through an isometric chart are scaled members. -/
theorem scaledMem_series [DecidableEq J] (iso : Bᴴ * B = 1) {M : Matrix J I ℂ} {N : Matrix K J ℂ}
    (first : M ∈ R.ScaledMem u v p q A B) (next : N ∈ R.ScaledMem v w q s B C) :
    N * M ∈ R.ScaledMem u w p s A C := by
  obtain ⟨c, hc, hm⟩ := first
  obtain ⟨e, he, hn⟩ := next
  refine ⟨e * c, mul_ne_zero he hc, ?_⟩
  have h := R.currentCodeMapBank_series (by convert iso) hm hn
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h

/-- Kronecker products of scaled members are scaled members. -/
theorem scaledMem_parallel {M : Matrix J I ℂ} {N : Matrix L K ℂ}
    (first : M ∈ R.ScaledMem u v p q A B) (second : N ∈ R.ScaledMem w x s t C E) :
    M ⊗ₖ N ∈ R.ScaledMem (Fin.append u w) (Fin.append v x) (Fin.append p s) (Fin.append q t)
      (orderedProductChart A C) (orderedProductChart B E) := by
  obtain ⟨c, hc, hm⟩ := first
  obtain ⟨e, he, hn⟩ := second
  refine ⟨c * e, mul_ne_zero hc he, ?_⟩
  have h := R.currentCodeMapBank_parallel hm hn
  rwa [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul] at h

/-- Scaled membership survives recasting the cuts along equalities of arities. -/
theorem scaledMem_recastCuts {I' J' : Type} [Fintype I'] [Fintype J'] {u' : Fin c → Bool} {v' : Fin d → Bool}
    {p' : Fin c → R.PortCurrent} {q' : Fin d → R.PortCurrent}
    {A' : Matrix (Fin c → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin d → Fin l ⊕ Fin r) J' ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ R.ScaledMem u v p q A B)
    (input : c = a) (output : d = b) (uEq : u ∘ Fin.cast input = u') (vEq : v ∘ Fin.cast output = v')
    (pEq : p ∘ Fin.cast input = p') (qEq : q ∘ Fin.cast output = q')
    (source : I' ≃ I) (target : J' ≃ J)
    (sourceChart : A.submatrix (fun pins => pins ∘ Fin.cast input.symm) source = A')
    (targetChart : B.submatrix (fun pins => pins ∘ Fin.cast output.symm) target = B') :
    T.submatrix target source ∈ R.ScaledMem u' v' p' q' A' B' := by
  obtain ⟨e, he, h⟩ := actual
  refine ⟨e, he, ?_⟩
  have k := R.currentCodeMapBank_recastCuts h input output uEq vEq pEq qEq source target sourceChart
    targetChart
  rwa [Matrix.submatrix_smul] at k

/-- Adjoints of scaled members are scaled members when the bank is adjoint-closed at these cuts. -/
theorem scaledMem_adjoint
    (adj : ∀ {M : Matrix J I ℂ}, M ∈ R.currentCodeMapBank u v p q A B → Mᴴ ∈ R.currentCodeMapBank v u q p B A)
    {M : Matrix J I ℂ} (h : M ∈ R.ScaledMem u v p q A B) : Mᴴ ∈ R.ScaledMem v u q p B A := by
  obtain ⟨e, he, hm⟩ := h
  refine ⟨star e, star_ne_zero.mpr he, ?_⟩
  have k := adj hm
  rwa [Matrix.conjTranspose_smul] at k

variable (R) in
/-- The code-map bank is closed under adjoints at all charts. -/
def AdjointClosed : Prop :=
  ∀ {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ}
    {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ} {M : Matrix J I ℂ},
    M ∈ R.currentCodeMapBank u v p q A B → Mᴴ ∈ R.currentCodeMapBank v u q p B A

/-- Adjoints of scaled members of an adjoint-closed palette are scaled members. -/
theorem scaledMem_adjoint' (adj : R.AdjointClosed) {M : Matrix J I ℂ} (h : M ∈ R.ScaledMem u v p q A B) :
    Mᴴ ∈ R.ScaledMem v u q p B A :=
  scaledMem_adjoint (fun hm => adj hm) h

/-- A map of members commuting with scalars maps scaled members to scaled members. -/
theorem scaledMem_map {I' J' : Type} [Fintype I'] [Fintype J'] {u' : Fin c → Bool} {v' : Fin d → Bool}
    {p' : Fin c → R.PortCurrent} {q' : Fin d → R.PortCurrent}
    {A' : Matrix (Fin c → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin d → Fin l ⊕ Fin r) J' ℂ}
    (f : Matrix J I ℂ → Matrix J' I' ℂ) (hf : ∀ (e : ℂ) T, f (e • T) = e • f T)
    (hb : ∀ T, T ∈ R.currentCodeMapBank u v p q A B → f T ∈ R.currentCodeMapBank u' v' p' q' A' B')
    {M : Matrix J I ℂ} (h : M ∈ R.ScaledMem u v p q A B) : f M ∈ R.ScaledMem u' v' p' q' A' B' := by
  obtain ⟨e, he, hm⟩ := h
  exact ⟨e, he, by rw [← hf]; exact hb _ hm⟩

/-- Scaled members have the rays of members. -/
theorem rays_scaledMem_subset :
    SymPlGH.projectiveRay ℂ '' R.ScaledMem u v p q A B ⊆
      SymPlGH.projectiveRay ℂ '' R.currentCodeMapBank u v p q A B := by
  rintro _ ⟨M, ⟨e, he, hm⟩, rfl⟩
  exact ⟨e • M, hm, SymPlGH.projectiveRay_smul_nonzero ℂ e he M⟩

section Successive

variable {D' X' Y' : Type} [Fintype D'] [Fintype X'] [Fintype Y']

omit [Fintype D'] [Fintype X'] [Fintype Y'] in
/-- The successive carrier passage of scaled passages is scaled by the product of the scalars. -/
theorem successiveCarrierPassage_smul [Fintype D'] (e e' : ℂ) (M : Matrix (X' × D') (D' × X') ℂ)
    (N : Matrix (Y' × D') (D' × Y') ℂ) :
    successiveCarrierPassage (e • M) (e' • N) = (e * e') • successiveCarrierPassage M N := by
  ext ⟨⟨x, y⟩, t⟩ ⟨t', ⟨x', y'⟩⟩
  simp only [successiveCarrierPassage, successiveCablePassage, passageBlock, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, star_mul', star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [star_star]
  ring

omit [Fintype D'] [Fintype X'] [Fintype Y'] in
/-- **The successive passage of scaled members is a scaled member.** -/
theorem scaledMem_successiveCarrierPassage [Fintype D'] [Fintype X'] [Fintype Y'] [DecidableEq D']
    [DecidableEq X'] [DecidableEq Y'] {F : Matrix (Fin a → Fin l ⊕ Fin r) D' ℂ}
    {G : Matrix (Fin b → Fin l ⊕ Fin r) X' ℂ} {H : Matrix (Fin c → Fin l ⊕ Fin r) Y' ℂ}
    (fIso : Fᴴ * F = 1) (gIso : Gᴴ * G = 1) (hIso : Hᴴ * H = 1)
    {M : Matrix (X' × D') (D' × X') ℂ} {N : Matrix (Y' × D') (D' × Y') ℂ}
    (first : M ∈ R.ScaledMem (Fin.append u v) (Fin.append v u) (Fin.append p q) (Fin.append q p)
      (orderedProductChart F G) (orderedProductChart G F))
    (second : N ∈ R.ScaledMem (Fin.append u w) (Fin.append w u) (Fin.append p s) (Fin.append s p)
      (orderedProductChart F H) (orderedProductChart H F))
    (leftWire : (1 : Matrix X' X' ℂ) ∈ R.currentCodeMapBank v v q q G G)
    (rightWire : (1 : Matrix Y' Y' ℂ) ∈ R.currentCodeMapBank w w s s H H) :
    successiveCarrierPassage M N ∈ R.ScaledMem
      (Fin.append u (Fin.append v w)) (Fin.append (Fin.append v w) u)
      (Fin.append p (Fin.append q s)) (Fin.append (Fin.append q s) p)
      (orderedProductChart F (orderedProductChart G H))
      (orderedProductChart (orderedProductChart G H) F) := by
  obtain ⟨e, he, hm⟩ := first
  obtain ⟨e', he', hn⟩ := second
  refine ⟨e * e', mul_ne_zero he he', ?_⟩
  rw [← successiveCarrierPassage_smul]
  exact R.currentCodeMapBank_successiveCarrierPassage fIso gIso hIso hm hn leftWire rightWire

end Successive

end SymPlGH.TwoSorted.ResiduePalette
