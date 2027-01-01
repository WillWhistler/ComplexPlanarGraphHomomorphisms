module

public import SymPlGH.Paper.Section31IsingTestFull

/-!
# Lemma 31.2 with complex vectors on indices

Vectors on indices are complex in Section 31. The kernel clause of Lemma 31.2(c) for a real
matrix `X` holds for complex vectors as well: `X` acts on the real and on the imaginary part
separately.

* `mulVec_ofReal_eq_zero_iff`: the kernel of a real matrix on complex vectors, from its kernel on
  real vectors, for a description by linear conditions with real coefficients `1`.
* `lemma_31_2_printed_full_complex`: Lemma 31.2, clauses (a), (b) and (c), with the kernel clause
  for real and for complex vectors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsingTestFull

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Paper.IndexInsertable
open SymPlGH.Paper.Together
open scoped BigOperators Matrix

/-- A real matrix whose kernel on real vectors is cut out by the vanishing of sums over given
sets of indices has the same description of its kernel on complex vectors. -/
theorem mulVec_ofReal_eq_zero_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin n → Finset (Fin n))
    (ker : ∀ v : Fin n → ℝ, X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ S a, v b = 0) (w : Fin n → ℂ) :
    X.map (fun x : ℝ => (x : ℂ)) *ᵥ w = 0 ↔ ∀ a, ∑ b ∈ S a, w b = 0 := by
  have hre : ∀ a, ((X.map (fun x : ℝ => (x : ℂ)) *ᵥ w) a).re =
      (X *ᵥ fun b => (w b).re) a := by
    intro a
    simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  have him : ∀ a, ((X.map (fun x : ℝ => (x : ℂ)) *ᵥ w) a).im =
      (X *ᵥ fun b => (w b).im) a := by
    intro a
    simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  constructor
  · intro h
    have r := (ker fun b => (w b).re).mp (funext fun a => by rw [← hre, h]; rfl)
    have i := (ker fun b => (w b).im).mp (funext fun a => by rw [← him, h]; rfl)
    intro a
    apply Complex.ext
    · rw [Complex.re_sum]
      exact r a
    · rw [Complex.im_sum]
      exact i a
  · intro h
    have r := (ker fun b => (w b).re).mpr fun a => by rw [← Complex.re_sum, h a]; rfl
    have i := (ker fun b => (w b).im).mpr fun a => by rw [← Complex.im_sum, h a]; rfl
    funext a
    apply Complex.ext
    · rw [hre, r]
      rfl
    · rw [him, i]
      rfl

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

open Classical in
/-- **Lemma 31.2 (Ising test)**, clauses (a), (b) and (c), for insertable matrices, with vectors
on indices complex: as `lemma_31_2_printed_full`, and in (c), for the matrices of (b) and of
(c), a complex vector is in the kernel exactly when its sums over the row classes vanish. -/
theorem lemma_31_2_printed_full_complex (nh : ¬ IsTuringHard P) :
    (∀ {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ), IndexListInsertable L Xs →
      ∀ (i : Fin k) (X : Matrix (Fin L.order) (Fin L.order) ℝ), (∀ a b, Xs i a b = (X a b : ℂ)) →
        (∀ a b, X a b = X b a) → (∀ a b, 0 ≤ X a b) → PlanarHom.Structures.NonnegativeClass X) ∧
    (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActual P L X → (∀ a b, 0 ≤ X a b) →
      X.PosSemidef → FullRow X → Nonempty (NonnegEndpoint X)) ∧
    (∀ {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ), IndexListInsertable L Xs →
      ∀ (i : Fin k) (X : Matrix (Fin L.order) (Fin L.order) ℝ), (∀ a b, Xs i a b = (X a b : ℂ)) →
        (∀ a b, 0 ≤ X a b) → X.PosSemidef → FullRow X →
        ∃ E : NonnegEndpoint X,
          IndexListInsertable L (Fin.append Xs (isingIndicators X E.supp)) ∧
          (∀ a b, E.supp.r a b → 0 < X a b) ∧ (∀ a b, ¬ E.supp.r a b → X a b = 0) ∧
          X.rank * E.t = L.order ∧
          (∀ v : Fin L.order → ℝ,
            X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0) ∧
          ∀ v : Fin L.order → ℂ,
            X.map (fun x : ℝ => (x : ℂ)) *ᵥ v = 0 ↔
              ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0) ∧
    (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActual P L X → (∀ a b, 0 ≤ X a b) →
      X.PosSemidef → FullRow X →
      ∃ E : NonnegEndpoint X,
        (∀ {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ), IndexListInsertable L Xs →
          IndexListInsertable L (Fin.append Xs (isingIndicators X E.supp))) ∧
        (∀ a b, E.supp.r a b → 0 < X a b) ∧ (∀ a b, ¬ E.supp.r a b → X a b = 0) ∧
        X.rank * E.t = L.order ∧
        (∀ v : Fin L.order → ℝ,
          X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0) ∧
        ∀ v : Fin L.order → ℂ,
          X.map (fun x : ℝ => (x : ℂ)) *ᵥ v = 0 ↔
            ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0) := by
  obtain ⟨ha, hb, hc, hd⟩ := lemma_31_2_printed_full (L := L) nh
  refine ⟨ha, hb, fun Xs h i X hX nn psd full => ?_, fun X hX nn psd full => ?_⟩
  · obtain ⟨E, ins, p, z, hr, ker⟩ := hc Xs h i X hX nn psd full
    exact ⟨E, ins, p, z, hr, ker, mulVec_ofReal_eq_zero_iff X _ ker⟩
  · obtain ⟨E, ins, p, z, hr, ker⟩ := hd X hX nn psd full
    exact ⟨E, ins, p, z, hr, ker, mulVec_ofReal_eq_zero_iff X _ ker⟩

/-- **Lemma 31.2 (Ising test).** The printed statement: `SymPlGH.Paper.IsingTestFull.lemma_31_2_printed_full_complex`. -/
alias _root_.SymPlGH.Paper.PrintedFirstE.lemma_31_2_printed := SymPlGH.Paper.IsingTestFull.lemma_31_2_printed_full_complex

end SymPlGH.Paper.IsingTestFull
