module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronCoords

/-!
# Frames through the live coordinates

See Lemma 17.27.

The projection of the coordinates of a letter onto its live coordinates (`liveProj`) has as word frame the indicator of
the live embedding of coordinate tuples (`wordFrame_liveProj`) and is a coisometry (`liveProj_mul_conjTranspose`).
For a family vanishing off the tuples of live letters, the projection intertwines the fibre blocks of the live
coordinates with those of all coordinates (`fibreBlkK_live_mul`). So frames on the live coordinates composed with the
projection are frames on all coordinates, zero on the dead ones: the relation (E) on the live coordinates gives it on
all coordinates (`rel_of_live`), and the partial isometries keep their ranges (`conj_liveProj`). Frames agreeing with
frames on the live coordinates at the live columns satisfy the relation on all coordinates when the strand matrix
vanishes against them at the dead tuples (`rel_full_of_live`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped BigOperators

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop) [∀ x, DecidablePred (live x)]

/-- The embedding of the live coordinates of a letter, on the coordinates of the live structure. -/
abbrev liveEmbL (x : Fin n) (t' : Fin ((liveCoords K live).dim x)) : Fin (K.dim x) := liveEmb K live x t'

variable (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)
  (hΨ : ∀ k a c j i, (¬ AllLive K live (out k) j ∨ ¬ AllLive K live (inp k) i) → Ψk k a c j i = 0)
include hΨ

omit hΨ in
/-- **A frame agreeing with a live frame on the live columns has the live word frame on live tuples.** -/
theorem wordFrame_embW {dS : Fin n → ℕ} (W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (K.dim x)) ℂ)
    (Wl : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin ((liveCoords K live).dim x)) ℂ)
    (hW : ∀ x l m τ t', W x l m τ (liveEmbL K live x t') = Wl x l m τ t') :
    ∀ (w : List (Fin n)) (p : Path J₀ w) (τ : WordIdx dS w) (j : WordIdx (liveCoords K live).dim w),
      wordFrame W w p τ (embW (liveEmbL K live) w j) = wordFrame Wl w p τ j
  | [], _, _, _ => rfl
  | x :: w, p, (τ₀, τ), (t', j) => by
    show W x _ _ τ₀ (liveEmbL K live x t') * wordFrame W w _ τ (embW (liveEmbL K live) w j) =
      Wl x _ _ τ₀ t' * wordFrame Wl w _ τ j
    rw [hW, wordFrame_embW W Wl hW w _ τ j]

/-- **The relation (E) on all coordinates from the live coordinates** (Lemma 17.27): for frames agreeing on the live
columns with frames on the live coordinates, the relation with the live fibre blocks gives the relation with the fibre
blocks of all coordinates, when the strand matrix composed with the frames vanishes at the dead tuples. -/
theorem rel_full_of_live {dS : Fin n → ℕ} (W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (K.dim x)) ℂ)
    (Wl : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin ((liveCoords K live).dim x)) ℂ)
    (hW : ∀ x l m τ t', W x l m τ (liveEmbL K live x t') = Wl x l m τ t')
    (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (M : Matrix (WordIdx dS (out k)) (WordIdx dS (inp k)) ℂ)
    (hrel : M * wordFrame Wl (inp k) p =
      wordFrame Wl (out k) q * fibreBlkK (liveCoords K live) (liveFam K live Ψk) k p q)
    (hdead : ∀ σ i, ¬ LiveW (liveEmbL K live) (inp k) i → (M * wordFrame W (inp k) p) σ i = 0) :
    M * wordFrame W (inp k) p = wordFrame W (out k) q * fibreBlkK K Ψk k p q := by
  classical
  have hS := liveSupp_fibreBlkK K live Ψk hΨ
  have hR := fibreBlkK_live K live Ψk
  have hinj := embW_injective (liveEmb_injective K live)
  ext σ i
  by_cases hi : LiveW (liveEmbL K live) (inp k) i
  · obtain ⟨i', rfl⟩ := hi
    have hl : (M * wordFrame W (inp k) p) σ (embW (liveEmbL K live) (inp k) i') =
        (M * wordFrame Wl (inp k) p) σ i' := by
      simp only [Matrix.mul_apply, wordFrame_embW K live W Wl hW]
    rw [hl, hrel, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective (embW (liveEmbL K live) (out k)) (hinj (out k)) _ _ (fun j hj => ?_) (fun j => ?_)
    · rw [hS k p q j _ (Or.inl fun ⟨j', hj'⟩ => hj ⟨j', hj'⟩), mul_zero]
    · rw [wordFrame_embW K live W Wl hW, ← hR k p q j i']
  · rw [hdead σ i hi, Matrix.mul_apply]
    exact (Finset.sum_eq_zero fun j _ => by rw [hS k p q j i (Or.inr hi), mul_zero]).symm

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
