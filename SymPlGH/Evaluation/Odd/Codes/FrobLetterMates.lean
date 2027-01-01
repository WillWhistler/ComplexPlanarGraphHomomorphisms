module

public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage

/-!
# The mates of the letters of the regular frame

Theorem 14.1 (the genuine mate of a passage is the passage through the dual letter that makes the cups
natural), Section 15 and Lemma 13.19.

A carrier `V'` is a mate of a carrier `V` through an identification `e` of their letters when the passage of every
code through `V'` is the conjugate of its passage through `V` with the coordinates of the code exchanged
(`Carrier.MateOf`). For the magic passages of COPY codes this is the relation of transposed blocks
(`CodeFamily.Carrier.toFrob_mateOf`). The relation passes to the cables over every word (`Carrier.cable_mateOf`) and to
the passages of the regular frame in the coordinates of a resolution (`FrameResolution.carrierPass_mateOf`), so the
letters given by mate carriers are mates (`FrameResolution.carrierLetters_mates`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

namespace Carrier

/-- **The mate of a carrier** (for Lemma 15.17): the passage of every code through `V'` is the conjugate of its
passage through `V` with the coordinates of the code exchanged, read through the identification `e` of the letters. -/
def MateOf (V' : F.Carrier Y') (V : F.Carrier Y) (e : Y' ≃ Y) : Prop :=
  ∀ s y₂ h' h y, V'.pass s (y₂, h') (h, y) = starRingEnd ℂ (V.pass s (e y₂, h) (h', e y))

/-- **The cables of mate carriers are mates**, over every word. -/
theorem cable_mateOf {V' : F.Carrier Y'} {V : F.Carrier Y} {e : Y' ≃ Y} (hm : V'.MateOf V e) :
    ∀ (w : List σ) (y₂ : Y') (a' a : F.word w) (y : Y'),
      V'.cable w (y₂, a') (a, y) = starRingEnd ℂ (V.cable w (e y₂, a) (a', e y))
  | [], y₂, a', a, y => by
    rw [V'.cable_nil, V.cable_nil]
    show (1 : Matrix Y' Y' ℂ) y₂ y = starRingEnd ℂ ((1 : Matrix Y Y ℂ) (e y₂) (e y))
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases hy : y₂ = y
    · simp [hy]
    · simp [hy, e.injective.ne hy]
  | s :: w, y₂, a', a, y => by
    rw [V'.cable_cons, V.cable_cons]
    show (passageBlock (V'.pass s) a'.1 a.1 * passageBlock (V'.cable w) a'.2 a.2) y₂ y =
      starRingEnd ℂ ((passageBlock (V.pass s) a.1 a'.1 * passageBlock (V.cable w) a.2 a'.2) (e y₂) (e y))
    simp only [Matrix.mul_apply, passageBlock, map_sum, map_mul]
    exact Fintype.sum_equiv e _ _ fun y₁ => by rw [hm s, cable_mateOf hm w]

end Carrier

namespace Coords

namespace FrameResolution

variable {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)

/-- **The passages of the regular frame through mate carriers are mates**, in the coordinates of a resolution: the
conjugate with the coordinates of the frame exchanged. -/
theorem carrierPass_mateOf {V' : F.Carrier Y'} {V : F.Carrier Y} {e : Y' ≃ Y} (hm : V'.MateOf V e) (y₂ : Y')
    (v t : Fin k) (y : Y') :
    R.carrierPass V' (y₂, v) (t, y) = starRingEnd ℂ (R.carrierPass V (e y₂, t) (v, e y)) := by
  rw [carrierPass, carrierPass, passCompress_apply, passCompress_apply]
  simp only [map_sum, map_mul, RCLike.star_def, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  have h := Carrier.cable_mateOf hm C.frameWord y₂ u' u y
  show starRingEnd ℂ (R.ι u' v) * V'.cable C.frameWord (y₂, u') (u, y) * R.ι u t =
    R.ι u t * starRingEnd ℂ (V.cable C.frameWord (e y₂, u) (u', e y)) * starRingEnd ℂ (R.ι u' v)
  rw [h]
  ring

/-- **The letters of mate carriers are mates** (Theorem 14.1): for a duality of the letters whose carriers are mates of
the carriers of the letters, the passages of the regular frame through the dual letters are the mates. -/
theorem carrierLetters_mates {letters : ℕ} {dim : Fin letters → ℕ} (Vs : ∀ a, F.Carrier (Fin (dim a)))
    (dual : Fin letters → Fin letters) (hdim : ∀ a, dim (dual a) = dim a)
    (hm : ∀ a, (Vs (dual a)).MateOf (Vs a) (finCongr (hdim a))) : (R.carrierLetters Vs).Mates dual hdim :=
  fun a y₂ v t y => R.carrierPass_mateOf (hm a) y₂ v t y

end FrameResolution

end Coords

end FrobCodeFamily

/-- **Magic passages with transposed blocks are mates** (Theorem 14.1): for carriers of a family of COPY codes, the
relation of transposed blocks with input and output exchanged is the relation of mates of the carriers of the family
of codes of Section 13, the blocks of a magic passage being self-adjoint. -/
theorem _root_.SymPlGH.Evaluation.Frames.CodeFamily.Carrier.toFrob_mateOf {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : SymPlGH.Evaluation.Frames.CodeFamily σ} {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] {V' : F.Carrier Y'} {V : F.Carrier Y} (e : Y' ≃ Y)
    (mate : ∀ s j l, passageBlock (V'.pass s) j l = ((passageBlock (V.pass s) l j)ᵀ).submatrix e e) :
    V'.toFrob.MateOf V.toFrob e := by
  intro s y₂ h' h y
  have h1 := congrFun (congrFun (mate s h' h) y₂) y
  have h2 := congrFun (congrFun ((V.magic s).hermitian h h').eq (e y₂)) (e y)
  simp only [passageBlock, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply] at h1 h2
  show V'.pass s (y₂, h') (h, y) = starRingEnd ℂ (V.pass s (e y₂, h) (h', e y))
  rw [h1, ← h2, starRingEnd_apply, star_star]

end SymPlGH.Evaluation.Odd.Codes
