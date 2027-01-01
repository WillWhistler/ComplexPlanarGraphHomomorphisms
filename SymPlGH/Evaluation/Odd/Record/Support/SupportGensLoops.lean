module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportGens
public import SymPlGH.Evaluation.Odd.Record.Support.SupportRealizationLetter

@[expose] public section

attribute [local simp] Function.swap

/-!
# The loops and unit norms of the support letters

Lemma 15.17 (the product multiplied by `d_B^(1/2)` and the unit divided by `d_B^(1/2)`),
Lemmas 15.17 and 15.16.

The opened trace form on the range of a support projection `P_x`, cut by a central `k`, is `m_x` times the standard
form of the block: there the physical letter algebra of the support piece has the loop `δ / m_x` and the unit norm
`δ m_x`, `δ` the loop of the block (`TraceIdentity x m δ k`; for `k = 1` on the whole range,
`TraceIdentity.of_uncut`). With the product multiplied by the scale `s_x` and the unit divided by it, the loop is
`s_x² δ / m_x` and the unit norm `δ m_x / s_x²`; both are `δ` exactly when `s_x² = m_x`, which is the choice of the
scales of the support generators. So at every component `e` under `k` (`e k = e`) over the support generators the
readings satisfy `μ μ^* = δ` and `η^* η = δ` (`rd_loop`, `rd_unitNorm`), and on the ranges the letter algebras of the
two support pieces have the loop and the unit norm `δ` (`letter_loop`, `letter_unitNorm`): the hypotheses `hloop`,
`hnorm` of the letter-supports theorem.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.CopyPartition (balancedCopyScale)
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}
  {b : Fin R.letters} {F : FusedCoordsAt laws W hW b} {q : ℕ}

namespace VComponent

variable {R' : RecordDatum L} {laws' : R'.Laws}

/-- A diagram reading as a multiple of another diagram reads, as a map of bimodules, as the same multiple. -/
theorem rd_eq_smul {D : VComponent laws'} {U V : List (Fin D.G.pieces)} {d d' : VDiag D.G U V} {c : L.K}
    (h : d.phys laws' D.e = c • d'.phys laws' D.e) : D.rd d = L.complexEmbedding c • D.rd d' := by
  unfold VComponent.rd
  rw [VComponent.openedHom_congr h (obimod_phys_cut D.hG D.he D.hee D.hes D.hep d)
      (obimod_smul c (obimod_phys_cut D.hG D.he D.hee D.hes D.hep d')),
    VWord.openedHom_smul c _ (obimod_phys_cut D.hG D.he D.hee D.hes D.hep d')]

end VComponent

namespace SupportGensInput

variable (S : SupportGensInput laws hW F q) (hroots : RootsUpTo L q)

/-- **The opened trace identity of a support projection** (Lemma 15.17): on the range of the grade
projection of the piece `x`, cut by the central `k`, the physical letter algebra has the loop `δ / m` and the unit
norm `δ m`. -/
structure TraceIdentity (x : Fin 3) (m : ℕ) (δ : L.K) (k : R.Reg → L.K) : Prop where
  loop : ocut (R.adjoinWire W) k (ocomp (adjoinWire_laws laws hW)
      (compress (adjoinWire_laws laws hW) (U := [x, x]) (V := [x]) S.P (letterMul (adjoinWire_laws laws hW) x))
      (oadj (adjoinWire_laws laws hW)
        (compress (adjoinWire_laws laws hW) (U := [x, x]) (V := [x]) S.P (letterMul (adjoinWire_laws laws hW) x)))) =
    (δ / m) • ocut (R.adjoinWire W) k (projWord (adjoinWire_laws laws hW) S.P [x])
  norm : ocut (R.adjoinWire W) k (ocomp (adjoinWire_laws laws hW)
      (oadj (adjoinWire_laws laws hW)
        (compress (adjoinWire_laws laws hW) (U := []) (V := [x]) S.P (letterUnit (adjoinWire_laws laws hW) x)))
      (compress (adjoinWire_laws laws hW) (U := []) (V := [x]) S.P (letterUnit (adjoinWire_laws laws hW) x))) =
    (δ * m) • ocut (R.adjoinWire W) k (projWord (adjoinWire_laws laws hW) S.P [])

/-- The square of a root of `m` is `m`. -/
theorem root_sq {x : L.K} {m : ℕ} (hx : L.complexEmbedding x = balancedCopyScale m) : x * x = (m : L.K) := by
  apply L.complexEmbedding.injective
  rw [map_mul, hx, map_natCast]
  simp only [balancedCopyScale]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The verification component over the support generators at a cut `e`. -/
abbrev component (e : R.Reg → L.K) (he : (R.adjoinWire W).IsCentral e) (hee : (R.adjoinWire W).prod e e = e)
    (hes : (R.adjoinWire W).star e = e) (hep : PassesWords (laws := adjoinWire_laws laws hW) (S.gens hroots) e) :
    VComponent (adjoinWire_laws laws hW) :=
  ⟨S.gens hroots, S.gens_laws hroots, e, he, hee, hes, hep⟩

variable {x : Fin 3} {m : ℕ} {δ : L.K} {k : R.Reg → L.K} {s : L.K} (hs : (S.gens hroots).scale x = s)
  (hsq : s * s = (m : L.K)) (hsc : R.conj s = s) (hm : (m : L.K) ≠ 0)
include hs hsq hsc hm

/-- **The scaled loop, cut by `k`**: `(s μ)(s μ)^* = δ` on the range cut by `k`. -/
theorem phys_loop (T : S.TraceIdentity x m δ k) :
    ocut (R.adjoinWire W) k ((VDiag.comp (VDiag.mul (G := S.gens hroots) x)
        (VDiag.adj (VDiag.mul (G := S.gens hroots) x))).phys (adjoinWire_laws laws hW) (R.adjoinWire W).unit) =
      δ • ocut (R.adjoinWire W) k
        ((VDiag.id (G := S.gens hroots) [x]).phys (adjoinWire_laws laws hW) (R.adjoinWire W).unit) := by
  change ocut (R.adjoinWire W) k (ocomp (adjoinWire_laws laws hW) ((VDiag.mul (G := S.gens hroots) x).phys
      (adjoinWire_laws laws hW) (R.adjoinWire W).unit) (oadj (adjoinWire_laws laws hW)
        ((VDiag.mul (G := S.gens hroots) x).phys (adjoinWire_laws laws hW) (R.adjoinWire W).unit))) =
    δ • ocut (R.adjoinWire W) k
      (ocut (R.adjoinWire W) (R.adjoinWire W).unit (projWord (adjoinWire_laws laws hW) S.P [x]))
  rw [VDiag.phys_mul (G := S.gens hroots) (adjoinWire_laws laws hW) (R.adjoinWire W).unit x, ocut_unit (adjoinWire_laws laws hW), ocut_unit (adjoinWire_laws laws hW), hs,
    oadj_smul, ocomp_smul_left, ocomp_smul_right, smul_smul, ocut_smul]
  refine (congrArg ((s * (R.adjoinWire W).conj s) • ·) T.loop).trans ?_
  have hc : s * (R.adjoinWire W).conj s * (δ / m) = δ := by
    change s * R.conj s * (δ / m) = δ
    rw [hsc, hsq]
    field_simp
  exact (smul_smul _ _ _).trans (congrArg (· • _) hc)

/-- **The scaled unit norm, cut by `k`**: `(η/s)^* (η/s) = δ` on the unit cut by `k`. -/
theorem phys_unitNorm (T : S.TraceIdentity x m δ k) :
    ocut (R.adjoinWire W) k ((VDiag.comp (VDiag.adj (VDiag.unit (G := S.gens hroots) x))
        (VDiag.unit (G := S.gens hroots) x)).phys (adjoinWire_laws laws hW) (R.adjoinWire W).unit) =
      δ • ocut (R.adjoinWire W) k
        ((VDiag.id (G := S.gens hroots) []).phys (adjoinWire_laws laws hW) (R.adjoinWire W).unit) := by
  change ocut (R.adjoinWire W) k (ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW)
      ((VDiag.unit (G := S.gens hroots) x).phys (adjoinWire_laws laws hW) (R.adjoinWire W).unit))
      ((VDiag.unit (G := S.gens hroots) x).phys (adjoinWire_laws laws hW) (R.adjoinWire W).unit)) =
    δ • ocut (R.adjoinWire W) k
      (ocut (R.adjoinWire W) (R.adjoinWire W).unit (projWord (adjoinWire_laws laws hW) S.P []))
  rw [VDiag.phys_unit (G := S.gens hroots) (adjoinWire_laws laws hW) (R.adjoinWire W).unit x, ocut_unit (adjoinWire_laws laws hW), ocut_unit (adjoinWire_laws laws hW), hs,
    oadj_smul, ocomp_smul_left, ocomp_smul_right, smul_smul, ocut_smul]
  refine (congrArg ((((R.adjoinWire W).conj (s⁻¹)) * s⁻¹) • ·) T.norm).trans ?_
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsq
    exact hm hsq.symm
  have hc : (R.adjoinWire W).conj s⁻¹ * s⁻¹ * (δ * m) = δ := by
    change R.conj s⁻¹ * s⁻¹ * (δ * m) = δ
    rw [map_inv₀, hsc, ← hsq]
    field_simp
  exact (smul_smul _ _ _).trans (congrArg (· • _) hc)

variable {e : R.Reg → L.K} (he : (R.adjoinWire W).IsCentral e) (hee : (R.adjoinWire W).prod e e = e)
  (hes : (R.adjoinWire W).star e = e) (hep : PassesWords (laws := adjoinWire_laws laws hW) (S.gens hroots) e)

/-- **The scaled loop at a component** under the cut `k`. -/
theorem rd_loop (hek : (R.adjoinWire W).prod e k = e) (T : S.TraceIdentity x m δ k) :
    Chains.BimCat.adj ((S.component hroots e he hee hes hep).rd (VDiag.mul (G := (S.component hroots e he hee hes hep).G) x)) ≫
        (S.component hroots e he hee hes hep).rd (VDiag.mul (G := (S.component hroots e he hee hes hep).G) x) =
      L.complexEmbedding δ • (S.component hroots e he hee hes hep).rd (VDiag.id (G := (S.component hroots e he hee hes hep).G) [x]) := by
  rw [← VComponent.rd_adj, ← VComponent.rd_comp]
  refine VComponent.rd_eq_smul ?_
  change (VDiag.comp (VDiag.mul (G := S.gens hroots) x) (VDiag.adj (VDiag.mul (G := S.gens hroots) x))).phys
      (adjoinWire_laws laws hW) e = δ • (VDiag.id (G := S.gens hroots) [x]).phys (adjoinWire_laws laws hW) e
  rw [phys_cut (S.gens_laws hroots) he hee hes hep, phys_cut (S.gens_laws hroots) he hee hes hep (VDiag.id [x]),
    ← hek, ← ocut_ocut (adjoinWire_laws laws hW), ← ocut_ocut (adjoinWire_laws laws hW),
    S.phys_loop hroots hs hsq hsc hm T, ocut_smul]

/-- **The scaled unit norm at a component** under the cut `k`. -/
theorem rd_unitNorm (hek : (R.adjoinWire W).prod e k = e) (T : S.TraceIdentity x m δ k) :
    (S.component hroots e he hee hes hep).rd (VDiag.unit (G := (S.component hroots e he hee hes hep).G) x) ≫
        Chains.BimCat.adj ((S.component hroots e he hee hes hep).rd (VDiag.unit (G := (S.component hroots e he hee hes hep).G) x)) =
      L.complexEmbedding δ • (S.component hroots e he hee hes hep).rd (VDiag.id (G := (S.component hroots e he hee hes hep).G) []) := by
  rw [← VComponent.rd_adj, ← VComponent.rd_comp]
  refine VComponent.rd_eq_smul ?_
  change (VDiag.comp (VDiag.adj (VDiag.unit (G := S.gens hroots) x)) (VDiag.unit (G := S.gens hroots) x)).phys
      (adjoinWire_laws laws hW) e = δ • (VDiag.id (G := S.gens hroots) []).phys (adjoinWire_laws laws hW) e
  rw [phys_cut (S.gens_laws hroots) he hee hes hep, phys_cut (S.gens_laws hroots) he hee hes hep (VDiag.id []),
    ← hek, ← ocut_ocut (adjoinWire_laws laws hW), ← ocut_ocut (adjoinWire_laws laws hW),
    S.phys_unitNorm hroots hs hsq hsc hm T, ocut_smul]

/-- **The loop of the letter algebra of a support piece on the ranges is the loop of the block.** -/
theorem letter_loop (H : VWord.CrossingLaws (S.component hroots e he hee hes hep))
    (hek : (R.adjoinWire W).prod e k = e) (T : S.TraceIdentity x m δ k) :
    (VWord.rangesDagger H).adjoint (VWord.letterMul H x) ≫ VWord.letterMul H x = L.complexEmbedding δ • 𝟙 _ :=
  VWord.letter_loop_of_rd H (S.rd_loop hroots hs hsq hsc hm he hee hes hep hek T)

/-- **The unit norm of the letter algebra of a support piece on the ranges is the loop of the block.** -/
theorem letter_unitNorm (H : VWord.CrossingLaws (S.component hroots e he hee hes hep))
    (hek : (R.adjoinWire W).prod e k = e) (T : S.TraceIdentity x m δ k) :
    VWord.letterUnit H x ≫ (VWord.rangesDagger H).adjoint (VWord.letterUnit H x) = L.complexEmbedding δ • 𝟙 _ :=
  VWord.letter_unitNorm_of_rd H (S.rd_unitNorm hroots hs hsq hsc hm he hee hes hep hek T)

omit hs hsq hsc hm in
/-- A positive natural number is nonzero in the field. -/
theorem natCast_ne_zero {n : ℕ} (hn : 0 < n) : (n : L.K) ≠ 0 := by
  intro h
  have h1 := congrArg L.complexEmbedding h
  rw [map_natCast, map_zero] at h1
  exact hn.ne' (by exact_mod_cast h1)

end SupportGensInput

end SymPlGH.Evaluation.Odd.Record
