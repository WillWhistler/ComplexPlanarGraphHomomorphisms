module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.ModulusTools

/-!
# The labelled claim carried to the rest of a block

See Section 15.

The graded product of labelled group elements over the sites of a block, conjugated by the unitary
`T` of the block, is the iterated tail action of the graded product of their readings on the labelled
slots of the rest of the reordered word (`labelled_one`). Expectations are unchanged by the
unitary (`conj_dot`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open Algebra.Super (IsHom evenPart oddPart gradingOp)

section Generic

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

set_option backward.proofsInPublic true in
omit [DecidableEq m] in
/-- Expectations are invariant under unitary conjugation of state and operator. -/
theorem conj_dot (T : Matrix m n ℂ) (h1 : Tᴴ * T = 1) (U : Matrix n n ℂ) (v : n → ℂ) :
    star (T *ᵥ v) ⬝ᵥ ((T * U * Tᴴ) *ᵥ (T *ᵥ v)) = star v ⬝ᵥ (U *ᵥ v) := by
  have e : (T * U * Tᴴ) *ᵥ (T *ᵥ v) = T *ᵥ (U *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [e]
  calc star (T *ᵥ v) ⬝ᵥ (T *ᵥ (U *ᵥ v)) = (star (T *ᵥ v) ᵥ* T) ⬝ᵥ (U *ᵥ v) :=
        dotProduct_mulVec _ _ _
    _ = (star v ᵥ* Tᴴ ᵥ* T) ⬝ᵥ (U *ᵥ v) := by rw [star_mulVec]
    _ = (star v ᵥ* (Tᴴ * T)) ⬝ᵥ (U *ᵥ v) := by rw [vecMul_vecMul]
    _ = star v ⬝ᵥ (U *ᵥ v) := by rw [h1, vecMul_one]

set_option backward.proofsInPublic true in
/-- Conjugation by a unitary commutes with ordered products. -/
theorem conj_ofFn_prod (T : Matrix m n ℂ) (h1 : Tᴴ * T = 1) (h2 : T * Tᴴ = 1) :
    ∀ (k : ℕ) (x : Fin k → Matrix n n ℂ),
      T * (List.ofFn x).prod * Tᴴ = (List.ofFn fun i => T * x i * Tᴴ).prod
  | 0, x => by simp [h2]
  | k + 1, x => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← conj_ofFn_prod T h1 h2 k,
      show T * (x 0 * (List.ofFn fun i => x i.succ).prod) * Tᴴ =
        T * x 0 * (Tᴴ * T) * (List.ofFn fun i => x i.succ).prod * Tᴴ by
        rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]]
    simp only [Matrix.mul_assoc]

end Generic

variable {S : SiteAlphabet}

set_option backward.proofsInPublic true in
/-- The rest transport commutes with ordered products. -/
theorem ThM_ofFn_prod (M : ℕ) (u : List (Fin S.types)) (h : 2 * M ≤ u.length) :
    ∀ (k : ℕ) (x : Fin k → Matrix (SpinIdx S (restW M u)) (SpinIdx S (restW M u)) ℂ),
      ThM M u (List.ofFn x).prod = (List.ofFn fun i => ThM M u (x i)).prod
  | 0, x => by simp [ThM_one M u h]
  | k + 1, x => by
    rw [List.ofFn_succ, List.prod_cons, ThM_mul M u h, ThM_ofFn_prod M u h k, List.ofFn_succ,
      List.prod_cons]

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} {C : ActualCollection L S conj}
  {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F) (w : List (Fin S.types))
  {partner : Slot F w → Slot F w}
  (hpart : PartnerInvolution partner)

set_option backward.proofsInPublic true in
/-- The rest of the reordered word of a block. -/
abbrev rword (partner : Slot F w → Slot F w) : List (Fin Z.S'.types) :=
  restW (firsts Z w partner).length (bword Z w partner)

include hpart

set_option backward.proofsInPublic true in
/-- The rest word at `q` is the rest factor type of site `q`. -/
theorem rword_getElem? (q : Fin w.length) :
    (rword Z w partner)[q.val]? = some (Z.factor w[q] Z.rslot) := by
  have := restW_bword Z w hpart q
  rwa [restPos_idxOf] at this

set_option backward.proofsInPublic true in
/-- Each site index lies in the rest word. -/
theorem rword_lt (q : Fin w.length) : q.val < (rword Z w partner).length := by
  have := rword_getElem? Z w hpart q
  by_contra h
  rw [List.getElem?_eq_none (by omega)] at this
  simp at this

set_option backward.proofsInPublic true in
/-- The rest word at `q` is the rest factor type of site `q`. -/
theorem rword_getElem (q : Fin w.length) :
    (rword Z w partner)[q.val]'(rword_lt Z w hpart q) = Z.factor w[q] Z.rslot := by
  have := rword_getElem? Z w hpart q
  rw [List.getElem?_eq_getElem (rword_lt Z w hpart q)] at this
  exact Option.some.inj this

set_option backward.proofsInPublic true in
/-- The block word has at least twice as many sites as first slots. -/
theorem bword_len : 2 * (firsts Z w partner).length ≤ (bword Z w partner).length := by
  have hπ := blockOrder_perm Z w hpart
  have h1 : (blockOrder Z w partner).length = (fw Z w).length := by
    rw [hπ.length_eq, List.length_range]
  have h2 : (blockOrder Z w partner).length =
      (pairPos Z w partner).length + (restPos Z w partner).length := List.length_append
  rw [length_relabelWord hπ, ← h1, h2, length_pairPos]; omega

set_option backward.proofsInPublic true in
/-- **One labelled group element of a site, carried to the rest.** -/
theorem labelled_one (hn : ∀ q : Fin w.length, 0 < S.spin w[q]) (LG : ∀ t, LabelledGroup (F t))
    (q : Fin w.length) (h : (LG w[q]).D) :
    blockT Z (blockOrder Z w partner) w * embedAt w q ((LG w[q]).u h) *
        (blockT Z (blockOrder Z w partner) w)ᴴ =
      ThM (firsts Z w partner).length (bword Z w partner)
        (Erg (rword Z w partner) ⟨q.val, rword_lt Z w hpart q⟩ (Z.factor w[q] Z.rslot)
          (slotU Z w[q] (LG w[q]) h)) := by
  have hπ := blockOrder_perm Z w hpart
  have hhom := slotU_isHom Z w[q] (LG w[q]) (hn q) h
  set y := natMat (slotU Z w[q] (LG w[q]) h)
  have hyfac : SlotHomAt (fac Z w[q]) Z.rslot ((LG w[q]).deg h) y :=
    ⟨by simp [fac], slotHom_congr (fac_rslot Z w[q]).symm (fun a b hab => by
      have := hhom a b; simp only [y, natMat, a.isLt, b.isLt, and_self, ↓reduceDIte] at hab
      exact this hab)⟩
  have hyr : SlotHomAt (rword Z w partner) q.val ((LG w[q]).deg h) y :=
    (slotHomAt_iff (rword_getElem? Z w hpart q)).mpr (slotHom_congr (fac_rslot Z w[q]) hyfac.2)
  rw [← siteΦ_cnj Z hπ q, slotU_spec]
  change siteΦ Z hπ q (Erg (fac Z w[q]) (rpos Z w[q]) (Z.factor w[q] Z.rslot) _) = _
  rw [Erg_hom (rtype Z w[q]) hhom]
  change siteΦ Z hπ q (embedH (fac Z w[q]) Z.rslot ((LG w[q]).deg h) y) = _
  rw [siteΦ_embedH Z hπ q Z.rslot.isLt hyfac,
    show q.val * Z.width + Z.rslot.val = rpos' Z w q from rfl, idxOf_rpos Z w hpart q,
    restPos_idxOf, embedH_ThM _ _ hyr, Erg_hom (rword_getElem Z w hpart q) hhom]

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
