module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPassage
public import SymPlGH.Evaluation.Odd.Fine.MidCutPassage
public import SymPlGH.Evaluation.Odd.Opened.Restrict
public import SymPlGH.Evaluation.Odd.Opened.Joint
public import SymPlGH.Evaluation.Odd.Codes.FrobPointsRight

/-!
# The middle cut by a merged pair projection at an outer opening (Lemmas 15.17, 15.16 and 13.19)

Lemmas 15.17 and 15.16, Lemma 13.19 (the merges of the adjoined pairs with the old slots, natural for the
passages).

For a code family `F` on two sorts with an outer opening `O`, a carrier `P` and a position pair `c`, with the merge
`m_c = mergeCoordOn F O 1 (fun _ => c)` of one adjoined pair with the old slots at `c` and the projection `E_π` on one
point `π` of the pair:

* `slotPairsPass_one_magic`: the passage of one pair is magic when the blocks of the two sorts commute;
* `adjoinedPass_conj_single`: the conjugate of `1 ⊗ E_π` by the passage of the frame with the pair is the identity of
  the old frame beside the block diagonal matrix of the blocks of the passage of the pair out of `π`, when the
  passage of the pair is magic;
* `midCut_merge_outer`: **the coevaluation of `P Pᵛ` cut in the middle by the position `m_cᴴ (1 ⊗ E_π) m_c` is the
  pinned merge** `(1 ⊗ pin) m_c`, `pin g = (B_(π←g) ⊗ 1) coev`, when the merge reads its own copy.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The passage of one pair of points through a carrier is magic** when the blocks of the two sorts commute. -/
theorem slotPairsPass_one_magic
    (hcomm : ∀ a c b d, passageBlock (P.pass false) a c * passageBlock (P.pass true) b d =
      passageBlock (P.pass true) b d * passageBlock (P.pass false) a c) :
    CheckerboardBlockProjections (Codes.slotPairsPass P 1) := by
  have e : Codes.slotPairsPass P 1 = Opened.reindexPass (Equiv.funUnique (Fin 1) (F.X false × F.X true))
      (Opened.jointPass (P.pass false) (P.pass true)) := by
    refine Codes.passage_ext_block fun f g => ?_
    have h0 : passageBlock (Codes.slotPairsPass P 0) (fun j : Fin 0 => f j.succ) (fun j : Fin 0 => g j.succ) = 1 := by
      ext y y'
      simp [passageBlock, Codes.slotPairsPass, Matrix.one_apply]
    have h1 : passageBlock (Codes.slotPairsPass P 1) f g = passageBlock (Codes.slotPairPass P) (f 0) (g 0) *
        passageBlock (Codes.slotPairsPass P 0) (fun j : Fin 0 => f j.succ) (fun j : Fin 0 => g j.succ) := by
      ext y y'
      rfl
    rw [h1, h0, Matrix.mul_one, Opened.passageBlock_reindexPass]
    rfl
  rw [e]
  exact Opened.reindexPass_magic _ (Opened.jointPass_magic (P.magic false) (P.magic true) hcomm)

/-- **The conjugate of a projection on one point of the adjoined pair by the passage of the frame with the pair** is
block diagonal with the blocks of the passage of the pair out of that point, beside the identity of the old frame. -/
theorem adjoinedPass_conj_single (hmagic : CheckerboardBlockProjections (Codes.slotPairsPass P 1))
    (π : Fin 1 → F.X false × F.X true) :
    (adjoinedPass F O P 1)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
        Matrix.single π π (1 : ℂ))) * adjoinedPass F O P 1 =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
        blockDiagPairs (fun g => passageBlock (Codes.slotPairsPass P 1) π g)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
  rw [adjoinedPass_eq_successive, successive_conj_pairs _ _ (compPass_old_unitary F O P).1,
    magic_conj_single _ hmagic π]

/-- **The coevaluation cut in the middle by the merged projection on one point of the pair is the pinned merge**
(Section 15). -/
theorem midCut_merge_outer (c : PositionPair F O) (hmagic : CheckerboardBlockProjections (Codes.slotPairsPass P 1))
    (π : Fin 1 → F.X false × F.X true)
    (hcopy : ∀ g t t₀, ∑ t₁, star (mergeCoordOn F O 1 (fun _ => c) (t₁, g) t) *
      mergeCoordOn F O 1 (fun _ => c) (t₁, g) t₀ = mergeCoordOn F O 1 (fun _ => c) (t, g) t₀)
    {Y' : Type} [Fintype Y'] [DecidableEq Y'] (cup : Matrix (Y × Y') Unit ℂ) :
    ltensorMat (F.compPass P O.sort O.res.ι)
        (((mergeCoordOn F O 1 (fun _ => c))ᴴ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Matrix.single π π (1 : ℂ)) *
          mergeCoordOn F O 1 (fun _ => c)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ cup) =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ blockPin (fun g => passageBlock (Codes.slotPairsPass P 1) π g) cup) *
        mergeCoordOn F O 1 (fun _ => c)).submatrix id Prod.fst := by
  have hPi' : (adjoinedPass F O P 1)ᴴᴴ * (adjoinedPass F O P 1)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact (adjoinedPass_unitary F O P 1).2
  have hconj : (adjoinedPass F O P 1)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
        Matrix.single π π (1 : ℂ))) * (adjoinedPass F O P 1)ᴴᴴ =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
        blockDiagPairs (fun g => passageBlock (Codes.slotPairsPass P 1) π g)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [conjTranspose_conjTranspose]
    exact adjoinedPass_conj_single F O P hmagic π
  have hm := adjoinedPass_adjoint_merge F O P 1 (fun _ => c)
  have key := midCut_merge (F.compPass P O.sort O.res.ι) (adjoinedPass F O P 1)ᴴ (mergeCoordOn F O 1 (fun _ => c))
    (compPass_old_unitary F O P).1 hPi' hm _ _ hconj hcopy cup
  exact key

end SymPlGH.Evaluation.Odd
