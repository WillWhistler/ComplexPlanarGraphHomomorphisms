module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.RealizedTwist
public import SymPlGH.Evaluation.Odd.Record.ChainRealizationWords
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimodOfHom

@[expose] public section

attribute [local simp] Function.swap

/-!
# The orbit sum of a realized map of the cell over the cells (Section 15)

Lemmas 13.27 and 15.17.

A slot permutation of the record acts on the regular coordinates through a slot permutation of the extended frame
(`σr`), and carries the cell, the last two old slots, to the pair of positions `cellImage σr g`. These classes are
permuted by left multiplication. Every slot permutation of the extended frame acts on the old slots as a slot
permutation of the old frame (`exists_extendsOld`), so the slot twists of the realization of a map `f` of the cell
are the realizations of the slot twists of `f` by the old restrictions (`atUnit_otwist_recordWordRealizeL`); equalities
of opened maps are read on their complex values at the unit (`oeq_of_map`).

Hence the orbit sum `realizedOrbitSum` of the realization of `f` over the classes `cellImage` is slot invariant and a
bimodule map, and for a self-adjoint idempotent `f` fixed by the slot permutations fixing the cell and with orthogonal
twists for different cells, it is a self-adjoint projection (`oadj_realizedOrbitSum`, `realizedOrbitSum_idem`): the
direct sum over the cells of the transported summands `X^c`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Cut

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {k : ℕ} (R : (F.restrictSorts e).SlotResolution old k)
  {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y}

/-- **Slot twists of a map cut by a left multiplication are orthogonal** when the twisted multiplications have zero
product: if `f = (L_z ⊗ 1) f` and `L_(α_g' z) L_(α_g z) = 0`, then `(α_g f α_gᴴ) (α_g' f α_g'ᴴ) = 0`. -/
theorem slotTwistBim_orth_of_cut {f : Chains.BimHom (oldOpening R P) (oldOpening R P)} (z : Matrix (Fin k) Unit ℂ)
    (hcut : (frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) z ⊗ₖ (1 : Matrix Y Y ℂ)) * fmat R f =
      fmat R f)
    (g g' : SlotPerm ((F.restrictSorts e).slotCount old))
    (hzz : frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) (R.α g' * z) *
      frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) (R.α g * z) = 0) :
    fmat R (slotTwistBim R g f) * fmat R (slotTwistBim R g' f) = 0 := by
  have hcutTw : ∀ h : SlotPerm ((F.restrictSorts e).slotCount old),
      (frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) (R.α h * z) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        fmat R (slotTwistBim R h f) = fmat R (slotTwistBim R h f) := by
    intro h
    have hc : R.α h * frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) z =
        frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) (R.α h * z) * R.α h := by
      rw [← leftAction_conj (R.α_unitary h) (slotAct_mul_hom R h) z, Matrix.mul_assoc _ (R.α h)ᴴ,
        slotAct_adj_mul R h, Matrix.mul_one]
    have hm : fmat R (slotTwistBim R h f) = kronConj (R.α h) (fmat R f) := slotTwistBim_mat R h f
    rw [hm]
    unfold kronConj
    conv_rhs => rw [← hcut]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kronOne_mul_kronOne, kronOne_mul_kronOne, hc]
  rw [← hcutTw g']
  calc fmat R (slotTwistBim R g f) * ((frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) (R.α g' * z) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * fmat R (slotTwistBim R g' f))
      = (frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) (R.α g' * z) ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((frobeniusLeftAction ((F.restrictSorts e).compMulOf old R.ι) (R.α g * z) ⊗ₖ (1 : Matrix Y Y ℂ)) *
            fmat R (slotTwistBim R g f)) * fmat R (slotTwistBim R g' f) := by
        rw [hcutTw g, ← Matrix.mul_assoc, leftLin_of_bimHom R (slotTwistBim R g f) (R.α g' * z)]
    _ = 0 := by
        rw [← Matrix.mul_assoc, kronOne_mul_kronOne, hzz, zero_kronecker, Matrix.zero_mul, Matrix.zero_mul]

end Cut

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) Rr.rdim) (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e) (hdisj : ∀ j i, new j ≠ e (old i))
  (σr : Rr.Perms →* SlotPerm (F.slotCount (extSort (e ∘ old) M new)))

variable {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {u : List (Fin Rr.letters)}
  (eu : WordIdx Rr.letterDim u ≃ Y)
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = F.compMulOf (extSort (e ∘ old) M new) R'.ι i (a, b))
  (hdef : DefinedOverL R' R)
  (hα : ∀ (g : Rr.Perms) i j, L.complexEmbedding (Rr.slotAction g i j) = R'.α (σr g) i j)

variable (hη : ∀ i, R'.unitCol i () = Rr.unitVecC i)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
