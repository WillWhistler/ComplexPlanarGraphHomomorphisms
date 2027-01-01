module

public import SymPlGH.Evaluation.Odd.Fine.ChainInduce
public import SymPlGH.Evaluation.Frames.FrameChainSplit
public import SymPlGH.Evaluation.Odd.Record.OpeningCorner

/-!
# The realization on the opened letters of a record datum over the extended reference
(Section 14)

See Section 14.

Let `Rr` be a record datum whose coordinates, product and unit are those of the slot resolution `R'` of the
extended family (`hm`, `hη`), and whose letters `w`, `w'` have the compressed passages of the carriers
`P`, `Q` (`hpass`). At the whole reference the opening wire of `OpeningCorner` is unitary
(`openingWireMat_unitary`). A map `f` of the openings of `P`, `Q` over the old reference, natural for the
passages of the new codes, is realized on the opened letters of `Rr` as the conjugate of its induced map by the
wires (`recordRealize`, a map of bimodules over the reference of `Rr`). Realization on the record is
multiplicative, unital, adjoint-preserving and faithful, and it agrees with `f` on the range of the composite
wire `W (K ⊗ 1)` (`recordRealize_wire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) Rr.rdim) (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)

/-- **The opened carrier of a carrier at the whole extended reference.** -/
abbrev wholeCarrier {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) :
    OpenedCarrierData R'.specialDaggerFrobenius R'.unitValue_eq_leftTrace (corner_one R') (one_mem_refAlg' R') where
  Y := Y
  c := F.compPass P (extSort (e ∘ old) M new) R'.ι
  cu := (R'.compPass_unitary' P).1
  cu' := (R'.compPass_unitary' P).2
  passMul := R'.compPass_mul' P
  pass := by
    unfold PassesCarrier
    rw [conjTranspose_one, Matrix.mul_one, Fine.openedRight_one R'.specialDaggerFrobenius (R'.compPass_unitary' P).1,
      one_kronecker_one]

variable {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  {P : F.Carrier Y} {Q : F.Carrier Z} {T : F.Carrier W}
  {w w' w'' : Fin Rr.letters} (eP : Fin (Rr.letterDim w) ≃ Y) (eQ : Fin (Rr.letterDim w') ≃ Z)
  (eT : Fin (Rr.letterDim w'') ≃ W)

/-- The opening wire of a letter at the whole extended reference. -/
abbrev wireAt (P : F.Carrier Y) (w : Fin Rr.letters) (eP : Fin (Rr.letterDim w) ≃ Y) :
    Matrix (Rr.Reg × WordIdx Rr.letterDim [w]) (Fin Rr.rdim × Y) ℂ :=
  openingWireMat (wholeCarrier R' (e := e) (old := old) P) w eP

variable (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = F.compMulOf (extSort (e ∘ old) M new) R'.ι i (a, b))
  (hη : ∀ i, R'.unitCol i () = Rr.unitVecC i)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
