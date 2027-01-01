module

public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberSig
public import SymPlGH.Evaluation.Odd.Record.LegsX.ChargedFuse

/-!
# The coupons of the leg-expanded charged datum are zero or palette maps

Lemma 15.17 (the expansion maps are composites of palette maps; the expanded coupon
`iota_out ∘ k ∘ iota_in^*`), Theorem 15.22 and Lemma 15.23 (a term with its adjoint).

At a support pair, read in the complex numbers:
* the expansion map of a word of letters is a palette map (`pm_wordMap`), the tensor product of those of its letters
  (`pm_iso`);
* every expanded coupon `iota_out ∘ k ∘ iota_in^*` of the signature of the charged datum with rotations is zero or a
  palette map (`pm_couponMat`), from `pm_sig`;
* so is every coupon of the expanded datum closed under adjoints (`pm_expandAdj`): the second block is the adjoint of
  the first.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame SymPlGH.Evaluation.Odd.Record.LegsX
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => PM Rl period hLo hRo (frameEmb D)

namespace LegsX

variable {σS : Type} [Fintype σS] [DecidableEq σS] {slotsS : σS → ℕ} {kS : ℕ}
  {FrS : SymPlGH.Evaluation.Frames.ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm slotsS) kS}
  {LtS : SymPlGH.Evaluation.Frames.ResolvedLetters FrS (2 * period) (fun _ => qP)} {lsS : Fin (2 * period) → σS}
  {lrdS : (a : Fin (2 * period)) → Fin (slotsS (lsS a)) → Matrix (Fin kS × Fin qP) (Fin kS × Fin qP) ℂ}
  (XS : ResolvedChargedData D period FrS LtS lsS lrdS) (hXS : XS.SupportRecord pair)

include hXS

local notation "Rb" => XS.base.bendDatum XS.base_dual_dual
local notation "Xl" => XS.bendExpansion XS.legExpansion
local notation "emb" => XS.L.complexEmbedding

/-- **The expansion map of a word of charged letters is a palette map**: the tensor product of the expansion maps of
its letters. -/
theorem pm_wordMap (C : FramedCyclicPresentation D period) : ∀ u : List (Fin (Charged.dLetters period)),
    PMc u (XS.legExpansion.flat u) ((XS.legExpansion.wordMap u).map emb)
  | [] => (pm_one D period []).of_eq (by
      ext ⟨⟩ ⟨⟩
      show (1 : Matrix Unit Unit ℂ) () () = emb ((1 : Matrix Unit Unit XS.L.K) () ())
      simp)
  | a :: u => by
    refine ((pm_iso XS hXS C a).append (pm_wordMap C u)).of_eq ?_
    ext y ⟨xa, xu⟩
    exact (map_mul XS.L.complexEmbedding _ _).symm

/-- **Every expanded coupon is zero or a palette map** (Lemma 15.17): `iota_out ∘ k ∘ iota_in^*` with `k` zero or a
palette map (`pm_sig`). -/
theorem pm_couponMat (C : FramedCyclicPresentation D period) (k : Fin (Rb).signature.coupons) :
    (∀ y x, (Xl).couponMat k y x = 0) ∨
      PMc (XS.legExpansion.flat ((Rb).signature.input k)) (XS.legExpansion.flat ((Rb).signature.output k))
        (((Xl).couponMat k).map emb) := by
  rcases pm_sig XS hXS C k with h0 | h
  · left
    have e : (Rb).signatureMat k = 0 := Matrix.ext h0
    have e' : (Xl).couponMat k = 0 := by
      unfold RecordDatum.LegExpansion.couponMat
      rw [e, Matrix.mul_zero, Matrix.zero_mul]
    intro y x
    rw [e']
    rfl
  · right
    refine (((pm_wordMap XS hXS C ((Rb).signature.input k)).adjoint.comp h).comp
      (pm_wordMap XS hXS C ((Rb).signature.output k))).of_eq ?_
    unfold RecordDatum.LegExpansion.couponMat
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    congr 2
    ext y x
    exact (XS.hconj _).symm

/-- **Every coupon of the expanded datum closed under adjoints is zero or a palette map.** -/
theorem pm_expandAdj (C : FramedCyclicPresentation D period) (j : Fin ((Rb).expandAdj (Xl)).coupons) :
    (∀ y x, ((Rb).expandAdj (Xl)).coupon j y x = 0) ∨
      PMc (((Rb).expandAdj (Xl)).couponIn j) (((Rb).expandAdj (Xl)).couponOut j)
        ((((Rb).expandAdj (Xl)).coupon j).map emb) := by
  have hn : ((Rb).expandAdj (Xl)).coupons = (Rb).signature.coupons + (Rb).signature.coupons := rfl
  by_cases h : j.val < (Rb).signature.coupons
  · obtain ⟨jv, hjv⟩ := j
    simp only at h
    have hin := RecordDatum.expandAdj_couponIn (Xl) ⟨jv, h⟩
    have hout := RecordDatum.expandAdj_couponOut (Xl) ⟨jv, h⟩
    have hH := RecordDatum.expandAdj_coupon_heq (Xl) ⟨jv, h⟩
    rcases pm_couponMat XS hXS C ⟨jv, h⟩ with h0 | hP
    · exact .inl fun y x => (entry_of_heq hH (congrArg (WordIdx XS.base.letterDim) hout)
        (congrArg (WordIdx XS.base.letterDim) hin) y x).trans (h0 _ _)
    · refine .inr (pm_congr D period hin.symm hout.symm hP _ (heq_wordMat hin.symm hout.symm fun y x => ?_))
      exact congrArg emb (entry_of_heq hH (congrArg (WordIdx XS.base.letterDim) hout)
        (congrArg (WordIdx XS.base.letterDim) hin) y x)
  · obtain ⟨k, rfl⟩ : ∃ k : Fin (Rb).signature.coupons,
        j = ⟨k.val + (Rb).signature.coupons, RecordDatum.expandAdj_lt' (Xl) k⟩ :=
      ⟨⟨j.val - (Rb).signature.coupons, by have := j.2; omega⟩, Fin.ext (by simp only; omega)⟩
    have hin := RecordDatum.expandAdj_couponIn' (Xl) k
    have hout := RecordDatum.expandAdj_couponOut' (Xl) k
    have hH := RecordDatum.expandAdj_coupon_heq' (Xl) k
    rcases pm_couponMat XS hXS C k with h0 | hP
    · refine .inl fun y x => (entry_of_heq hH (congrArg (WordIdx XS.base.letterDim) hout)
        (congrArg (WordIdx XS.base.letterDim) hin) y x).trans ?_
      exact (congrArg XS.conj (h0 _ _)).trans (map_zero _)
    · refine .inr (pm_congr D period hin.symm hout.symm hP.adjoint _
        (heq_wordMat hin.symm hout.symm fun y x => ?_))
      refine (congrArg emb (entry_of_heq hH (congrArg (WordIdx XS.base.letterDim) hout)
        (congrArg (WordIdx XS.base.letterDim) hin) y x)).trans ?_
      exact XS.hconj _

end LegsX

end SymPlGH.Evaluation.Odd.Record
