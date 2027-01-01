module

public import SymPlGH.Even.Direct.Route.RouteOccurrenceBank

/-!
# The coupons of the even datum as bank members

Lemma 14.35 (the coupons of the probe bank), Theorem 14.1, Lemma 14.21.

`EvenDatumCore.CouponMem` is the membership of one coupon of the datum in the bank of the local palette with
extended coefficients at the charts of its words: the hypothesis `memCoupon` of the probe bank at that coupon. It
holds at every coupon whose words are made of letters placed as physical words and whose entries are a nonzero
multiple of the compression of a bank member between the colourings of the physical words by the coordinates of the
two words (`EvenDatumCore.couponMem_of_physical`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation}
  (ι : P.field.K →+* L.K) (period : ℕ)

namespace EvenDatumCore

variable {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore L.K L.complexEmbedding names dimOf)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **A coupon of the datum is a bank member at the charts of its words** (Lemma 14.35): the hypothesis `memCoupon`
of the probe bank at the coupon `k`, on the local palette with extended coefficients. -/
def CouponMem (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i]))) (k : Fin C.coupons) :
    Prop :=
  (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) ∈ (localExt R₀ period ι).currentCodeMapBank
    (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
    (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
    (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
    (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
    ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponIn k)) *
      C.wC f conj (listWord ((C.datum f conj).couponIn k)))
    ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponOut k)) *
      C.wC f conj (listWord ((C.datum f conj).couponOut k)))

/-- **A coupon whose entries are a multiple of the compression of a bank member between physical words is a bank
member at the charts of its words** (Lemmas 14.21 and 14.35 and Section 14): its letters are letters of names placed
as their
physical words, `N` is a bank member between the colourings of the physical words of its two words, and at valid index
lists its entries read in `ℂ` are `c` times the compression of `N` by the coordinates of the two words. -/
theorem couponMem_of_physical (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ)
    (cur : ℕ → List (localExt R₀ period ι).PortCurrent) (k : Fin C.coupons) (U V : Word)
    (hwU : (C.couponWords k).1 = U) (hwV : (C.couponWords k).2 = V)
    (hU : ∀ a ∈ U, a.1 ∈ names ∧ (pl (C.nameIdx a.1)).PlacedAs (fine a.1) (cur a.1) (embed a.1))
    (hV : ∀ a ∈ V, a.1 ∈ names ∧ (pl (C.nameIdx a.1)).PlacedAs (fine a.1) (cur a.1) (embed a.1))
    {N : Matrix (Fin (wordFine fine V).length → Fin q ⊕ Fin q)
      (Fin (wordFine fine U).length → Fin q ⊕ Fin q) ℂ}
    (hN : N ∈ (localExt R₀ period ι).currentCodeMapBank
      (fun j => (wordFine fine U).getD j.val false)
      (fun j => (wordFine fine V).getD j.val false)
      (fun j => currentAt (localExt R₀ period ι) (wordCurrent (localExt R₀ period ι) cur U) j)
      (fun j => currentAt (localExt R₀ period ι) (wordCurrent (localExt R₀ period ι) cur V) j)
      (1 : Matrix (Fin (wordFine fine U).length → Fin q ⊕ Fin q)
        (Fin (wordFine fine U).length → Fin q ⊕ Fin q) ℂ)
      (1 : Matrix (Fin (wordFine fine V).length → Fin q ⊕ Fin q)
        (Fin (wordFine fine V).length → Fin q ⊕ Fin q) ℂ))
    (c : L.K) (hc : c ≠ 0)
    (hE : ∀ o i, Valid dimOf V o → Valid dimOf U i →
      L.complexEmbedding (C.couponTable k o i) = L.complexEmbedding c * ∑ x, (∑ y,
        star (wordEmbed fine embed V o (List.ofFn y)) * N y x) *
          wordEmbed fine embed U i (List.ofFn x)) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  subst hwU hwV
  have hU' : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a :=
    fun a ha => C.physicalLetter_full f conj codePl pl _ _ _ a (hU a ha).2
  have hV' : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine embed cur a :=
    fun a ha => C.physicalLetter_full f conj codePl pl _ _ _ a (hV a ha).2
  refine (ResiduePalette.currentCodeMapBank_rechart _ _ _ _ _ _).mpr ?_
  rw [C.wC_listWord f conj, C.wC_listWord f conj]
  refine Set.mem_of_eq_of_mem (one_submatrix_mul_mul _ _ _) ?_
  refine mem_of_physical (C.fullBankLetters f conj codePl pl) C.lo fine embed cur hU' hV' hN c hc ?_
  ext o i
  change L.complexEmbedding ((C.datum f conj).coupon k
    ((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k) (C.fullIdxEquiv f conj ((C.datum f conj).couponOut k) o))
    ((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k)
      (C.fullIdxEquiv f conj ((C.datum f conj).couponIn k) i))) = _
  refine (congrArg L.complexEmbedding (C.coupon_entry hf (RingHom.id L.K) (fun _ => rfl) k _ _)).trans ?_
  rw [RingHom.id_apply]
  have key : ∀ a b : List ℕ, a = listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o →
      b = listWordIdx (C.fullDim f conj) ((C.couponWords k).1.map C.lo) i →
      L.complexEmbedding (C.couponTable k a b) = L.complexEmbedding c * ∑ x, (∑ y,
        star (wordEmbed fine embed (C.couponWords k).2
          (listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o) (List.ofFn y)) * N y x) *
        wordEmbed fine embed (C.couponWords k).1
          (listWordIdx (C.fullDim f conj) ((C.couponWords k).1.map C.lo) i) (List.ofFn x) := by
    intro a b ha hb
    subst ha hb
    exact hE _ _ (C.valid_listWordIdx f conj _ (fun a ha => (hV a ha).1) o)
      (C.valid_listWordIdx f conj _ (fun a ha => (hU a ha).1) i)
  exact key _ _ (C.idx_fullIdx f conj _ o) (C.idx_fullIdx f conj _ i)

end EvenDatumCore

end SymPlGH.Record.Direct
