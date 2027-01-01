module

public import SymPlGH.Even.Direct.Even.EvenCouponBridge
public import SymPlGH.Even.Direct.Route.RouteCouponMem

/-!
# The coupons of the even datum at the charts of their letter words

Lemmas 13.28 and 14.35.

A coupon of the even datum that is a bank member at the charts of its words in the full alphabet
(`EvenDatumCore.CouponMem`) is a bank member at the charts of its words of letters in the placement of the member frame
(`EvenDatumCore.couponMem_wordCh`): on words of datum letters the full alphabet realizes the letters as their
placements (`realize_listWord`), the compression of the full alphabet is the identity (`wC_listWord`), and the chart of
the word is the ordered product of the letter charts (`tupleChart_listWord`).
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
  (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
  (pl : NamePlacements (localExt R₀ period ι) names dimOf)
  (emptyWire : (1 : Matrix Unit Unit ℂ) ∈ (localExt R₀ period ι).currentCodeMapBank
      (shores (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter (localExt R₀ period ι))))
      (shores (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter (localExt R₀ period ι))))
      (currents (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter (localExt R₀ period ι))))
      (currents (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter (localExt R₀ period ι))))
      (emptyChart q) (emptyChart q))

/-- The member placement of the even datum: its codes and its letters at their placements. -/
abbrev memberPl : SlotPlacementData (C.datum f conj) C.family (Rp := localExt R₀ period ι) :=
  placementOfPorts (C.datum f conj) C.family codePl (C.letterPlacement pl) emptyWire

/-- The coordinates of a word of datum letters in the full alphabet and as index lists. -/
def fullWordEquiv (w : List (Fin (C.datum f conj).letters)) :
    SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord w) ≃ WordIdx (C.datum f conj).letterDim w :=
  (C.fullIdxEquiv f conj w).trans ((C.datum f conj).indexEquiv w)

/-- **The full alphabet realizes a word of datum letters as the word of their placements.** -/
theorem realize_listWord : ∀ w : List (Fin (C.datum f conj).letters),
    (C.fullBankLetters f conj codePl pl).realization.realize (listWord w) =
      (C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW w
  | [] => rfl
  | _ :: w => congrArg (SymPlGH.Decision.Spaces.Word.tensor _) (realize_listWord w)

/-- **The chart of a word of datum letters is the ordered product of the letter charts.** -/
theorem tupleChart_listWord : ∀ w : List (Fin (C.datum f conj).letters),
    HEq (((C.fullBankLetters f conj codePl pl).tupleChart (listWord w)).submatrix id (C.fullWordEquiv f conj w).symm)
      ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordCh w)
  | [] => HEq.rfl
  | a :: w => by
    have hE : (C.fullWordEquiv f conj (a :: w)).symm = (Equiv.refl _).prodCongr (C.fullWordEquiv f conj w).symm :=
      Equiv.ext fun _ => rfl
    rw [hE]
    change HEq ((orderedProductChart ((C.fullBankLetters f conj codePl pl).chart (some a))
      ((C.fullBankLetters f conj codePl pl).tupleChart (listWord w))).submatrix id
        ((Equiv.refl _).prodCongr (C.fullWordEquiv f conj w).symm)) _
    rw [← SlotPlacementData.orderedProductChart_submatrix_equiv, Equiv.coe_refl, Matrix.submatrix_id_id]
    exact orderedProductChart_heq rfl (congrArg len (C.realize_listWord R₀ ι period f conj
      codePl pl emptyWire w)) HEq.rfl (tupleChart_listWord w)

/-- Multiplying by a column-reindexed identity reindexes the columns. -/
theorem mul_submatrix_one {J K : Type} [Fintype J] [Fintype K] [DecidableEq K] {m : ℕ}
    (M : Matrix (Fin m → Fin q ⊕ Fin q) J ℂ) (e : J ≃ K) :
    M * (1 : Matrix K K ℂ).submatrix e id = M.submatrix id e.symm := by
  ext z i
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · intro j _ hj
    have : e j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **A coupon of the even datum at the charts of its words of letters** (Lemma 14.35): a coupon that is a bank member
at the charts of its words in the full alphabet is a bank member at the charts of the words of letters of the member
placement. -/
theorem couponMem_wordCh (k : Fin C.coupons) (hk : C.CouponMem R₀ ι period f conj codePl pl k) :
    ((C.datum f conj).coupon k).map L.complexEmbedding ∈ (localExt R₀ period ι).currentCodeMapBank
      (shores ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW ((C.datum f conj).couponIn k)))
      (shores ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW ((C.datum f conj).couponOut k)))
      (currents ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW ((C.datum f conj).couponIn k)))
      (currents ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW ((C.datum f conj).couponOut k)))
      ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordCh ((C.datum f conj).couponIn k))
      ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordCh ((C.datum f conj).couponOut k)) := by
  unfold CouponMem at hk
  rw [C.wC_listWord f conj, C.wC_listWord f conj, mul_submatrix_one, mul_submatrix_one] at hk
  have r := (localExt R₀ period ι).currentCodeMapBank_recastCuts hk rfl rfl rfl rfl rfl rfl
    ((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k)).symm
    ((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k)).symm
    (A' := ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponIn k))).submatrix id
      (C.fullWordEquiv f conj ((C.datum f conj).couponIn k)).symm)
    (B' := ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponOut k))).submatrix id
      (C.fullWordEquiv f conj ((C.datum f conj).couponOut k)).symm) rfl rfl
  have r2 := bank_congr_words (C.realize_listWord R₀ ι period f conj codePl pl emptyWire _)
    (C.realize_listWord R₀ ι period f conj codePl pl emptyWire _)
    (C.tupleChart_listWord R₀ ι period f conj codePl pl emptyWire _)
    (C.tupleChart_listWord R₀ ι period f conj codePl pl emptyWire _) r
  refine (congrArg (· ∈ _) ?_).mp r2
  ext y x
  change (((C.datum f conj).coupon k).map L.complexEmbedding)
      ((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k) (((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k)).symm y))
      ((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k) (((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k)).symm x)) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The cup of a datum letter at the charts of its words of letters** (Theorem 14.1): the genuine cup, placed with the
mate placement of the dual letter. -/
theorem cupMem_wordCh (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hd : ∀ i : Fin names.length, 0 < dimOf names[i]) (a : Fin (C.datum f conj).letters) :
    ((C.datum f conj).cup a).map L.complexEmbedding ∈ (localExt R₀ period ι).currentCodeMapBank
      (shores ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW []))
      (shores ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW [a, (C.datum f conj).dual a]))
      (currents ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW []))
      (currents ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW [a, (C.datum f conj).dual a]))
      ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordCh [])
      ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordCh [a, (C.datum f conj).dual a]) := by
  have : Nonempty (Fin (C.dim a)) := ⟨⟨0, hd _⟩⟩
  have h := PortPlacement.mem_cup_cast (C.letterPlacement pl a) (C.letterPlacement pl (dualAt a))
    (C.dim_dual a).symm (C.letterPlacement_dual pl a)
  refine Set.mem_of_eq_of_mem ?_ h
  ext ⟨x, y, u⟩ v
  exact hf _ (C.complexData.cup_mem a _ _)

/-- **The cap of a datum letter at the charts of its words of letters** (Theorem 14.1). -/
theorem capMem_wordCh (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hd : ∀ i : Fin names.length, 0 < dimOf names[i]) (a : Fin (C.datum f conj).letters) :
    ((C.datum f conj).cap a).map L.complexEmbedding ∈ (localExt R₀ period ι).currentCodeMapBank
      (shores ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW [(C.datum f conj).dual a, a]))
      (shores ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW []))
      (currents ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW [(C.datum f conj).dual a, a]))
      (currents ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordW []))
      ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordCh [(C.datum f conj).dual a, a])
      ((C.memberPl R₀ ι period f conj codePl pl emptyWire).wordCh []) := by
  have : Nonempty (Fin (C.dim (dualAt a))) := ⟨⟨0, hd _⟩⟩
  have h := PortPlacement.mem_cap_cast (C.letterPlacement pl (dualAt a)) (C.letterPlacement pl a)
    (C.dim_dual a) (C.letterPlacement_of_dual pl a)
  refine Set.mem_of_eq_of_mem ?_ h
  ext v ⟨x, y, u⟩
  exact hf _ (C.complexData.cap_mem a _ _)

/-- A coupon whose reading vanishes is zero. -/
theorem coupon_eq_zero_of_read (k : Fin C.coupons)
    (h0 : (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0) : (C.datum f conj).coupon k = 0 := by
  ext o i
  have h := congrFun (congrFun h0 (((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k)).symm o))
    (((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k)).symm i)
  change L.complexEmbedding ((C.datum f conj).coupon k
      ((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k)
        (((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k)).symm o))
      ((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k)
        (((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k)).symm i))) = 0 at h
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact (map_eq_zero_iff _ L.complexEmbedding.injective).mp h

/-- **The coupons, cups and caps of the even datum are zero or members of its member frame** Lemmas 13.28 and 14.35:
from the coupons zero or bank members at the charts of their words in the full alphabet (`memCoupon`), and the genuine
cups and caps. -/
theorem couponsZeroMem (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hd : ∀ i : Fin names.length, 0 < dimOf names[i])
    (hcoupon : ∀ k : Fin C.coupons, (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      C.CouponMem R₀ ι period f conj codePl pl k) :
    CouponsZeroMem (C.datum f conj) C.family C.sort (C.memberPl R₀ ι period f conj codePl pl emptyWire) C.resolution
      C.full (C.datumSlot f conj) (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
      (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj)) :=
  (C.memberPl R₀ ι period f conj codePl pl emptyWire).couponsZeroMem_of (D := C.datum f conj) (F := C.family)
    C.sort C.resolution C.full (C.datumSlot f conj) (slotPlace_typed (C.datum f conj) C.family C.sort (C.datum_slots f conj))
    (slotPlace_injective (C.datum f conj) C.family C.sort (C.datum_slots f conj))
    (fun k => (hcoupon k).imp (C.coupon_eq_zero_of_read f conj k)
      (C.couponMem_wordCh R₀ ι period f conj codePl pl emptyWire k))
    (C.cupMem_wordCh R₀ ι period f conj codePl pl emptyWire hf hd)
    (C.capMem_wordCh R₀ ι period f conj codePl pl emptyWire hf hd)

end EvenDatumCore

end SymPlGH.Record.Direct
