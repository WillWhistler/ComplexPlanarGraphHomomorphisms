module

public import SymPlGH.Evaluation.Frames.FrameWordPassage
public import SymPlGH.Even.Direct.Even.EvenRouteAdjoints
public import SymPlGH.Even.Direct.Compile.CompileCupNatural

/-!
# The coupons of the table are natural in the even record datum of the route

See Lemma 14.24 (natural gates; the codes pass every letter) and Lemmas 14.20 and 14.23 (the old
coupons are natural for the passages of every code), with Lemma 13.19 (`I ⊗ f` is a bimodule map exactly when
`c_V (I ⊗ f) = (f ⊗ I) c_Y`).

A coupon of the table whose matrix, read in `ℂ`, intertwines the passages of every code through its two
words (`CodeNatural`) intertwines the passages of the frame (slot by slot, `wordIntertwines_frame`) and the
compressed passages of the reference (`wordIntertwines_compPass`), which are the passages of the datum;
read in the record field it passes the reference, so its coupon in the signature is natural
(`naturalCoupon_tableCoupon`). Hence a list-`1` table whose expressions are built from such coupons gives
an expansion with forced lists (`forcedLists_routeExpansion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- The matrix of a coupon of the table in complex coordinates. -/
def couponMatrixC (k : Fin C.coupons) :
    Matrix (WordIdx C.dim ((C.couponWords k).2.map C.lo)) (WordIdx C.dim ((C.couponWords k).1.map C.lo)) ℂ :=
  fun o i => e (C.couponTable k (idxList C.dim _ o) (idxList C.dim _ i))

/-- **A coupon of the table natural for every code** (Lemmas 14.23 and 14.24): its matrix intertwines the
passages of every code through its two words. -/
def CodeNatural (k : Fin C.coupons) : Prop :=
  ∀ s, WordIntertwines (wordC (fun a => (C.letterCarrier a).pass s) ((C.couponWords k).1.map C.lo))
    (wordC (fun a => (C.letterCarrier a).pass s) ((C.couponWords k).2.map C.lo)) (C.couponMatrixC k)

/-- The passage of the complex data is the composed passage of the letter carriers. -/
theorem complexData_passage : C.complexData.passage = fun a => C.family.compPass (C.letterCarrier a) C.sort C.resolution.ι :=
  funext fun a => ofOld_passage (2 * names.length) C.dim C.letterCarrier dualAt C.sort C.resolution.ι a

/-- The coupon intertwines the passages of the complex datum. -/
theorem wordIntertwines_complex (k : Fin C.coupons) (h : C.CodeNatural k) :
    WordIntertwines (wordC C.complexData.passage ((C.couponWords k).1.map C.lo))
      (wordC C.complexData.passage ((C.couponWords k).2.map C.lo)) (C.couponMatrixC k) := by
  rw [complexData_passage]
  exact wordIntertwines_compPass C.family C.letterCarrier C.sort C.resolution.ι C.resolution.iso
    (fun a => C.resolution.comm (C.letterCarrier a)) _
    (wordIntertwines_frame C.family C.letterCarrier C.sort _ h)

/-- **A coupon of the table natural for every code passes the reference of the datum** (Lemma 13.19). -/
theorem passesReference_tableCoupon (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (k : Fin C.coupons) (h : C.CodeNatural k) :
    PassesReference (R := C.datum f conj) ((C.couponWords k).1.map C.lo) ((C.couponWords k).2.map C.lo)
      ((C.datum f conj).coupon k) := by
  intro p q
  have hc := congrFun (congrFun (C.wordIntertwines_complex k h q.2 p.1) q.1) p.2
  apply L.complexEmbedding.injective
  simp only [map_sum, map_mul]
  have ew : ∀ w (a : WordIdx C.dim w × Fin C.rank) (b : Fin C.rank × WordIdx C.dim w),
      L.complexEmbedding (wordC (C.datum f conj).passage w a b) = wordC C.complexData.passage w a b :=
    fun w a b => ComplexRecordData.emb_wordC C.complexData L f conj hf w a b
  have ec : ∀ o i, L.complexEmbedding ((C.datum f conj).coupon k o i) = C.couponMatrixC k o i :=
    fun o i => hf _ (C.complexData.coupon_mem k o i)
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (hc.trans (Finset.sum_congr rfl fun y _ => ?_))
  · exact congrArg₂ (· * ·) (ew _ _ _) (ec _ _)
  · exact (congrArg₂ (· * ·) (ec _ _) (ew _ _ _)).symm

/-- **The coupon of the signature of a coupon of the table natural for every code is natural**
(Lemma 14.34). -/
theorem naturalCoupon_tableCoupon (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (laws : (C.datum f conj).Laws) (k : Fin C.coupons) (h : C.CodeNatural k) :
    (C.datum f conj).NaturalCoupon laws (C.tableCoupon f conj k) := by
  apply naturalCoupon_of_passes
  have h1 : (C.tableCoupon f conj k).val < (C.datum f conj).coupons := k.2
  simp only [RecordDatum.signatureMat, h1, ↓reduceDIte]
  refine passesReference_cast (C.tableCoupon_input k) rfl _ _ ?_
  refine passesReference_cast rfl (C.tableCoupon_output k) _ _ ?_
  exact C.passesReference_tableCoupon hf k h

end EvenDatumCore

end SymPlGH.Record.Direct
