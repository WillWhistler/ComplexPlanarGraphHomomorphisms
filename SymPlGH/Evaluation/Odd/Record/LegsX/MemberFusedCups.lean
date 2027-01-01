module

public import SymPlGH.Evaluation.Odd.Record.LegsX.PairWire

/-!
# The cups and caps of the fused letters are bank members

Lemma 15.17 (the pairs `V^v V` fused into letters, with the nested cups and caps of their
words), Theorem 15.22.

The cup of a fused letter is the nested cup of its pair `b c = l(s, e) l(s, −e)`. Read on the flat word `b c b c` it
pairs the first coordinate with the last and the second with the third (`fusedCup_apply`). It is the genuine cup of
`c b` inside the genuine cup of `b c` (`pm_pairCup`), each the unit state on `l(s, 0)` followed by a coordinate
coproduct. The cap is the adjoint (`pm_pairCap`, `fusedCap_apply`). So the cups and caps of the fused letters are read
on the flat words by palette maps (`flatRead_cup`, `flatRead_cap`; `FlatRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open ExpansionTable (pairDeg pairDegV)

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed PhysicalFrame
  OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame SymPlGH.Evaluation.Odd.Record.LegsX
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (period : ℕ)
  [NeZero period] (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => PM Rl period hLo hRo (frameEmb D)

/-- The indicator of an equality of two numbers is symmetric. -/
theorem if_swap {q : ℕ} (a b : Fin q) : (if a = b then (1 : ℂ) else 0) = if b = a then 1 else 0 :=
  if_congr eq_comm rfl rfl

namespace LegsX

/-- The nested cup of a pair, on the word `b c b c`. -/
def pairCupMat (s : Bool) :
    Matrix (WordIdx dq [l period s (pairDeg period s), l period s (pairDegV period s), l period s (pairDeg period s),
      l period s (pairDegV period s)]) (WordIdx dq []) ℂ :=
  fun z _ => (if z.1 = z.2.2.2.1 then 1 else 0) * (if z.2.1 = z.2.2.1 then 1 else 0)

include pair in
/-- **The nested cup of a pair is a palette map**: the genuine cup of `c b` inside the genuine cup of `b c`. -/
theorem pm_pairCup (C : FramedCyclicPresentation D period) (s : Bool) :
    PMc [] [l period s (pairDeg period s), l period s (pairDegV period s), l period s (pairDeg period s), l period s
        (pairDegV period s)]
      (pairCupMat (qP := qP) period s) := by
  have hout := pm_congr D period (u' := []) (v' := [l period s (pairDeg period s), l period s (pairDegV period s)]) rfl
    (by rw [ExpansionTable.neg_pairDeg]) (pm_genCup D period pair C s (pairDeg period s))
    (genCup period (l period s (pairDeg period s)) (l period s (pairDegV period s)))
    (heq_genCup period rfl (by rw [ExpansionTable.neg_pairDeg]))
  have hin := pm_congr D period (u' := []) (v' := [l period s (pairDegV period s), l period s (pairDeg period s)]) rfl
    (by rw [ExpansionTable.neg_pairDegV]) (pm_genCup D period pair C s (pairDegV period s))
    (genCup period (l period s (pairDegV period s)) (l period s (pairDeg period s)))
    (heq_genCup period rfl (by rw [ExpansionTable.neg_pairDegV]))
  have hT := hout.comp ((pm_one D period [l period s (pairDeg period s)]).append
    (hin.append (pm_one D period [l period s (pairDegV period s)])))
  refine hT.of_eq ?_
  ext ⟨z₁, z₂, z₃, z₄, ⟨⟩⟩ ⟨⟩
  rw [Matrix.mul_apply]
  change ∑ j : Fin qP × Fin qP × Unit, (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (z₁, ()) (j.1, ()) *
      (genCup period (l period s (pairDegV period s)) (l period s (pairDeg period s)) (z₂, z₃, ()) () *
        (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (z₄, ()) (j.2.1, ())) *
      genCup period (l period s (pairDeg period s)) (l period s (pairDegV period s)) j () =
        pairCupMat period s (z₁, z₂, z₃, z₄, ()) ()
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply, Prod.mk.injEq, and_true, genCup,
    pairCupMat]
  rw [Finset.sum_eq_single z₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single z₄ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  by_cases h1 : z₁ = z₄ <;> by_cases h2 : z₂ = z₃ <;> simp [h1, h2]

/-- The nested cap of a pair, on the word `b c b c`. -/
def pairCapMat (s : Bool) :
    Matrix (WordIdx dq []) (WordIdx dq [l period s (pairDeg period s), l period s (pairDegV period s), l period s
        (pairDeg period s),
      l period s (pairDegV period s)]) ℂ :=
  fun _ z => (if z.1 = z.2.2.2.1 then 1 else 0) * (if z.2.1 = z.2.2.1 then 1 else 0)

include pair in
/-- **The nested cap of a pair is a palette map**: the adjoint of the nested cup. -/
theorem pm_pairCap (C : FramedCyclicPresentation D period) (s : Bool) :
    PMc [l period s (pairDeg period s), l period s (pairDegV period s), l period s (pairDeg period s), l period s
        (pairDegV period s)] []
      (pairCapMat (qP := qP) period s) := by
  refine (pm_pairCup D period pair C s).adjoint.of_eq ?_
  ext ⟨⟩ ⟨z₁, z₂, z₃, z₄, ⟨⟩⟩
  simp only [Matrix.conjTranspose_apply, pairCupMat, pairCapMat]
  split_ifs <;> simp

variable {D period pair}
variable {σS : Type} [Fintype σS] [DecidableEq σS] {slotsS : σS → ℕ} {kS : ℕ}
  {FrS : SymPlGH.Evaluation.Frames.ResolvedFrame (SymPlGH.Evaluation.Frames.SlotPerm slotsS) kS}
  {LtS : SymPlGH.Evaluation.Frames.ResolvedLetters FrS (2 * period) (fun _ => qP)} {lsS : Fin (2 * period) → σS}
  {lrdS : (a : Fin (2 * period)) → Fin (slotsS (lsS a)) → Matrix (Fin kS × Fin qP) (Fin kS × Fin qP) ℂ}
  (XS : ResolvedChargedData D period FrS LtS lsS lrdS) (hXS : XS.SupportRecord pair) (srt : Fin 2 → XS.base.sorts)
  (rs : (k : Fin 2) → ReaderSystem XS.base.slots (srt k))
  (reader : ∀ k, Fin (rs k).n →
    Matrix (Fin XS.base.rdim × WordIdx XS.base.letterDim (XS.pairOf k))
      (Fin XS.base.rdim × WordIdx XS.base.letterDim (XS.pairOf k)) XS.L.K)

/-- **The cup of a fused letter** pairs the first coordinate of the pair with the last and the second with the
third. -/
theorem fusedCup_apply (k : Fin 2)
    (x y : Fin (((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)).letterDim k)) :
    XS.L.complexEmbedding (((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)).cup k (x,
      (y, ())) ()) =
      pairCupMat (qP := qP) period (decide (k = 1))
        ((((XS.pairGroupingSys srt rs reader).fuseData.coord k x).1, ((XS.pairGroupingSys srt rs
          reader).fuseData.coord k x).2.1,
          ((XS.pairGroupingSys srt rs reader).fuseData.coord k y).1, ((XS.pairGroupingSys srt rs
            reader).fuseData.coord k y).2.1,
          ()) : WordIdx dq [l period (decide (k = 1)) (pairDeg period (decide (k = 1))), l period (decide (k =
              1)) (pairDegV period (decide (k = 1))),
            l period (decide (k = 1)) (pairDeg period (decide (k = 1))), l period (decide (k = 1)) (pairDegV period
                (decide (k = 1)))]) () := by
  show XS.L.complexEmbedding
    (XS.base.cup _ (((XS.pairGroupingSys srt rs reader).fuseData.coord k x).1,
        (((XS.pairGroupingSys srt rs reader).fuseData.coord k y).2.1, ())) () *
      (XS.base.cup _ (((XS.pairGroupingSys srt rs reader).fuseData.coord k x).2.1,
        (((XS.pairGroupingSys srt rs reader).fuseData.coord k y).1, ())) () * 1)) = _
  rw [map_mul, map_mul, map_one, mul_one]
  exact congrArg₂ (· * ·) ((base_cup_apply XS _ _ _).trans (if_swap _ _))
    ((base_cup_apply XS _ _ _).trans (if_swap _ _))

local notation "Dd" => RecordDatum.bendDatum (ResolvedChargedData.fusedSys XS srt rs reader)
  (ResolvedChargedData.fused_dual_dualSys XS srt rs reader)
local notation "Fu" => RecordDatum.Grouping.fuseData (ResolvedChargedData.pairGroupingSys XS srt rs reader)
local notation "emb" => XS.L.complexEmbedding

/-- **A coupon of the fused datum read on the flat words by a palette map**: a palette map on the flat words of its
two words whose entries at the coordinates of the fused letters are those of the coupon. -/
def FlatRead (kk : Fin (Dd).signature.coupons) : Prop :=
  ∃ M : Matrix (WordIdx dq (RecordDatum.flatWords XS.pairOf ((Dd).signature.output kk)))
      (WordIdx dq (RecordDatum.flatWords XS.pairOf ((Dd).signature.input kk))) ℂ,
    PMc (RecordDatum.flatWords XS.pairOf ((Dd).signature.input kk))
      (RecordDatum.flatWords XS.pairOf ((Dd).signature.output kk)) M ∧
    ∀ z z', M (flatOf (Dd) XS.pairOf (Fu).coord _ z) (flatOf (Dd) XS.pairOf (Fu).coord _ z') =
      emb ((Dd).signatureMat kk z z')

theorem cup_flat (k : Fin 2) (O : List (Fin 2)) (hO : O = [k, k])
    (z : WordIdx (Dd).letterDim O) :
    pairCupMat (qP := qP) period (decide (k = 1))
        (cast (congrArg (WordIdx dq) (congrArg (RecordDatum.flatWords XS.pairOf) hO))
          (flatOf (Dd) XS.pairOf (Fu).coord O z)) () =
      emb ((Dd).cup k (cast (congrArg (WordIdx (Dd).letterDim) hO) z) ()) := by
  subst hO
  obtain ⟨x, y, ⟨⟩⟩ := z
  exact (fusedCup_apply XS srt rs reader k x y).symm

set_option maxHeartbeats 400000 in
include pair in
include hXS in
/-- **The cups of the fused letters are read on the flat words by palette maps.** -/
theorem flatRead_cup (C : FramedCyclicPresentation D period) (kk : Fin (Dd).signature.coupons)
    (h1 : ¬ kk.val < (Dd).coupons) (h2 : kk.val < (Dd).coupons + (Dd).letters) : FlatRead XS srt rs reader kk := by
  have hlet : (Dd).letters = 2 := rfl
  let k : Fin 2 := ⟨kk.val - (Dd).coupons, by omega⟩
  have hout : (Dd).signature.output kk = [k, k] := RecordDatum.signature_cup_output kk h1 h2
  have hin : (Dd).signature.input kk = [] := RecordDatum.signature_cup_input kk h1 h2
  have hfo : RecordDatum.flatWords XS.pairOf ((Dd).signature.output kk) =
      [l period (decide (k = 1)) (pairDeg period (decide (k = 1))), l period (decide (k = 1)) (pairDegV period (decide
          (k = 1))),
        l period (decide (k = 1)) (pairDeg period (decide (k = 1))), l period (decide (k = 1)) (pairDegV period (decide
            (k = 1)))] := by
    rw [hout]; rfl
  have hfi : RecordDatum.flatWords XS.pairOf ((Dd).signature.input kk) = [] := by
    rw [hin]; rfl
  refine ⟨Matrix.of fun y x => pairCupMat (qP := qP) period (decide (k = 1)) (cast (congrArg (WordIdx dq) hfo) y)
    (cast (congrArg (WordIdx dq) hfi) x),
    pm_congr D period hfi.symm hfo.symm (pm_pairCup D period pair C (decide (k = 1))) _
      (heq_wordMat hfi.symm hfo.symm fun y x => rfl), fun z z' => ?_⟩
  exact (cup_flat XS srt rs reader k _ hout z).trans
    (congrArg emb (RecordDatum.signatureMat_cup_apply (R := Dd) kk h1 h2 z z')).symm

/-- **The cap of a fused letter** pairs the first coordinate of the pair with the last and the second with the
third. -/
theorem fusedCap_apply (k : Fin 2)
    (x y : Fin (((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)).letterDim k)) :
    XS.L.complexEmbedding (((XS.fusedSys srt rs reader).bendDatum (XS.fused_dual_dualSys srt rs reader)).cap k () (y,
      (x, ()))) =
      pairCapMat (qP := qP) period (decide (k = 1)) ()
        ((((XS.pairGroupingSys srt rs reader).fuseData.coord k y).1, ((XS.pairGroupingSys srt rs
          reader).fuseData.coord k y).2.1,
          ((XS.pairGroupingSys srt rs reader).fuseData.coord k x).1, ((XS.pairGroupingSys srt rs
            reader).fuseData.coord k x).2.1,
          ()) : WordIdx dq [l period (decide (k = 1)) (pairDeg period (decide (k = 1))), l period (decide (k =
              1)) (pairDegV period (decide (k = 1))),
            l period (decide (k = 1)) (pairDeg period (decide (k = 1))), l period (decide (k = 1)) (pairDegV period
                (decide (k = 1)))]) := by
  show XS.L.complexEmbedding
    (((1 : Matrix Unit Unit XS.L.K) () () * XS.base.cap _ () (((XS.pairGroupingSys srt rs reader).fuseData.coord k y).1,
        (((XS.pairGroupingSys srt rs reader).fuseData.coord k x).2.1, ()))) *
      XS.base.cap _ () (((XS.pairGroupingSys srt rs reader).fuseData.coord k y).2.1,
        (((XS.pairGroupingSys srt rs reader).fuseData.coord k x).1, ()))) = _
  rw [Matrix.one_apply_eq, one_mul, map_mul]
  exact congrArg₂ (· * ·) (base_cap_apply XS _ _ _) (base_cap_apply XS _ _ _)

theorem cap_flat (k : Fin 2) (O : List (Fin 2)) (hO : O = [k, k])
    (z : WordIdx (Dd).letterDim O) :
    pairCapMat (qP := qP) period (decide (k = 1)) ()
        (cast (congrArg (WordIdx dq) (congrArg (RecordDatum.flatWords XS.pairOf) hO))
          (flatOf (Dd) XS.pairOf (Fu).coord O z)) =
      emb ((Dd).cap k () (cast (congrArg (WordIdx (Dd).letterDim) hO) z)) := by
  subst hO
  obtain ⟨y, x, ⟨⟩⟩ := z
  exact (fusedCap_apply XS srt rs reader k x y).symm

set_option maxHeartbeats 400000 in
include pair in
include hXS in
/-- **The caps of the fused letters are read on the flat words by palette maps.** -/
theorem flatRead_cap (C : FramedCyclicPresentation D period) (kk : Fin (Dd).signature.coupons)
    (h1 : ¬ kk.val < (Dd).coupons) (h2 : ¬ kk.val < (Dd).coupons + (Dd).letters) : FlatRead XS srt rs reader kk := by
  have hlet : (Dd).letters = 2 := rfl
  have hk := kk.2
  change kk.val < (Dd).coupons + (Dd).letters + (Dd).letters at hk
  let k : Fin 2 := ⟨kk.val - (Dd).coupons - (Dd).letters, by omega⟩
  have hin : (Dd).signature.input kk = [k, k] := RecordDatum.signature_cap_input kk h1 h2
  have hout : (Dd).signature.output kk = [] := RecordDatum.signature_cap_output kk h1 h2
  have hfi : RecordDatum.flatWords XS.pairOf ((Dd).signature.input kk) =
      [l period (decide (k = 1)) (pairDeg period (decide (k = 1))), l period (decide (k = 1)) (pairDegV period (decide
          (k = 1))),
        l period (decide (k = 1)) (pairDeg period (decide (k = 1))), l period (decide (k = 1)) (pairDegV period (decide
            (k = 1)))] := by
    rw [hin]; rfl
  have hfo : RecordDatum.flatWords XS.pairOf ((Dd).signature.output kk) = [] := by
    rw [hout]; rfl
  refine ⟨Matrix.of fun y x => pairCapMat (qP := qP) period (decide (k = 1)) (cast (congrArg (WordIdx dq) hfo) y)
    (cast (congrArg (WordIdx dq) hfi) x),
    pm_congr D period hfi.symm hfo.symm (pm_pairCap D period pair C (decide (k = 1))) _
      (heq_wordMat hfi.symm hfo.symm fun y x => rfl), fun z z' => ?_⟩
  refine Eq.trans ?_ (congrArg emb (RecordDatum.signatureMat_cap_apply (R := Dd) kk h1 h2 z z')).symm
  exact cap_flat XS srt rs reader k _ hin z'

end LegsX

end SymPlGH.Evaluation.Odd.Record
