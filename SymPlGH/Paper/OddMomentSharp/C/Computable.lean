module

public import SymPlGH.Paper.OddMomentSharp.C.PairShape

/-!
# Computability of the bounds of the pair theorem at the dimensions

The index bound `pairBndDimsAt A x` and the size bound `pairNormDimsAt A x` are computable in the bound `A` of the
stable index and the integers `x` (`pairBndDimsAt_computable`, `pairNormDimsAt_computable`); so are the bounds of
`PairShapeDataC` at every computable bound `idx` of the stable index (`pairBndAtIdx_computable`,
`pairNormAtIdx_computable`), the library's bound `libIdx` among them (`libIdx_computable`), and the closed forms
`pairBndDims`, `pairNormDims`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentSharp

open SymPlGH.Decision.Bounded SymPlGH.Decision.Compile.Bal SymPlGH.Algorithm
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)

section Comp

variable {α : Type} [Primcodable α] {fn fa fz fk fd fc fA : α → ℕ}
  (hn : Primrec fn) (ha : Primrec fa) (hz : Primrec fz) (hk : Primrec fk) (hd : Primrec fd) (hc : Primrec fc)
  (hA : Primrec fA)

private theorem hpow : Primrec₂ (fun a b : ℕ => a ^ b) := primrec₂_natPow

include hn hz in
theorem dDl_primrec : Primrec fun x => dDl (fn x) (fz x) :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp hn (Primrec.nat_mul.comp hn hn)) (Primrec.nat_mul.comp hz hz)

include hn ha hz hk in
theorem dRm_primrec : Primrec fun x => dRm (fn x) (fa x) (fz x) (fk x) :=
  Primrec.nat_mul.comp (Primrec.nat_max.comp hk (Primrec.nat_mul.comp hn hz))
    (Primrec.nat_mul.comp (hpow.comp ha hn) hk)

include hn ha hz hk in
theorem dDm_primrec : Primrec fun x => dDm (fn x) (fa x) (fz x) (fk x) :=
  Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hk (dDl_primrec hn hz))
    (dRm_primrec hn ha hz hk))

include hn ha hz hk in
theorem dNb_primrec : Primrec fun x => dNb (fn x) (fa x) (fz x) (fk x) := by
  have h := dRm_primrec hn ha hz hk
  exact hpow.comp (Primrec.nat_mul.comp h h) (Primrec.const 2)

include hn in
theorem pNl_primrec : Primrec fun x => pNl (fn x) :=
  Primrec.nat_add.comp (Primrec.const 2) (hpow.comp (Primrec.const 2) (Primrec.succ.comp hn))

include hn ha hz hk in
theorem dRQ_primrec : Primrec fun x => dRQ (fn x) (fa x) (fz x) (fk x) := by
  have h := pNl_primrec hn
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h h) (dNb_primrec hn ha hz hk)

include hn hz hk in
theorem dP0_primrec : Primrec fun x => dP0 (fn x) (fz x) (fk x) :=
  Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_mul.comp (dDl_primrec hn hz) hk)

include hn in
theorem cmpLen_primrec : Primrec fun x => cmpLen (fn x) := Primrec.nat_add.comp hn (Primrec.const 2)

include hn hd in
theorem sharpSeq_dGl_primrec : Primrec₂ fun x j => sharpSeq (dGl (fn x) (fd x)) j := by
  have hE := cmpLen_primrec hn
  have hG : Primrec₂ fun x m => 2 * (dGl (fn x) (fd x) m + m) := by
    unfold dGl
    exact (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp
          (Primrec.nat_add.comp Primrec.snd (hE.comp Primrec.fst)) (Primrec.const 1)))
        (Primrec.nat_mul.comp (hE.comp Primrec.fst) (hd.comp Primrec.fst)))
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)) Primrec.snd)).to₂
  have h : Primrec₂ fun x j => (fun m => 2 * (dGl (fn x) (fd x) m + m))^[j] 6 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 6) (hG.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun x j => (mseq_eq_iterate _ 6 j).symm

include hn hd hA in
theorem dM_primrec : Primrec fun x => dM (fn x) (fd x) (fA x) :=
  (sharpSeq_dGl_primrec hn hd).comp Primrec.id hA

include hn hd hA in
theorem dLw_primrec : Primrec fun x => dLw (fn x) (fd x) (fA x) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (dM_primrec hn hd hA) (cmpLen_primrec hn)) hd)
    (Primrec.const 4)

include hn hz hk hd hA in
theorem dNs_primrec : Primrec fun x => dNs (fn x) (fz x) (fk x) (fd x) (fA x) := by
  have hM := dM_primrec hn hd hA
  exact Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp hk hk)) (Primrec.nat_mul.comp
      (hpow.comp (Primrec.const 2) (Primrec.succ.comp hM)) (hpow.comp (dP0_primrec hn hz hk) hM)))

include hn ha hz hk hd hc hA in
theorem dSlots_primrec : Primrec fun x => dSlots (fn x) (fa x) (fz x) (fk x) (fd x) (fc x) (fA x) := by
  have hNl := pNl_primrec hn
  have hNb := dNb_primrec hn ha hz hk
  have hbb := blockBound_primrec.comp hn
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hc (Primrec.const 4)) (Primrec.nat_mul.comp (Primrec.const 2) hNl))
    (Primrec.nat_mul.comp (Primrec.succ.comp hNl) (Primrec.nat_mul.comp (Primrec.succ.comp hNl) hNb)))
    (Primrec.nat_mul.comp hNl (Primrec.nat_mul.comp hNl hbb))) (dNs_primrec hn hz hk hd hA))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.succ.comp hNl) hk))

include hn ha hz hk hd hc hA in
theorem dB0_primrec : Primrec fun x => dB0 (fn x) (fa x) (fz x) (fk x) (fd x) (fc x) (fA x) := by
  have hDm := dDm_primrec hn ha hz hk
  have hLw := dLw_primrec hn hd hA
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (hpow.comp hDm hLw) (dSlots_primrec hn ha hz hk hd hc hA)) (Primrec.nat_mul.comp (Primrec.const 2) hLw))
      (Primrec.const 4)) (pNl_primrec hn)) (Primrec.const 2)) hk) (blockBound_primrec.comp hn)) hDm

include hn ha hz hk hd hc hA in
theorem dBf_primrec : Primrec fun x => dBf (fn x) (fa x) (fz x) (fk x) (fd x) (fc x) (fA x) := by
  have h := dB0_primrec hn ha hz hk hd hc hA
  exact Primrec.nat_add.comp h (qBound_primrec.comp (Primrec.const 2) (hLeaves_primrec.comp h))

end Comp

/-- **The index bound at a bound of the stable index is computable.** -/
theorem pairBndDimsAt_primrec : Primrec₂ pairBndDimsAt := by
  have hx : Primrec fun y : ℕ × DimsInts => y.2 := Primrec.snd
  have p1 := Primrec.fst.comp hx
  have p2 := Primrec.fst.comp (Primrec.snd.comp hx)
  have p3 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have p4 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hx)))
  have p5 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hx))))
  have p6 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp hx)))))
  exact (dBf_primrec p1 p2 p3 p4 p5 p6 Primrec.fst).to₂

theorem pairBndDimsAt_computable : Computable₂ pairBndDimsAt := pairBndDimsAt_primrec.to_comp

/-- **The size bound at a bound of the stable index is computable.** -/
theorem pairNormDimsAt_computable : Computable₂ pairNormDimsAt := by
  have hx : Computable fun y : ℕ × DimsInts => y.2 := Computable.snd
  have pl : Computable fun y : ℕ × DimsInts => y.2.2.2.2.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp hx))))))
  have pe : Computable fun y : ℕ × DimsInts => y.2.2.2.2.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp hx))))))
  have h := shapeNorm_computable.comp (pairBndDimsAt_computable.comp Computable.fst Computable.snd |>.pair
    (pl.pair pe))
  exact (h.of_eq fun y => rfl).to₂

theorem squareDims_primrec : Primrec squareDims := by
  have p1 : Primrec fun x : PairInts => x.1 := Primrec.fst
  have p2 : Primrec fun x : PairInts => x.2.1 := Primrec.fst.comp Primrec.snd
  have rest : Primrec fun x : PairInts => x.2.2 := Primrec.snd.comp Primrec.snd
  exact (p1.pair ((Primrec.nat_max.comp (Primrec.const 1) p2).pair
    ((Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_mul.comp p2 p2)).pair rest))).of_eq fun x => rfl

theorem skel_primrec : Primrec PairInts.skel := by
  unfold PairInts.skel
  exact Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
    ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))

/-- **The bounds of `PairShapeDataC` at a computable bound of the stable index are computable.** -/
theorem pairNormAtIdx_computable {idx : SkelInts → ℕ} (hidx : Computable idx) :
    Computable (pairNormAtIdx idx) :=
  (pairNormDimsAt_computable.comp (hidx.comp skel_primrec.to_comp) squareDims_primrec.to_comp).of_eq
    fun _ => rfl

theorem pairBndAtIdx_computable {idx : SkelInts → ℕ} (hidx : Computable idx) :
    Computable (pairBndAtIdx idx) := by
  have hemb : Primrec fun y : SkelInts => ((y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2, 0, 0) : PairInts) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
        ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
          ((Primrec.const 0).pair (Primrec.const 0))))))
  exact (pairBndDimsAt_computable.comp hidx (squareDims_primrec.comp hemb).to_comp).of_eq fun y => rfl

/-- The integers `(n, p, k, d_G, cnt)` as a code type. -/
abbrev SkelT : SymPlGH.Algorithm.Language.Ty := .prod .nat (.prod .nat (.prod .nat (.prod .nat .nat)))

/-- **The library's bound of the stable index is computable.** -/
theorem libIdx_computable : Computable libIdx := by
  have p1 : Primrec fun y : SkelInts => y.1 := Primrec.fst
  have pa : Primrec fun y : SkelInts => max 1 y.2.1 :=
    Primrec.nat_max.comp (Primrec.const 1) (Primrec.fst.comp Primrec.snd)
  have pz : Primrec fun y : SkelInts => max 1 (y.2.1 * y.2.1) :=
    Primrec.nat_max.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  have pk : Primrec fun y : SkelInts => y.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pd : Primrec fun y : SkelInts => y.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrq := dRQ_primrec p1 pa pz pk
  have hp0 := dP0_primrec p1 pz pk
  have hK : Computable fun y : SkelT.denote =>
      dVars y.1 (max 1 (y.2.1 * y.2.1)) y.2.2.1 :=
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mul.comp pk pk)) hp0) hp0).to_comp
  have hB : Computable₂ fun (y : SkelT.denote) (j : ℕ) =>
      sharpSeq (dGl y.1 y.2.2.2.1) (dRQ y.1 (max 1 y.2.1) (max 1 (y.2.1 * y.2.1)) y.2.2.1 + (j + 1)) :=
    ((sharpSeq_dGl_primrec p1 pd).comp Primrec.fst (Primrec.nat_add.comp (hrq.comp Primrec.fst)
      (Primrec.succ.comp Primrec.snd))).to_comp
  have hT := SymPlGH.Decision.Bounds.treeHeight_computable (σ := SkelT) _ _ hK hB
  exact (Primrec.nat_add.to_comp.comp hrq.to_comp hT).of_eq fun y => rfl

theorem pairNormAtIdx_libIdx_computable : Computable (pairNormAtIdx libIdx) :=
  pairNormAtIdx_computable libIdx_computable

theorem pairBndAtIdx_libIdx_computable : Computable (pairBndAtIdx libIdx) :=
  pairBndAtIdx_computable libIdx_computable

/-- The library's bound of the stable index at the dimensions is computable. -/
theorem pairIdxDims_computable : Computable pairIdxDims := by
  have p1 : Primrec fun x : DimsInts => x.1 := Primrec.fst
  have pa : Primrec fun x : DimsInts => x.2.1 := Primrec.fst.comp Primrec.snd
  have pz : Primrec fun x : DimsInts => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pk : Primrec fun x : DimsInts => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have pd : Primrec fun x : DimsInts => x.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hred : Primrec fun x : DimsInts => ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1) : SkelInts) :=
    p1.pair (pa.pair (pz.pair (pk.pair pd)))
  have hrq := dRQ_primrec (Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ × ℕ) |>.comp Primrec.id)
    (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hp0 := dP0_primrec (Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ × ℕ) |>.comp Primrec.id)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hK : Computable fun y : SkelT.denote => dVars y.1 y.2.2.1 y.2.2.2.1 :=
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))) hp0) hp0).to_comp
  have hB : Computable₂ fun (y : SkelT.denote) (j : ℕ) =>
      sharpSeq (dGl y.1 y.2.2.2.2) (dRQ y.1 y.2.1 y.2.2.1 y.2.2.2.1 + (j + 1)) :=
    ((sharpSeq_dGl_primrec Primrec.fst (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp
      Primrec.fst (Primrec.nat_add.comp (hrq.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))).to_comp
  have hT := SymPlGH.Decision.Bounds.treeHeight_computable (σ := SkelT) _ _ hK hB
  exact ((Primrec.nat_add.to_comp.comp hrq.to_comp hT).comp hred.to_comp).of_eq fun x => rfl

theorem pairBndDims_computable : Computable pairBndDims :=
  (pairBndDimsAt_computable.comp pairIdxDims_computable Computable.id).of_eq fun _ => rfl

theorem pairNormDims_computable : Computable pairNormDims :=
  (pairNormDimsAt_computable.comp pairIdxDims_computable Computable.id).of_eq fun _ => rfl

end SymPlGH.Paper.OddMomentSharp
