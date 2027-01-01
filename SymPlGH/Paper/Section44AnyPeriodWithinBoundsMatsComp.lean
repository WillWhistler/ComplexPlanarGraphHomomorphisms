module

public import SymPlGH.Paper.Section44WithinBoundsMatsComp
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1
public import SymPlGH.Decision.Even.Bound.InputBound

/-!
# The bounds on the matrices of rule (VB1) at candidate data of any period are computable

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OddCol
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Loops.Cut SymPlGH.Paper.OddMomentSharp
open SymPlGH.Decision.Bounded SymPlGH.Decision.Bounds

/-! ### The integers of the skeleton -/

/-! ### The stable indices -/

/-! ### The skeleton bound over the stable indices -/

theorem oddIntsAt_pow_computable : Computable fun p : (ℕ × ℕ) × SheetCode => 2 ^ (p.1.2 + 1) :=
  SymPlGH.Shared.primrec₂_natPow.to_comp.comp (Computable.const 2)
    (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.fst))

theorem oddIntsAt_leaf_computable : Computable fun p : (ℕ × ℕ) × SheetCode => 3 * 2 ^ (p.1.2 + 1) :=
  Primrec.nat_mul.to_comp.comp (Computable.const 3) oddIntsAt_pow_computable

theorem oddIntsAt_rows_computable : Computable fun p : (ℕ × ℕ) × SheetCode => p.2.rows :=
  Computable.comp (f := fun c : SheetCode => c.rows) (g := fun p : (ℕ × ℕ) × SheetCode => p.2) rows_computable
    Computable.snd

theorem oddIntsAt_n_computable : Computable fun p : (ℕ × ℕ) × SheetCode => p.1.1 :=
  Computable.comp (f := fun p : ℕ × ℕ => p.1) (g := fun p : (ℕ × ℕ) × SheetCode => p.1) Computable.fst
    Computable.fst

theorem oddIntsAt_args_computable : Computable fun p : (ℕ × ℕ) × SheetCode =>
    ((p.2.rows, 2 ^ (p.1.2 + 1), 3 * 2 ^ (p.1.2 + 1)) : ℕ × ℕ × ℕ) :=
  oddIntsAt_rows_computable.pair (oddIntsAt_pow_computable.pair oddIntsAt_leaf_computable)

theorem oddIntsAt_cnt_computable : Computable fun p : (ℕ × ℕ) × SheetCode =>
    oddCntNP paperLengthsP p.2.rows (2 ^ (p.1.2 + 1)) (3 * 2 ^ (p.1.2 + 1)) :=
  ((oddCntNP_computable paperLengthsP_valid paperLengthsP_memValid).comp oddIntsAt_args_computable).of_eq
    fun _ => rfl

theorem oddIntsAt_lit_computable : Computable fun p : (ℕ × ℕ) × SheetCode =>
    oddLitN p.2.rows (2 ^ (p.1.2 + 1)) (3 * 2 ^ (p.1.2 + 1)) :=
  (oddLitN_computable.comp oddIntsAt_args_computable).of_eq fun _ => rfl

theorem oddIntsAt_extraArgs_computable : Computable fun p : (ℕ × ℕ) × SheetCode =>
    ((p.2.rows, 2 ^ (p.1.2 + 1), 3 * 2 ^ (p.1.2 + 1),
      oddCntNP paperLengthsP p.2.rows (2 ^ (p.1.2 + 1)) (3 * 2 ^ (p.1.2 + 1))) : ℕ × ℕ × ℕ × ℕ) :=
  oddIntsAt_rows_computable.pair (oddIntsAt_pow_computable.pair (oddIntsAt_leaf_computable.pair
    oddIntsAt_cnt_computable))

theorem oddIntsAt_extra_computable : Computable fun p : (ℕ × ℕ) × SheetCode =>
    oddExtraNP paperLengthsP p.2.rows (2 ^ (p.1.2 + 1)) (3 * 2 ^ (p.1.2 + 1))
      (oddCntNP paperLengthsP p.2.rows (2 ^ (p.1.2 + 1)) (3 * 2 ^ (p.1.2 + 1))) :=
  ((oddExtraNP_computable paperLengthsP_valid paperLengthsP_memValid).comp
    oddIntsAt_extraArgs_computable).of_eq fun _ => rfl

theorem oddIntsAt_computable :
    Computable fun p : (ℕ × ℕ) × SheetCode => oddIntsAt paperLengthsP p.1.1 p.1.2 p.2 :=
  (oddIntsAt_n_computable.pair (oddIntsAt_pow_computable.pair (oddIntsAt_leaf_computable.pair
    (oddIntsAt_cnt_computable.pair (oddIntsAt_lit_computable.pair oddIntsAt_extra_computable))))).of_eq
    fun _ => rfl

theorem candInts_computableAny : Computable₂ candIntsAny :=
  (oddIntsAt_computable.comp (Computable.pair (Computable.pair
    (primCert_n_primrec.to_comp.comp Computable.snd)
    (SymPlGH.Decision.Even.Bound.t_primrec.to_comp.comp Computable.snd)) Computable.fst)).of_eq fun _ => rfl

theorem skelB_eqAny (c : SheetCode) (w : PrimCert) : skelBAny c w =
    ((List.range (printedIdx w.n (printedPeriod w) + 1)).map fun ia =>
      pairBndPrinted w.n (printedPeriod w) (0, 0, 0, prmDG (candIntsAny c w) (printedPeriod w) ia,
        prmCnt (candIntsAny c w) (printedPeriod w) ia)).foldr max 0 := by
  unfold skelBAny
  rw [foldr_max_comm]
  congr 1

theorem skelB_computableAny : Computable₂ skelBAny := by
  have hw : Computable fun p : SheetCode × PrimCert => p.2 := Computable.snd
  have hn : Computable fun p : SheetCode × PrimCert => p.2.n := primCert_n_primrec.to_comp.comp hw
  have hl : Computable fun p : SheetCode × PrimCert => printedPeriod p.2 := printedPeriod_primrec.to_comp.comp hw
  have hx : Computable fun p : SheetCode × PrimCert => candIntsAny p.1 p.2 := candInts_computableAny.comp Computable.fst hw
  have hr : Computable fun p : SheetCode × PrimCert => List.range (printedIdx p.2.n (printedPeriod p.2) + 1) :=
    Primrec.list_range.to_comp.comp (Computable.succ.comp (printedIdx_computable.comp hn hl))
  have hF : Computable₂ fun (p : SheetCode × PrimCert) (ia : ℕ) =>
      pairBndPrinted p.2.n (printedPeriod p.2) (0, 0, 0, prmDG (candIntsAny p.1 p.2) (printedPeriod p.2) ia,
        prmCnt (candIntsAny p.1 p.2) (printedPeriod p.2) ia) := by
    have harg : Computable fun z : (SheetCode × PrimCert) × ℕ => (candIntsAny z.1.1 z.1.2, printedPeriod z.1.2, z.2) :=
      Computable.pair (hx.comp Computable.fst) (Computable.pair (hl.comp Computable.fst) Computable.snd)
    exact (pairBndPrinted_computable.comp (Computable.pair (Computable.pair (hn.comp Computable.fst)
      (hl.comp Computable.fst)) (Computable.pair (prmDG_computable.comp harg)
        (prmCnt_primrec.to_comp.comp harg)))).to₂
  exact (computable_foldr_max hr hF).of_eq fun p => (skelB_eqAny p.1 p.2).symm

/-! ### The matrices -/

/-- **The index of the first slot of the grading part is computable.** -/
theorem matsN0_computableAny : Computable₂ matsN0Any := by
  have hp : Primrec fun y : OddInts × ℕ × ℕ => oN0P paperLengthsP y.1 y.2.1 y.2.2 :=
    oN0P_primrec' paperLengthsP_valid paperLengthsP_memValid Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  have hx : Computable fun p : SheetCode × PrimCert => candIntsAny p.1 p.2 :=
    candInts_computableAny.comp Computable.fst Computable.snd
  exact (hp.to_comp.comp (Computable.pair hx (Computable.pair (skelB_computableAny.comp Computable.fst Computable.snd)
    ((oddNSXP_computable paperLengthsP_valid paperLengthsP_memValid).comp hx)))).of_eq fun _ => rfl

/-- **The bound on the sizes of the slots is computable.** -/
theorem slotSizeB_computableAny : Computable₂ slotSizeBAny := by
  have hp : Primrec fun y : OddInts × ℕ × ℕ => oSlotXP paperLengthsP y.1 y.2.1 y.2.2 :=
    oSlotXP_primrec' paperLengthsP_valid paperLengthsP_memValid Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hx : Computable fun p : SheetCode × PrimCert => candIntsAny p.1 p.2 :=
    candInts_computableAny.comp Computable.fst Computable.snd
  have hB : Computable fun p : SheetCode × PrimCert => skelBAny p.1 p.2 := skelB_computableAny.comp Computable.fst
    Computable.snd
  exact (Primrec.nat_max.to_comp.comp hB (hp.to_comp.comp (Computable.pair hx (Computable.pair hB
    ((oddNSXP_computable paperLengthsP_valid paperLengthsP_memValid).comp hx))))).of_eq fun _ => rfl

end SymPlGH.Paper.PrintedRows

