module

public import SymPlGH.Paper.Section44WithinBoundsRowsB
public import SymPlGH.Paper.Section44WithinBoundsNormBase

/-!
# The bounds on the matrices of rule (VB1) are computable

The index `matsN0 c w` of the first slot of the grading part and the bound `slotSizeB c w` on the sizes of the
slots (Theorem 44.4, (VB1) of Section 41.4) are computable functions of the code and the certificate of
Lemma 45.1 (`matsN0_computable`, `slotSizeB_computable`). Both are read from the largest skeleton bound over the
stable indices up to the bound of Step 5 (`skelB`), which is computable through the height of the tree of
Lemma 43.8 (`printedIdx_computable`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OddCol
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Loops.Cut SymPlGH.Paper.OddMomentSharp
open SymPlGH.Decision.Bounded SymPlGH.Decision.Bounds

/-! ### The integers of the skeleton -/

theorem cmpTermsP_primrec : Primrec cmpTermsP :=
  Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) nPrime_primrec)

theorem symCountP_eq (n m : ℕ) : symCountP n m = 2 + nuNum n * vb4Sum (dEx n) m := by
  rw [vb4Sum_eq]; rfl

theorem symCountP_primrec : Primrec₂ symCountP :=
  (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (nuNum_primrec.comp Primrec.fst)
    (pr_vb4Sum.comp (dEx_primrec.comp Primrec.fst) Primrec.snd))).to₂.of_eq fun n m => (symCountP_eq n m).symm

theorem genCountP_primrec : Primrec₂ genCountP := by
  have hn : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hr := nRem_primrec.comp hn
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 4)
    (Primrec.nat_mul.comp (Primrec.const 2) hr))
    (Primrec.nat_mul.comp (Primrec.succ.comp hr) (Primrec.nat_mul.comp hr (cmpTermsP_primrec.comp hn))))
    (Primrec.nat_mul.comp (Primrec.succ.comp hr) (Primrec.nat_mul.comp (Primrec.succ.comp hr)
      (Primrec.nat_pow.comp (dRem_primrec.comp hn) (Primrec.const 2)))))
    (symCountP_primrec.comp hn Primrec.snd)).to₂.of_eq fun _ _ => rfl

theorem dimP_primrec : Primrec dimP :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp nuNum_primrec dEx_primrec) dRem_primrec)
    (Primrec.const 1)

theorem pNl_primrec_nat : Primrec fun k : ℕ => pNl k :=
  (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.succ.comp Primrec.id))).of_eq
    fun _ => rfl

/-- The argument of the skeleton bound: `((n, ℓ), (d_G, cnt))`. -/
abbrev SkArg := (ℕ × ℕ) × (ℕ × ℕ)

theorem skelB0P_computable :
    Computable fun x : SkArg => skelB0P x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hn : Computable fun x : SkArg => x.1.1 := Computable.fst.comp Computable.fst
  have hl : Computable fun x : SkArg => x.1.2 := Computable.snd.comp Computable.fst
  have hd : Computable fun x : SkArg => x.2.1 := Computable.fst.comp Computable.snd
  have hc : Computable fun x : SkArg => x.2.2 := Computable.snd.comp Computable.snd
  have wbPer : Computable fun x : SkArg => lenListed x.1.1 x.1.2 := lenListed_computable.comp hn hl
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hlv : Computable fun x : SkArg => leavesP x.1.1 x.1.2 x.2.1 :=
    (add.comp (add.comp (add.comp wbPer (nCmp_primrec.to_comp.comp hn)) hd) (Computable.const 4)).of_eq fun _ => rfl
  have hp : Computable fun x : SkArg => pNl (2 * nPrime x.1.1) :=
    pNl_primrec_nat.to_comp.comp (mul.comp (Computable.const 2) (nPrime_primrec.to_comp.comp hn))
  have hrk := nRk_primrec.to_comp.comp hn
  have hct := cmpTermsP_primrec.to_comp.comp hn
  have hsy : Computable fun x : SkArg => symCountP x.1.1 (lenListed x.1.1 x.1.2) := symCountP_primrec.to_comp.comp hn wbPer
  have hnu := nuNum_primrec.to_comp.comp hn
  have hsl : Computable fun x : SkArg => slotsP x.1.1 x.1.2 x.2.2 :=
    (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp hc (Computable.const 4))
      (mul.comp (Computable.const 2) hp)) (mul.comp (Computable.succ.comp hp) (mul.comp (Computable.succ.comp hp) hrk)))
      (mul.comp hp (mul.comp hp hct))) hsy)
      (mul.comp (Computable.const 2) (mul.comp (Computable.succ.comp hp) hnu))).of_eq fun _ => rfl
  have hdim := dimP_primrec.to_comp.comp hn
  exact (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp
    (Primrec.nat_pow.to_comp.comp hdim hlv) hsl) (mul.comp (Computable.const 2) hlv)) (Computable.const 4)) hp)
    (Computable.const 2)) hnu) hct) hdim).of_eq fun _ => rfl

/-- The skeleton bound read from its two integers `d_G` and `cnt`. -/
theorem pairBndPrinted_eq (n ℓ : ℕ) (y : SkelInts) :
    pairBndPrinted n ℓ y = skelB0P n ℓ y.2.2.2.1 y.2.2.2.2 +
      SymPlGH.Decision.Bounded.qBound 2 (SymPlGH.Decision.Bounded.hLeaves (skelB0P n ℓ y.2.2.2.1 y.2.2.2.2)) := rfl

theorem pairBndPrinted_computable : Computable fun x : SkArg => pairBndPrinted x.1.1 x.1.2 (0, 0, 0, x.2.1, x.2.2) :=
  (Primrec.nat_add.to_comp.comp skelB0P_computable (SymPlGH.Decision.Bounded.qBound_primrec.to_comp.comp
    (Computable.const 2) (SymPlGH.Decision.Bounded.hLeaves_primrec.to_comp.comp skelB0P_computable))).of_eq
    fun _ => rfl

/-! ### The stable indices -/

theorem printedIdx_computable : Computable₂ printedIdx := by
  have hK : Computable fun x : (SymPlGH.Algorithm.Language.Ty.prod .nat .nat).denote => nVar x.1 :=
    (nVar_primrec.comp Primrec.fst).to_comp
  have hB : Computable₂ fun (x : (SymPlGH.Algorithm.Language.Ty.prod .nat .nat).denote) (j : ℕ) =>
      lenSeq x.1 x.2 (nRk x.1 + (j + 1)) :=
    (lenSeq_primrec.comp (Primrec.pair Primrec.fst (Primrec.nat_add.comp
      (nRk_primrec.comp (Primrec.fst.comp Primrec.fst)) (Primrec.succ.comp Primrec.snd)))).to_comp
  have h := SymPlGH.Decision.Bounds.treeHeight_computable (σ := .prod .nat .nat) _ _ hK hB
  have h' : Computable fun x : ℕ × ℕ => nRk x.1 + (treeHeight (nVar x.1) (fun j => lenSeq x.1 x.2 (nRk x.1 + (j + 1)))
      - 1) :=
    Primrec.nat_add.to_comp.comp (nRk_primrec.to_comp.comp Computable.fst)
      (Primrec.nat_sub.to_comp.comp h (Computable.const 1))
  exact h'.of_eq fun _ => rfl

/-! ### The skeleton bound over the stable indices -/

/-- The fold of `skelB` is the largest value over the indices. -/
theorem foldr_max_comm {β : Type} (F : β → ℕ) : ∀ l : List β,
    l.foldr (fun ia m => max m (F ia)) 0 = (l.map F).foldr max 0
  | [] => rfl
  | a :: l => by
    rw [List.foldr_cons, List.map_cons, List.foldr_cons, foldr_max_comm F l, max_comm]

/-- The skeleton bound at a stable index. -/
theorem pairBnd_prmW (x : OddInts) (δ ia : ℕ) :
    pairBndPrinted x.1 δ (prmW x δ ia).skel = pairBndPrinted x.1 δ (0, 0, 0, prmDG x δ ia, prmCnt x δ ia) := by
  rw [prmW_skel]; rfl

theorem primCert_n_primrec : Primrec PrimCert.n :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd : Primrec fun w : PrimCert => w.2)))

theorem candInts_computable : Computable₂ candInts :=
  ((oddIntsCand_computable paperLengthsP_valid paperLengthsP_memValid).comp
    (Computable.pair (primCert_n_primrec.to_comp.comp Computable.snd) Computable.fst)).of_eq fun _ => rfl

theorem prmDG_computable : Computable fun x : OddInts × ℕ × ℕ => prmDG x.1 x.2.1 x.2.2 :=
  (Primrec.nat_max.to_comp.comp ((oddQLenP_computable paperLengthsP_valid paperLengthsP_memValid).comp
    Computable.fst) (Primrec.nat_add.comp (Primrec.nat_add.comp (lenSeq_primrec.comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.const 2) (nCmp_primrec.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.const 6)).to_comp).of_eq fun _ => rfl

theorem prmCnt_primrec : Primrec fun x : OddInts × ℕ × ℕ => prmCnt x.1 x.2.1 x.2.2 := by
  have hx : Primrec fun x : OddInts × ℕ × ℕ => x.1 := Primrec.fst
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (oddGensN_primrec' (Primrec.fst.comp hx)
    (Primrec.fst.comp (Primrec.snd.comp hx))) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp hx))))
    (genCountP_primrec.comp (Primrec.fst.comp hx) (lenSeq_primrec.comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp hx) (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))))).of_eq
    fun _ => rfl

theorem skelB_eq (c : SheetCode) (w : PrimCert) : skelB c w =
    ((List.range (printedIdx w.n (printedPeriod w) + 1)).map fun ia =>
      pairBndPrinted w.n (printedPeriod w) (0, 0, 0, prmDG (candInts c w) (printedPeriod w) ia,
        prmCnt (candInts c w) (printedPeriod w) ia)).foldr max 0 := by
  unfold skelB
  rw [foldr_max_comm]
  congr 1

theorem skelB_computable : Computable₂ skelB := by
  have hw : Computable fun p : SheetCode × PrimCert => p.2 := Computable.snd
  have hn : Computable fun p : SheetCode × PrimCert => p.2.n := primCert_n_primrec.to_comp.comp hw
  have hl : Computable fun p : SheetCode × PrimCert => printedPeriod p.2 := printedPeriod_primrec.to_comp.comp hw
  have hx : Computable fun p : SheetCode × PrimCert => candInts p.1 p.2 := candInts_computable.comp Computable.fst hw
  have hr : Computable fun p : SheetCode × PrimCert => List.range (printedIdx p.2.n (printedPeriod p.2) + 1) :=
    Primrec.list_range.to_comp.comp (Computable.succ.comp (printedIdx_computable.comp hn hl))
  have hF : Computable₂ fun (p : SheetCode × PrimCert) (ia : ℕ) =>
      pairBndPrinted p.2.n (printedPeriod p.2) (0, 0, 0, prmDG (candInts p.1 p.2) (printedPeriod p.2) ia,
        prmCnt (candInts p.1 p.2) (printedPeriod p.2) ia) := by
    have harg : Computable fun z : (SheetCode × PrimCert) × ℕ => (candInts z.1.1 z.1.2, printedPeriod z.1.2, z.2) :=
      Computable.pair (hx.comp Computable.fst) (Computable.pair (hl.comp Computable.fst) Computable.snd)
    exact (pairBndPrinted_computable.comp (Computable.pair (Computable.pair (hn.comp Computable.fst)
      (hl.comp Computable.fst)) (Computable.pair (prmDG_computable.comp harg)
        (prmCnt_primrec.to_comp.comp harg)))).to₂
  exact (computable_foldr_max hr hF).of_eq fun p => (skelB_eq p.1 p.2).symm

/-! ### The matrices -/

/-- **The index of the first slot of the grading part is computable.** -/
theorem matsN0_computable : Computable₂ matsN0 := by
  have hp : Primrec fun y : OddInts × ℕ × ℕ => oN0P paperLengthsP y.1 y.2.1 y.2.2 :=
    oN0P_primrec' paperLengthsP_valid paperLengthsP_memValid Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  have hx : Computable fun p : SheetCode × PrimCert => candInts p.1 p.2 :=
    candInts_computable.comp Computable.fst Computable.snd
  exact (hp.to_comp.comp (Computable.pair hx (Computable.pair (skelB_computable.comp Computable.fst Computable.snd)
    ((oddNSXP_computable paperLengthsP_valid paperLengthsP_memValid).comp hx)))).of_eq fun _ => rfl

/-- **The bound on the sizes of the slots is computable.** -/
theorem slotSizeB_computable : Computable₂ slotSizeB := by
  have hp : Primrec fun y : OddInts × ℕ × ℕ => oSlotXP paperLengthsP y.1 y.2.1 y.2.2 :=
    oSlotXP_primrec' paperLengthsP_valid paperLengthsP_memValid Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hx : Computable fun p : SheetCode × PrimCert => candInts p.1 p.2 :=
    candInts_computable.comp Computable.fst Computable.snd
  have hB : Computable fun p : SheetCode × PrimCert => skelB p.1 p.2 := skelB_computable.comp Computable.fst
    Computable.snd
  exact (Primrec.nat_max.to_comp.comp hB (hp.to_comp.comp (Computable.pair hx (Computable.pair hB
    ((oddNSXP_computable paperLengthsP_valid paperLengthsP_memValid).comp hx))))).of_eq fun _ => rfl

end SymPlGH.Paper.PrintedRows
