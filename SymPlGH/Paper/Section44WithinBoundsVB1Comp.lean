module

public import SymPlGH.Paper.Section44WithinBoundsVB1B

/-!
# The test of (VB1) is computable

`vb1AtB_computable_of`: the test `vb1AtB` is computable when the two bounds on the matrices, `matsN0` and
`slotSizeB`, are computable functions of the code and the candidate data.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch Primrec

/-! ### Duplicates -/

/-- A list without repeated members, as a fold. -/
def nodupB {α : Type} [DecidableEq α] (l : List α) : Bool :=
  (l.foldr (fun a (p : Bool × List α) => (p.1 && !memE a p.2, a :: p.2)) (true, [])).1

theorem foldr_nodupB {α : Type} [DecidableEq α] : ∀ l : List α,
    l.foldr (fun a (p : Bool × List α) => (p.1 && !memE a p.2, a :: p.2)) (true, []) = (nodupB l, l)
  | [] => rfl
  | a :: l => by
    have h := foldr_nodupB l
    rw [List.foldr_cons, h]
    congr 1
    unfold nodupB
    rw [List.foldr_cons, h]

theorem nodupB_iff {α : Type} [DecidableEq α] : ∀ l : List α, nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | a :: l => by
    have h := nodupB_iff l
    have e : nodupB (a :: l) = (nodupB l && !memE a l) := by
      show (List.foldr _ (true, []) (a :: l)).1 = _
      rw [List.foldr_cons, foldr_nodupB l]
    rw [e, Bool.and_eq_true, h, List.nodup_cons, Bool.not_eq_true']
    simp only [memE, List.any_eq_false, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun ha => h2 a ha rfl, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun x hx hxa => h1 (hxa ▸ hx)⟩

theorem pr_nodupB {α : Type} [Primcodable α] [DecidableEq α] : Primrec (nodupB (α := α)) := by
  have hstep : Primrec₂ fun (l : List α) (q : α × (Bool × List α)) => (q.2.1 && !memE q.1 q.2.2, q.1 :: q.2.2) :=
    (Primrec.pair (Primrec.and.comp (fst.comp (snd.comp snd))
      (Primrec.not.comp (primrec_memE (fst.comp snd) (snd.comp (snd.comp snd)))))
      (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))).to₂
  exact (fst.comp (list_foldr Primrec.id (const (true, [])) hstep)).of_eq fun _ => rfl

/-! ### The pieces -/

theorem lS_primrec : Primrec₂ lS :=
  (SymPlGH.Decision.Loops.Cut.gradeWireLen_primrec.comp (Primrec.pair (nuNum_primrec.comp fst) lCut_primrec)).to₂

theorem lOrd_primrec : Primrec₂ lOrd :=
  (SymPlGH.Decision.Loops.Cut.ordLen_primrec.comp (Primrec.pair (nuNum_primrec.comp fst) lCut_primrec)).to₂

theorem dGrade_primrec : Primrec₂ dGrade :=
  (Primrec.nat_add.comp (nuNum_primrec.comp fst) (Primrec.nat_pow.comp (nP_primrec.comp fst) lS_primrec)).to₂

theorem dRel_primrec : Primrec₂ dRel :=
  (Primrec.nat_mul.comp (nuNum_primrec.comp fst) (Primrec.nat_pow.comp (nP_primrec.comp fst)
    (Primrec.nat_max.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (const 2) lOrd_primrec) lS_primrec)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (const 2) (nuNum_primrec.comp fst))
        (const 1)) (Primrec.nat_mul.comp lGw_primrec lS_primrec))))).to₂

theorem dConn_primrec : Primrec dConn :=
  Primrec.nat_pow.comp nP_primrec (Primrec.nat_sub.comp nuNum_primrec (const 1))

theorem dLeg_primrec : Primrec dLeg := Primrec.nat_mul.comp nuNum_primrec nPrime_primrec

theorem dCarried_primrec : Primrec dCarried :=
  Primrec.nat_pow.comp nP_primrec (Primrec.nat_sub.comp (Primrec.nat_mul.comp (const 2) nuNum_primrec) (const 1))

theorem outerN_primrec : Primrec outerN :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp (list_length.comp GPart.outer_primrec)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (const 2) (Primrec.nat_mul.comp (const 4)
      (list_length.comp GPart.fac_primrec))) (list_length.comp (allRules_primrec.comp GPart.fac_primrec))))
    (Primrec.nat_mul.comp (const 2) (list_length.comp GPart.brg_primrec))) (const 2)

theorem pr_gSlotCount : Primrec gSlotCount := by
  have h1 : Primrec fun g : GPart => (g.wraps.map fun w => w.2.2.length).sum :=
    pr_listSum.comp (list_map GPart.wraps_primrec (list_length.comp (snd.comp (snd.comp snd))).to₂)
  have h2 : Primrec fun g : GPart => (g.rules.map fun r => r.2.1.2.length + 3).sum :=
    pr_listSum.comp (list_map GPart.rules_primrec (Primrec.nat_add.comp
      (list_length.comp (snd.comp (fst.comp (snd.comp snd)))) (const 3)).to₂)
  have h3 : Primrec fun g : GPart => (g.ans.map fun a => a.2.2.1.2.length + 3).sum :=
    pr_listSum.comp (list_map GPart.ans_primrec (Primrec.nat_add.comp
      (list_length.comp (snd.comp (fst.comp (snd.comp (snd.comp snd))))) (const 3)).to₂)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (const 4) (list_length.comp GPart.lets_primrec)) h1) h2) h3)
    (list_length.comp GPart.brg_primrec)).of_eq fun _ => rfl

theorem pr_gSlots : Primrec gSlots := by
  have hl : Primrec fun g : GPart => g.lets.flatMap fun ℓ => [ℓ.2.2.1.1, ℓ.2.2.1.2.1, ℓ.2.2.1.2.2, ℓ.2.2.2] :=
    list_flatMap GPart.lets_primrec (list_cons.comp (fst.comp (fst.comp (snd.comp (snd.comp snd))))
      (list_cons.comp (fst.comp (snd.comp (fst.comp (snd.comp (snd.comp snd)))))
        (list_cons.comp (snd.comp (snd.comp (fst.comp (snd.comp (snd.comp snd)))))
          (list_cons.comp (snd.comp (snd.comp (snd.comp snd))) (const []))))).to₂
  have hw : Primrec fun g : GPart => g.wraps.flatMap fun w => w.2.2.map Prod.snd :=
    list_flatMap GPart.wraps_primrec (list_map (snd.comp (snd.comp snd)) (snd.comp snd).to₂).to₂
  have hr : Primrec fun g : GPart => g.rules.flatMap fun r => r.2.1.2.map Prod.snd ++ [r.2.2.1, r.2.2.2.1, r.2.2.2.2] :=
    list_flatMap GPart.rules_primrec (list_append.comp (list_map (snd.comp (fst.comp (snd.comp snd)))
      (snd.comp snd).to₂) (list_cons.comp (fst.comp (snd.comp (snd.comp snd)))
        (list_cons.comp (fst.comp (snd.comp (snd.comp (snd.comp snd))))
          (list_cons.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))) (const []))))).to₂
  have ha : Primrec fun g : GPart => g.ans.flatMap fun a =>
      a.2.2.1.2.map Prod.snd ++ [a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2] :=
    list_flatMap GPart.ans_primrec (list_append.comp (list_map (snd.comp (fst.comp (snd.comp (snd.comp snd))))
      (snd.comp snd).to₂) (list_cons.comp (fst.comp (snd.comp (snd.comp (snd.comp snd))))
        (list_cons.comp (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
          (list_cons.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))) (const []))))).to₂
  have hb : Primrec fun g : GPart => g.brg.flatMap fun b => [b.1, b.2.2.2] :=
    list_flatMap GPart.brg_primrec (list_cons.comp (fst.comp snd) (list_cons.comp
      (snd.comp (snd.comp (snd.comp snd))) (const []))).to₂
  have ho : Primrec fun g : GPart => g.outer.flatMap fun o => o.2.1 ++ o.2.2 :=
    list_flatMap GPart.outer_primrec (list_append.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
  exact (list_append.comp (list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (list_append.comp hl hw) hr) ha) hb) GPart.basis_primrec) ho).of_eq fun _ => rfl

theorem pr_laySlots : Primrec laySlots := by
  have hc : Primrec fun lay : Cols.ColsLayout => lay.1.2.2.1.map Prod.fst :=
    list_map Cols.cl_cups (fst.comp snd).to₂
  have hL : Primrec fun lay : Cols.ColsLayout => lay.1.2.2.2.2.map Prod.snd :=
    list_map Cols.cl_L (snd.comp snd).to₂
  have hco : Primrec fun lay : Cols.ColsLayout => lay.2.1.map Prod.fst := list_map Cols.cl_cols (fst.comp snd).to₂
  have him : Primrec fun lay : Cols.ColsLayout => lay.2.2.2.1.flatMap fun im => [im.1, im.2.1] :=
    list_flatMap Cols.cl_images (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd))
      (const []))).to₂
  have hro : Primrec fun lay : Cols.ColsLayout => lay.2.2.2.2.flatMap fun r => r.2.2.map Prod.fst :=
    list_flatMap Cols.cl_rows (list_map (snd.comp (snd.comp snd)) (fst.comp snd).to₂).to₂
  exact (list_cons.comp Cols.cl_eta (list_cons.comp Cols.cl_dec (list_append.comp (list_append.comp
    (list_append.comp (list_append.comp (list_append.comp hc Cols.cl_bas) hL) hco) him) hro))).of_eq fun _ => rfl

theorem pr_outerRowsB : Primrec fun x : (ℕ × ℕ) × GPart => outerRowsB x.1.1 x.1.2 x.2 := by
  have hn : Primrec fun x : (ℕ × ℕ) × GPart => x.1.1 := fst.comp fst
  have hl : Primrec fun x : (ℕ × ℕ) × GPart => x.1.2 := snd.comp fst
  have hg : Primrec fun x : (ℕ × ℕ) × GPart => x.2 := snd
  have hF : Primrec fun x : (ℕ × ℕ) × GPart => x.2.fac.length := list_length.comp (GPart.fac_primrec.comp hg)
  have hR : Primrec fun x : (ℕ × ℕ) × GPart => (allRules x.2.fac).length :=
    list_length.comp (allRules_primrec.comp (GPart.fac_primrec.comp hg))
  have hA : Primrec fun x : (ℕ × ℕ) × GPart => outerN x.2 := outerN_primrec.comp hg
  have hO : Primrec fun x : (ℕ × ℕ) × GPart => x.2.outer.length := list_length.comp (GPart.outer_primrec.comp hg)
  have hB : Primrec fun x : (ℕ × ℕ) × GPart => x.2.brg.length := list_length.comp (GPart.brg_primrec.comp hg)
  have hd : Primrec fun z : ((ℕ × ℕ) × GPart) × ℕ => (z.1.2.outer.getD z.2 (0, [], [])).1 :=
    fst.comp ((list_getD (0, [], [])).comp (GPart.outer_primrec.comp (hg.comp fst)) snd)
  have imp : ∀ {p : ((ℕ × ℕ) × GPart) × ℕ → Prop} [DecidablePred p] {b : ((ℕ × ℕ) × GPart) × ℕ → ℕ},
      PrimrecPred p → Primrec b → Primrec fun z => !decide (p z) || decide ((z.1.2.outer.getD z.2 (0, [], [])).1 ≤ b z) :=
    fun hp hb => Primrec.or.comp (Primrec.not.comp hp.decide) (pdle hd hb)
  have q : Primrec₂ fun (x : (ℕ × ℕ) × GPart) (i : ℕ) =>
      let d := (x.2.outer.getD i (0, [], [])).1
      (!decide (i < 2) || decide (d ≤ dLeg x.1.1)) &&
      (!decide (2 ≤ i ∧ i < 2 + 4 * x.2.fac.length) || decide (d ≤ dGrade x.1.1 x.1.2)) &&
      (!decide (2 + 4 * x.2.fac.length ≤ i ∧ i < 2 + 4 * x.2.fac.length + (allRules x.2.fac).length) ||
        decide (d ≤ dRel x.1.1 x.1.2)) &&
      (!decide (2 + 4 * x.2.fac.length + (allRules x.2.fac).length + outerN x.2 ≤ i ∧
        i < 2 + (4 * x.2.fac.length + (allRules x.2.fac).length + 2 * outerN x.2)) ||
        decide (d ≤ dRel x.1.1 x.1.2)) &&
      (!decide (2 + (4 * x.2.fac.length + (allRules x.2.fac).length + 2 * outerN x.2) ≤ i) ||
        decide (d ≤ dConn x.1.1)) := by
    have hi : Primrec fun z : ((ℕ × ℕ) × GPart) × ℕ => z.2 := snd
    have F : Primrec fun z : ((ℕ × ℕ) × GPart) × ℕ => z.1.2.fac.length := hF.comp fst
    have R : Primrec fun z : ((ℕ × ℕ) × GPart) × ℕ => (allRules z.1.2.fac).length := hR.comp fst
    have A : Primrec fun z : ((ℕ × ℕ) × GPart) × ℕ => outerN z.1.2 := hA.comp fst
    exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (imp (Primrec.nat_lt.comp hi (const 2)) (dLeg_primrec.comp (hn.comp fst :
        Primrec fun z : ((ℕ × ℕ) × GPart) × ℕ => z.1.1.1)))
      (imp (PrimrecPred.and (Primrec.nat_le.comp (const 2) hi) (Primrec.nat_lt.comp hi
        (Primrec.nat_add.comp (const 2) (Primrec.nat_mul.comp (const 4) F)))) (dGrade_primrec.comp (hn.comp fst)
          (hl.comp fst))))
      (imp (PrimrecPred.and (Primrec.nat_le.comp (Primrec.nat_add.comp (const 2) (Primrec.nat_mul.comp (const 4) F)) hi)
        (Primrec.nat_lt.comp hi (Primrec.nat_add.comp (Primrec.nat_add.comp (const 2)
          (Primrec.nat_mul.comp (const 4) F)) R))) (dRel_primrec.comp (hn.comp fst) (hl.comp fst))))
      (imp (PrimrecPred.and (Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
          (const 2) (Primrec.nat_mul.comp (const 4) F)) R) A) hi)
        (Primrec.nat_lt.comp hi (Primrec.nat_add.comp (const 2) (Primrec.nat_add.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (const 4) F) R) (Primrec.nat_mul.comp (const 2) A)))))
        (dRel_primrec.comp (hn.comp fst) (hl.comp fst))))
      (imp (Primrec.nat_le.comp (Primrec.nat_add.comp (const 2) (Primrec.nat_add.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (const 4) F) R) (Primrec.nat_mul.comp (const 2) A))) hi)
        (dConn_primrec.comp (hn.comp fst)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.eq.comp hO (Primrec.nat_add.comp (Primrec.nat_add.comp (const 2)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (const 4) hF) hR)
      (Primrec.nat_mul.comp (const 2) hA))) (Primrec.nat_mul.comp (const 2) hB))).decide (pdle hA
        (list_length.comp (GPart.ans_primrec.comp hg))))
    (primrec_all (list_range.comp hO) q)).of_eq fun _ => rfl

theorem pr_proofBoundsB : Primrec₂ proofBoundsB := by
  have hd : Primrec fun z : (ℕ × GPart) × ℕ => (z.1.2.outer.getD z.2 (0, [], [])).1 :=
    fst.comp ((list_getD (0, [], [])).comp (GPart.outer_primrec.comp (snd.comp fst)) snd)
  have hi : Primrec fun z : (ℕ × GPart) × ℕ => z.2 := snd
  have F : Primrec fun z : (ℕ × GPart) × ℕ => z.1.2.fac.length := list_length.comp (GPart.fac_primrec.comp (snd.comp fst))
  have R : Primrec fun z : (ℕ × GPart) × ℕ => (allRules z.1.2.fac).length :=
    list_length.comp (allRules_primrec.comp (GPart.fac_primrec.comp (snd.comp fst)))
  have A : Primrec fun z : (ℕ × GPart) × ℕ => outerN z.1.2 := outerN_primrec.comp (snd.comp fst)
  have lo : Primrec fun z : (ℕ × GPart) × ℕ => 2 + 4 * z.1.2.fac.length + (allRules z.1.2.fac).length :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (const 2) (Primrec.nat_mul.comp (const 4) F)) R
  have q : Primrec₂ fun (x : ℕ × GPart) (i : ℕ) =>
      !decide (2 + 4 * x.2.fac.length + (allRules x.2.fac).length ≤ i ∧
        i < 2 + 4 * x.2.fac.length + (allRules x.2.fac).length + outerN x.2) ||
      decide ((x.2.outer.getD i (0, [], [])).1 ≤ x.1) :=
    (Primrec.or.comp (Primrec.not.comp (PrimrecPred.and (Primrec.nat_le.comp lo hi)
      (Primrec.nat_lt.comp hi (Primrec.nat_add.comp lo A))).decide) (pdle hd (fst.comp fst))).to₂
  exact (primrec_all (list_range.comp (list_length.comp (GPart.outer_primrec.comp snd))) q).to₂.of_eq
    fun _ _ => rfl

/-! ### The test -/

instance instPrimcodableSPC : Primcodable ((SheetCode × PrimCert) × CycCode) := Primcodable.prod

theorem litConsts_computable : Computable₂ litConsts := by
  have h : Computable fun cc : CycCode => (OddPal.oddPal cc).map fun p => p.2.2 :=
    comp_map OddPal.Prog.oddPal_computable (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable fun z : CycCode × (ℕ × ℕ × List (List NumC)) => z.2.2.2).to₂
  have hm : Computable fun x : SheetCode × PrimCert => (cycOf x.1 x.2).map fun cc =>
      (OddPal.oddPal cc).map fun p => p.2.2 :=
    Computable.option_map cycOf_primrec.to_comp (h.comp Computable.snd :
      Computable fun z : (SheetCode × PrimCert) × CycCode => (OddPal.oddPal z.2).map fun p => p.2.2).to₂
  show Computable fun x : SheetCode × PrimCert => litConsts x.1 x.2
  exact (Computable.option_getD hm (Computable.const [])).of_eq fun _ => rfl

theorem leaves_computable :
    Computable fun x : SheetCode × PrimCert => OddPal.oddLeafD ((cycOf x.1 x.2).getD default) :=
  OddPal.Prog.oddLeafD_computable.comp (Computable.option_getD cycOf_primrec.to_comp (Computable.const default))

theorem layShape_computable : Computable₂ layShape := by
  have hs : Computable fun x : Shape × GPart => x.1.fillUniv := Shape.fillUniv_computable.comp Computable.fst
  have hbr : Primrec fun x : Shape × GPart => x.2.brg := GPart.brg_primrec.comp snd
  have hb : Computable fun x : Shape × GPart => decide (x.2.brg = []) :=
    ((Primrec.eq.comp hbr (const [])).decide :).to_comp
  have ho : Computable fun x : Shape × GPart => x.1.fillUniv.withOuter x.2.outer :=
    (withOuter_primrec.to_comp.comp hs (GPart.outer_primrec.to_comp.comp Computable.snd) :)
  show Computable fun x : Shape × GPart => layShape x.1 x.2
  exact (Computable.cond hb hs ho).of_eq fun x => by
    unfold layShape; by_cases h : x.2.brg = [] <;> simp [h]

/-- The argument of the test of (VB1). -/
abbrev VArg := ((SheetCode × PrimCert) × ℕ) × (Shape × GPart) × Cols.ColsLayout

theorem decide_nodup_eq {α : Type} [DecidableEq α] (l : List α) : decide l.Nodup = nodupB l :=
  Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq, nodupB_iff])

local instance (priority := high) instPCVArg : Primcodable VArg := Primcodable.prod
local instance instPCColRow : Primcodable (VArg × Cols.ColRow) := Primcodable.prod
local instance instPCColRowT : Primcodable ((VArg × Cols.ColRow) × (ℕ × ℕ)) := Primcodable.prod
local instance instPCG1 : Primcodable (VArg × GLetC) := Primcodable.prod
local instance instPCG2 : Primcodable (VArg × RulC) := Primcodable.prod
local instance instPCG3 : Primcodable (VArg × WrapC) := Primcodable.prod
local instance instPCG4 : Primcodable (VArg × OuterC) := Primcodable.prod
local instance instPCG5 : Primcodable (VArg × AnsC) := Primcodable.prod
local instance instPCq2 : Primcodable (VArg × List (List (ℕ × List ℕ × ℕ))) := Primcodable.prod
local instance instPCq3 : Primcodable ((VArg × List (List (ℕ × List ℕ × ℕ))) × List (ℕ × List ℕ × ℕ)) :=
  Primcodable.prod
local instance instPCq4 :
    Primcodable (((VArg × List (List (ℕ × List ℕ × ℕ))) × List (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ)) :=
  Primcodable.prod

/-- The number of leaves of the table at the integers of the candidate data is computable. -/
theorem leafN_candInts_computable :
    Computable fun p : SheetCode × PrimCert => OddCol.oddLeafN (candInts p.1 p.2) :=
  Computable.comp (f := fun x : OddInts => OddCol.oddLeafN x)
    (g := fun p : SheetCode × PrimCert => candInts p.1 p.2)
    (OddCol.oddLeafN_primrec' Primrec.id).to_comp
    (((OddCol.oddIntsCand_computable SymPlGH.Decision.Loops.Cut.paperLengthsP_valid
      SymPlGH.Decision.Loops.Cut.paperLengthsP_memValid).comp
      (Computable.pair ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
        (Primrec.snd : Primrec fun w : PrimCert => w.2)))).to_comp.comp Computable.snd) Computable.fst)).of_eq
      fun _ => rfl)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- **The test of (VB1) is computable**, given computable bounds on the matrices. -/
theorem vb1AtB_computable_of (hN0 : Computable₂ matsN0) (hSz : Computable₂ slotSizeB) :
    Computable fun x : VArg => vb1AtB x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 x.1.2 := by
  have hcw : Computable fun x : VArg => x.1.1 := Computable.fst.comp Computable.fst
  have hc : Computable fun x : VArg => x.1.1.1 := Computable.fst.comp hcw
  have hw : Computable fun x : VArg => x.1.1.2 := Computable.snd.comp hcw
  have hdZ : Computable fun x : VArg => x.1.2 := Computable.snd.comp Computable.fst
  have hsg : Computable fun x : VArg => x.2.1 := Computable.fst.comp Computable.snd
  have hs : Computable fun x : VArg => x.2.1.1 := Computable.fst.comp hsg
  have hg : Computable fun x : VArg => x.2.1.2 := Computable.snd.comp hsg
  have hlay : Computable fun x : VArg => x.2.2 := Computable.snd.comp Computable.snd
  have hsF : Computable fun x : VArg => x.2.1.1.fillUniv := (Shape.fillUniv_computable.comp hs :)
  have hM : Computable fun x : VArg => x.2.1.1.mats.length :=
    (Computable.list_length.comp (Shape.mats_primrec.to_comp.comp hs) :)
  have hq : Computable fun x : VArg => x.2.1.1.queries := (Shape.queries_primrec.to_comp.comp hs :)
  have hk : Computable fun x : VArg => x.2.1.1.kdim := (Shape.kdim_primrec.to_comp.comp hs :)
  have hns : Computable fun x : VArg => x.2.1.1.nsym := (Shape.nsym_primrec.to_comp.comp hs :)
  have hnr : Computable fun x : VArg => x.2.1.1.nrem := (Shape.nrem_primrec.to_comp.comp hs :)
  have hdl : Computable fun x : VArg => x.2.1.1.dims.length :=
    (Computable.list_length.comp (Shape.dims_primrec.to_comp.comp hs) :)
  have hn : Computable fun x : VArg => x.1.1.2.n :=
    ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).of_eq fun _ => rfl :
      Primrec fun w : PrimCert => w.n).to_comp.comp hw
  have hper : Computable fun x : VArg => printedPeriod x.1.1.2 := (printedPeriod_primrec.to_comp.comp hw :)
  have hlv : Computable fun x : VArg => OddPal.oddLeafD ((cycOf x.1.1.1 x.1.1.2).getD default) :=
    (leaves_computable.comp hcw :)
  have hLS : Computable fun x : VArg => layShape x.2.1.1 x.2.1.2 := (layShape_computable.comp hs hg :)
  have hT : Computable fun x : VArg => OddCol.oddLeafN (candInts x.1.1.1 x.1.1.2) :=
    Computable.comp (f := fun p : SheetCode × PrimCert => OddCol.oddLeafN (candInts p.1 p.2))
      leafN_candInts_computable hcw
  -- the fields
  have f1 : Computable fun x : VArg => x.2.1.1.queries.all fun e => decide (e.2.2 = []) :=
    comp_all hq (Primrec.eq.decide.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
      (Computable.const [])).to₂
  have f2 : Computable fun x : VArg => decide (x.2.1.2.mems = []) :=
    Primrec.eq.decide.to_comp.comp (GPart.mems_primrec.to_comp.comp hg) (Computable.const [])
  have f3 : Computable fun x : VArg => decide ((x.2.1.1.queries.map fun e => (e.1, e.2.1)).Nodup) :=
    (pr_nodupB.to_comp.comp (comp_map hq (Computable.pair (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))).to₂)).of_eq fun _ => (decide_nodup_eq _).symm
  have hkeys : Computable fun x : VArg => reqQueryKeys x.1.1.2 x.2.1.1.fillUniv x.2.1.2 x.2.2 :=
    (reqQueryKeys_computable.comp (Computable.pair hw (Computable.pair (Computable.pair hsF hg) hlay)) :)
  have f4 : Computable fun x : VArg => x.2.1.1.queries.all fun e => decide (Prog.nrm x.2.1.1.fillUniv e.1 = e.1) &&
      memE (e.1, e.2.1) (reqQueryKeys x.1.1.2 x.2.1.1.fillUniv x.2.1.2 x.2.2) :=
    comp_all hq (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp (nrmC_computable.comp (Computable.pair
      (hsF.comp Computable.fst) (Computable.fst.comp Computable.snd))) (Computable.fst.comp Computable.snd))
      ((primrec_memE Primrec.fst Primrec.snd).to_comp.comp (Computable.pair (Computable.pair
        (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (hkeys.comp Computable.fst)))).to₂
  have hids0 : Computable fun x : VArg => reqIdsAll x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 :=
    (reqIdsAll_computable.comp (Computable.pair (Computable.pair hc hw) (Computable.pair hsg hlay)) :)
  have hids : Computable fun x : VArg => reqIdsAll x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 ++ dimIdsAll x.2.1.1.fillUniv x.2.1.2 :=
    (Primrec.list_append.to_comp.comp hids0 (dimIdsAll_primrec.to_comp.comp (Computable.pair hsF hg)) :)
  have hex : Computable fun x : VArg => x.2.1.1.extra := (Shape.extra_primrec.to_comp.comp hs :)
  have hhp : Computable fun x : VArg => headerPair (Encodable.encode x.2.2) := by
    have h1 : Primrec fun lay : Cols.ColsLayout => headerPair (Encodable.encode lay) :=
      (Primrec.pair (list_cons.comp (Primrec.pair (const 1) (Primrec.pair (const 0) Primrec.encode)) (const []))
        (list_cons.comp (Primrec.pair (const 1) (Primrec.pair (const 0) Primrec.encode)) (const []))).of_eq
        fun _ => rfl
    exact h1.to_comp.comp hlay
  have f5 : Computable fun x : VArg =>
      headerB (reqIdsAll x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 ++ dimIdsAll x.2.1.1.fillUniv x.2.1.2) x.2.2 x.2.1.1.extra := by
    have e : ∀ x : VArg, headerB (reqIdsAll x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 ++ dimIdsAll x.2.1.1.fillUniv x.2.1.2) x.2.2 x.2.1.1.extra =
        (!decide (x.2.1.1.extra.length = 0) && decide (x.2.1.1.extra.getD 0 default = headerPair
          (Encodable.encode x.2.2)) && listInB (reqIdsAll x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 ++ dimIdsAll x.2.1.1.fillUniv x.2.1.2)
            (reqIdsAll x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 ++ dimIdsAll x.2.1.1.fillUniv x.2.1.2).length x.2.1.1.extra.tail) := fun x => by
      cases x.2.1.1.extra <;> simp [headerB]
    have hhd : Computable fun x : VArg => x.2.1.1.extra.getD 0 default :=
      ((list_getD default).to_comp.comp hex (Computable.const 0) :)
    have hli : Computable fun x : VArg => listInB (reqIdsAll x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 ++ dimIdsAll x.2.1.1.fillUniv x.2.1.2)
        (reqIdsAll x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 x.2.2 ++ dimIdsAll x.2.1.1.fillUniv x.2.1.2).length x.2.1.1.extra.tail :=
      ((pr_listInB Primrec.fst (Primrec.list_length.comp Primrec.fst) Primrec.snd).to_comp.comp
        (Computable.pair hids (Primrec.list_tail.to_comp.comp hex)) :)
    refine (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hex)
        (Computable.const 0))) (Primrec.eq.decide.to_comp.comp hhd hhp)) hli).of_eq fun x => (e x).symm
  have hN0' : Computable fun x : VArg => matsN0 x.1.1.1 x.1.1.2 := hN0.comp hc hw
  have hSz' : Computable fun x : VArg => slotSizeB x.1.1.1 x.1.1.2 := hSz.comp hc hw
  have f6 : Computable fun x : VArg => decide (x.2.1.1.mats.length ≤ matsN0 x.1.1.1 x.1.1.2 + x.2.1.1.kdim +
      2 * x.2.1.1.kdim * x.2.1.2.outer.length + gSlotCount x.2.1.2 + x.2.1.2.wraps.length) :=
    Primrec.nat_le.decide.to_comp.comp hM (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hN0' hk) (Primrec.nat_mul.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) hk)
        (Computable.list_length.comp (GPart.outer_primrec.to_comp.comp hg))))
      (pr_gSlotCount.to_comp.comp hg)) (Computable.list_length.comp (GPart.wraps_primrec.to_comp.comp hg)))
  have hlit : Computable fun x : VArg => litConsts x.1.1.1 x.1.1.2 := litConsts_computable.comp hc hw
  have f7 : Computable fun x : VArg => x.2.1.1.mats.all fun m => decide (m.1 ≤ slotSizeB x.1.1.1 x.1.1.2) &&
      decide (m.2.1 ≤ slotSizeB x.1.1.1 x.1.1.2) && (decide (m.2.2 = none) ||
        (List.range x.2.1.1.kdim).any (fun i => decide (m.2.2 = some (unitCol x.2.1.1.kdim i))) ||
        (litConsts x.1.1.1 x.1.1.2).any fun lit => decide (m.2.2 = some lit)) := by
    have hm1 : Computable fun z : VArg × (ℕ × ℕ × Option (List (List NumC))) => z.2.1 :=
      Computable.fst.comp Computable.snd
    have hm2 : Computable fun z : VArg × (ℕ × ℕ × Option (List (List NumC))) => z.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hm3 : Computable fun z : VArg × (ℕ × ℕ × Option (List (List NumC))) => z.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hu : Computable₂ fun (z : VArg × (ℕ × ℕ × Option (List (List NumC)))) (i : ℕ) =>
        decide (z.2.2.2 = some (unitCol z.1.2.1.1.kdim i)) :=
      (Primrec.eq.decide.to_comp.comp (hm3.comp Computable.fst) (Primrec.option_some.to_comp.comp
        (unitCol_primrec.to_comp.comp (hk.comp (Computable.fst.comp Computable.fst)) Computable.snd))).to₂
    have hl : Computable₂ fun (z : VArg × (ℕ × ℕ × Option (List (List NumC)))) (lit : List (List NumC)) =>
        decide (z.2.2.2 = some lit) :=
      (Primrec.eq.decide.to_comp.comp (hm3.comp Computable.fst) (Primrec.option_some.to_comp.comp
        Computable.snd)).to₂
    have h12 : Computable fun z : VArg × (ℕ × ℕ × Option (List (List NumC))) =>
        decide (z.2.1 ≤ slotSizeB z.1.1.1.1 z.1.1.1.2) && decide (z.2.2.1 ≤ slotSizeB z.1.1.1.1 z.1.1.1.2) :=
      (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp hm1 (hSz'.comp Computable.fst))
        (Primrec.nat_le.decide.to_comp.comp hm2 (hSz'.comp Computable.fst)) :)
    have h3 : Computable fun z : VArg × (ℕ × ℕ × Option (List (List NumC))) => decide (z.2.2.2 = none) :=
      (Primrec.eq.decide.to_comp.comp hm3 (Computable.const none) :)
    have h4 : Computable fun z : VArg × (ℕ × ℕ × Option (List (List NumC))) =>
        (List.range z.1.2.1.1.kdim).any fun i => decide (z.2.2.2 = some (unitCol z.1.2.1.1.kdim i)) :=
      (SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any
        (Primrec.list_range.to_comp.comp (hk.comp Computable.fst)) hu :)
    have h5 : Computable fun z : VArg × (ℕ × ℕ × Option (List (List NumC))) =>
        (litConsts z.1.1.1.1 z.1.1.1.2).any fun lit => decide (z.2.2.2 = some lit) :=
      (SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any (hlit.comp Computable.fst) hl :)
    have q : Computable₂ fun (x : VArg) (m : ℕ × ℕ × Option (List (List NumC))) =>
        decide (m.1 ≤ slotSizeB x.1.1.1 x.1.1.2) && decide (m.2.1 ≤ slotSizeB x.1.1.1 x.1.1.2) &&
          (decide (m.2.2 = none) || (List.range x.2.1.1.kdim).any (fun i => decide (m.2.2 = some (unitCol x.2.1.1.kdim i))) ||
            (litConsts x.1.1.1 x.1.1.2).any fun lit => decide (m.2.2 = some lit)) :=
      (Primrec.and.to_comp.comp h12 (Primrec.or.to_comp.comp (Primrec.or.to_comp.comp h3 h4) h5) :).to₂
    exact comp_all (Shape.mats_primrec.to_comp.comp hs) q
  have hR : Computable fun x : VArg => List.range x.2.1.1.mats.length := (Primrec.list_range.to_comp.comp hM :)
  have f8 : Computable fun x : VArg => tableInB (List.range x.2.1.1.mats.length) x.2.1.1.nsym x.2.1.1.nsym x.2.1.1.swaps :=
    ((pr_tableInB (A := fun y : List ℕ × ℕ × ℕ × List (List ℕ) => y.1) fst (fst.comp snd) (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd))).to_comp.comp (Computable.pair hR (Computable.pair hns (Computable.pair hns
        (Shape.swaps_primrec.to_comp.comp hs)))) :)
  have f9 : Computable fun x : VArg => tableInB (List.range x.2.1.1.mats.length) x.2.1.1.nsym x.2.1.1.nrem x.2.1.1.remPass :=
    ((pr_tableInB (A := fun y : List ℕ × ℕ × ℕ × List (List ℕ) => y.1) fst (fst.comp snd) (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd))).to_comp.comp (Computable.pair hR (Computable.pair hns (Computable.pair hnr
        (Shape.remPass_primrec.to_comp.comp hs)))) :)
  have f10 : Computable fun x : VArg =>
      tableInB (List.range x.2.1.1.mats.length) (x.2.1.1.dims.length + 1) x.2.1.1.kdim x.2.1.1.actL :=
    ((pr_tableInB (A := fun y : List ℕ × ℕ × ℕ × List (List ℕ) => y.1) fst (fst.comp snd) (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd))).to_comp.comp (Computable.pair hR (Computable.pair (Computable.succ.comp hdl)
        (Computable.pair hk (Shape.actL_primrec.to_comp.comp hs)))) :)
  have f11 : Computable fun x : VArg =>
      tableInB (List.range x.2.1.1.mats.length) (x.2.1.1.dims.length + 1) x.2.1.1.kdim x.2.1.1.actR :=
    ((pr_tableInB (A := fun y : List ℕ × ℕ × ℕ × List (List ℕ) => y.1) fst (fst.comp snd) (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd))).to_comp.comp (Computable.pair hR (Computable.pair (Computable.succ.comp hdl)
        (Computable.pair hk (Shape.actR_primrec.to_comp.comp hs)))) :)
  have hbm : Computable fun x : VArg => x.2.1.1.bmaps := (Shape.bmaps_primrec.to_comp.comp hs :)
  have heb : Computable fun x : VArg => x.2.1.1.eblocks := (Shape.eblocks_primrec.to_comp.comp hs :)
  have hsy : Computable fun x : VArg => x.2.1.1.symGens := (shape_symGens_primrec.to_comp.comp hs :)
  have hcg : Computable fun x : VArg => x.2.1.1.catGens := (Shape.catGens_primrec.to_comp.comp hs :)
  have f12 : Computable fun x : VArg => x.2.1.1.bmaps.all fun b => decide (b.1 ≤ x.2.1.1.nrem) &&
      decide (b.2.1 ≤ x.2.1.1.nrem) && decide (b.2.2.2 < x.2.1.1.mats.length) := by
    have q : Computable₂ fun (x : VArg) (b : ℕ × ℕ × List ℕ × ℕ) => decide (b.1 ≤ x.2.1.1.nrem) &&
        decide (b.2.1 ≤ x.2.1.1.nrem) && decide (b.2.2.2 < x.2.1.1.mats.length) :=
      (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
        (Primrec.nat_le.decide.to_comp.comp (Computable.fst.comp Computable.snd :
          Computable fun z : VArg × (ℕ × ℕ × List ℕ × ℕ) => z.2.1) (hnr.comp Computable.fst))
        (Primrec.nat_le.decide.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd) :
          Computable fun z : VArg × (ℕ × ℕ × List ℕ × ℕ) => z.2.2.1) (hnr.comp Computable.fst)))
        (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd)) : Computable fun z : VArg × (ℕ × ℕ × List ℕ × ℕ) => z.2.2.2.2)
          (hM.comp Computable.fst)) :).to₂
    exact comp_all hbm q
  have f13 : Computable fun x : VArg => decide (x.2.1.1.eblocks.length ≤ x.2.1.1.nrem + 1) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp heb) (Computable.succ.comp hnr)
  have f14 : Computable fun x : VArg => x.2.1.1.eblocks.all fun row => decide (row.length ≤ x.2.1.1.nrem) &&
      row.all fun blk => blk.all fun y => decide (y.1 ≤ x.2.1.1.nrem) && decide (y.2.2 < x.2.1.1.mats.length) := by
    have q3 : Computable₂ fun (z : (VArg × List (List (ℕ × List ℕ × ℕ))) × List (ℕ × List ℕ × ℕ))
        (y : ℕ × List ℕ × ℕ) => decide (y.1 ≤ z.1.1.2.1.1.nrem) && decide (y.2.2 < z.1.1.2.1.1.mats.length) :=
      (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (Computable.fst.comp Computable.snd :
          Computable fun w : ((VArg × List (List (ℕ × List ℕ × ℕ))) × List (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ) =>
            w.2.1) (hnr.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
        (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.snd) :
          Computable fun w : ((VArg × List (List (ℕ × List ℕ × ℕ))) × List (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ) =>
            w.2.2.2) (hM.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))) :).to₂
    have q2 : Computable₂ fun (z : VArg × List (List (ℕ × List ℕ × ℕ))) (blk : List (ℕ × List ℕ × ℕ)) =>
        blk.all fun y => decide (y.1 ≤ z.1.2.1.1.nrem) && decide (y.2.2 < z.1.2.1.1.mats.length) :=
      (comp_all Computable.snd q3 :).to₂
    have q1 : Computable₂ fun (x : VArg) (row : List (List (ℕ × List ℕ × ℕ))) => decide (row.length ≤ x.2.1.1.nrem) &&
        row.all fun blk => blk.all fun y => decide (y.1 ≤ x.2.1.1.nrem) && decide (y.2.2 < x.2.1.1.mats.length) :=
      (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp Computable.snd)
        (hnr.comp Computable.fst)) (comp_all Computable.snd q2) :).to₂
    exact comp_all heb q1
  have hst : Computable fun t : List ℕ => decide (SymTok t) := pr_symTokB.to_comp
  have f15 : Computable fun x : VArg => x.2.1.1.symGens.all fun t => decide (t.2.2 < x.2.1.1.mats.length) &&
      decide (SymTok t.1) && decide (SymTok t.2.1) := by
    have q : Computable₂ fun (x : VArg) (t : List ℕ × List ℕ × ℕ) => decide (t.2.2 < x.2.1.1.mats.length) &&
        decide (SymTok t.1) && decide (SymTok t.2.1) :=
      (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd)) (hM.comp Computable.fst))
        (hst.comp (Computable.fst.comp Computable.snd))) (hst.comp (Computable.fst.comp (Computable.snd.comp
          Computable.snd))) :).to₂
    exact comp_all hsy q
  have f16 : Computable fun x : VArg => x.2.1.1.bmaps.all fun b => decide (SymTok b.2.2.1) :=
    comp_all hbm (hst.comp (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))) :
      Computable fun z : VArg × (ℕ × ℕ × List ℕ × ℕ) => decide (SymTok z.2.2.2.1)).to₂
  have f17 : Computable fun x : VArg => x.2.1.1.eblocks.all fun row => row.all fun blk => blk.all fun y =>
      decide (SymTok y.2.1) := by
    have q3 : Computable₂ fun (z : (VArg × List (List (ℕ × List ℕ × ℕ))) × List (ℕ × List ℕ × ℕ))
        (y : ℕ × List ℕ × ℕ) => decide (SymTok y.2.1) :=
      (hst.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) :
        Computable fun w : ((VArg × List (List (ℕ × List ℕ × ℕ))) × List (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ) =>
          decide (SymTok w.2.2.1)).to₂
    have q2 : Computable₂ fun (z : VArg × List (List (ℕ × List ℕ × ℕ))) (blk : List (ℕ × List ℕ × ℕ)) =>
        blk.all fun y => decide (SymTok y.2.1) := (comp_all Computable.snd q3 :).to₂
    exact comp_all heb (comp_all Computable.snd q2 :).to₂
  have hsh : Computable fun x : VArg => x.2.1.1.sharpItems := (Prog.sharpItems_computable.comp hs :)
  have hog : Computable fun x : VArg => origGens x.2.2 := (origGens_primrec.to_comp.comp hlay :)
  have f18 : Computable fun x : VArg =>
      decide (x.2.1.1.catGens.length ≤ x.2.1.1.sharpItems.length + (origGens x.2.2).length) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hcg) (Primrec.nat_add.to_comp.comp
      (Computable.list_length.comp hsh) (Computable.list_length.comp hog))
  have f19 : Computable fun x : VArg => x.2.1.1.catGens.all fun e => decide (e.2.2 < x.2.1.1.mats.length) &&
      ((x.2.1.1.sharpItems.any fun y => decide (e.1 = y.1) && decide (e.2.1 = y.2.1)) ||
        (origGens x.2.2).any fun o => decide (olc e.1 = olc o.1) && decide (olc e.2.1 = olc o.2.1) &&
          decide (e.2.2 = o.2.2)) := by
    have a1 : Computable₂ fun (z : VArg × (List ℕ × List ℕ × ℕ)) (y : List ℕ × List ℕ × ℕ) =>
        decide (z.2.1 = y.1) && decide (z.2.2.1 = y.2.1) :=
      (Primrec.and.comp (Primrec.eq.decide.comp (fst.comp (snd.comp fst)) (fst.comp snd))
        (Primrec.eq.decide.comp (fst.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp snd)))).to_comp.to₂
    have a2 : Computable₂ fun (z : VArg × (List ℕ × List ℕ × ℕ)) (o : List ℕ × List ℕ × ℕ) =>
        decide (olc z.2.1 = olc o.1) && decide (olc z.2.2.1 = olc o.2.1) && decide (z.2.2.2 = o.2.2) :=
      (Primrec.and.comp (Primrec.and.comp
        (Primrec.eq.decide.comp (olc_primrec.comp (fst.comp (snd.comp fst))) (olc_primrec.comp (fst.comp snd)))
        (Primrec.eq.decide.comp (olc_primrec.comp (fst.comp (snd.comp (snd.comp fst))))
          (olc_primrec.comp (fst.comp (snd.comp snd)))))
        (Primrec.eq.decide.comp (snd.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp snd)))).to_comp.to₂
    have q : Computable₂ fun (x : VArg) (e : List ℕ × List ℕ × ℕ) => decide (e.2.2 < x.2.1.1.mats.length) &&
        ((x.2.1.1.sharpItems.any fun y => decide (e.1 = y.1) && decide (e.2.1 = y.2.1)) ||
          (origGens x.2.2).any fun o => decide (olc e.1 = olc o.1) && decide (olc e.2.1 = olc o.2.1) &&
            decide (e.2.2 = o.2.2)) :=
      (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)) (hM.comp Computable.fst)) (Primrec.or.to_comp.comp
          (SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any (hsh.comp Computable.fst) a1)
          (SymPlGH.Decision.Replica.ReplicaVerifier.computable_list_any (hog.comp Computable.fst) a2)) :).to₂
    exact comp_all hcg q
  have hbas : Computable fun x : VArg => x.2.2.1.2.2.2.1 := (Cols.cl_bas.to_comp.comp hlay :)
  have hcols : Computable fun x : VArg => x.2.2.2.1 := (Cols.cl_cols.to_comp.comp hlay :)
  have hcups : Computable fun x : VArg => x.2.2.1.2.2.1 := (Cols.cl_cups.to_comp.comp hlay :)
  have hlits : Computable fun x : VArg => x.2.2.1.2.2.2.2 := (Cols.cl_L.to_comp.comp hlay :)
  have himg : Computable fun x : VArg => x.2.2.2.2.2.1 := (Cols.cl_images.to_comp.comp hlay :)
  have hrows : Computable fun x : VArg => x.2.2.2.2.2.2 := (Cols.cl_rows.to_comp.comp hlay :)
  have f20 : Computable fun x : VArg => decide (x.2.2.1.2.2.2.1.length = x.2.1.1.kdim) :=
    Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hbas) hk
  have f21 : Computable fun x : VArg => x.2.2.1.2.2.2.1.all fun i => decide (i < x.2.1.1.mats.length) :=
    comp_all hbas (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hM.comp Computable.fst) :
      Computable fun z : VArg × ℕ => decide (z.2 < z.1.2.1.1.mats.length)).to₂
  have hlr : Computable fun x : VArg => lRep x.1.1.2.n (printedPeriod x.1.1.2) := lRep_primrec.to_comp.comp hn hper
  have f22 : Computable fun x : VArg => x.2.2.2.1.all fun a => decide (a.2.length ≤ lRep x.1.1.2.n (printedPeriod x.1.1.2)) :=
    comp_all hcols (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp (Computable.snd.comp
      Computable.snd)) (hlr.comp Computable.fst) :
        Computable fun z : VArg × (ℕ × List ℕ) => decide (z.2.2.length ≤ lRep z.1.1.1.2.n (printedPeriod z.1.1.1.2))).to₂
  have f23 : Computable fun x : VArg => decide (x.2.2.1.2.2.1.length = 2) :=
    Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hcups) (Computable.const 2)
  have f24 : Computable fun x : VArg => decide (x.2.2.1.2.2.2.2.length = 2) :=
    Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hlits) (Computable.const 2)
  have f25 : Computable fun x : VArg => decide (x.2.2.2.2.2.1.length = 2) :=
    Primrec.eq.decide.to_comp.comp (Computable.list_length.comp himg) (Computable.const 2)
  have f26 : Computable fun x : VArg => decide (x.2.2.2.1.length ≤ nRep x.1.1.2.n (printedPeriod x.1.1.2) + 1) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hcols)
      (Computable.succ.comp (nRep_primrec.to_comp.comp hn hper))
  have f27 : Computable fun x : VArg => x.2.2.2.1.all fun a => decide (a.1 < x.2.1.1.mats.length) :=
    comp_all hcols (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.snd) (hM.comp Computable.fst) :
      Computable fun z : VArg × (ℕ × List ℕ) => decide (z.2.1 < z.1.2.1.1.mats.length)).to₂
  have f28 : Computable fun x : VArg => decide (x.2.2.2.2.2.2.length ≤ 1 + x.2.2.2.1.length ^ 2 +
      2 * x.2.2.2.1.length + (OddPal.oddLeafD ((cycOf x.1.1.1 x.1.1.2).getD default)).length) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hrows) (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.const 1)
        (Primrec.nat_pow.to_comp.comp (Computable.list_length.comp hcols) (Computable.const 2)))
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.list_length.comp hcols)))
      (Computable.list_length.comp hlv))
  have f29 : Computable fun x : VArg => x.2.2.2.2.2.2.all fun r =>
      decide (r.2.2.length ≤ OddCol.oddLeafN (candInts x.1.1.1 x.1.1.2) + 1) &&
      r.2.2.all fun t => decide (t.1 < x.2.1.1.mats.length) := by
    have q2 : Computable₂ fun (z : VArg × Cols.ColRow) (t : ℕ × ℕ) => decide (t.1 < z.1.2.1.1.mats.length) :=
      (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.snd) (hM.comp (Computable.fst.comp
        Computable.fst)) : Computable fun w : (VArg × Cols.ColRow) × (ℕ × ℕ) =>
          decide (w.2.1 < w.1.1.2.1.1.mats.length)).to₂
    have q : Computable₂ fun (x : VArg) (r : Cols.ColRow) =>
        decide (r.2.2.length ≤ OddCol.oddLeafN (candInts x.1.1.1 x.1.1.2) + 1) &&
        r.2.2.all fun t => decide (t.1 < x.2.1.1.mats.length) :=
      (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp (Computable.snd.comp
        (Computable.snd.comp Computable.snd))) (Computable.succ.comp (hT.comp Computable.fst)))
        (comp_all (Computable.snd.comp (Computable.snd.comp Computable.snd)) q2) :).to₂
    exact comp_all hrows q
  have f30 : Computable fun x : VArg => (laySlots x.2.2).all fun k => decide (k < x.2.1.1.mats.length) :=
    comp_all (pr_laySlots.to_comp.comp hlay) (Primrec.nat_lt.decide.to_comp.comp Computable.snd
      (hM.comp Computable.fst) : Computable fun z : VArg × ℕ => decide (z.2 < z.1.2.1.1.mats.length)).to₂
  have f31 : Computable fun x : VArg => (gSlots x.2.1.2).all fun k => decide (k < x.2.1.1.mats.length) :=
    comp_all (pr_gSlots.to_comp.comp hg) (Primrec.nat_lt.decide.to_comp.comp Computable.snd
      (hM.comp Computable.fst) : Computable fun z : VArg × ℕ => decide (z.2 < z.1.2.1.1.mats.length)).to₂
  have hLd : Computable fun x : VArg => (layShape x.2.1.1 x.2.1.2).dims.length :=
    (Computable.list_length.comp (Shape.dims_primrec.to_comp.comp hLS) :)
  have f32 : Computable fun x : VArg => x.2.2.1.2.2.2.2.all fun y => decide (y.1.length = 1) &&
      y.1.all fun c => decide (c ≤ (layShape x.2.1.1 x.2.1.2).dims.length) := by
    have q2 : Computable₂ fun (z : VArg × (List ℕ × ℕ)) (c : ℕ) => decide (c ≤ (layShape z.1.2.1.1 z.1.2.1.2).dims.length) :=
      (Primrec.nat_le.decide.to_comp.comp Computable.snd (hLd.comp (Computable.fst.comp Computable.fst)) :
        Computable fun w : (VArg × (List ℕ × ℕ)) × ℕ => decide (w.2 ≤ (layShape w.1.1.2.1.1 w.1.1.2.1.2).dims.length)).to₂
    have q : Computable₂ fun (x : VArg) (y : List ℕ × ℕ) => decide (y.1.length = 1) &&
        y.1.all fun c => decide (c ≤ (layShape x.2.1.1 x.2.1.2).dims.length) :=
      (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp (Computable.fst.comp
        Computable.snd)) (Computable.const 1)) (comp_all (Computable.fst.comp Computable.snd) q2) :).to₂
    exact comp_all hlits q
  have f33 : Computable fun x : VArg => x.2.2.2.1.all fun a => a.2.all fun c =>
      decide (c ≤ (layShape x.2.1.1 x.2.1.2).dims.length) := by
    have q2 : Computable₂ fun (z : VArg × (ℕ × List ℕ)) (c : ℕ) => decide (c ≤ (layShape z.1.2.1.1 z.1.2.1.2).dims.length) :=
      (Primrec.nat_le.decide.to_comp.comp Computable.snd (hLd.comp (Computable.fst.comp Computable.fst)) :
        Computable fun w : (VArg × (ℕ × List ℕ)) × ℕ => decide (w.2 ≤ (layShape w.1.1.2.1.1 w.1.1.2.1.2).dims.length)).to₂
    exact comp_all hcols (comp_all (Computable.snd.comp Computable.snd) q2 :).to₂
  have hrk : Computable fun x : VArg => reqRowKeys (layShape x.2.1.1 x.2.1.2) x.2.2
      (OddPal.oddLeafD ((cycOf x.1.1.1 x.1.1.2).getD default)) :=
    (reqRowKeys_computable.comp (Computable.pair (Computable.pair hLS hlay) hlv) :)
  have hcs : Computable fun x : VArg => x.2.2.2.1.map Prod.fst :=
    (comp_map hcols (Computable.fst.comp Computable.snd : Computable fun z : VArg × (ℕ × List ℕ) => z.2.1).to₂ :)
  have f34 : Computable fun x : VArg => x.2.2.2.2.2.2.all fun r =>
      memE (r.1, r.2.1) (reqRowKeys (layShape x.2.1.1 x.2.1.2) x.2.2
        (OddPal.oddLeafD ((cycOf x.1.1.1 x.1.1.2).getD default))) &&
      r.2.2.all fun t => memE t.2 (x.2.2.2.1.map Prod.fst) := by
    have mem : Computable₂ fun (n : ℕ) (l : List ℕ) => memE n l :=
      (primrec_memE (α := ℕ × List ℕ) Primrec.fst Primrec.snd).to_comp
    have memK : Computable₂ fun (k : List MTok × List ℕ) (l : List (List MTok × List ℕ)) => memE k l :=
      (primrec_memE (α := (List MTok × List ℕ) × List (List MTok × List ℕ)) Primrec.fst Primrec.snd).to_comp
    have hz1 : Computable fun w : (VArg × Cols.ColRow) × (ℕ × ℕ) => w.2.2 := Computable.snd.comp Computable.snd
    have hz2 : Computable fun w : (VArg × Cols.ColRow) × (ℕ × ℕ) => w.1.1.2.2.2.1.map Prod.fst :=
      hcs.comp (Computable.fst.comp Computable.fst)
    have q2 : Computable₂ fun (z : VArg × Cols.ColRow) (t : ℕ × ℕ) => memE t.2 (z.1.2.2.2.1.map Prod.fst) :=
      (mem.comp hz1 hz2).to₂
    have q : Computable₂ fun (x : VArg) (r : Cols.ColRow) =>
        memE (r.1, r.2.1) (reqRowKeys (layShape x.2.1.1 x.2.1.2) x.2.2
          (OddPal.oddLeafD ((cycOf x.1.1.1 x.1.1.2).getD default))) &&
        r.2.2.all fun t => memE t.2 (x.2.2.2.1.map Prod.fst) :=
      (Primrec.and.to_comp.comp (memK.comp (Computable.pair (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd)) :
          Computable fun z : VArg × Cols.ColRow => (z.2.1, z.2.2.1)) (hrk.comp Computable.fst))
        (comp_all (Computable.snd.comp (Computable.snd.comp Computable.snd) :
          Computable fun z : VArg × Cols.ColRow => z.2.2.2) q2) :).to₂
    exact comp_all hrows q
  have hlets : Computable fun x : VArg => x.2.1.2.lets := (GPart.lets_primrec.to_comp.comp hg :)
  have hfac : Computable fun x : VArg => x.2.1.2.fac := (GPart.fac_primrec.to_comp.comp hg :)
  have hrules : Computable fun x : VArg => x.2.1.2.rules := (GPart.rules_primrec.to_comp.comp hg :)
  have hwraps : Computable fun x : VArg => x.2.1.2.wraps := (GPart.wraps_primrec.to_comp.comp hg :)
  have hans : Computable fun x : VArg => x.2.1.2.ans := (GPart.ans_primrec.to_comp.comp hg :)
  have houter : Computable fun x : VArg => x.2.1.2.outer := (GPart.outer_primrec.to_comp.comp hg :)
  have hAL : Computable fun x : VArg => allLets x.2.1.2.fac := (pr_allLets.to_comp.comp hfac :)
  have hAR : Computable fun x : VArg => allRules x.2.1.2.fac := (allRules_primrec.to_comp.comp hfac :)
  have f35 : Computable fun x : VArg => x.2.1.2.lets.all fun ℓ => memE ℓ.1 (allLets x.2.1.2.fac) := by
    have m : Computable₂ fun (a : LetC) (l : List LetC) => memE a l :=
      (primrec_memE (α := LetC × List LetC) Primrec.fst Primrec.snd).to_comp
    exact comp_all hlets (m.comp (Computable.fst.comp Computable.snd) (hAL.comp Computable.fst) :
      Computable fun z : VArg × GLetC => memE z.2.1 (allLets z.1.2.1.2.fac)).to₂
  have f36 : Computable fun x : VArg => x.2.1.2.rules.all fun r => memE r.1 (allRules x.2.1.2.fac) := by
    have m : Computable₂ fun (a : RuleC) (l : List RuleC) => memE a l :=
      (primrec_memE (α := RuleC × List RuleC) Primrec.fst Primrec.snd).to_comp
    exact comp_all hrules (m.comp (Computable.fst.comp Computable.snd) (hAR.comp Computable.fst) :
      Computable fun z : VArg × RulC => memE z.2.1 (allRules z.1.2.1.2.fac)).to₂
  have f37 : Computable fun x : VArg => x.2.1.2.wraps.all fun wr => decide (wr.1 < x.2.1.2.lets.length) &&
      decide (wr.2.1 ≤ x.2.1.1.dims.length) :=
    comp_all hwraps (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.list_length.comp (hlets.comp Computable.fst))) (Primrec.nat_le.decide.to_comp.comp
        (Computable.fst.comp (Computable.snd.comp Computable.snd)) (hdl.comp Computable.fst)) :
      Computable fun z : VArg × WrapC => decide (z.2.1 < z.1.2.1.2.lets.length) &&
        decide (z.2.2.1 ≤ z.1.2.1.1.dims.length)).to₂
  have f38 : Computable fun x : VArg => decide (x.2.1.2.lets.length ≤ 2 * x.2.1.2.fac.length) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hlets)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.list_length.comp hfac))
  have f39 : Computable fun x : VArg => decide (x.2.1.2.basis.length = x.2.1.1.kdim) :=
    Primrec.eq.decide.to_comp.comp (Computable.list_length.comp (GPart.basis_primrec.to_comp.comp hg)) hk
  have f40 : Computable fun x : VArg =>
      decide (x.2.1.2.wraps.length ≤ x.2.1.2.lets.length * (x.2.1.1.dims.length + 1)) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hwraps)
      (Primrec.nat_mul.to_comp.comp (Computable.list_length.comp hlets) (Computable.succ.comp hdl))
  have f41 : Computable fun x : VArg => decide (x.2.1.2.rules.length ≤ (allRules x.2.1.2.fac).length) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hrules) (Computable.list_length.comp hAR)
  have f42 : Computable fun x : VArg => outerRowsB x.1.1.2.n (printedPeriod x.1.1.2) x.2.1.2 :=
    (pr_outerRowsB.to_comp.comp (Computable.pair (Computable.pair hn hper) hg) :)
  have f43 : Computable fun x : VArg => x.2.1.2.outer.all fun o => decide (o.2.1.length = x.2.1.1.kdim) &&
      decide (o.2.2.length = x.2.1.1.kdim) :=
    comp_all houter (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp
      (Computable.fst.comp (Computable.snd.comp Computable.snd))) (hk.comp Computable.fst))
      (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd))) (hk.comp Computable.fst)) :
      Computable fun z : VArg × OuterC => decide (z.2.2.1.length = z.1.2.1.1.kdim) &&
        decide (z.2.2.2.length = z.1.2.1.1.kdim)).to₂
  have f44 : Computable fun x : VArg => decide (x.2.1.2.ans.length ≤ 3 * x.2.1.2.brg.length ^ 2) :=
    Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp hans) (Primrec.nat_mul.to_comp.comp
      (Computable.const 3) (Primrec.nat_pow.to_comp.comp (Computable.list_length.comp
        (GPart.brg_primrec.to_comp.comp hg)) (Computable.const 2)))
  have f45 : Computable fun x : VArg => x.2.1.2.ans.all fun a => decide (a.1.length ≤ 4) &&
      decide (a.2.1.length ≤ x.2.1.2.fac.length) :=
    comp_all hans (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp
      (Computable.fst.comp Computable.snd)) (Computable.const 4)) (Primrec.nat_le.decide.to_comp.comp
        (Computable.list_length.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (Computable.list_length.comp (hfac.comp Computable.fst))) :
      Computable fun z : VArg × AnsC => decide (z.2.1.length ≤ 4) && decide (z.2.2.1.length ≤ z.1.2.1.2.fac.length)).to₂
  have f46 : Computable fun x : VArg => x.2.1.2.rules.all fun r => decide (r.2.1.1.length = 1) :=
    comp_all hrules (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp (Computable.fst.comp
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))) (Computable.const 1) :
      Computable fun z : VArg × RulC => decide (z.2.2.1.1.length = 1)).to₂
  have f47 : Computable fun x : VArg => x.2.1.2.ans.all fun a => decide (a.2.2.1.1.length ≤ 1) :=
    comp_all hans (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp (Computable.fst.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))) (Computable.const 1) :
      Computable fun z : VArg × AnsC => decide (z.2.2.2.1.1.length ≤ 1)).to₂
  have f48 : Computable fun x : VArg => proofBoundsB x.1.2 x.2.1.2 := (pr_proofBoundsB.to_comp.comp hdZ hg :)
  have A := Primrec.and.to_comp
  exact (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp
    (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp
    (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp
    (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp f1 f2) f3) f4) f5) f6) f7) f8) f9) f10) f11) f12) f13) f14) f15)
    f16) f17) f18) f19) f20) f21) f22) f23) f24) f25) f26) f27) f28) f29) f30) f31) f32) f33) f34) f35) f36) f37)
    f38) f39) f40) f41) f42) f43) f44) f45) f46) f47) f48).of_eq fun _ => rfl

end SymPlGH.Paper.PrintedRows
