module

public import SymPlGH.Paper.Section44WithinBoundsNorm
public import SymPlGH.Paper.Section44WithinBoundsVB1Comp

/-!
# The bound on the shapes within the bounds is computable

The bound `withinBnd c w` of Theorem 44.4 on the size of a valid certificate within the bounds is a computable
function of the code and the certificate of Lemma 45.1 (`withinBnd_computable`): its base quantities are primitive
recursive in the order and the period, or computable through the integers of the matrices (`matsN0`,
`slotSizeB`), the cyclic datum and the length of row 26, and each later stage is the largest value of a computable
function over the values of bounded size of the earlier stage (`maxEnum_computable`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

/-- The arguments of the bound: the code and the certificate of Lemma 45.1. -/
abbrev WBArg := SheetCode × PrimCert

section Comp

variable {f g : WBArg → ℕ}

theorem wbAdd (hf : Computable f) (hg : Computable g) : Computable fun p => f p + g p :=
  Primrec.nat_add.to_comp.comp hf hg

theorem wbMul (hf : Computable f) (hg : Computable g) : Computable fun p => f p * g p :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem wbPow (hf : Computable f) (hg : Computable g) : Computable fun p => f p ^ g p :=
  Primrec.nat_pow.to_comp.comp hf hg

theorem wbNum (k : ℕ) : Computable fun _ : WBArg => k := Computable.const k

theorem wbOrd : Computable fun p : WBArg => p.2.n := primCert_n_primrec.to_comp.comp Computable.snd

theorem wbPer : Computable fun p : WBArg => printedPeriod p.2 := printedPeriod_primrec.to_comp.comp Computable.snd

theorem cn {F : ℕ → ℕ} (h : Primrec F) : Computable fun p : WBArg => F p.2.n := h.to_comp.comp wbOrd

theorem cnl {F : ℕ → ℕ → ℕ} (h : Primrec₂ F) : Computable fun p : WBArg => F p.2.n (printedPeriod p.2) :=
  h.to_comp.comp wbOrd wbPer

end Comp

/-- `maxEnum_computable` with the function computable at another encoding of the code type. -/
theorem maxEnum_computable_of_eq {α : Type} [Primcodable α] (τ : Ty) {inst : Primcodable τ.denote}
    (h : Ty.instPrimcodable τ = inst) {f : α → τ.denote → ℕ}
    (hf : @Computable (α × τ.denote) ℕ (@Primcodable.prod _ _ _ inst) _ fun p => f p.1 p.2) {n : α → ℕ}
    (hn : Computable n) : Computable fun a => maxEnum τ (f a) (n a) := by
  subst h
  exact maxEnum_computable τ hf hn

theorem sglT_primcodable :
    Ty.instPrimcodable sglT = (inferInstance : Primcodable (Shape × GPart × Cols.ColsLayout)) := by
  simp only [sglT, Ty.instPrimcodable, Ty.primcodable]

/-- The size of a value is computable at another encoding of the code type. -/
theorem tyNorm_computable_of_eq (τ : Ty) {inst : Primcodable τ.denote} (h : Ty.instPrimcodable τ = inst) :
    @Computable τ.denote ℕ inst _ (tyNorm τ) := by
  subst h
  exact (tyNorm_primrec τ).to_comp

theorem rowKeys_primcodable :
    Ty.instPrimcodable (.list rowKeyT) = (inferInstance : Primcodable (List (List MTok × List ℕ))) := by
  simp only [rowKeyT, Prog.mtokT, Ty.instPrimcodable, Ty.primcodable]
  try rfl

theorem qKeys_primcodable :
    Ty.instPrimcodable (.list qKeyT) = (inferInstance : Primcodable (List (List ℕ × List ℕ))) := by
  simp only [qKeyT, Ty.instPrimcodable, Ty.primcodable]
  try rfl

theorem extras_primcodable :
    Ty.instPrimcodable (.list Prog.extraT) = (inferInstance : Primcodable (List (List MTok × List MTok))) := by
  simp only [Prog.extraT, Prog.mtokT, Ty.instPrimcodable, Ty.primcodable]
  try rfl

theorem bNu_c : Computable fun p : WBArg => bNu p.2 := cn nuNum_primrec
theorem bF_c : Computable fun p : WBArg => bF p.2 := wbPow bNu_c (wbNum 2)
theorem bFo_c : Computable fun p : WBArg => bFo p.2 := wbPow (cnl lCut_primrec) (wbPow bNu_c (wbNum 2))
theorem bDl_c : Computable fun p : WBArg => bDl p.2 := wbAdd (cn nRem_primrec) (wbNum 2)
theorem bDm_c : Computable fun p : WBArg => bDm p.2 := wbAdd (cn dEx_primrec) (cn dRem_primrec)

theorem bRA_c : Computable fun p : WBArg => bRA p.2 := by
  have hf : Computable fun x : WBArg × (Ty.list .nat).denote => tyNorm (.list ruleCT) (allRules x.2) :=
    ((tyNorm_primrec (.list ruleCT)).comp (allRules_primrec.comp Primrec.snd)).to_comp
  exact maxEnum_computable (.list .nat) (f := fun _ fac => tyNorm (.list ruleCT) (allRules fac)) hf
    (wbMul bF_c (wbAdd bFo_c (wbNum 1)))

theorem bAns_c : Computable fun p : WBArg => bAns p.2 := wbMul (wbNum 3) (wbPow bNu_c (wbNum 2))
theorem bO_c : Computable fun p : WBArg => bO p.2 :=
  wbAdd (wbAdd (wbAdd (wbAdd (wbNum 2) (wbMul (wbNum 4) bF_c)) bRA_c) (wbMul (wbNum 2) bAns_c)) (wbMul (wbNum 2) bNu_c)
theorem bOD_c : Computable fun p : WBArg => bOD p.2 :=
  wbAdd (wbAdd (wbAdd (wbAdd (cn dLeg_primrec) (cnl dGrade_primrec)) (cnl dRel_primrec)) (cn dCarried_primrec))
    (cn dConn_primrec)
theorem bLS_c : Computable fun p : WBArg => bLS p.2 := wbAdd (wbAdd bNu_c bDm_c) bOD_c
theorem bNO_c : Computable fun p : WBArg => bNO p.2 := wbAdd bDl_c bO_c
theorem bWS_c : Computable fun p : WBArg => bWS p.2 := wbAdd (wbNum 1) (wbPow bLS_c (wbNum 6))
theorem bPS_c : Computable fun p : WBArg => bPS p.2 := wbAdd (wbNum 1) (wbPow (wbAdd bLS_c (wbNum 1)) (wbNum 2))
theorem bWn_c : Computable fun p : WBArg => bWn p.2 := wbMul (wbMul (wbNum 2) bF_c) (wbAdd bDl_c (wbNum 1))
theorem bGS_c : Computable fun p : WBArg => bGS p.2 :=
  wbAdd (wbAdd (wbAdd (wbAdd (wbMul (wbNum 8) bF_c) (wbMul bWn_c bWS_c)) (wbMul bRA_c (wbAdd bPS_c (wbNum 3))))
    (wbMul bAns_c (wbAdd bPS_c (wbNum 3)))) bNu_c
theorem bM_c : Computable fun p : WBArg => bM p.1 p.2 :=
  wbAdd (wbAdd (wbAdd (wbAdd matsN0_computable bNu_c) (wbMul (wbMul (wbNum 2) bNu_c) bO_c)) bGS_c) bWn_c

theorem bUC_c : Computable fun p : WBArg => bUC p.2 := by
  have hf : Computable fun x : WBArg × (Ty.prod .nat .nat).denote =>
      tyNorm (.list (.list Prog.numT)) (unitCol x.2.1 x.2.2) :=
    ((tyNorm_primrec (.list (.list Prog.numT))).comp (unitCol_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).to_comp
  exact maxEnum_computable (.prod .nat .nat) (f := fun _ q => tyNorm (.list (.list Prog.numT)) (unitCol q.1 q.2))
    hf (wbMul (wbNum 2) bNu_c)

theorem bLit_c : Computable fun p : WBArg => bLit p.1 p.2 :=
  (tyNorm_primrec (.list (.list (.list Prog.numT)))).to_comp.comp litConsts_computable

theorem bLL_c : Computable fun p : WBArg => bLL p.2 := lenListed_computable.comp wbOrd wbPer

theorem bShape1_c : Computable fun p : WBArg => bShape1 p.1 p.2 := by
  have hM := bM_c
  have hSB : Computable fun p : WBArg => slotSizeB p.1 p.2 := slotSizeB_computable
  have hR := cn nRem_primrec
  unfold bShape1
  exact wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbMul bDl_c (wbAdd bDm_c (wbNum 1))) (wbNum 2))
    (wbMul hM (wbAdd (wbAdd (wbAdd (wbAdd (wbMul (wbNum 2) hSB) bUC_c) bLit_c) (wbNum 1)) (wbNum 1))))
    (wbMul (wbNum 2) (wbAdd (wbMul (wbNum 2) (wbAdd hM (wbNum 1))) (wbNum 1))))
    (wbMul (wbNum 2) (wbAdd (wbMul hR (wbAdd hM (wbNum 1))) (wbNum 1))))
    (wbMul (cn nRk_primrec) (wbAdd (wbAdd (wbAdd (wbMul (wbNum 2) hR) (wbAdd (wbMul (wbNum 6) bLL_c) (wbNum 1))) hM)
      (wbNum 1))))
    (wbMul (wbAdd hR (wbNum 1)) (wbAdd (wbMul hR (wbAdd (wbMul (wbPow (wbNum 2) (wbMul (wbNum 2) (cn nPrime_primrec)))
      (wbAdd (wbAdd (wbAdd hR (wbAdd (wbMul (wbNum 6) (cn nCmp_primrec)) (wbNum 1))) hM) (wbNum 1))) (wbNum 1))) (wbNum 1))))
    (wbMul (wbAdd (wbNum 2) (wbMul bNu_c (pr_vb4Sum.to_comp.comp (cn dEx_primrec) bLL_c)))
      (wbAdd (wbAdd (wbAdd (wbMul (wbNum 6) bLL_c) (wbNum 2)) hM) (wbNum 1)))) bNu_c)
    (wbMul (wbNum 2) (wbMul (wbAdd bDl_c (wbNum 1)) (wbAdd (wbMul bNu_c (wbAdd hM (wbNum 1))) (wbNum 1))))

theorem bG_c : Computable fun p : WBArg => bG p.1 p.2 := by
  have hM := bM_c
  have hP : Computable fun p : WBArg => (bNO p.2 + 1) + bPS p.2 * (lRel p.2.n (printedPeriod p.2) * (bDl p.2 + 1) +
      bM p.1 p.2 + 1) :=
    wbAdd (wbAdd bNO_c (wbNum 1)) (wbMul bPS_c (wbAdd (wbAdd (wbMul (cnl lRel_primrec) (wbAdd bDl_c (wbNum 1))) hM)
      (wbNum 1)))
  unfold bG
  exact wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbMul bF_c (wbAdd bFo_c (wbNum 1)))
    (wbMul bO_c (wbAdd (wbAdd bOD_c (wbMul (wbNum 2) (wbMul bNu_c (wbAdd hM (wbNum 1))))) (wbNum 1))))
    (wbMul bNu_c (wbAdd hM (wbNum 1))))
    (wbMul (wbMul (wbNum 2) bF_c) (wbAdd (wbAdd (wbAdd bF_c (wbMul (wbNum 2) bNO_c)) (wbMul (wbNum 4) hM)) (wbNum 1))))
    (wbMul bWn_c (wbAdd (wbAdd (wbAdd (wbMul (wbNum 2) bF_c) bDl_c) (wbMul bWS_c (wbAdd (wbAdd (wbMul (cnl lCj_primrec)
      (wbAdd bDl_c (wbNum 1))) hM) (wbNum 1)))) (wbNum 1))))
    (wbMul bRA_c (wbAdd (wbAdd (wbAdd bRA_c hP) (wbMul (wbNum 3) hM)) (wbNum 1))))
    (wbMul bAns_c (wbAdd (wbAdd (wbAdd (wbAdd (wbMul (wbNum 4) (wbAdd bNO_c (wbNum 1))) (wbAdd (cnl lGw_primrec) bF_c)) hP)
      (wbMul (wbNum 3) hM)) (wbNum 1))))
    (wbMul bNu_c (wbAdd (wbAdd (wbAdd (wbMul (wbNum 2) hM) bNu_c) (wbMul (wbNum 2) bNO_c)) (wbNum 1)))

theorem ccOf_c : Computable fun p : WBArg => ccOf p.1 p.2 :=
  Computable.option_getD cycOf_primrec.to_comp (Computable.const default)

theorem bLay_c : Computable fun p : WBArg => bLay p.1 p.2 := by
  have hM := bM_c
  have ht : Computable fun p : WBArg => (ccOf p.1 p.2).1 := Computable.fst.comp ccOf_c
  unfold bLay
  exact wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbMul (wbNum 2) hM) (wbMul (wbNum 2) (wbAdd hM (wbNum 3))))
    (wbMul bNu_c (wbAdd hM (wbNum 1)))) (wbMul (wbNum 2) (wbAdd (wbAdd (wbAdd bNO_c (wbNum 1)) hM) (wbNum 1))))
    (wbMul (wbAdd (cnl nRep_primrec) (wbNum 1)) (wbAdd (wbAdd hM (wbMul (cnl lRep_primrec) (wbAdd bNO_c (wbNum 1))))
      (wbNum 1)))) (wbMul (wbNum 2) (wbPow (wbNum 2) (wbAdd ht (wbNum 1)))))
    (wbMul (wbNum 2) (wbAdd (wbAdd (wbMul (wbNum 2) hM) (wbNum 4)) (wbNum 1)))

theorem bStage1_c : Computable fun p : WBArg => bStage1 p.1 p.2 := wbAdd (wbAdd bShape1_c bG_c) bLay_c

theorem wbLeaves_c : Computable fun p : WBArg => wbLeaves p.1 p.2 :=
  OddPal.Prog.oddLeafD_computable.comp (Computable.option_getD cycOf_primrec.to_comp (Computable.const default))

/-- The arguments of the rows asked for. -/
theorem rowKeyArg_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    (((layShape x.2.1 x.2.2.1, x.2.2.2), wbLeaves x.1.1 x.1.2) : RowKeyArg) :=
  ((layShape_computable.comp (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
    Computable.snd))).pair (Computable.snd.comp (Computable.snd.comp Computable.snd))).pair
    (wbLeaves_c.comp Computable.fst)

theorem rowKeys_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    reqRowKeys (layShape x.2.1 x.2.2.1) x.2.2.2 (wbLeaves x.1.1 x.1.2) :=
  Computable.comp (f := fun y : RowKeyArg => reqRowKeys y.1.1 y.1.2 y.2)
    (g := fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
      (((layShape x.2.1 x.2.2.1, x.2.2.2), wbLeaves x.1.1 x.1.2) : RowKeyArg)) reqRowKeys_computable rowKeyArg_c

theorem rowKeysNorm_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    tyNorm (.list rowKeyT) (reqRowKeys (layShape x.2.1 x.2.2.1) x.2.2.2 (wbLeaves x.1.1 x.1.2)) :=
  Computable.comp (f := tyNorm (.list rowKeyT)) (g := fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    reqRowKeys (layShape x.2.1 x.2.2.1) x.2.2.2 (wbLeaves x.1.1 x.1.2))
    (tyNorm_computable_of_eq (.list rowKeyT) rowKeys_primcodable) rowKeys_c

/-- The size of the rows asked for, as a function of the arguments and of a value of the first stage. -/
def rkF (p : WBArg) (σ : Shape × GPart × Cols.ColsLayout) : ℕ :=
  tyNorm (.list rowKeyT) (reqRowKeys (layShape σ.1 σ.2.1) σ.2.2 (wbLeaves p.1 p.2))

theorem bRK_c : Computable fun p : WBArg => bRK p.1 p.2 := by
  have hf : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) => rkF x.1 x.2 := rowKeysNorm_c
  have h := maxEnum_computable_of_eq sglT sglT_primcodable (f := rkF) hf bStage1_c
  exact h.of_eq fun p => by unfold bRK; rfl

theorem bCols_c : Computable fun p : WBArg => bCols p.2 := wbAdd (cnl nRep_primrec) (wbNum 1)

theorem bTerms_c : Computable fun p : WBArg => bTerms p.1 p.2 :=
  wbAdd ((OddCol.oddLeafN_primrec' Primrec.id).to_comp.comp candInts_computable) (wbNum 1)

theorem bStage2_c : Computable fun p : WBArg => bStage2 p.1 p.2 := by
  have hlen : Computable fun p : WBArg => (wbLeaves p.1 p.2).length := Computable.list_length.comp wbLeaves_c
  unfold bStage2
  exact wbAdd bStage1_c (wbMul (wbAdd (wbAdd (wbAdd (wbNum 1) (wbPow bCols_c (wbNum 2))) (wbMul (wbNum 2) bCols_c)) hlen)
    (wbAdd (wbAdd bRK_c (wbMul bTerms_c (wbAdd (wbMul (wbNum 2) bM_c) (wbNum 1)))) (wbNum 1)))

theorem bGM_c : Computable fun p : WBArg => bGM p.1 p.2 := by
  have hs : Computable fun σ : Shape × GPart × Cols.ColsLayout => tyNorm (.list Prog.genT) (Shape.sharpItems σ.1) :=
    (tyNorm_primrec (.list Prog.genT)).to_comp.comp (Prog.sharpItems_computable.comp Computable.fst)
  have ho : Computable fun σ : Shape × GPart × Cols.ColsLayout => tyNorm (.list Prog.genT) (origGens σ.2.2) :=
    ((tyNorm_primrec (.list Prog.genT)).comp (origGens_primrec.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have hf : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
      tyNorm (.list Prog.genT) (Shape.sharpItems x.2.1) + tyNorm (.list Prog.genT) (origGens x.2.2.2) :=
    Primrec.nat_add.to_comp.comp (hs.comp Computable.snd) (ho.comp Computable.snd)
  exact maxEnum_computable_of_eq sglT sglT_primcodable (f := fun _ σ => tyNorm (.list Prog.genT) (Shape.sharpItems σ.1) +
    tyNorm (.list Prog.genT) (origGens σ.2.2)) hf bStage2_c

theorem bHD_c : Computable fun p : WBArg => bHD p.1 p.2 := by
  have hf : Computable fun x : WBArg × OddPal.Prog.colsLayT.denote => Encodable.encode (x.2 : Cols.ColsLayout) :=
    Computable.encode.comp Computable.snd
  exact maxEnum_computable OddPal.Prog.colsLayT (f := fun _ lay => Encodable.encode (lay : Cols.ColsLayout)) hf
    bStage2_c

theorem bStage3_c : Computable fun p : WBArg => bStage3 p.1 p.2 :=
  wbAdd (wbAdd bStage2_c (wbMul bGM_c (wbAdd (wbAdd (wbAdd bGM_c bM_c) (wbNum 2)) (wbNum 1))))
    (wbAdd (wbMul (wbNum 2) bHD_c) (wbNum 5))

theorem qKeyArg_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    ((x.1.2, (Shape.fillUniv x.2.1, x.2.2.1), x.2.2.2) : PrimCert × ((Shape × GPart) × Cols.ColsLayout)) :=
  (Computable.snd.comp Computable.fst).pair (((Shape.fillUniv_computable.comp (Computable.fst.comp
    Computable.snd)).pair (Computable.fst.comp (Computable.snd.comp Computable.snd))).pair
    (Computable.snd.comp (Computable.snd.comp Computable.snd)))

theorem qKeys_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    reqQueryKeys x.1.2 (Shape.fillUniv x.2.1) x.2.2.1 x.2.2.2 :=
  Computable.comp (f := fun y : PrimCert × ((Shape × GPart) × Cols.ColsLayout) => reqQueryKeys y.1 y.2.1.1 y.2.1.2 y.2.2)
    (g := fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
      ((x.1.2, (Shape.fillUniv x.2.1, x.2.2.1), x.2.2.2) : PrimCert × ((Shape × GPart) × Cols.ColsLayout)))
    reqQueryKeys_computable qKeyArg_c

/-- The size of the queries asked for, as a function of the arguments and of a value of the third stage. -/
def qkF (p : WBArg) (σ : Shape × GPart × Cols.ColsLayout) : ℕ :=
  tyNorm (.list qKeyT) (reqQueryKeys p.2 (Shape.fillUniv σ.1) σ.2.1 σ.2.2)

theorem qkF_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) => qkF x.1 x.2 :=
  Computable.comp (f := tyNorm (.list qKeyT)) (g := fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    reqQueryKeys x.1.2 (Shape.fillUniv x.2.1) x.2.2.1 x.2.2.2)
    (tyNorm_computable_of_eq (.list qKeyT) qKeys_primcodable) qKeys_c

theorem bQK_c : Computable fun p : WBArg => bQK p.1 p.2 := by
  have h := maxEnum_computable_of_eq sglT sglT_primcodable (f := qkF) qkF_c bStage3_c
  exact h.of_eq fun p => by unfold bQK; rfl

theorem idsArg_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    ((x.1, (x.2.1, x.2.2.1), x.2.2.2) : IdsArg) :=
  Computable.fst.pair (((Computable.fst.comp Computable.snd).pair (Computable.fst.comp (Computable.snd.comp
    Computable.snd))).pair (Computable.snd.comp (Computable.snd.comp Computable.snd)))

theorem ids_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    reqIdsAll x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 :=
  Computable.comp (f := fun y : IdsArg => reqIdsAll y.1.1 y.1.2 y.2.1.1 y.2.1.2 y.2.2)
    (g := fun x : WBArg × (Shape × GPart × Cols.ColsLayout) => ((x.1, (x.2.1, x.2.2.1), x.2.2.2) : IdsArg))
    reqIdsAll_computable idsArg_c

/-- The size of the identities asked for, as a function of the arguments and of a value of the third stage. -/
def iaF (p : WBArg) (σ : Shape × GPart × Cols.ColsLayout) : ℕ :=
  tyNorm (.list Prog.extraT) (reqIdsAll p.1 p.2 σ.1 σ.2.1 σ.2.2 ++ dimIdsAll (Shape.fillUniv σ.1) σ.2.1)

theorem idsD_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    reqIdsAll x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 ++ dimIdsAll (Shape.fillUniv x.2.1) x.2.2.1 :=
  (Primrec.list_append.to_comp.comp ids_c (dimIdsAll_primrec.to_comp.comp (Computable.pair
    (Shape.fillUniv_computable.comp (Computable.fst.comp Computable.snd))
    (Computable.fst.comp (Computable.snd.comp Computable.snd)))) :)

theorem iaF_c : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) => iaF x.1 x.2 :=
  Computable.comp (f := tyNorm (.list Prog.extraT)) (g := fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
    reqIdsAll x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 ++ dimIdsAll (Shape.fillUniv x.2.1) x.2.2.1)
    (tyNorm_computable_of_eq (.list Prog.extraT) extras_primcodable) idsD_c

theorem bIA_c : Computable fun p : WBArg => bIA p.1 p.2 := by
  have h := maxEnum_computable_of_eq sglT sglT_primcodable (f := iaF) iaF_c bStage3_c
  exact h.of_eq fun p => by unfold bIA; rfl

/-- **The bound on the shapes within the bounds is computable.** -/
theorem withinBnd_computable : Computable₂ withinBnd :=
  wbAdd (wbAdd bStage3_c (wbMul bQK_c (wbAdd bQK_c (wbNum 1)))) (wbMul bIA_c (wbAdd bIA_c (wbNum 1)))

end SymPlGH.Paper.PrintedRows
