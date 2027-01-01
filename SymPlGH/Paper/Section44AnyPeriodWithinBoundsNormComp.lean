module

public import SymPlGH.Paper.Section44WithinBoundsNormComp
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsMatsComp
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsNorm
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1B
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1Comp

/-!
# The norm bound at candidate data of any period is computable

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

section Comp

variable {f g : WBArg → ℕ}

end Comp

theorem bM_cAny : Computable fun p : WBArg => bMAny p.1 p.2 :=
  wbAdd (wbAdd (wbAdd (wbAdd matsN0_computableAny bNu_c) (wbMul (wbMul (wbNum 2) bNu_c) bO_c)) bGS_c) bWn_c

theorem bShape1_cAny : Computable fun p : WBArg => bShape1Any p.1 p.2 := by
  have hM := bM_cAny
  have hSB : Computable fun p : WBArg => slotSizeBAny p.1 p.2 := slotSizeB_computableAny
  have hR := cn nRem_primrec
  unfold bShape1Any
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

theorem bG_cAny : Computable fun p : WBArg => bGAny p.1 p.2 := by
  have hM := bM_cAny
  have hP : Computable fun p : WBArg => (bNO p.2 + 1) + bPS p.2 * (lRel p.2.n (printedPeriod p.2) * (bDl p.2 + 1) +
      bMAny p.1 p.2 + 1) :=
    wbAdd (wbAdd bNO_c (wbNum 1)) (wbMul bPS_c (wbAdd (wbAdd (wbMul (cnl lRel_primrec) (wbAdd bDl_c (wbNum 1))) hM)
      (wbNum 1)))
  unfold bGAny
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

theorem bLay_cAny : Computable fun p : WBArg => bLayAny p.1 p.2 := by
  have hM := bM_cAny
  have ht : Computable fun p : WBArg => (ccOf p.1 p.2).1 := Computable.fst.comp ccOf_c
  unfold bLayAny
  exact wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbAdd (wbMul (wbNum 2) hM) (wbMul (wbNum 2) (wbAdd hM (wbNum 3))))
    (wbMul bNu_c (wbAdd hM (wbNum 1)))) (wbMul (wbNum 2) (wbAdd (wbAdd (wbAdd bNO_c (wbNum 1)) hM) (wbNum 1))))
    (wbMul (wbAdd (cnl nRep_primrec) (wbNum 1)) (wbAdd (wbAdd hM (wbMul (cnl lRep_primrec) (wbAdd bNO_c (wbNum 1))))
      (wbNum 1)))) (wbMul (wbNum 2) (wbPow (wbNum 2) (wbAdd ht (wbNum 1)))))
    (wbMul (wbNum 2) (wbAdd (wbAdd (wbMul (wbNum 2) hM) (wbNum 4)) (wbNum 1)))

theorem bStage1_cAny : Computable fun p : WBArg => bStage1Any p.1 p.2 := wbAdd (wbAdd bShape1_cAny bG_cAny) bLay_cAny

theorem bRK_cAny : Computable fun p : WBArg => bRKAny p.1 p.2 := by
  have hf : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) => rkF x.1 x.2 := rowKeysNorm_c
  have h := maxEnum_computable_of_eq sglT sglT_primcodable (f := rkF) hf bStage1_cAny
  exact h.of_eq fun p => by unfold bRKAny; rfl

theorem bTerms_cAny : Computable fun p : WBArg => bTermsAny p.1 p.2 :=
  wbAdd ((OddCol.oddLeafN_primrec' Primrec.id).to_comp.comp candInts_computableAny) (wbNum 1)

theorem bStage2_cAny : Computable fun p : WBArg => bStage2Any p.1 p.2 := by
  have hlen : Computable fun p : WBArg => (wbLeaves p.1 p.2).length := Computable.list_length.comp wbLeaves_c
  unfold bStage2Any
  exact wbAdd bStage1_cAny (wbMul (wbAdd (wbAdd (wbAdd (wbNum 1) (wbPow bCols_c (wbNum 2))) (wbMul (wbNum 2) bCols_c)) hlen)
    (wbAdd (wbAdd bRK_cAny (wbMul bTerms_cAny (wbAdd (wbMul (wbNum 2) bM_cAny) (wbNum 1)))) (wbNum 1)))

theorem bGM_cAny : Computable fun p : WBArg => bGMAny p.1 p.2 := by
  have hs : Computable fun σ : Shape × GPart × Cols.ColsLayout => tyNorm (.list Prog.genT) (Shape.sharpItems σ.1) :=
    (tyNorm_primrec (.list Prog.genT)).to_comp.comp (Prog.sharpItems_computable.comp Computable.fst)
  have ho : Computable fun σ : Shape × GPart × Cols.ColsLayout => tyNorm (.list Prog.genT) (origGens σ.2.2) :=
    ((tyNorm_primrec (.list Prog.genT)).comp (origGens_primrec.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have hf : Computable fun x : WBArg × (Shape × GPart × Cols.ColsLayout) =>
      tyNorm (.list Prog.genT) (Shape.sharpItems x.2.1) + tyNorm (.list Prog.genT) (origGens x.2.2.2) :=
    Primrec.nat_add.to_comp.comp (hs.comp Computable.snd) (ho.comp Computable.snd)
  exact maxEnum_computable_of_eq sglT sglT_primcodable (f := fun _ σ => tyNorm (.list Prog.genT) (Shape.sharpItems σ.1) +
    tyNorm (.list Prog.genT) (origGens σ.2.2)) hf bStage2_cAny

theorem bHD_cAny : Computable fun p : WBArg => bHDAny p.1 p.2 := by
  have hf : Computable fun x : WBArg × OddPal.Prog.colsLayT.denote => Encodable.encode (x.2 : Cols.ColsLayout) :=
    Computable.encode.comp Computable.snd
  exact maxEnum_computable OddPal.Prog.colsLayT (f := fun _ lay => Encodable.encode (lay : Cols.ColsLayout)) hf
    bStage2_cAny

theorem bStage3_cAny : Computable fun p : WBArg => bStage3Any p.1 p.2 :=
  wbAdd (wbAdd bStage2_cAny (wbMul bGM_cAny (wbAdd (wbAdd (wbAdd bGM_cAny bM_cAny) (wbNum 2)) (wbNum 1))))
    (wbAdd (wbMul (wbNum 2) bHD_cAny) (wbNum 5))

theorem bQK_cAny : Computable fun p : WBArg => bQKAny p.1 p.2 := by
  have h := maxEnum_computable_of_eq sglT sglT_primcodable (f := qkF) qkF_c bStage3_cAny
  exact h.of_eq fun p => by unfold bQKAny; rfl

theorem bIA_cAny : Computable fun p : WBArg => bIAAny p.1 p.2 := by
  have h := maxEnum_computable_of_eq sglT sglT_primcodable (f := iaF) iaF_c bStage3_cAny
  exact h.of_eq fun p => by unfold bIAAny; rfl

/-- **The bound on the shapes within the bounds is computable.** -/
theorem withinBnd_computableAny : Computable₂ withinBndAny :=
  wbAdd (wbAdd bStage3_cAny (wbMul bQK_cAny (wbAdd bQK_cAny (wbNum 1)))) (wbMul bIA_cAny (wbAdd bIA_cAny (wbNum 1)))

end SymPlGH.Paper.PrintedRows

