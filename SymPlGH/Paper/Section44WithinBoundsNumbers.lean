module

public import SymPlGH.Paper.Section44WithinBoundsVB1

/-!
# The printed integers of rows 13 to 26 are computable

The integers of the case (4) of Table 45.bounds, and the bounds of rows 13 to 26 that `PrintedRows13to26` uses, are
primitive recursive or computable functions of the order `n` and the period `ℓ`. They enter the finite list of
Theorem 44.4, which is written down from the bounds before any sentence is decided.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile.Bal

theorem nPrime_primrec : Primrec nPrime := Primrec.nat_pow.comp Primrec.id (Primrec.const 4)

theorem nuNum_primrec : Primrec nuNum :=
  Primrec.nat_pow.comp nPrime_primrec (Primrec.nat_mul.comp (Primrec.const 2) nPrime_primrec)

theorem nP_primrec : Primrec nP :=
  Primrec.nat_pow.comp (Primrec.nat_mul.comp nuNum_primrec nPrime_primrec) (Primrec.const 3)

theorem nMat_primrec : Primrec nMat :=
  Primrec.nat_mul.comp nuNum_primrec (Primrec.nat_pow.comp nP_primrec (Primrec.const 2))

theorem nZ_primrec : Primrec nZ :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) nPrime_primrec)
    (Primrec.nat_pow.comp nP_primrec (Primrec.const 2))

theorem nCmp_primrec : Primrec nCmp :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) nPrime_primrec) (Primrec.const 2)

theorem nRem_primrec : Primrec nRem :=
  Primrec.nat_pow.comp (Primrec.const 2)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) nPrime_primrec) (Primrec.const 1))

theorem dRem_primrec : Primrec dRem :=
  Primrec.nat_mul.comp (Primrec.nat_pow.comp nP_primrec (Primrec.nat_mul.comp (Primrec.const 2) nPrime_primrec))
    nZ_primrec

theorem dEx_primrec : Primrec dEx :=
  Primrec.nat_add.comp (Primrec.nat_add.comp nuNum_primrec nZ_primrec)
    (Primrec.nat_pow.comp nZ_primrec (Primrec.const 2))

theorem nRep_primrec : Primrec₂ nRep := by
  have hn : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hl : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hfact : Primrec fun x : ℕ × ℕ => (nPrime x.1).factorial :=
    (factF_primrec.comp (nPrime_primrec.comp hn)).of_eq fun x => factF_eq _
  have htot : Primrec fun x : ℕ × ℕ => Nat.totient (2 * x.2) :=
    (phiC_primrec.comp (Primrec.nat_mul.comp (Primrec.const 2) hl)).of_eq fun x => phiC_eq _
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_pow.comp hfact (Primrec.const 2))
      (Primrec.nat_pow.comp (Primrec.const 2) (nuNum_primrec.comp hn)))
    (Primrec.nat_pow.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (nPrime_primrec.comp hn)) htot)
      (Primrec.nat_pow.comp (nMat_primrec.comp hn) (Primrec.const 2))))).to₂

theorem lPre_primrec : Primrec₂ lPre :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 9) Primrec.snd)
    (Primrec.nat_pow.comp (Primrec.const 2) nRep_primrec)).to₂

theorem lCut_primrec : Primrec₂ lCut :=
  (Primrec.nat_max.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp lPre_primrec (Primrec.const 2))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (nuNum_primrec.comp Primrec.fst))
      (Primrec.const 1)))).to₂

theorem nRk_primrec : Primrec nRk :=
  Primrec.nat_pow.comp (Primrec.nat_mul.comp nRem_primrec dRem_primrec) (Primrec.const 2)

theorem nVar_primrec : Primrec nVar :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) nuNum_primrec)
    (Primrec.nat_pow.comp dEx_primrec (Primrec.const 2))

theorem lRep_primrec : Primrec₂ lRep :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)
    (Primrec.nat_pow.comp (Primrec.const 2) nRep_primrec)).to₂

theorem printedPeriod_primrec : Primrec printedPeriod := by
  have ht : Primrec fun w : SymPlGH.Decision.Branch.PrimCert => 2 ^ w.t :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.const 4) ht).of_eq fun _ => rfl


section Lengths

open SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut

theorem conjLen_primrec : Primrec fun p : ℕ × ℕ × ℕ => conjLen p.1 p.2.1 p.2.2 := by
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hc : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hq : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (gradeWireLen_primrec.comp (Primrec.pair hk hc))) (Primrec.nat_mul.comp (Primrec.const 2) hq)) (Primrec.const 3)

theorem relLen_primrec : Primrec fun p : ℕ × ℕ × ℕ × ℕ => relLen p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hk : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hc : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hd : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hl : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ho := ordLen_primrec.comp (Primrec.pair hk hc)
  have hg := gradeWireLen_primrec.comp (Primrec.pair hk hc)
  unfold relLen
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_max.comp (Primrec.nat_mul.comp (Primrec.const 2) ho) hl) hg))
    (Primrec.nat_mul.comp (Primrec.const 2) hk)) (Primrec.const 1))
    (Primrec.nat_mul.comp hd (Primrec.nat_add.comp hc (Primrec.nat_mul.comp (Primrec.const 2) hk)))

theorem fixLenClosed_primrec : Primrec fun p : ℕ × ℕ × ℕ × ℕ => fixLenClosed p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hk : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hc : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hq : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hS := inStrLen_primrec' hk hc
  have hd := derLen_primrec.comp (Primrec.pair hk (Primrec.pair hc hS))
  have hr := relLen_primrec.comp (Primrec.pair hk (Primrec.pair hc (Primrec.pair hd hS)))
  have hj := conjLen_primrec.comp (Primrec.pair hk (Primrec.pair hc hq))
  have ho := ordLen_primrec.comp (Primrec.pair hk hc)
  have ha : Primrec fun p : ℕ × ℕ × ℕ × ℕ => answerLetters p.2.2.2 (inStrLen p.1 p.2.1) :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hp (Primrec.const 4)) (Primrec.nat_add.comp hS (Primrec.const 2))
  unfold fixLenClosed fixLen
  exact Primrec.nat_max.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hr)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_pow.comp hj ho)))
    (Primrec.nat_max.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.const 1) (redB_primrec' (Primrec.nat_mul.comp (Primrec.const 2) ho)))) hr)
        (Primrec.nat_pow.comp hj (Primrec.nat_mul.comp (Primrec.const 2) ho)))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hp (Primrec.const 4))
        (Primrec.nat_add.comp (Primrec.const 2) (redB_primrec' ha)))
        (Primrec.nat_pow.comp (Primrec.nat_add.comp (Primrec.nat_max.comp hj hr) (Primrec.const 2))
          (Primrec.nat_add.comp ha (Primrec.const 2)))))

theorem lgw_primrec : Primrec₂ lgw := by
  have hk : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hc : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have ha : Primrec fun p : ℕ × ℕ => p.1 ^ 2 := Primrec.nat_pow.comp hk (Primrec.const 2)
  have hca : Primrec fun p : ℕ × ℕ => p.2 ^ (p.1 ^ 2) := Primrec.nat_pow.comp hc ha
  have hn : Primrec fun p : ℕ × ℕ => nnrm p.1 p.2 :=
    Primrec.nat_add.comp hca (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_pow.comp (Primrec.nat_mul.comp ha hca) ha) ha)
      (Primrec.nat_add.comp hca (Primrec.nat_mul.comp (Primrec.nat_pow.comp ha (Primrec.const 2))
        (Primrec.nat_pow.comp hc (Primrec.nat_add.comp ha (Primrec.const 1))))))
  exact (Primrec.nat_mul.comp ha (Primrec.nat_add.comp (Primrec.nat_mul.comp hn
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) (Primrec.const 2))) hca)).to₂

end Lengths

theorem lCj_primrec : Primrec₂ lCj :=
  (conjLen_primrec.comp (Primrec.pair (nuNum_primrec.comp Primrec.fst)
    (Primrec.pair lCut_primrec (nPrime_primrec.comp Primrec.fst)))).to₂

theorem lGw_primrec : Primrec₂ lGw :=
  (lgw_primrec.comp (nuNum_primrec.comp Primrec.fst) lCut_primrec).to₂

theorem lRel_primrec : Primrec₂ lRel :=
  (SymPlGH.Decision.Loops.Cut.relLenClosed_primrec.comp
    (Primrec.pair (nuNum_primrec.comp Primrec.fst) lCut_primrec)).to₂

theorem lFix_primrec : Primrec₂ lFix :=
  (fixLenClosed_primrec.comp (Primrec.pair (nuNum_primrec.comp Primrec.fst) (Primrec.pair lCut_primrec
    (Primrec.pair (nPrime_primrec.comp Primrec.fst) lPre_primrec)))).to₂

theorem gFun_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => gFun p.1.1 p.1.2 p.2 := by
  have hn : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hl : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hm : Primrec fun p : (ℕ × ℕ) × ℕ => p.2 := Primrec.snd
  have hc := nCmp_primrec.comp hn
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.nat_add.comp (Primrec.nat_add.comp hm hc) (Primrec.const 1)))
    (Primrec.nat_mul.comp hc (Primrec.nat_max.comp (lFix_primrec.comp hn hl)
      (Primrec.nat_mul.comp (lCj_primrec.comp hn hl) (Primrec.nat_add.comp (Primrec.nat_add.comp hm
        (Primrec.nat_mul.comp (Primrec.const 2) hc)) (Primrec.const 6))))))
    (Primrec.nat_mul.comp (Primrec.const 2) hm)

theorem lenSeq_primrec : Primrec fun p : (ℕ × ℕ) × ℕ => lenSeq p.1.1 p.1.2 p.2 :=
  (SymPlGH.Decision.Compile.Bal.OddCol.sharpSeq_primrec₂' (Gl := fun (a : ℕ × ℕ) m => gFun a.1 a.2 m)
    (gFun_primrec.of_eq fun _ => rfl).to₂).comp Primrec.fst Primrec.snd

theorem treeBeta_computable : Computable₂ treeBeta := by
  have hK : Computable fun x : (SymPlGH.Algorithm.Language.Ty.prod .nat .nat).denote => nVar x.1 :=
    (nVar_primrec.comp Primrec.fst).to_comp
  have hB : Computable₂ fun (x : (SymPlGH.Algorithm.Language.Ty.prod .nat .nat).denote) (j : ℕ) =>
      lenSeq x.1 x.2 (nRk x.1 + (j + 1)) :=
    (lenSeq_primrec.comp (Primrec.pair Primrec.fst (Primrec.nat_add.comp
      (nRk_primrec.comp (Primrec.fst.comp Primrec.fst)) (Primrec.succ.comp Primrec.snd)))).to_comp
  have h := SymPlGH.Decision.Bounds.treeHeight_computable (σ := .prod .nat .nat) _ _ hK hB
  have h' : Computable fun x : ℕ × ℕ => treeBeta x.1 x.2 :=
    (Primrec.nat_sub.to_comp.comp h (Computable.const 1)).of_eq fun _ => rfl
  exact h'.to₂

theorem lenListed_computable : Computable₂ lenListed :=
  (lenSeq_primrec.to_comp.comp (Computable.pair Computable.id
    (Primrec.nat_add.to_comp.comp (nRk_primrec.to_comp.comp Computable.fst) treeBeta_computable))).to₂

end SymPlGH.Paper.PrintedRows
