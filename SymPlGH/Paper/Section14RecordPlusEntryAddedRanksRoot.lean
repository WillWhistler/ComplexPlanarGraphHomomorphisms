module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksNodes

/-!
# The sites of `D⁺` with readers on the added legs, flagged at the root (Lemma 14.37)

At the root of a record, the sites of the comparison of `D⁺` with readers on the added legs and the evaluation
expression refine those of `D⁺` along the flags of the new variables of the expansion
(`siteFrom_plusWith_addStarts_refF`): the public variables of `D⁺` go in order to the variables of the expansion with
readers on the added legs at the same leaves, and the added positions of the evaluation expression go in order to the
new variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Q : PlusData} (Cat : PlusCatalogue Q) (Ev : EvalData (P := Q)) (K : RecordKit) (r : Record)

/-- A target leg of a fixed tensor with readers on the added legs. -/
theorem legTgt_fixed (starts : ℕ → ℕ → ℕ → Bool) {i t : ℕ} {s g : List ℕ}
    (he : r.exprs.getD i (.cup 0) = .fixed t s g ∨ r.exprs.getD i (.cup 0) = .fixedMap t s g)
    (hk : (Cat.fixed t (legWord r.program s) (legWord r.program g)).isSome) (k : ℕ) (a : Letter)
    (hkl : k < (Cat.flatW (legWord r.program g)).length) :
    LegTgt (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i 0 ((Cat.flatW (legWord r.program s)).length + k) a)
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i 0
        ((Cat.flatW (legWord r.program s)).length + k) a) :=
  ⟨stdLegS_legUp Cat K r starts _ _ _ a, legOne_stdLegS Cat r.program _ _ _ _ _ a,
    legOne_stdLegS Cat r.program _ _ _ _ _ a, isReadLeg_addStarts_fixed Cat K r starts he hk k a hkl⟩

/-- **The sites of the comparison of `D⁺` with readers on the added legs refine those of `D⁺` along the new
variables** at the root of a record, the island sites being those with the bank start at the forced coupons `fc`. -/
theorem siteFrom_plusWith_addStarts_refF {d : ℕ} (starts : ℕ → ℕ → ℕ → Bool) (fc : Fin Q.R.signature.coupons → Bool)
    (c₁ : Fin d) (L : ℕ → Prop)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin Q.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr Q.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr Q.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hc : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars Q.X (Cat.plusProgram r.program) (Record.plusWith Cat starts K r).2).isSome)
    (hEp : (CExpr.expandVars Q.X (Cat.plusProgram r.program)
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2).isSome) :
    ∃ emb, SiteRefF (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusWith Cat starts K r).2
        (Record.evalWith Cat Ev K starts r).2)
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2) emb
      (varFlags (Record.plusWith Cat starts K r).2 (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2) := by
  obtain ⟨H1, H2⟩ := jointFrom_refF Cat K Ev r (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts)
    (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) (islandSitesB fc c₁)
    (r.exprLegs K) (fun i env => evalNode_addStarts Cat Ev K r starts (r.exprLegs K) i env)
    (fun i t s g he hk => ⟨fun o a ho => (stdLegS_addStarts_eq Cat K r starts (bwdOut_fixed_zero Cat K r he ho) a).symm,
      fun k a hkl => legTgt_fixed Cat K r starts he hk k a hkl⟩)
    (fun i t w env env' c c' c'' hi h1 h2 h3 => islandSitesB_detached_refF Cat K Ev r fc c₁ starts hK hfc hfcE hfcR
      hwire hlen hi h1 h2 h3)
    r.exprs 0 ([], [], []) ([], [], []) (by simp) rfl rfl rfl rfl (fun j c c' sx sp h => by simp at h)
  have hcp := plusFrom_root_addStarts Cat K r starts hc
  have hc0 := plusFrom_root_of_isSome Cat K r starts hc
  have hv := evalFrom_root_of_isSome Cat Ev K r starts hc'
  have hvp : (evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some (Record.evalWith Cat Ev K starts r).2 := by
    rw [← jointFrom_snd Cat Ev K _ (islandSitesB fc c₁) r (r.exprLegs K) r.exprs 0 ([], [], []), ← H1, jointFrom_snd]
    exact hv
  have h1 := siteFrom_root Cat Ev K _ (islandSitesB fc c₁) Q.X (Cat.plusProgram r.program) L r (r.exprLegs K) hc0 hv hE
  have h2 := siteFrom_root Cat Ev K _ (islandSitesB fc c₁) Q.X (Cat.plusProgram r.program) L r (r.exprLegs K) hcp hvp
    hEp
  refine H2 r.rootNode _ _ _ _ ?_ ?_ h1 h2
  · rw [jointFrom_fst]; exact hc0
  · rw [jointFrom_fst]; exact hcp

end SymPlGH.Paper.Section14Record
