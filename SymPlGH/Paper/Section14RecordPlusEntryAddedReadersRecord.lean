module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedIslands
public import SymPlGH.Paper.Section14RecordPlusEntryAddedReadersValues
public import SymPlGH.Paper.Section14RecordPlusRunsR1

/-!
# The evaluation expression vanishes off the values of its added readers (Lemma 14.37)

At a record, the expansion `D⁺` with readers on the added legs (`Record.addStarts`) has sites of the comparison with
the evaluation expression refining those of `D⁺` (`siteFrom_plusWith_addStarts_ref`), when the decoders of every
island core read the listed readouts of the expansion with readers on the added legs at outputs carrying a variable.
Hence the evaluation expression vanishes at every private tuple agreeing with a public tuple of `D⁺` at the kept
positions and differing from given values `pv` at an added reader, as soon as the expansion with readers on the added
legs vanishes wherever the label of one of its new readers differs from `pv` (`liftSum_evalWith_eq_zero`): the
hypothesis `hUsome` of the conversion, with the propagation `fun z => some (pv z)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Q : PlusData} (Cat : PlusCatalogue Q) (Ev : EvalData (P := Q)) (K : RecordKit) (r : Record)

theorem legLeaf_addStarts (starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    LegLeaf (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j o a)
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i j o a) := by
  refine ⟨legPiece_stdLegS Cat r.program _ _ i j o a, legPiece_stdLegS Cat r.program _ _ i j o a, ?_⟩
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg Record.addStarts
  split_ifs <;> simp_all [isReadLeg]

theorem stdLegS_addStarts_detached (starts : ℕ → ℕ → ℕ → Bool) {i : ℕ} {t : RTree} {w : ℕ}
    (he : r.exprs.getD i (.cup 0) = .detached t w) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i 0 =
      Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i 0 := by
  funext o a
  refine (stdLegS_addStarts_eq Cat K r starts ?_ a).symm
  unfold Record.bwdOut
  rw [fwdNode_detached_zero r he, Bool.false_and]

/-- **`D⁺` with readers on the added legs has an expansion at the root wherever `D⁺` has one.** -/
theorem plusFrom_root_addStarts (starts : ℕ → ℕ → ℕ → Bool)
    (h : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome) :
    (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none =
        some (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 := by
  have hrel := forall₂_getD (plusFrom_legRel Cat r.program
    (leg₁ := Cat.stdLegS r.program (Record.fwdOut Cat K r) starts)
    (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K (r.exprLegs K)
    r.exprs 0 List.Forall₂.nil) r.rootNode
  unfold Record.plusWith Record.plusWithG
  revert h hrel
  cases (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none <;>
    cases (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none <;> intro h hrel <;> simp_all

theorem plusFrom_root_of_isSome (starts : ℕ → ℕ → ℕ → Bool)
    (h : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome) :
    (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none = some (Record.plusWith Cat starts K r).2 := by
  unfold Record.plusWith Record.plusWithG
  revert h
  cases (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none <;> simp

theorem evalFrom_root_of_isSome (starts : ℕ → ℕ → ℕ → Bool)
    (h : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome) :
    (evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none = some (Record.evalWith Cat Ev K starts r).2 := by
  unfold Record.evalWith Record.evalWithG
  revert h
  cases (evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none <;> simp

/-- **The sites of the comparison of `D⁺` with readers on the added legs refine those of `D⁺`** at the root of a
record, the island sites being those with the bank start at the forced coupons `fc`. -/
theorem siteFrom_plusWith_addStarts_ref {d : ℕ} (starts : ℕ → ℕ → ℕ → Bool) (fc : Fin Q.R.signature.coupons → Bool)
    (c₁ : Fin d) (L : ℕ → Prop)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin Q.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (halign : ∀ i t w env c' cp, r.exprs.getD i (.cup 0) = .detached t w →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w = some c' →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some cp →
      ReadsAligned fc (wrapUnits cp).tail (decoderUnits c'))
    (hc : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars Q.X (Cat.plusProgram r.program) (Record.plusWith Cat starts K r).2).isSome)
    (hEp : (CExpr.expandVars Q.X (Cat.plusProgram r.program)
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2).isSome) :
    SiteRefE (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusWith Cat starts K r).2
        (Record.evalWith Cat Ev K starts r).2)
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2) := by
  refine siteFrom_addStarts_ref Cat Ev K r starts (islandSitesB fc c₁) Q.X (Cat.plusProgram r.program) L
    (r.exprLegs K) ?_ (plusFrom_root_of_isSome Cat K r starts hc) (plusFrom_root_addStarts Cat K r starts hc)
    (evalFrom_root_of_isSome Cat Ev K r starts hc') hE hEp
  intro i t w env env' he
  exact islandSitesB_detached_ref Cat K r.program fc c₁ (fun j o a => legLeaf_addStarts Cat K r starts i j o a)
    (stdLegS_addStarts_detached Cat K r starts he) hK hfc (r.exprLegs K) env env' t w _
    (fun c' cp h1 h2 => halign i t w env' c' cp he h1 h2)

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]

/-- **The evaluation expression vanishes off the values of its added readers** (the hypothesis `hUsome` of
`privateAlternatives_evalWith` for the propagation `fun z => some (pv z)`): with the matches of `D⁺` and of `D⁺` with
readers on the added legs against the evaluation expression, and the decoders of every island core reading the
listed readouts of the latter at outputs carrying a variable, there is a refinement `emb` of the sites along which,
whenever `D⁺` with readers on the added legs vanishes where the label of a new reader differs from `pv` of the
public tuple read along `emb`, the evaluation expression vanishes at every private tuple agreeing with a public tuple
at the kept positions and differing from `pv` at an added position. -/
theorem liftSum_evalWith_eq_zero (starts : ℕ → ℕ → ℕ → Bool) (fc : Fin Q.R.signature.coupons → Bool)
    (c₁ : Fin Q.labels) (L : ℕ → Prop)
    (tbl : ℕ → (u v : Word) → Option (OExpr Q.R.signature (u.map Q.X.letterOf) (v.map Q.X.letterOf)))
    (A : RegAlgebra Λ Q.L.K) (dim : Fin Q.R.letters → ℕ) (σ : Fin Q.R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) Q.L.K)
    (mat : ∀ k, Matrix (WordIdx dim (Q.R.signature.output k)) (WordIdx dim (Q.R.signature.input k)) Q.L.K)
    (Pi : H → Q.lists → Matrix (Λ × Λ) (Λ × Λ) Q.L.K)
    (Θ : H → ∀ a, Fin (Q.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) Q.L.K) (ρ₀ : H)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin Q.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (halign : ∀ i t w env c' cp, r.exprs.getD i (.cup 0) = .detached t w →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w = some c' →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K
        (r.exprLegs K) env i (.detached t w) = some cp →
      ReadsAligned fc (wrapUnits cp).tail (decoderUnits c'))
    (hc : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X (Cat.plusProgram r.program) (Record.plusWith Cat starts K r).2 = some (⟨[], [], E⟩, ps))
    {Ep : OExpr Q.R.signature [] []} {psp : List ℕ}
    (hEp : CExpr.expandVars Q.X (Cat.plusProgram r.program) (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 =
      some (⟨[], [], Ep⟩, psp))
    {E' : OExpr Q.R.signature [] []} {ps' : List ℕ}
    (hE' : CExpr.expandVars { Q.X with table := tbl } (Record.evalWith Cat Ev K starts r).1
      (Record.evalWith Cat Ev K starts r).2 = some (⟨[], [], E'⟩, ps'))
    (hm : MatchAt A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le Q.X { Q.X with table := tbl }
      (Cat.plusProgram r.program) (Record.evalWith Cat Ev K starts r).1 (Record.plusWith Cat starts K r).2
      (Record.evalWith Cat Ev K starts r).2
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusWith Cat starts K r).2
        (Record.evalWith Cat Ev K starts r).2).1
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusWith Cat starts K r).2
        (Record.evalWith Cat Ev K starts r).2).2)
    (hmp : MatchAt A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le Q.X { Q.X with table := tbl }
      (Cat.plusProgram r.program) (Record.evalWith Cat Ev K starts r).1
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2).1
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2).2)
    (pv : (Fin ps.length → Fin Q.labels) → Fin ps'.length → Fin Q.labels) :
    ∃ emb : ℕ → ℕ,
      SiteRef (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusWith Cat starts K r).2
          (Record.evalWith Cat Ev K starts r).2)
        (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
          (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2) emb ∧
      ((∀ (y : Fin psp.length → Fin Q.labels) (z : Fin ps.length → Fin Q.labels),
        (∀ i c, forcedFin (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
          (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2).2 i =
            some c → y i = c) →
        (∀ (i : Fin ps.length) (hi : emb i.val < psp.length), y ⟨emb i.val, hi⟩ = z i) →
        liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ Ep psp (List.ofFn y) ≠ 0 →
        ∀ (j : Fin ps'.length) (p : Fin psp.length),
          srcFin (N := ps.length) (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
            (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 j = none →
          srcFin (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
            (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2).1 j =
              some p → y p = pv z j) →
      ∀ (z : Fin ps.length → Fin Q.labels) (w : Fin ps'.length → Fin Q.labels),
        (∀ i c, forcedFin (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
          (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).2 i = some c → z i = c) →
        some (pv z) = some w → ∀ t : Fin ps'.length → Fin Q.labels,
          (∀ j i, srcFin (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
            (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 j = some i → t j = z i) →
          (∃ j, srcFin (N := ps.length) (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
            (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 j = none ∧ t j ≠ w j) →
          liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E' ps' (List.ofFn t) = 0) := by
  obtain ⟨emb, href⟩ := siteFrom_plusWith_addStarts_ref Cat Ev K r starts fc c₁ L hK hfc halign hc hc'
    (by rw [hE]; rfl) (by rw [hEp]; rfl)
  refine ⟨emb, href, fun hd z w hz hw t ht hne => ?_⟩
  simp only [Option.some.injEq] at hw
  subst hw
  exact liftSum_eq_zero_of_ref A dim σ P mat Pi Θ ρ₀ _ href hm hmp hE hEp hE' pv hd z hz t ht hne

end SymPlGH.Paper.Section14Record
