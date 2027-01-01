module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksRoot
public import SymPlGH.Paper.Section14RecordPlusEntryPublicPlusChains

/-!
# The added readers of the evaluation expression stand at the legs read backwards, in order (Lemma 14.37)

At a record whose runs start at no leg read backwards, the sites of the comparison of `D⁺` with readers on the added
legs and the evaluation expression refine those of `D⁺` along a map `emb` of the public variables such that
(`addedReaders_ranks`):
* the public tuple of `D⁺` read along `emb` from a public tuple of `D⁺` with readers on the added legs is that tuple
  with the variables of the added readers removed (`restrictY`);
* the added position `j` of the evaluation expression is kept from the variable of the reader at the leaf of the leg
  `addedRank j` read backwards (`Record.bwdLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Drop

variable {α : Type}

/-- **A tuple with its flagged entries removed.** -/
def dropFlags (F : List Bool) (y : List α) : List α := (y.zip F).filterMap fun q => if q.2 then none else some q.1

theorem dropFlags_cons (b : Bool) (F : List Bool) (a : α) (y : List α) :
    dropFlags (b :: F) (a :: y) = (if b then [] else [a]) ++ dropFlags F y := by
  unfold dropFlags; cases b <;> simp

theorem dropFlags_append (F G : List Bool) (y : List α) (h : F.length ≤ y.length) :
    dropFlags (F ++ G) y = dropFlags F (y.take F.length) ++ dropFlags G (y.drop F.length) := by
  unfold dropFlags
  conv_lhs => rw [← List.take_append_drop F.length y]
  rw [List.zip_append (by simp; omega), List.filterMap_append]

theorem dropFlags_replicate (y : List α) : dropFlags (List.replicate y.length false) y = y := by
  induction y with
  | nil => rfl
  | cons a y ih => rw [List.length_cons, List.replicate_succ, dropFlags_cons, ih]; rfl

theorem getElem?_dropFlags : ∀ (F : List Bool) (y : List α), F.length = y.length → ∀ i : ℕ,
    (dropFlags F y)[i]? = ((falseIdx F)[i]?).bind fun (p : ℕ) => y[p]?
  | [], [], _, i => by simp [dropFlags, falseIdx]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: F, a :: y, h, i => by
      rw [dropFlags_cons, falseIdx]
      cases b
      · cases i with
        | zero => simp
        | succ i =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.getElem?_cons_succ]
            rw [getElem?_dropFlags F y (by simpa using h) i, List.getElem?_map]
            cases (falseIdx F)[i]? <;> simp
      · simp only [↓reduceIte, List.nil_append]
        rw [getElem?_dropFlags F y (by simpa using h) i, List.getElem?_map]
        cases (falseIdx F)[i]? <;> simp

variable {n : ℕ} {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **Removing the variables of the added readers** removes the entries flagged as new variables. -/
theorem restrictY_eq_dropFlags : ∀ {c c' : CExpr R₀.signature}, LegRel LegUp c c' → ∀ y : List α,
    y.length = nVars c' → restrictY c c' y = dropFlags (varFlags c c') y
  | _, _, .plain (c := c) hp, y, hy => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      rw [varFlags_leaf_self hl, ← hy, dropFlags_replicate]
      cases c <;> first | rfl | exact absurd hl id
  | _, _, .leg (c := c) (d := c') ⟨hl, hu⟩, y, hy => by
      rcases hu with rfl | ⟨x, a, rfl, rfl⟩
      · rw [varFlags_leaf_self hl, ← hy, dropFlags_replicate]
        cases c <;> first | rfl | exact absurd hl id
      · match y, hy with
        | [b], _ => rfl
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, y, hy => by
      obtain ⟨a1, -, -, -⟩ := varFlags_legUp hf 0
      rw [nVars_comp_add] at hy
      show restrictY f f' (y.take (nVars f')) ++ restrictY g g' (y.drop (nVars f')) =
        dropFlags (varFlags f f' ++ varFlags g g') y
      rw [dropFlags_append _ _ _ (by omega), a1, restrictY_eq_dropFlags hf _ (by simp; omega),
        restrictY_eq_dropFlags hg _ (by simp; omega)]
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, y, hy => by
      obtain ⟨a1, -, -, -⟩ := varFlags_legUp hf 0
      rw [nVars_tensor_add] at hy
      show restrictY f f' (y.take (nVars f')) ++ restrictY g g' (y.drop (nVars f')) =
        dropFlags (varFlags f f' ++ varFlags g g') y
      rw [dropFlags_append _ _ _ (by omega), a1, restrictY_eq_dropFlags hf _ (by simp; omega),
        restrictY_eq_dropFlags hg _ (by simp; omega)]

end Drop

variable {Q : PlusData} (Cat : PlusCatalogue Q) (Ev : EvalData (P := Q)) (K : RecordKit) (r : Record)

/-- **The added readers of the evaluation expression stand at the legs read backwards, in order** (Lemma 14.37): at a
record whose runs start at no leg read backwards, the sites of the comparison with readers on the added legs refine
those of `D⁺` along a map `emb` of the public variables under which a public tuple of `D⁺` with readers on the added
legs reads, along `emb`, the tuple with the variables of the added readers removed, and the added position `j` of the
evaluation expression is kept from the variable of the reader at the leaf of the leg `addedRank j` read backwards. -/
theorem addedReaders_ranks {d : ℕ} (starts : ℕ → ℕ → ℕ → Bool)
    (hs : ∀ i j o, Record.bwdOut Cat K r i j o = true → starts i j o = false)
    (fc : Fin Q.R.signature.coupons → Bool) (c₁ : Fin d) (L : ℕ → Prop)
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
    {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X (Cat.plusProgram r.program) (Record.plusWith Cat starts K r).2 = some (⟨[], [], E⟩, ps))
    {Ep : OExpr Q.R.signature [] []} {psp : List ℕ}
    (hEp : CExpr.expandVars Q.X (Cat.plusProgram r.program)
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 = some (⟨[], [], Ep⟩, psp)) :
    ∃ emb : ℕ → ℕ,
      SiteRef (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusWith Cat starts K r).2
          (Record.evalWith Cat Ev K starts r).2)
        (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
          (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2) emb ∧
      (∀ {α : Type} (y : Fin psp.length → α) (z : Fin ps.length → α),
        (∀ (i : Fin ps.length) (hi : emb i.val < psp.length), y ⟨emb i.val, hi⟩ = z i) →
        restrictY (Record.plusWith Cat starts K r).2 (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2
          (List.ofFn y) = List.ofFn z) ∧
      ∀ j, (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusWith Cat starts K r).2
          (Record.evalWith Cat Ev K starts r).2).1[j]? = some none →
        ∃ p, (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
            (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2).1[j]? =
              some (some p) ∧
          ∃ hk : addedRank (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
              (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 j <
                (Record.bwdLegs Cat K r).length,
            (((Record.bwdLegs Cat K r)[addedRank (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
              (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 j].1, 1), p) ∈
              varLetters (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 0 0 := by
  obtain ⟨emb, href⟩ := siteFrom_plusWith_addStarts_refF Cat Ev K r starts fc c₁ L hK hfc hfcE hfcR hwire hlen hc hc'
    (by rw [hE]; rfl) (by rw [hEp]; rfl)
  have hLU := plusWith_legUp Cat K r starts
  obtain ⟨f1, f2, f3, -⟩ := varFlags_legUp hLU 0
  have hps := CExpr.length_varKinds Q.X (Cat.plusProgram r.program) _ hE
  have hpsp := CExpr.length_varKinds Q.X (Cat.plusProgram r.program) _ hEp
  have hch := changedLeaves_plusWith Cat K r starts hs
  refine ⟨emb, href.ref, ?_, ?_⟩
  · intro α y z hyz
    rw [restrictY_eq_dropFlags hLU _ (by simp [nVars, hpsp])]
    apply List.ext_getElem?
    intro i
    rw [getElem?_dropFlags _ _ (by simp [f1, nVars, hpsp])]
    by_cases hi : i < ps.length
    · have hs2 : i < (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusWith Cat starts K r).2
          (Record.evalWith Cat Ev K starts r).2).2.length := by
        rw [href.lenS, f2]; simpa [nVars, hps] using hi
      have hfl : i < (falseIdx (varFlags (Record.plusWith Cat starts K r).2
          (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2)).length := by
        rw [length_falseIdx, f2]; simpa [nVars, hps] using hi
      have he := href.embEq i hs2
      have hlt := href.ref.embLt i hs2
      rw [href.lenF, f1] at hlt
      have hlt' : emb i < psp.length := by simpa [nVars, hpsp] using hlt
      rw [List.getElem?_eq_getElem hfl, ← List.getD_eq_getElem _ 0 hfl, ← he, Option.bind_some,
        List.getElem?_ofFn, List.getElem?_ofFn]
      simp only [hlt', hi, dite_true]
      exact congrArg some (hyz ⟨i, hi⟩ hlt')
    · have hfl : (falseIdx (varFlags (Record.plusWith Cat starts K r).2
          (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2)).length ≤ i := by
        rw [length_falseIdx, f2]; simp [nVars, hps]; omega
      rw [List.getElem?_eq_none hfl, List.getElem?_eq_none (by simp; omega)]
      rfl
  · intro j hj
    have hp := href.addedEq j hj
    refine ⟨_, hp, ?_⟩
    have hr := addedRank_lt hj
    rw [href.nAdded] at hr
    have hlen' : (changedLeaves (Record.plusWith Cat starts K r).2
        (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 0).length = (Record.bwdLegs Cat K r).length := by
      rw [hch, List.length_map]
    have hk : addedRank (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 j <
          (Record.bwdLegs Cat K r).length := by rw [← hlen', f3]; exact hr
    refine ⟨hk, ?_⟩
    have hm := varLetters_changed hLU 0 0 _ hr
    rw [Nat.zero_add, hch, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map] at hm
    exact hm

end SymPlGH.Paper.Section14Record
