module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanks
public import SymPlGH.Paper.Section14RecordPlusEntryAddedReadersRecord
public import SymPlGH.Paper.Section14RecordPlusEntryLegPrinter

/-!
# The values of the added readers of the evaluation expression (Lemma 14.37)

Values at the legs read backwards are printed (`PrintsLegs`) when, at every public tuple of `D⁺`, the value at the leg
`k` is the slot of a text variable moved along a chain of letters of `D⁺` from its reader to the letter of the leg:
the form in which a member of the leg prints its name (`bwdLeg_printed`), and the form of the values along fixed
chains (`pvLeg`, `printsLegs_pvLeg`). The value at an added position `j` of the evaluation expression is the value at
the leg `addedRank j` (`addedVal`).

At a record whose runs start at no leg read backwards, when at every public tuple of `D⁺` with readers on the added
legs where its partial sum does not vanish the reader at every leg read backwards reads the slot of the start of any
chain to it moved along the chain (`hlive`, at the tuple with the variables of the added readers removed), the
evaluation expression vanishes at every private tuple agreeing with a public tuple of `D⁺` at the kept positions and
differing from the printed values at an added position (`liftSum_evalWith_eq_zero_of_chains`): the hypothesis
`hUsome` of the conversion, with the propagation `fun z => some (addedVal pvU src z)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Range

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

theorem length_dropFlags {α : Type} : ∀ (F : List Bool) (y : List α), F.length = y.length →
    (dropFlags F y).length = F.count false
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: F, a :: y, h => by
      rw [dropFlags_cons, List.length_append, length_dropFlags F y (by simpa using h)]
      cases b <;> simp [List.count_cons] <;> omega

/-- **The kinds of the variables of the first expression** are those of the second with the new ones removed. -/
theorem varKinds_eq_dropFlags : ∀ {c c' : CExpr R₀.signature}, LegRel LegUp c c' →
    CExpr.varKinds c = dropFlags (varFlags c c') (CExpr.varKinds c')
  | _, _, .plain (c := c) hp => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      rw [varFlags_leaf_self hl]
      exact (dropFlags_replicate _).symm
  | _, _, .leg (c := c) (d := c') ⟨hl, hu⟩ => by
      rcases hu with rfl | ⟨x, a, rfl, rfl⟩
      · rw [varFlags_leaf_self hl]
        exact (dropFlags_replicate _).symm
      · rfl
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg => by
      obtain ⟨a1, -, -, -⟩ := varFlags_legUp hf 0
      show CExpr.varKinds f ++ CExpr.varKinds g = dropFlags (varFlags f f' ++ varFlags g g')
        (CExpr.varKinds f' ++ CExpr.varKinds g')
      rw [dropFlags_append _ _ _ (by simp [a1, nVars]), a1, show nVars f' = (CExpr.varKinds f').length from rfl,
        List.take_left, List.drop_left, ← varKinds_eq_dropFlags hf, ← varKinds_eq_dropFlags hg]
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg => by
      obtain ⟨a1, -, -, -⟩ := varFlags_legUp hf 0
      show CExpr.varKinds f ++ CExpr.varKinds g = dropFlags (varFlags f f' ++ varFlags g g')
        (CExpr.varKinds f' ++ CExpr.varKinds g')
      rw [dropFlags_append _ _ _ (by simp [a1, nVars]), a1, show nVars f' = (CExpr.varKinds f').length from rfl,
        List.take_left, List.drop_left, ← varKinds_eq_dropFlags hf, ← varKinds_eq_dropFlags hg]

/-- **The tuple with the variables of the added readers removed reads in range** where the tuple does. -/
theorem readsRange_restrictY {c c' : CExpr R₀.signature} (h : LegRel LegUp c c') {d : ℕ} {y : List (Fin d)}
    (hy : ReadsRange c' y) : ReadsRange c (restrictY c c' y) := by
  obtain ⟨f1, f2, -, -⟩ := varFlags_legUp h 0
  have hyl : (varFlags c c').length = y.length := by rw [f1, hy.1]
  rw [restrictY_eq_dropFlags h y hy.1]
  refine ⟨by rw [length_dropFlags _ _ hyl, f2], fun i a hi => ?_⟩
  rw [varKinds_eq_dropFlags h, getElem?_dropFlags _ _ (by rw [f1])] at hi
  rw [getElem?_dropFlags _ _ hyl]
  cases hp : (falseIdx (varFlags c c'))[i]? with
  | none => rw [hp] at hi; cases hi
  | some p =>
      rw [hp] at hi
      exact hy.2 p a hi

end Range

variable {Q : PlusData} (Cat : PlusCatalogue Q) (Ev : EvalData (P := Q)) (K : RecordKit) (r : Record)
  {RT : RecordDatum Q.L} {G : Type} [Group G] (TL : LiftedLetters RT Q.R.letters G) {act : G → RT.Perms → RT.Perms}
  (code : RT.Perms ↪ Fin Q.labels)

/-- **Values printed at the legs read backwards**: at every public tuple `z` of `D⁺` and every leg `k` read backwards,
the value `pvU z k` is the slot of a text variable of `D⁺` moved along a chain of letters of `D⁺` from its reader to
the letter of the leg, at `z`. -/
def PrintsLegs (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels) : Prop :=
  ∀ (z : List (Fin Q.labels)), ReadsRange (Record.plusD Cat K r) z → ∀ (k : ℕ), k < (Record.bwdLegs Cat K r).length →
    ∃ (s : List (FlowStep × Bool)) (x₀ : ℕ × ℕ) (i : ℕ), (x₀, i) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s
        (Record.bwdLegLetter Cat K r k) ∧
      (pvU z k).val = chainTransport TL code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
        Q.X (Record.tws Cat K r) 1 (Record.plusD Cat K r) z s (slotVal z i)

/-- **The value proposed at the added position `j`**: the value at the leg of its rank among the added positions of
the sources `src`. -/
def addedVal (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels) (src : List (Option ℕ)) {N M : ℕ}
    (z : Fin N → Fin Q.labels) (j : Fin M) : Fin Q.labels :=
  pvU (List.ofFn z) (addedRank src j.val)

/-- **The value along given chains**: the slot of the start variable `(ch k).2` moved along the chain `(ch k).1` of
letters of `D⁺`, at the public tuple `z` of `D⁺` (the default `dflt` off the labels). -/
def pvLeg (ch : ℕ → List (FlowStep × Bool) × ℕ) (dflt : Fin Q.labels) (z : List (Fin Q.labels)) (k : ℕ) :
    Fin Q.labels :=
  if h : chainTransport TL code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r)) Q.X
      (Record.tws Cat K r) 1 (Record.plusD Cat K r) z (ch k).1 (slotVal z (ch k).2) < Q.labels then
    ⟨_, h⟩
  else dflt

/-- **The values along chains to the legs read backwards are printed at the legs.** -/
theorem printsLegs_pvLeg (ch : ℕ → List (FlowStep × Bool) × ℕ) (dflt : Fin Q.labels)
    (hch : ∀ k < (Record.bwdLegs Cat K r).length, ∃ x₀ : ℕ × ℕ,
      (x₀, (ch k).2) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ (ch k).1
        (Record.bwdLegLetter Cat K r k))
    (hlt : ∀ z k, chainTransport TL code act (inPC TL Q.X (Record.tws Cat K r)) (outPC TL Q.X (Record.tws Cat K r))
      Q.X (Record.tws Cat K r) 1 (Record.plusD Cat K r) z (ch k).1 (slotVal z (ch k).2) < Q.labels) :
    PrintsLegs Cat K r TL (act := act) code (pvLeg Cat K r TL (act := act) code ch dflt) := by
  intro z _ k hk
  obtain ⟨x₀, h0, h1⟩ := hch k hk
  refine ⟨(ch k).1, x₀, (ch k).2, h0, h1, ?_⟩
  unfold pvLeg
  rw [dif_pos (hlt z k)]

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]

/-- **The evaluation expression vanishes off the values proposed at the legs read backwards** (Lemma 14.37; the
hypothesis `hUsome` of the conversion for the propagation `fun z => some (addedVal pvU src z)`). -/
theorem liftSum_evalWith_eq_zero_of_chains (pvU : List (Fin Q.labels) → ℕ → Fin Q.labels)
    (hpv : PrintsLegs Cat K r TL (act := act) code pvU) (fc : Fin Q.R.signature.coupons → Bool)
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
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr Q.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr Q.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r)
        (Record.addStarts Cat K r (Record.runStarts Cat K r))) K
        (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hc : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X (Cat.plusProgram r.program) (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 =
      some (⟨[], [], E⟩, ps))
    {Ep : OExpr Q.R.signature [] []} {psp : List ℕ}
    (hEp : CExpr.expandVars Q.X (Cat.plusProgram r.program)
      (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 = some (⟨[], [], Ep⟩, psp))
    {E' : OExpr Q.R.signature [] []} {ps' : List ℕ}
    (hE' : CExpr.expandVars { Q.X with table := tbl } (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).1
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2 = some (⟨[], [], E'⟩, ps'))
    (hm : MatchAt A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le Q.X { Q.X with table := tbl }
      (Cat.plusProgram r.program) (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).1
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.runStarts Cat K r) K r).2 (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).2)
    (hmp : MatchAt A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le Q.X { Q.X with table := tbl }
      (Cat.plusProgram r.program) (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).1
      (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2
        (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1
      (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2
        (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).2)
    (hrange : ∀ y : Fin psp.length → Fin Q.labels,
      liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ Ep psp (List.ofFn y) ≠ 0 →
      ReadsRange (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 (List.ofFn y))
    (hlive : ∀ y : Fin psp.length → Fin Q.labels,
      liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ Ep psp (List.ofFn y) ≠ 0 →
      ∀ (k : ℕ) (hk : k < (Record.bwdLegs Cat K r).length) (j : ℕ),
        (((Record.bwdLegs Cat K r)[k].1, 1), j) ∈
          varLetters (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 0 0 →
        ∀ (s : List (FlowStep × Bool)) (x₀ : ℕ × ℕ) (i : ℕ), (x₀, i) ∈ varLetters (Record.plusD Cat K r) 0 0 →
        LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s
          (Record.bwdLegLetter Cat K r k) →
        slotVal (List.ofFn y) j = chainTransport TL code act (inPC TL Q.X (Record.tws Cat K r))
          (outPC TL Q.X (Record.tws Cat K r)) Q.X (Record.tws Cat K r) 1 (Record.plusD Cat K r)
          (restrictY (Record.plusD Cat K r)
            (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 (List.ofFn y)) s
          (slotVal (restrictY (Record.plusD Cat K r)
            (Record.plusWith Cat (Record.addStarts Cat K r (Record.runStarts Cat K r)) K r).2 (List.ofFn y)) i))
    (z : Fin ps.length → Fin Q.labels)
    (hz : ∀ i c, forcedFin (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).2 i = some c → z i = c)
    (t : Fin ps'.length → Fin Q.labels)
    (ht : ∀ j i, srcFin (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 j = some i → t j = z i)
    (hne : ∃ j, srcFin (N := ps.length) (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 j = none ∧
        t j ≠ addedVal pvU (siteFrom Q.X (Cat.plusProgram r.program) L
          (islandSitesB fc c₁) (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
          (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 z j) :
    liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E' ps' (List.ofFn t) = 0 := by
  obtain ⟨emb, href, hres, hadd⟩ := addedReaders_ranks Cat Ev K r (Record.runStarts Cat K r)
    (fun i j o h => runStarts_bwdOut Cat K r h) fc c₁ L hK hfc hfcE hfcR hwire hlen hc hc' hE hEp
  refine liftSum_eq_zero_of_ref A dim σ P mat Pi Θ ρ₀ _ href hm hmp hE hEp hE' _ ?_ z hz t ht hne
  intro y z' _ hyz hnz j p hj hp
  have hj' : (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
      (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
      (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1[j.val]? = some none := by
    unfold srcFin at hj
    cases hs : (siteFrom Q.X (Cat.plusProgram r.program) L (islandSitesB fc c₁)
        (Record.plusWith Cat (Record.runStarts Cat K r) K r).2
        (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1[j.val]? with
    | none =>
        have hl := href.len
        obtain ⟨E₂, ps₂, hE₂, hlsp, -, -, -⟩ := hmp Ep psp hEp
        rw [hE'] at hE₂
        simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hE₂
        obtain ⟨rfl, rfl⟩ := hE₂
        rw [List.getElem?_eq_none_iff] at hs
        have := j.isLt
        omega
    | some o =>
        rw [hs] at hj
        cases o with
        | none => rfl
        | some i =>
            obtain ⟨E₁, ps₁, hE₁, -, hlf, -, -⟩ := hm E ps hE
            have hb := href.bound j.val i hs
            rw [hlf] at hb
            simp [hb] at hj
  obtain ⟨p', hp', hk, hmem⟩ := hadd j.val hj'
  have hpp : p.val = p' := by
    unfold srcFin at hp
    rw [hp'] at hp
    simp only [Option.bind_some] at hp
    split_ifs at hp with hh
    cases hp; rfl
  rw [← hpp] at hmem
  have hrz : ReadsRange (Record.plusD Cat K r) (List.ofFn z') := by
    rw [← hres y z' hyz]
    exact readsRange_restrictY (plusWith_legUp Cat K r (Record.runStarts Cat K r)) (hrange y hnz)
  obtain ⟨s, x₀, i, h0, hch, hval⟩ := hpv (List.ofFn z') hrz _ hk
  have hv := hlive y hnz _ hk p.val hmem s x₀ i h0 hch
  rw [hres y z' hyz] at hv
  have hy : slotVal (List.ofFn y) p.val = (y p).val := by simp [slotVal]
  rw [hy, ← hval] at hv
  exact Fin.ext hv

end SymPlGH.Paper.Section14Record
