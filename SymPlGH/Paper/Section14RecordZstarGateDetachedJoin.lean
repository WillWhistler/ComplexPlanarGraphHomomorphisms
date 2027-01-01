module

public import SymPlGH.Paper.Section14RecordZstarGateStartJoin
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRootPorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandReadoutFrontier
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRoot

/-!
# The variables of the tree of a detached node sit at its target (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

An expression with no local tensor and no reader has no variables (`varLetters_noVars`). A variable of a local tensor
whose source legs are identities sits at a letter of its target (`wrapOcc_varLetter_tgt`). The tree of a detached
node, built of crossing nodes over subtrees, equality tensors without variables over their further legs, and listed
readouts with their absorbed crossings, has its variables at letters of its target (`treeMap_tgtVars`), when every
equality tensor has no variables and every listed readout has its variables at its target.

A hole of a context sits at a position of the first filling (`ctxHole_posAtL`) and expands with it
(`ctxHole_expands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Vars

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The variables of an expression sit at letters of its target.** -/
def TgtVars (c : CExpr S) : Prop :=
  ∀ (vb o : ℕ) {x : ℕ × ℕ} {v : ℕ}, (x, v) ∈ varLetters c vb o → x ∈ (runTgt ws c o).map Prod.fst

/-- **An expression with no local tensor and no reader has no variables.** -/
theorem varLetters_noVars : ∀ (c : CExpr S), cexprNoVars c = true → ∀ vb o, varLetters c vb o = []
  | .comp f g, h, vb, o => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      simp [varLetters, varLetters_noVars f h.1, varLetters_noVars g h.2]
  | .tensor f g, h, vb, o => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      simp [varLetters, varLetters_noVars f h.1, varLetters_noVars g h.2]
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl
  | .occ _, h, _, _ => by simp [cexprNoVars] at h
  | .read _, h, _, _ => by simp [cexprNoVars] at h
  | .select _, h, _, _ => by simp [cexprNoVars] at h

end Vars

section Legs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws₀ ws : WordProgram)

/-- **A chain of legs read by identities has no variables.** -/
theorem readsAt_noVars (lg : ℕ → Letter → CExpr P.R.signature) :
    ∀ (w : Word) (off : ℕ), (∀ o' a, off ≤ o' → o' < off + w.length → ∃ q, lg o' a = .identity q) →
      ∀ vb o, varLetters (Cat.readsAt ws₀ lg off w) vb o = []
  | [], _, _, _, _ => rfl
  | a :: rest, off, h, vb, o => by
      obtain ⟨q, hq⟩ := h off a le_rfl (by simp)
      simp only [PlusCatalogue.readsAt, varLetters, hq, List.nil_append]
      exact readsAt_noVars lg rest (off + 1) (fun o' a' h₁ h₂ => h o' a' (by omega) (by simp; omega)) _ _

/-- **A local tensor read by identities has no variables.** -/
theorem wrapOcc_noVars (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u v : Word)
    (h : ∀ o' a, o' < u.length + v.length → ∃ q, lg o' a = .identity q) (vb o : ℕ) :
    varLetters (Cat.wrapOcc ws₀ lg k u v) vb o = [] := by
  simp only [PlusCatalogue.wrapOcc, varLetters]
  rw [readsAt_noVars Cat ws₀ lg u 0 (fun o' a _ h₂ => h o' a (by omega)),
    readsAt_noVars Cat ws₀ lg v u.length (fun o' a h₁ h₂ => h o' a (by omega))]
  rfl

/-- **A variable of a local tensor whose source legs are identities sits at a letter of its target.** -/
theorem wrapOcc_varLetter_tgt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (u v : Word) (hsrc : ∀ o' a, o' < u.length → ∃ q, lg o' a = .identity q) :
    TgtVars ws (Cat.wrapOcc ws₀ lg k u v) := by
  intro vb o x w hx
  have hx' : (x, w) ∈ varLetters (Cat.readsAt ws₀ lg u.length v)
      (vb + nVars (Cat.readsAt ws₀ lg 0 u) + nVars (CExpr.occ (S := P.R.signature) k))
      (o + leafCount (Cat.readsAt ws₀ lg 0 u) + leafCount (CExpr.occ (S := P.R.signature) k)) := by
    simp only [PlusCatalogue.wrapOcc, varLetters] at hx
    rw [readsAt_noVars Cat ws₀ lg u 0 (fun o' a _ h₂ => hsrc o' a (by omega))] at hx
    simpa [varLetters] using hx
  exact readsAt_varLetter_tgt Cat ws₀ ws lg hlg v _ _ _ hx'

variable {Cat ws₀ ws}

/-- **A crossing node over a subterm with its variables at its target has its variables at its target.** -/
theorem tgtVars_crossNodeC (s : Bool) (Y Yd : ℕ × Bool) {c : CExpr P.R.signature} (hc : TgtVars ws c) :
    TgtVars ws (Cat.crossNodeC ws₀ s Y Yd c) := by
  intro vb o x w hx
  have hcr := varLetters_noVars (Cat.crossRight ws₀ s false [Y]) (cexprNoVars_crossRight Cat ws₀ s false [Y])
  set A : CExpr P.R.signature := .tensor (.identity (Cat.colourPort ws₀ s false)) (.cup Y) with hA
  set B : CExpr P.R.signature := .tensor (Cat.crossRight ws₀ s false [Y]) (.identity Yd) with hB
  have hx' : (x, w) ∈ varLetters c (vb + nVars A + nVars B + nVars (CExpr.identity (S := P.R.signature) Y))
      (o + leafCount A + leafCount B + leafCount (CExpr.identity (S := P.R.signature) Y)) := by
    simp only [PlusCatalogue.crossNodeC, varLetters, hcr, ← hA, ← hB] at hx
    simpa [varLetters, hA, hB, hcr] using hx
  have hm := hc _ _ hx'
  simp only [PlusCatalogue.crossNodeC, runTgt, List.map_append, ← hA, ← hB]
  exact List.mem_append_right _ (List.mem_append_left _ hm)

/-- **An equality tensor without variables over further legs with their variables at their targets has its
variables at its target.** -/
theorem tgtVars_forest {dup f g : CExpr P.R.signature} (hdup : ∀ vb o, varLetters dup vb o = [])
    (hf : TgtVars ws f) (hg : TgtVars ws g) : TgtVars ws (.comp dup (.tensor f g)) := by
  intro vb o x w hx
  simp only [varLetters, runTgt, List.map_append, hdup, List.nil_append, List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (hf _ _ hx)
  · exact Or.inr (hg _ _ hx)

end Legs

section Tree

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature) (i : ℕ) (s : Bool) (Lw : List (ℕ × Word × Word))
  (hdup : ∀ (j : ℕ) (c : CExpr Q.R.signature),
    (j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ∈ Lw →
    Cat.occAt ws₀ leg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some c → ∀ vb o, varLetters c vb o = [])
  (hro : ∀ (k j : ℕ) (kk : Fin Q.R.signature.coupons),
    (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw → Cat.readout s k = some kk →
    TgtVars ws (Cat.wrapOcc ws₀ (leg i j) kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))))

include hro in
/-- **A listed readout with its absorbed crossings has its variables at its target.** -/
theorem readoutMap_tgtVars (k : ℕ) : ∀ (dd p j : ℕ) (e : CExpr Q.R.signature),
    (j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k)) ∈ Lw →
    Cat.readoutMap ws₀ leg i s k dd p j = some e → TgtVars ws e
  | 0, p, j, e, hm, he => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at he
      obtain ⟨kk, hk, rfl⟩ := Option.map_eq_some_iff.mp he
      exact hro k j kk hm hk
  | dd + 1, p, j, e, hm, he => by
      cases hsp : readoutSplit ws₀ p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨x, z⟩ := xz
          rw [readoutMap_succ Cat ws₀ leg i s k dd p j hsp] at he
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
          exact tgtVars_crossNodeC s _ _ (readoutMap_tgtVars k dd z j inner hm hinner)

include hdup hro

mutual
/-- **The tree of a detached tree has its variables at its target**, when every equality tensor of three legs has no
variables and every listed readout has its variables at its target. -/
theorem treeMap_tgtVars : ∀ (t : RTree) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.treeMap ws₀ leg i s t j = some (tm, j') → (RTree.localWords Cat s t j).1 ⊆ Lw → TgtVars ws tm
  | .equality cs, j, tm, j', h, hL => by
      rw [PlusCatalogue.treeMap] at h
      rw [RTree.localWords] at hL
      exact forestMap_tgtVars cs j tm j' h hL
  | .crossing key p inv c, j, tm, j', h, hL => by
      rw [treeMap_crossing] at h
      rw [RTree.localWords] at hL
      obtain ⟨cj, hcj, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact tgtVars_crossNodeC s _ _ (treeMap_tgtVars c j cj.1 cj.2 hcj hL)
  | .readout _ k p dd, j, tm, j', h, hL => by
      rw [PlusCatalogue.treeMap] at h
      obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      simp only [RTree.localWords] at hL
      exact readoutMap_tgtVars Cat ws₀ ws leg i s Lw hro k dd p j e (hL List.mem_cons_self) he
  | .corner _, j, tm, j', h, _ => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **The further legs of an equality tensor have their variables at their target.** -/
theorem forestMap_tgtVars : ∀ (cs : RForest) (j : ℕ) (tm : CExpr Q.R.signature) (j' : ℕ),
    Cat.forestMap ws₀ leg i s cs j = some (tm, j') → (RForest.localWords Cat s cs j).1 ⊆ Lw → TgtVars ws tm
  | .nil, j, tm, j', h, _ => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, tm, j', h, hL => by
      rw [PlusCatalogue.forestMap] at h
      rw [RForest.localWords] at hL
      exact treeMap_tgtVars t j tm j' h hL
  | .cons t (.cons t' rest), j, tm, j', h, hL => by
      simp only [PlusCatalogue.forestMap] at h
      obtain ⟨dup, hdp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tj, htj, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rj, hrj, h⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [RForest.localWords] at hL
      have hd := hdup j dup (hL List.mem_cons_self) hdp
      have h1 : (RTree.localWords Cat s t (j + 1)).1 ⊆ Lw := fun e he =>
        hL (List.mem_cons_of_mem _ (List.mem_append_left _ he))
      have hsnd : (RTree.localWords Cat s t (j + 1)).2 = tj.2 :=
        (treeMap_snd_eq_localWords Cat ws₀ leg i s t (j + 1) tj.1 tj.2 htj).symm
      have h2 : (RForest.localWords Cat s (.cons t' rest) tj.2).1 ⊆ Lw := fun e he =>
        hL (List.mem_cons_of_mem _ (List.mem_append_right _ (by rw [hsnd]; exact he)))
      exact tgtVars_forest hd (forestMap_tgtVars (.cons t' rest) tj.2 rj.1 rj.2 hrj h2)
        (treeMap_tgtVars t (j + 1) tj.1 tj.2 htj h1)
end

end Tree

section Starts

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The legs of the inclusion of a detached node select no output.** -/
theorem fwdOut_zero_detached {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w) (o : ℕ) :
    Record.fwdOut Cat K r i 0 o = false := by
  unfold Record.fwdOut Record.fwdNode
  rw [hi]
  have h : ((RTree.readoutLegs [] t 2).1.any fun jp => jp.1 == 0) = false := by
    rw [List.any_eq_false]
    intro jp hjp
    have := (le_of_mem_readoutLegs [] t 2).1 jp hjp
    simp only [beq_iff_eq]
    omega
  simp [h]

/-- **A source leg selects no output.** -/
theorem fwdOut_src {i j o : ℕ} {u v : Word} (hw : Record.legWords Cat K r i j = some (u, v)) (ho : o < u.length) :
    Record.fwdOut Cat K r i j o = false := by
  unfold Record.fwdOut
  rw [hw]
  have : ¬ u.length ≤ o := by omega
  simp [fwdOutLeg, this]

/-- **A colour leg selecting no output is an identity at the starts of the runs.** -/
theorem stdLegS_runStarts_colour {i j o : ℕ} {u v : Word} (hw : Record.legWords Cat K r i j = some (u, v))
    {s c : Bool} (ho : (u ++ v)[o]? = some (Cat.colourLetter s c)) (hsel : Record.fwdOut Cat K r i j o = false)
    (a : Letter) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a =
      .identity (Cat.leafAddr r.program a, false) := by
  have haux : Record.legAux Cat K r i j o = false := by
    unfold Record.legAux Record.legLetter
    rw [hw]
    simp only [Option.bind_some, ho]
    unfold PlusCatalogue.isColour PlusCatalogue.colourLetter
    cases c <;> cases s <;> simp
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  rw [hsel]
  simp [Record.runStarts, haux]

end Starts


section Holes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **A hole of a context sits at a position of the first filling**, read at its right lift. -/
theorem ctxHole_posAtL {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (h : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    ∀ {ρ₀ : H} {c : CExpr R₀.signature} {i : ℕ}, PosAtL (outPC T X ws) ρ₀ c K.fillL o i vb ρ →
      ∃ iE, PosAtL (outPC T X ws) ρ₀ c e oE iE vbE ρE := by
  induction h with
  | here => exact fun hp => ⟨_, hp⟩
  | compL _ ih => exact fun hp => ih hp.compL
  | compR _ ih => exact fun hp => ih hp.compR
  | tensorL _ ih => exact fun hp => ih hp.tens_l
  | tensorR _ ih => exact fun hp => ih hp.tens_r

/-- **A hole of a context expands when the first filling does.** -/
theorem ctxHole_expands (Xe : CompressedExpansion R₀.signature) {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H}
    {o o' : ℕ} {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (h : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    (CExpr.expandVars Xe ws K.fillL).isSome → (CExpr.expandVars Xe ws e).isSome := by
  induction h with
  | here => exact id
  | @compL f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro hE
      exact ih (expandVars_comp_isSome (X := Xe) (ws := ws) (f := f.fillL) (g := g.fillL) hE).1
  | @compR f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro hE
      exact ih (expandVars_comp_isSome (X := Xe) (ws := ws) (f := f.fillL) (g := g.fillL) hE).2
  | @tensorL f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro hE
      exact ih (expandVars_tensor_isSome (X := Xe) (ws := ws) (f := f.fillL) (g := g.fillL) hE).1
  | @tensorR f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro hE
      exact ih (expandVars_tensor_isSome (X := Xe) (ws := ws) (f := f.fillL) (g := g.fillL) hE).2

end Holes

end SymPlGH.Paper.Section14Record
