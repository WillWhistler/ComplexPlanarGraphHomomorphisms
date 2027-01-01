module

public import SymPlGH.Paper.Section14RecordPlusRunsFormRen
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCapStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion

/-!
# The runs of the stored form of the merged face (Theorem 14.10, `The diagram`; proof of Lemma 14.23, `Boxes`)

The merge writes the content of the merged face in five steps (`Record.mgContent`): two rotations, the juxtaposition,
the closing, and a last rotation. On the expansions of the final record the map and the node of the new form are
built from the maps and the nodes of the two old forms by the same steps. The runs on two expressions pass through a
closing (`formRunsX_closeO`, a part without joins after both).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem compPairs_capStepM_nil (ws W : WordProgram) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))
    (o : ℕ) : compPairs W (Cat.capStepM ws A y B) o = [] := by
  simp only [PlusCatalogue.capStepM, compPairs, compPairs_idPorts_nil, List.nil_append]

theorem capStepM_leaves_noTable (ws : WordProgram) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    ∀ e ∈ leavesFrom (Cat.capStepM ws A y B) 0, ∀ l s t, e.2 ≠ CExpr.table l s t := by
  intro e he l s t h
  rcases PlusCatalogue.leaves_capStepM (Cat := Cat) (ws := ws) A y B 0 e he with ⟨w, hw⟩ | rfl
  · rw [hw] at h; cases h
  · cases h

/-- **The runs on two expressions pass through a closing** of both. -/
theorem formRunsX_closeO {r : Record} (ws : WordProgram) (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))
    {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
    {NewM NewC : ℕ × ℕ → Prop} (X : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC)
    (hQsh : ∀ t, o = some t → ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) (Cat.capStepM ws t.1 t.2.1 t.2.2) (Cat.flatAddr r.program q) p x) :
    ∃ back' fwd' bBack' bFwd' NewM' NewC', FormRunsX Cat K r (Cat.closeO ws o Em) (Cat.closeO ws o Ec)
      back' fwd' bBack' bFwd' NewM' NewC' := by
  rcases o with _ | t
  · exact ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩
  · exact formRunsX_comp (Cat.capStepM ws t.1 t.2.1 t.2.2) X
      (fun o x y φ => PlusCatalogue.runJoins_capStepM _ _ _ _ o x y φ)
      (capStepM_leaves_noTable ws _ _ _) (fun o => compPairs_capStepM_nil ws _ _ _ _ o) (hQsh t rfl)

/-! ## The steps on the expansions of one record -/

/-- **A closing of the map and of the node of a form, on the expansions of one record**: both close at the same
letter against the same node, with the same target items. -/
theorem formRunsX_close_at {R : Record} {m c m' c' n p : ℕ} (hm : R.exprs[m']? = some (.close m n p))
    (hc : R.exprs[c']? = some (.close c n p)) (hmlt : m < m') (hclt : c < c') {sa sc ta : List Item}
    (hlm : R.exprLegs K m = some (sa, ta)) (hlc : R.exprLegs K c = some (sc, ta))
    {c₁ c₂ d₁ d₂ : List Item} (hs₁ : splitItems R.program n ta = some (c₁, c₂))
    (hs₂ : splitItems R.program (2 * (R.program.word p).length) c₂ = some (d₁, d₂))
    (hxm : Record.plusAt Cat (Cat.legTag R.program) K R m = some (Record.nodeTagged Cat K R m))
    (hxc : Record.plusAt Cat (Cat.legTag R.program) K R c = some (Record.nodeTagged Cat K R c))
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K R (Record.nodeTagged Cat K R m) (Record.nodeTagged Cat K R c) back fwd bBack bFwd NewM NewC)
    (hQsh : ∀ q, Record.SharedLeaf K R q → ∀ p' x, ¬ OccLetter (Cat.plusProgram R.program)
      (Cat.capStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, true) (Cat.ports R.program d₂))
      (Cat.flatAddr R.program q) p' x) :
    ∃ back' fwd' bBack' bFwd' NewM' NewC', FormRunsX Cat K R (Record.nodeTagged Cat K R m')
      (Record.nodeTagged Cat K R c') back' fwd' bBack' bFwd' NewM' NewC' := by
  have key : ∀ {a a' : ℕ} {s : List Item}, R.exprs[a']? = some (.close a n p) → a < a' →
      R.exprLegs K a = some (s, ta) →
      Record.plusAt Cat (Cat.legTag R.program) K R a = some (Record.nodeTagged Cat K R a) →
      Record.nodeTagged Cat K R a' = .comp (Record.nodeTagged Cat K R a)
        (Cat.capStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, true) (Cat.ports R.program d₂)) := by
    intro a a' s he ha hla hxa
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
    apply nodeTagged_eq_of_plusAt
    unfold Record.plusAt
    rw [PlusCatalogue.plusFrom_close (Cat := Cat) (ws := R.program) (Cat.legTag R.program) K (R.exprLegs K) R.exprs
      hj hej ha]
    unfold Record.plusAt at hxa
    rw [hxa]; simp [hla, hs₁, hs₂]
  rw [key hm hmlt hlm hxm, key hc hclt hlc hxc]
  exact formRunsX_comp _ X (fun o x y φ => PlusCatalogue.runJoins_capStepM _ _ _ _ o x y φ)
    (capStepM_leaves_noTable R.program _ _ _) (fun o => compPairs_capStepM_nil R.program _ _ _ _ o) hQsh

/-- **A juxtaposition of two forms, on the expansions of one record**: the nodes of `juxtNodes` after the gathering
fixed map at `g`. -/
theorem formRunsX_juxt_at {R : Record} {g t ci : ℕ} {A B : List ℕ} {f₁ f₂ : BVForm} {k : Fin P.R.signature.coupons}
    (e0 : R.exprs[g]? = some (.fixedMap t A B)) (e1 : R.exprs[g + 1]? = some (.mtensor f₁.map f₂.map))
    (e2 : R.exprs[g + 2]? = some (.mcomp g (g + 1))) (e3 : R.exprs[g + 3]? = some (.scalar ci (g + 2)))
    (e4 : R.exprs[g + 4]? = some (.juxt f₁.node f₂.node))
    (hm₁ : f₁.map < g) (hm₂ : f₂.map < g) (hn₁ : f₁.node < g) (hn₂ : f₂.node < g)
    (hsome : ∀ j < g, Record.plusAt Cat (Cat.legTag R.program) K R j = some (Record.nodeTagged Cat K R j))
    (hk : Cat.fixed t (legWord R.program A) (legWord R.program B) = some k)
    (hjuxt : ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K R
        (.comp (Cat.wrapOcc R.program (Cat.legTag R.program g 0) k (Cat.flatW (legWord R.program A))
          (Cat.flatW (legWord R.program B)))
          (.tensor (Record.nodeTagged Cat K R f₁.map) (Record.nodeTagged Cat K R f₂.map)))
        (.tensor (Record.nodeTagged Cat K R f₁.node) (Record.nodeTagged Cat K R f₂.node)) back fwd bBack bFwd NewM NewC) :
    ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K R (Record.nodeTagged Cat K R (g + 3))
      (Record.nodeTagged Cat K R (g + 4)) back fwd bBack bFwd NewM NewC := by
  have pG := plusAt_fixedMap (Cat := Cat) (K := K) e0 hk
  have p1 : Record.plusAt Cat (Cat.legTag R.program) K R (g + 1) =
      some (.tensor (Record.nodeTagged Cat K R f₁.map) (Record.nodeTagged Cat K R f₂.map)) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e1
    rw [plusAt_eq Cat _ K R _ hj, hej]
    simp [PlusCatalogue.nodePlus, hsome _ hm₁, hsome _ hm₂, show f₁.map < g + 1 by omega,
      show f₂.map < g + 1 by omega]
  have p2 : Record.plusAt Cat (Cat.legTag R.program) K R (g + 2) =
      some (.comp (Cat.wrapOcc R.program (Cat.legTag R.program g 0) k (Cat.flatW (legWord R.program A))
        (Cat.flatW (legWord R.program B)))
        (.tensor (Record.nodeTagged Cat K R f₁.map) (Record.nodeTagged Cat K R f₂.map))) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e2
    rw [plusAt_eq Cat _ K R _ hj, hej]
    simp [PlusCatalogue.nodePlus, pG, p1]
  have p3 := plusAt_scalar' (Cat := Cat) (K := K) e3 (by omega)
  have p4 : Record.plusAt Cat (Cat.legTag R.program) K R (g + 4) =
      some (.tensor (Record.nodeTagged Cat K R f₁.node) (Record.nodeTagged Cat K R f₂.node)) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e4
    rw [plusAt_eq Cat _ K R _ hj, hej]
    simp [PlusCatalogue.nodePlus, hsome _ hn₁, hsome _ hn₂, show f₁.node < g + 4 by omega,
      show f₂.node < g + 4 by omega]
  rw [nodeTagged_eq_of_plusAt (p3.trans p2), nodeTagged_eq_of_plusAt p4]
  exact hjuxt

end SymPlGH.Paper.Section14Record
