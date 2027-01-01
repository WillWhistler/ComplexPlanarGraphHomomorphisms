module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMerge
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpBox

/-!
# The runs of a stored form through a closing, a cup and a regrouping, on the expansions of one record (Lemma 14.39, the stored forms)

At one record `R` whose nodes have their expansions (`Record.ExpOK`: well typed, covered, the words of its program
listed and old), the runs of the map `m` of a form against its node `c` (`Record.FormAtX`: the two have the same
target items, the node no source items, and `FormRunsX` holds on their expansions) pass to the map and the node of

* a closing of both at the same letter against the same node (`formAtX_close`);
* a cup placed in both at the same letter (`formAtX_placeCup`);
* the composite of both with the identity on the strings of a list of nodes (`formAtX_mcompIdents`);

when no shared leaf of `R` occurs in the new node (`Record.NoShOcc`), which holds for every part of an expression in
which no shared leaf occurs (`Record.NoShOcc.comp_left` and its companions).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **No shared leaf of `R` occurs in the expression `c`.** -/
def Record.NoShOcc (R : Record) (c : CExpr P.R.signature) : Prop :=
  ∀ q, Record.SharedLeaf K R q → ∀ p x, ¬ OccLetter (Cat.plusProgram R.program) c (Cat.flatAddr R.program q) p x

namespace Record.NoShOcc

variable {R : Record} {f g : CExpr P.R.signature}

theorem comp_left (h : Record.NoShOcc Cat K R (.comp f g)) : Record.NoShOcc Cat K R f :=
  fun q hq p x hx => h q hq p x (occLetter_comp_left0 hx)

theorem comp_right (h : Record.NoShOcc Cat K R (.comp f g)) : Record.NoShOcc Cat K R g :=
  fun q hq p x hx => h q hq p _ (occLetter_comp_right0 hx)

theorem tensor_left (h : Record.NoShOcc Cat K R (.tensor f g)) : Record.NoShOcc Cat K R f :=
  fun q hq p x hx => h q hq p x (occLetter_tensor_left0 hx)

theorem tensor_right (h : Record.NoShOcc Cat K R (.tensor f g)) : Record.NoShOcc Cat K R g :=
  fun q hq p x hx => h q hq p _ (occLetter_tensor_right0 hx)

theorem rotE {Y C : List (ℕ × Bool)} (h : Record.NoShOcc Cat K R (Cat.rotE R.program f Y C)) : Record.NoShOcc Cat K R f := by
  unfold PlusCatalogue.rotE at h
  exact (h.comp_right.comp_left.tensor_right.tensor_left)

end Record.NoShOcc

variable (Cat K) in
/-- **The nodes of the expressions of `R` have their expansions**: `R` is well typed and covered, and the words of
its program are listed and old. -/
structure Record.ExpOK (R : Record) : Prop where
  listed : Cat.WordsListed R.program
  old : Cat.OldWords R.program
  typed : R.WellTyped K
  cov : R.Covered Cat K

theorem Record.ExpOK.plusAt {R : Record} (h : Record.ExpOK Cat K R) {c : ℕ} {la : List Item × List Item}
    (hl : R.exprLegs K c = some la) :
    Record.plusAt Cat (Cat.legTag R.program) K R c = some (Record.nodeTagged Cat K R c) := by
  obtain ⟨X, hX⟩ := Record.plusFrom_some h.listed h.old h.typed h.cov hl
  unfold Record.plusAt Record.nodeTagged
  rw [hX]; rfl

variable (Cat K) in
/-- **The runs of a map against a node, on the expansions of `R`**: the map `m` and the node `c` have the same target
items, the node has no source items, and the runs of the expansion of `m` follow those of `c`. -/
def Record.FormAtX (R : Record) (m c : ℕ) : Prop :=
  (∃ sa ta, R.exprLegs K m = some (sa, ta) ∧ R.exprLegs K c = some ([], ta)) ∧
    ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K R (Record.nodeTagged Cat K R m) (Record.nodeTagged Cat K R c)
      back fwd bBack bFwd NewM NewC

/-! ## A closing -/

theorem exprLegs_close_of {R : Record} (hT : R.WellTyped K) {j a n p : ℕ} (he : R.exprs[j]? = some (.close a n p))
    (ha : a < j) {sa ta : List Item} (hla : R.exprLegs K a = some (sa, ta)) :
    ∃ c₁ c₂ d₁ d₂, splitItems R.program n ta = some (c₁, c₂) ∧
      splitItems R.program (2 * (R.program.word p).length) c₂ = some (d₁, d₂) ∧
      R.exprLegs K j = some (sa, c₁ ++ d₂) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  obtain ⟨src, tgt, hlg, -⟩ := hT j hj
  have hlg' := hlg
  rw [exprLegs_eq K R j hj, hej] at hlg'
  simp only [ENode.legs, ha, ite_true, hla, Option.bind_some] at hlg'
  cases hc : splitItems R.program n ta with
  | none => rw [hc] at hlg'; cases hlg'
  | some c =>
    rw [hc] at hlg'
    simp only [Option.bind_some] at hlg'
    cases hd : splitItems R.program (2 * (R.program.word p).length) c.2 with
    | none => rw [hd] at hlg'; cases hlg'
    | some d =>
      rw [hd] at hlg'
      simp only [Option.bind_some] at hlg'
      split at hlg'
      · refine ⟨c.1, c.2, d.1, d.2, by first | rfl | rw [hc], by first | rfl | rw [hd], ?_⟩
        rw [hlg]; exact hlg'.symm
      · cases hlg'

theorem nodeTagged_close {R : Record} (hE : Record.ExpOK Cat K R) {j a n p : ℕ}
    (he : R.exprs[j]? = some (.close a n p)) (ha : a < j) {sa ta : List Item} (hla : R.exprLegs K a = some (sa, ta))
    {c₁ c₂ d₁ d₂ : List Item} (hs₁ : splitItems R.program n ta = some (c₁, c₂))
    (hs₂ : splitItems R.program (2 * (R.program.word p).length) c₂ = some (d₁, d₂)) :
    Record.nodeTagged Cat K R j = .comp (Record.nodeTagged Cat K R a)
      (Cat.capStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, true) (Cat.ports R.program d₂)) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  have hxa := hE.plusAt hla
  apply nodeTagged_eq_of_plusAt
  unfold Record.plusAt
  rw [PlusCatalogue.plusFrom_close (Cat := Cat) (ws := R.program) (Cat.legTag R.program) K (R.exprLegs K) R.exprs
    hj hej ha]
  unfold Record.plusAt at hxa
  rw [hxa]; simp [hla, hs₁, hs₂]

/-- **A closing of the map and the node of a form at the same letter against the same node** keeps the runs of the
map against the node. -/
theorem formAtX_close {R : Record} (hE : Record.ExpOK Cat K R) {m c m' c' n p : ℕ}
    (hm : R.exprs[m']? = some (.close m n p)) (hc : R.exprs[c']? = some (.close c n p)) (hmlt : m < m')
    (hclt : c < c') (H : Record.FormAtX Cat K R m c) (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c')) :
    Record.FormAtX Cat K R m' c' := by
  obtain ⟨⟨sa, ta, hlm, hlc⟩, X⟩ := H
  obtain ⟨c₁, c₂, d₁, d₂, hs₁, hs₂, hl'⟩ := exprLegs_close_of hE.typed hc hclt hlc
  obtain ⟨c₁', c₂', d₁', d₂', hs₁', hs₂', hlm'⟩ := exprLegs_close_of hE.typed hm hmlt hlm
  rw [hs₁] at hs₁'; cases hs₁'
  rw [hs₂] at hs₂'; cases hs₂'
  refine ⟨⟨sa, c₁ ++ d₂, hlm', hl'⟩, ?_⟩
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩ := X
  have hQ : Record.NoShOcc Cat K R
      (Cat.capStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, true) (Cat.ports R.program d₂)) := by
    have := hsh; rw [nodeTagged_close hE hc hclt hlc hs₁ hs₂] at this; exact this.comp_right
  exact formRunsX_close_at hm hc hmlt hclt hlm hlc hs₁ hs₂ (hE.plusAt hlm) (hE.plusAt hlc) X hQ

/-! ## A placed cup -/

theorem exprLegs_placeCup_of {R : Record} (hT : R.WellTyped K) {j p a n : ℕ}
    (he : R.exprs[j]? = some (.placeCup p a n)) (ha : a < j) {sa ta : List Item}
    (hla : R.exprLegs K a = some (sa, ta)) :
    ∃ c₁ c₂, splitItems R.program n ta = some (c₁, c₂) ∧
      R.exprLegs K j = some (sa, c₁ ++ [Item.node p false, Item.node p true] ++ c₂) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  obtain ⟨src, tgt, hlg, -⟩ := hT j hj
  have hlg' := hlg
  rw [exprLegs_eq K R j hj, hej] at hlg'
  simp only [ENode.legs, ha, ite_true, hla, Option.bind_some] at hlg'
  obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hlg'
  exact ⟨c.1, c.2, hc, by rw [hlg, ← hce]⟩

theorem nodeTagged_placeCup {R : Record} (hE : Record.ExpOK Cat K R) {j p a n : ℕ}
    (he : R.exprs[j]? = some (.placeCup p a n)) (ha : a < j) {sa ta : List Item}
    (hla : R.exprLegs K a = some (sa, ta)) {c₁ c₂ : List Item} (hs : splitItems R.program n ta = some (c₁, c₂)) :
    Record.nodeTagged Cat K R j = .comp (Record.nodeTagged Cat K R a)
      (Cat.cupStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, false) (Cat.ports R.program c₂)) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  have hxa := hE.plusAt hla
  apply nodeTagged_eq_of_plusAt
  unfold Record.plusAt
  rw [PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := R.program) (Cat.legTag R.program) K (R.exprLegs K)
    R.exprs hj hej ha]
  unfold Record.plusAt at hxa
  rw [hxa]; simp [hla, hs]

/-- **A cup placed in the map and the node of a form at the same letter** keeps the runs of the map against the
node. -/
theorem formAtX_placeCup {R : Record} (hE : Record.ExpOK Cat K R) {m c m' c' p n : ℕ}
    (hm : R.exprs[m']? = some (.placeCup p m n)) (hc : R.exprs[c']? = some (.placeCup p c n)) (hmlt : m < m')
    (hclt : c < c') (H : Record.FormAtX Cat K R m c) (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c')) :
    Record.FormAtX Cat K R m' c' := by
  obtain ⟨⟨sa, ta, hlm, hlc⟩, X⟩ := H
  obtain ⟨c₁, c₂, hs, hl'⟩ := exprLegs_placeCup_of hE.typed hc hclt hlc
  obtain ⟨c₁', c₂', hs', hlm'⟩ := exprLegs_placeCup_of hE.typed hm hmlt hlm
  rw [hs] at hs'; cases hs'
  refine ⟨⟨sa, _, hlm', hl'⟩, ?_⟩
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩ := X
  have ec := nodeTagged_placeCup hE hc hclt hlc hs
  have em := nodeTagged_placeCup hE hm hmlt hlm hs
  have hQ : Record.NoShOcc Cat K R
      (Cat.cupStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, false) (Cat.ports R.program c₂)) := by
    have := hsh; rw [ec] at this; exact this.comp_right
  rw [ec, em]
  exact formRunsX_comp _ X (fun o x y φ => PlusCatalogue.runJoins_cupStepM _ _ _ _ o x y φ)
    (cupStepM_leaves_noTable Cat R.program _ _ _) (fun o => compPairs_cupStepM_nil Cat R.program _ _ _ _ o) hQ

/-! ## The identity on the strings of a list of nodes -/

theorem identChainE_eq_idPorts (ws : WordProgram) : ∀ (q : ℕ) (qs : List ℕ),
    Cat.identChainE ws (q :: qs) = Cat.idPorts ws ((q :: qs).map fun q => (Cat.flatAddr ws q, false))
  | _, [] => rfl
  | q, q' :: qs => by
    simp only [PlusCatalogue.identChainE, List.map_cons, PlusCatalogue.idPorts]
    rw [identChainE_eq_idPorts ws q' qs, List.map_cons]

/-- **The composite of the map and the node of a form with the identity on the strings of a list of nodes** keeps
the runs of the map against the node: `m'` and `c'` compose `m` and `c` with the identity expressions `bm`, `bc` of
the nodes `qs`. -/
theorem formAtX_mcompIdents {R : Record} (hE : Record.ExpOK Cat K R) {m c m' c' bm bc : ℕ} {qs : List ℕ}
    (hqs : qs ≠ []) (hm : R.exprs[m']? = some (.mcomp m bm)) (hc : R.exprs[c']? = some (.mcomp c bc))
    (hmlt : m < m') (hclt : c < c') (hbm : bm < m') (hbc : bc < c')
    (hxm : Record.plusAt Cat (Cat.legTag R.program) K R bm = some (Cat.identChainE R.program qs))
    (hxc : Record.plusAt Cat (Cat.legTag R.program) K R bc = some (Cat.identChainE R.program qs))
    (hlbm : R.exprLegs K bm = some (qs.map (Item.node · false), qs.map (Item.node · false)))
    (hlbc : R.exprLegs K bc = some (qs.map (Item.node · false), qs.map (Item.node · false)))
    (H : Record.FormAtX Cat K R m c) (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c')) :
    Record.FormAtX Cat K R m' c' := by
  obtain ⟨⟨sa, ta, hlm, hlc⟩, X⟩ := H
  obtain ⟨hl', hp'⟩ := plusAt_mcomp_sl Cat K hE.typed hc hclt hbc (hE.plusAt hlc) hxc hlc hlbc
  obtain ⟨hlm', hpm'⟩ := plusAt_mcomp_sl Cat K hE.typed hm hmlt hbm (hE.plusAt hlm) hxm hlm hlbm
  refine ⟨⟨sa, _, hlm', hl'⟩, ?_⟩
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩ := X
  obtain ⟨q₀, qs₀, rfl⟩ := List.exists_cons_of_ne_nil hqs
  have ec := nodeTagged_eq_of_plusAt hp'
  have em := nodeTagged_eq_of_plusAt hpm'
  have hQ : Record.NoShOcc Cat K R (Cat.identChainE R.program (q₀ :: qs₀)) := by
    have := hsh; rw [ec] at this; exact this.comp_right
  rw [ec, em]
  rw [identChainE_eq_idPorts] at hQ ⊢
  exact formRunsX_comp _ X (fun o x y φ => PlusCatalogue.runJoins_idPorts _ _ _ _ o x y φ)
    (fun e he l s t h => by
      obtain ⟨w, hw⟩ := PlusCatalogue.leavesFrom_idPorts_tables Cat R.program _ 0 e he
      rw [hw] at h; cases h)
    (fun o => compPairs_idPorts_nil Cat R.program _ _ o) hQ

end SymPlGH.Paper.Section14Record
