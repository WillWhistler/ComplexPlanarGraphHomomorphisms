module

public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeTrack
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodes

/-!
# The steps of the merged content on the expansions of one record, with the codes of the maps

At one record `R` whose nodes have their expansions (`Record.ExpOK`), the runs of the map of a form against its node
(`Record.FormAtX`) pass through the nodes that a step of the merged content writes, and the codes of the markers of
the map are followed:

* a rotation (`Record.formAtX_rotNodes`), given the runs through the rotation map at `R` (`Record.RotRunsAt`): the
  codes stay;
* the juxtaposition (`Record.formAtX_juxtNodes`): the codes are those of the gathering map, then those of the two maps;
* a closing (`Record.formAtX_closeNodes`): the codes stay.

At each step the items of the target of the node stay nodes of the program (`Record.TgtNodesAt`), and no shared leaf
occurring in the new node, none occurs in the old ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (K) in
/-- **The items of the target of a node are nodes of the program.** -/
def Record.TgtNodesAt (R : Record) (c : ℕ) : Prop :=
  ∀ sa ta, R.exprLegs K c = some (sa, ta) → ∀ it ∈ ta, itemIsNode R.program it = true

variable (Cat K) in
/-- **The runs through the rotation map at `R`**: at the nodes of a rotation (the rotation `c'` of the node `c`, the
scalar `m'` of the rotation map `m₀` of the map `m` with its two sides `tR`, `tL`, each an identity or a transport on
the string of `p`), the runs of `m` against `c` give those of `m'` against `c'`, with the same codes, when the items of
the target of `m` are nodes and no shared leaf occurs in `c'`. -/
def Record.RotRunsAt (R : Record) : Prop :=
  ∀ {c c' m m' m₀ tR tL k ci p : ℕ}, R.exprs[c']? = some (.rotate c k) → R.exprs[m']? = some (.scalar ci m₀) →
    R.exprs[m₀]? = some (.rotMap tR tL m k) → c < c' → m < m₀ → m₀ < m' → tR < m₀ → tL < m₀ →
    (R.exprs[tR]? = some (.ident p) ∨ ∃ w inv, R.exprs[tR]? = some (.transport p w inv)) →
    (R.exprs[tL]? = some (.ident p) ∨ ∃ w inv, R.exprs[tL]? = some (.transport p w inv)) →
    Record.TgtNodesAt K R m → Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c') →
    Record.FormAtX Cat K R m c →
    Record.FormAtX Cat K R m' c' ∧ codesAt (Record.nodeTagged Cat K R m') 0 = codesAt (Record.nodeTagged Cat K R m) 0

/-- The codes of an expression without tables are none. -/
theorem codesAt_nil_of_noTable {Q : CExpr P.R.signature} (h : ∀ e ∈ leavesFrom Q 0, ∀ l s t, e.2 ≠ CExpr.table l s t) :
    codesAt Q 0 = [] := by
  unfold codesAt
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  unfold mcode
  split
  · rename_i l s t heq; exact absurd heq (h e he l s t)
  · rfl

theorem tgtNodesAt_map {R : Record} {m c : ℕ} (X : Record.FormAtX Cat K R m c) (hT : Record.TgtNodesAt K R c) :
    Record.TgtNodesAt K R m := by
  obtain ⟨⟨sa, ta, hlm, hlc⟩, -⟩ := X
  intro sa' ta' h
  rw [hlm] at h; cases h
  exact hT [] ta hlc

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotSideNode_shape (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    rotSideNode ops s Q p o = .ident p ∨ ∃ w inv, rotSideNode ops s Q p o = .transport p w inv := by
  cases o with
  | none => exact .inl rfl
  | some b => exact .inr ⟨_, _, rfl⟩

/-! ## A rotation -/

/-- **A rotation on the expansions of `R`**: the nodes of `rotateNodes` written at the end of the expressions of `s`. -/
theorem Record.formAtX_rotNodes {R : Record} (hE : Record.ExpOK Cat K R) (RA : Record.RotRunsAt Cat K R)
    {s : Record} {fm : BVForm} {p k : ℕ}
    (hx : ∀ i (e : ENode), (rotateNodes ops s fm p k)[i]? = some e → R.exprs[s.exprs.length + i]? = some e)
    (hm : fm.map < s.exprs.length) (hn : fm.node < s.exprs.length) (X : Record.FormAtX Cat K R fm.map fm.node)
    (hT : Record.TgtNodesAt K R fm.node)
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (s.exprs.length + 4))) :
    Record.FormAtX Cat K R (s.exprs.length + 3) (s.exprs.length + 4) ∧
      codesAt (Record.nodeTagged Cat K R (s.exprs.length + 3)) 0 = codesAt (Record.nodeTagged Cat K R fm.map) 0 ∧
      Record.TgtNodesAt K R (s.exprs.length + 4) ∧ Record.NoShOcc Cat K R (Record.nodeTagged Cat K R fm.node) := by
  have h0 := hx 0 _ rfl
  have h1 := hx 1 _ rfl
  have h2 := hx 2 _ rfl
  have h3 := hx 3 _ rfl
  have h4 := hx 4 _ rfl
  simp only [rotateNodes, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at h0 h1 h2 h3 h4
  have side : ∀ (b : Bool) (o : Option ℕ) (j : ℕ), R.exprs[j]? = some (rotSideNode ops b (s.program.word p) p o) →
      R.exprs[j]? = some (.ident p) ∨ ∃ w inv, R.exprs[j]? = some (.transport p w inv) := by
    intro b o j hj
    rcases rotSideNode_shape ops b (s.program.word p) p o with h | ⟨w, inv, h⟩
    · exact .inl (by rw [hj, h])
    · exact .inr ⟨w, inv, by rw [hj, h]⟩
  obtain ⟨⟨sa, ta, hlm, hlc⟩, -⟩ := id X
  obtain ⟨X', hcodes⟩ := RA h4 h3 h2 (by omega) (by omega) (by omega) (by omega) (by omega)
    (side true fm.right _ h0) (side false fm.left _ h1) (tgtNodesAt_map X hT) hsh X
  obtain ⟨cY, cC, hsp, hl4, hp4⟩ := plusAt_rotate Cat K hE.typed h4 (by omega) (hE.plusAt hlc) hlc
  refine ⟨X', hcodes, ?_, ?_⟩
  · intro sa' ta' h it hit
    rw [hl4] at h; cases h
    have := (splitItems_spec' R.program _ ta _ hsp).1
    exact hT [] ta hlc it (by rw [this]; simp only [List.mem_append] at hit ⊢; tauto)
  · have h' := hsh
    rw [nodeTagged_eq_of_plusAt hp4] at h'
    exact h'.rotE

/-! ## The juxtaposition -/

/-- **The juxtaposition on the expansions of `R`**: the gathering fixed map at `g`, then `juxtNodes`, given the runs of
the gathering map on the two maps (`Record.formRunsX_gather_at`). -/
theorem Record.formAtX_juxtNodes {R : Record} (hE : Record.ExpOK Cat K R)
    {g t ci : ℕ} {A B : List ℕ} {f₁ f₂ : BVForm} {k : Fin P.R.signature.coupons}
    (e0 : R.exprs[g]? = some (.fixedMap t A B)) (e1 : R.exprs[g + 1]? = some (.mtensor f₁.map f₂.map))
    (e2 : R.exprs[g + 2]? = some (.mcomp g (g + 1))) (e3 : R.exprs[g + 3]? = some (.scalar ci (g + 2)))
    (e4 : R.exprs[g + 4]? = some (.juxt f₁.node f₂.node))
    (hm₁ : f₁.map < g) (hm₂ : f₂.map < g) (hn₁ : f₁.node < g) (hn₂ : f₂.node < g)
    (hk : Cat.fixed t (legWord R.program A) (legWord R.program B) = some k)
    (Y : ∃ back fwd bBack bFwd NewM NewC, FormRunsX Cat K R
      (.comp (Cat.wrapOcc R.program (Cat.legTag R.program g 0) k (Cat.flatW (legWord R.program A))
        (Cat.flatW (legWord R.program B)))
        (.tensor (Record.nodeTagged Cat K R f₁.map) (Record.nodeTagged Cat K R f₂.map)))
      (.tensor (Record.nodeTagged Cat K R f₁.node) (Record.nodeTagged Cat K R f₂.node)) back fwd bBack bFwd NewM NewC)
    (X₁ : Record.FormAtX Cat K R f₁.map f₁.node) (X₂ : Record.FormAtX Cat K R f₂.map f₂.node)
    (hT₁ : Record.TgtNodesAt K R f₁.node) (hT₂ : Record.TgtNodesAt K R f₂.node) :
    Record.FormAtX Cat K R (g + 3) (g + 4) ∧
      codesAt (Record.nodeTagged Cat K R (g + 3)) 0 =
        codesAt (Cat.wrapOcc R.program (Cat.legTag R.program g 0) k (Cat.flatW (legWord R.program A))
          (Cat.flatW (legWord R.program B))) 0 ++
          (codesAt (Record.nodeTagged Cat K R f₁.map) 0 ++ codesAt (Record.nodeTagged Cat K R f₂.map) 0) ∧
      Record.TgtNodesAt K R (g + 4) := by
  have hsome : ∀ j < g, Record.plusAt Cat (Cat.legTag R.program) K R j = some (Record.nodeTagged Cat K R j) := by
    intro j hj
    obtain ⟨hg, -⟩ := List.getElem?_eq_some_iff.mp e0
    obtain ⟨s, t, hl, -⟩ := hE.typed j (by omega)
    exact hE.plusAt hl
  have XJ := formRunsX_juxt_at e0 e1 e2 e3 e4 hm₁ hm₂ hn₁ hn₂ hsome hk Y
  obtain ⟨⟨sa₁, ta₁, hlm₁, hlc₁⟩, -⟩ := id X₁
  obtain ⟨⟨sa₂, ta₂, hlm₂, hlc₂⟩, -⟩ := id X₂
  -- the items
  obtain ⟨hg0, hej0⟩ := List.getElem?_eq_some_iff.mp e0
  obtain ⟨hg1, hej1⟩ := List.getElem?_eq_some_iff.mp e1
  obtain ⟨hg2, hej2⟩ := List.getElem?_eq_some_iff.mp e2
  obtain ⟨hg3, hej3⟩ := List.getElem?_eq_some_iff.mp e3
  have hl0 : R.exprLegs K g = some (A.map (Item.node · false), B.map (Item.node · false)) := by
    rw [exprLegs_eq K R g hg0, hej0]; rfl
  have hl1 : R.exprLegs K (g + 1) = some (sa₁ ++ sa₂, ta₁ ++ ta₂) := by
    rw [exprLegs_eq K R (g + 1) hg1, hej1]
    simp [ENode.legs, show f₁.map < g + 1 by omega, show f₂.map < g + 1 by omega, hlm₁, hlm₂]
  obtain ⟨s₂, t₂, hl2, -⟩ := hE.typed (g + 2) hg2
  have hl2' := hl2
  rw [exprLegs_eq K R (g + 2) hg2, hej2] at hl2'
  simp only [ENode.legs, show g < g + 2 by omega, show g + 1 < g + 2 by omega, ite_true, hl0, hl1,
    Option.bind_some] at hl2'
  have hl2e : R.exprLegs K (g + 2) = some (A.map (Item.node · false), ta₁ ++ ta₂) := by
    rw [hl2]; split at hl2'
    · exact hl2'.symm
    · cases hl2'
  have hl3 : R.exprLegs K (g + 3) = some (A.map (Item.node · false), ta₁ ++ ta₂) := by
    rw [exprLegs_eq K R (g + 3) hg3, hej3]
    simp only [ENode.legs, show g + 2 < g + 3 by omega, ite_true]
    exact hl2e
  obtain ⟨hl4, -⟩ := plusAt_juxt Cat K e4 (by omega) (by omega) (hE.plusAt hlc₁) (hE.plusAt hlc₂) hlc₁ hlc₂
  -- the expansion of the map
  have pG := plusAt_fixedMap (Cat := Cat) (K := K) e0 hk
  have p1 : Record.plusAt Cat (Cat.legTag R.program) K R (g + 1) =
      some (.tensor (Record.nodeTagged Cat K R f₁.map) (Record.nodeTagged Cat K R f₂.map)) := by
    rw [plusAt_eq Cat _ K R _ hg1, hej1]
    simp [PlusCatalogue.nodePlus, hsome _ hm₁, hsome _ hm₂, show f₁.map < g + 1 by omega,
      show f₂.map < g + 1 by omega]
  have p2 : Record.plusAt Cat (Cat.legTag R.program) K R (g + 2) =
      some (.comp (Cat.wrapOcc R.program (Cat.legTag R.program g 0) k (Cat.flatW (legWord R.program A))
        (Cat.flatW (legWord R.program B)))
        (.tensor (Record.nodeTagged Cat K R f₁.map) (Record.nodeTagged Cat K R f₂.map))) := by
    rw [plusAt_eq Cat _ K R _ hg2, hej2]
    simp [PlusCatalogue.nodePlus, pG, p1]
  have p3 := plusAt_scalar' (Cat := Cat) (K := K) e3 (by omega)
  refine ⟨⟨⟨_, _, hl3, hl4⟩, XJ⟩, ?_, ?_⟩
  · rw [nodeTagged_eq_of_plusAt (p3.trans p2), codesAt_comp, codesAt_tensor]
  · intro sa' ta' h it hit
    rw [hl4] at h; cases h
    rcases List.mem_append.mp hit with hit | hit
    · exact hT₁ [] ta₁ hlc₁ it hit
    · exact hT₂ [] ta₂ hlc₂ it hit

/-! ## A closing -/

/-- **A closing on the expansions of `R`**: the map and the node closed at the same letter against the same node. -/
theorem Record.formAtX_closeNodes {R : Record} (hE : Record.ExpOK Cat K R) {m c m' c' n p : ℕ}
    (hm : R.exprs[m']? = some (.close m n p)) (hc : R.exprs[c']? = some (.close c n p)) (hmlt : m < m')
    (hclt : c < c') (X : Record.FormAtX Cat K R m c) (hT : Record.TgtNodesAt K R c)
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c')) :
    Record.FormAtX Cat K R m' c' ∧
      codesAt (Record.nodeTagged Cat K R m') 0 = codesAt (Record.nodeTagged Cat K R m) 0 ∧
      Record.TgtNodesAt K R c' ∧ Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c) := by
  have X' := formAtX_close hE hm hc hmlt hclt X hsh
  obtain ⟨⟨sa, ta, hlm, hlc⟩, -⟩ := id X
  obtain ⟨c₁, c₂, d₁, d₂, hs₁, hs₂, hl'⟩ := exprLegs_close_of hE.typed hc hclt hlc
  refine ⟨X', ?_, ?_, ?_⟩
  · rw [nodeTagged_close hE hm hmlt hlm hs₁ hs₂, codesAt_comp,
      codesAt_nil_of_noTable (capStepM_leaves_noTable R.program _ _ _), List.append_nil]
  · intro sa' ta' h it hit
    rw [hl'] at h; cases h
    have e1 := (splitItems_spec' R.program _ ta _ hs₁).1
    have e2 := (splitItems_spec' R.program _ c₂ _ hs₂).1
    refine hT [] ta hlc it ?_
    rw [e1, e2]
    simp only [List.mem_append] at hit ⊢
    tauto
  · have h' := hsh
    rw [nodeTagged_close hE hc hclt hlc hs₁ hs₂] at h'
    exact h'.comp_left

/-! ## No shared leaf in the earlier nodes -/

/-- No shared leaf occurring in a rotation, none occurs in the rotated node. -/
theorem Record.noShOcc_of_rotate {R : Record} (hE : Record.ExpOK Cat K R) {c c' k : ℕ}
    (he : R.exprs[c']? = some (.rotate c k)) (hc : c < c')
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c')) :
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨s', t', hl', -⟩ := hE.typed c' hj
  rw [exprLegs_eq K R c' hj, hej] at hl'
  simp only [ENode.legs, hc, ite_true, Option.bind_eq_some_iff] at hl'
  obtain ⟨x, hx, hx'⟩ := hl'
  split at hx'
  · rename_i h0
    have hla : R.exprLegs K c = some ([], x.2) := by rw [hx, ← h0]
    obtain ⟨cY, cC, -, -, hp⟩ := plusAt_rotate Cat K hE.typed he hc (hE.plusAt hla) hla
    have h' := hsh
    rw [nodeTagged_eq_of_plusAt hp] at h'
    exact h'.rotE
  · cases hx'

/-- No shared leaf occurring in a closing, none occurs in the closed node. -/
theorem Record.noShOcc_of_close {R : Record} (hE : Record.ExpOK Cat K R) {c c' n p : ℕ}
    (he : R.exprs[c']? = some (.close c n p)) (hc : c < c')
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c')) :
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R c) := by
  obtain ⟨s, t, hl, -⟩ := hE.typed c (by have := (List.getElem?_eq_some_iff.mp he).1; omega)
  obtain ⟨c₁, c₂, d₁, d₂, hs₁, hs₂, -⟩ := exprLegs_close_of hE.typed he hc hl
  have h' := hsh
  rw [nodeTagged_close hE he hc hl hs₁ hs₂] at h'
  exact h'.comp_left

/-- No shared leaf occurring in a juxtaposition, none occurs in its two nodes. -/
theorem Record.noShOcc_of_juxt {R : Record} (hE : Record.ExpOK Cat K R) {a b j : ℕ}
    (he : R.exprs[j]? = some (.juxt a b)) (ha : a < j) (hb : b < j)
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R j)) :
    Record.NoShOcc Cat K R (Record.nodeTagged Cat K R a) ∧ Record.NoShOcc Cat K R (Record.nodeTagged Cat K R b) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨sa, ta, hla, -⟩ := hE.typed a (by omega)
  obtain ⟨sb, tb, hlb, -⟩ := hE.typed b (by omega)
  have hp : Record.plusAt Cat (Cat.legTag R.program) K R j =
      some (.tensor (Record.nodeTagged Cat K R a) (Record.nodeTagged Cat K R b)) := by
    rw [plusAt_eq Cat _ K R _ hj, hej]
    simp [PlusCatalogue.nodePlus, hE.plusAt hla, hE.plusAt hlb, ha, hb]
  have h' := hsh
  rw [nodeTagged_eq_of_plusAt hp] at h'
  exact ⟨h'.tensor_left, h'.tensor_right⟩

end SymPlGH.Paper.Section14Record
