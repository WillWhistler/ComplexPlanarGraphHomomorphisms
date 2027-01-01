module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLeafOriginTags
public import SymPlGH.Paper.Section14RecordPlusEntryLegNames

/-!
# The hole of a leg read backwards (Section 14.10, Lemmas 14.46 and 14.47; proof of
Lemma 14.23)

The expansion `D⁺`, its tags and the expansion with a marker on every leg are assembled node by node from the same
templates, except at the special nodes, whose templates are their expansions (`Record.LeafOriginJ`,
`leafOriginO_plusFromT`). So every marker of `Record.plusTagged` is a marker on a leg of a special node `i`: the leaf
of `D⁺` at its place carries the tag of the leaf at the same place of the expansion of the node `i` (`leafOrigin_root`).
At a context of `D⁺` and the evaluation expression whose holes carry the sites with their tags (`CtxTags`), that tag
names a hole of the context, the expansion of the node `i` and its evaluation, and the marker is the leaf of the hole
at its place (`bwdLegHoles`); in particular every leg read backwards lies in the hole of its node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## Templates of the nodes -/

section Templates

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (K : RecordKit)

/-- A special node: a detached tree, a fixed tensor or a fixed map. -/
def SpecForm (e : ENode) : Prop :=
  (∃ t w, e = .detached t w) ∨ (∃ t s g, e = .fixed t s g) ∨ (∃ t s g, e = .fixedMap t s g)

theorem nodeTemplate_spec (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item))
    (k : ℕ) {e : ENode} (he : SpecForm e) :
    Cat.nodeTemplate ws leg K legs k e = (Cat.nodePlus ws leg K legs (fun _ => none) k e).map fun x => [.inl x.tokens] := by
  rcases he with ⟨t, w, rfl⟩ | ⟨t, s, g, rfl⟩ | ⟨t, s, g, rfl⟩ <;> rfl

theorem nodeTemplate_ordinary (leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (k : ℕ) {e : ENode} (he : ¬ SpecForm e) :
    Cat.nodeTemplate ws leg₁ K legs k e = Cat.nodeTemplate ws leg₂ K legs k e := by
  cases e with
  | detached t w => exact absurd (Or.inl ⟨t, w, rfl⟩) he
  | fixed t s g => exact absurd (Or.inr (Or.inl ⟨t, s, g, rfl⟩)) he
  | fixedMap t s g => exact absurd (Or.inr (Or.inr ⟨t, s, g, rfl⟩)) he
  | _ => rfl

theorem noMark_idPortsT (ps : List (ℕ × Bool)) : NoMark (idPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_idPorts]; exact noMark_tokens_of_allPlain (allPlain_idPorts Cat ws ps)

theorem noMark_cupPortsT (ps : List (ℕ × Bool)) : NoMark (cupPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_cupPorts]; exact noMark_tokens_of_allPlain (allPlain_cupPorts Cat ws ps)

theorem noMark_capPortsT (ps : List (ℕ × Bool)) : NoMark (capPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_capPorts]; exact noMark_tokens_of_allPlain (allPlain_capPorts Cat ws ps)

theorem noMark_sideSeg (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ) {L : List CToken}
    (h : Cat.sideSeg ws D ok wires tgtWires t = .inl L) : NoMark L := by
  unfold PlusCatalogue.sideSeg at h
  split at h
  · simp only [Sum.inl.injEq] at h
    subst h
    have hR := sideE_legRel Cat ws (R := fun _ _ => False) D true wires tgtWires
      (LegRel.plain (c := CExpr.identity (0, false)) trivial)
    have hA := allPlain_of_legRel_self (fun _ h => h) hR rfl
    exact noMark_tokens_of_allPlain hA
  · cases h

/-- The expansion of a node that reads no leg is written by the expansion for itself. -/
theorem allPlain_nodePlus_noLeg (legs : ℕ → Option (List Item × List Item)) (k : ℕ) (e : ENode)
    (hleg : ∀ leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature,
      Cat.nodePlus ws leg₁ K legs (fun _ => none) k e = Cat.nodePlus ws leg₂ K legs (fun _ => none) k e)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) {x : CExpr P.R.signature}
    (hx : Cat.nodePlus ws leg K legs (fun _ => none) k e = some x) : AllPlain x := by
  rw [hleg leg (fun _ _ _ _ => .cup (0, false))] at hx
  have hrel := nodePlus_legRel Cat ws (leg₁ := fun _ _ _ _ => .cup (0, false)) (leg₂ := fun _ _ _ _ => .cap (0, false))
    K legs (env₁ := fun _ => none) (env₂ := fun _ => none) (fun _ => .none) k e
  rw [← hleg (fun _ _ _ _ => .cup (0, false)) (fun _ _ _ _ => .cap (0, false)), hx] at hrel
  cases hrel with
  | some h =>
      refine allPlain_of_legRel_self (fun c hc => ?_) h rfl
      obtain ⟨i, j, o, a, h1, h2⟩ := hc
      rw [h1] at h2
      cases h2

end Templates

/-- Closes the goals `NoMark` of the literal tokens of a template. -/
macro "nomark" : tactic => `(tactic| repeat' (first
  | exact noMark_nil
  | exact noMark_idPortsT _ _ _
  | exact noMark_cupPortsT _ _ _
  | exact noMark_capPortsT _ _ _
  | exact fun h => by simp at h
  | refine noMark_cons ?_ ?_
  | refine noMark_append ?_ ?_))

section Templates2

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (K : RecordKit)

/-- **The literal tokens of the template of an ordinary node carry no marker.** -/
theorem noMark_nodeTemplate (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (legs : ℕ → Option (List Item × List Item)) (k : ℕ) {e : ENode} (he : ¬ SpecForm e) {segs : List Seg}
    (h : Cat.nodeTemplate ws leg K legs k e = some segs) : ∀ L, Sum.inl L ∈ segs → NoMark L := by
  cases e with
  | detached t w => exact absurd (Or.inl ⟨t, w, rfl⟩) he
  | fixed t s g => exact absurd (Or.inr (Or.inl ⟨t, s, g, rfl⟩)) he
  | fixedMap t s g => exact absurd (Or.inr (Or.inr ⟨t, s, g, rfl⟩)) he
  | transport p w inv =>
      simp only [PlusCatalogue.nodeTemplate, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      intro L hL; simp at hL; subst hL
      exact noMark_tokens_of_allPlain (allPlain_nodePlus_noLeg Cat ws K legs k (.transport p w inv)
        (fun _ _ => rfl) leg hx)
  | rotMap tR tL j k' =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨lR, -, lL, -, lJ, -, cJ, -, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := h
      intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with hL | hL | hL | hL | hL | hL | hL
      · simp only [Sum.inl.injEq] at hL; subst hL; nomark
      · exact noMark_sideSeg Cat ws _ _ _ _ _ hL.symm
      · simp only [Sum.inl.injEq] at hL; subst hL; nomark
      · exact noMark_sideSeg Cat ws _ _ _ _ _ hL.symm
      · simp only [Sum.inl.injEq] at hL; subst hL; nomark
      · cases hL
      · simp only [Sum.inl.injEq] at hL; subst hL; nomark
  | _ =>
      simp only [PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, Option.map_some, Option.some.injEq] at h
      first
        | (subst h; intro L hL; simp at hL; try subst hL; nomark)
        | (obtain ⟨la, -, c, -, rfl⟩ := h; intro L hL; simp at hL
           first | (subst hL; nomark) | (rcases hL with rfl | rfl <;> nomark))
        | (obtain ⟨la, -, c, -, d, -, rfl⟩ := h; intro L hL; simp at hL; subst hL; nomark)

end Templates2

/-! ## The invariant of the leaves of the markers -/

section Origin

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

set_option hygiene false in
local notation "𝐥₁" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
set_option hygiene false in
local notation "𝐥₂" => Cat.legTag r.program

/-- **The leaves of the markers**, for the tokens `T` of an expansion with the standard legs, their tags `A`, and
the tokens `T'` of the expansion with markers: the tags have the length of the tokens, the two expansions have the
same number of leaves, and at the place of a marker of `T'`, on a leg of the node `i`, the tag of the leaf of `T` is
the tag of the leaf at the place of that marker in the expansion of the node `i`. -/
def Record.LeafOriginJ (T A T' : List CToken) : Prop :=
  A.length = T.length ∧ (T.filter isLeafTok).length = (T'.filter isLeafTok).length ∧
  ∀ (p l : ℕ) (α : ℕ × Bool), (T'.filter isLeafTok)[p]? = some (2, l, α, α) → α.2 = true →
    ∃ (i jj o : ℕ) (a : Letter) (d dT : CExpr P.R.signature) (q : ℕ), Record.specNode r i = true ∧
      Cat.nodePlus r.program 𝐥₁ K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some d ∧
      Cat.nodePlus r.program 𝐥₂ K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some dT ∧
      (q, Cat.legTag r.program i jj o a) ∈ leavesFrom dT 0 ∧ l = legCode i jj o ∧ q < leafCount d ∧
      (leafTagsOf T A)[p]? = (leafTagsOf d.tokens (d.tokens.mapIdx fun j _ => tagTok i 0 j))[q]?

/-- The invariant of the leaves of the markers on optional token lists: all three absent, or all three present. -/
def Record.LeafOriginO (x a y : Option (List CToken)) : Prop :=
  (x = none ∧ a = none ∧ y = none) ∨ ∃ T A T', x = some T ∧ a = some A ∧ y = some T' ∧ Record.LeafOriginJ Cat K r T A T'

theorem leafOriginJ_nil : Record.LeafOriginJ Cat K r [] [] [] :=
  ⟨rfl, rfl, fun p l α h => by simp at h⟩

theorem leafOriginJ_append {T₁ A₁ T₁' T₂ A₂ T₂' : List CToken} (h₁ : Record.LeafOriginJ Cat K r T₁ A₁ T₁')
    (h₂ : Record.LeafOriginJ Cat K r T₂ A₂ T₂') : Record.LeafOriginJ Cat K r (T₁ ++ T₂) (A₁ ++ A₂) (T₁' ++ T₂') := by
  obtain ⟨l1, c1, m1⟩ := h₁
  obtain ⟨l2, c2, m2⟩ := h₂
  refine ⟨by simp [l1, l2], by simp [List.filter_append, c1, c2], ?_⟩
  intro p l α hp hα
  rw [List.filter_append] at hp
  rw [leafTagsOf_append l1.symm]
  have hL := length_leafTagsOf l1.symm
  by_cases hpl : p < (T₁'.filter isLeafTok).length
  · rw [List.getElem?_append_left hpl] at hp
    obtain ⟨i, jj, o, a, d, dT, q, h1, h2, h3, h4, h5, h6, h7⟩ := m1 p l α hp hα
    refine ⟨i, jj, o, a, d, dT, q, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [List.getElem?_append_left (by omega)]
    exact h7
  · rw [List.getElem?_append_right (by omega)] at hp
    obtain ⟨i, jj, o, a, d, dT, q, h1, h2, h3, h4, h5, h6, h7⟩ := m2 _ l α hp hα
    refine ⟨i, jj, o, a, d, dT, q, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [List.getElem?_append_right (by omega), hL, c1]
    exact h7

theorem leafOriginJ_lit (k s : ℕ) {L : List CToken} (hL : NoMark L) :
    Record.LeafOriginJ Cat K r L (L.mapIdx fun j _ => tagTok k s j) L := by
  refine ⟨by simp, rfl, fun p l α hp hα => ?_⟩
  have hm : (2, l, α, α) ∈ L := (List.mem_filter.mp (List.mem_of_getElem? hp)).1
  rw [hL l α hm] at hα
  cases hα

theorem leafOriginO_cons {F₁ F₂ F₃ : Seg → Option (List CToken)} {g g' : Seg} {gs gs' : List Seg}
    (hg : Record.LeafOriginO Cat K r (F₁ g) (F₂ g') (F₃ g))
    (hs : Record.LeafOriginO Cat K r ((gs.mapM F₁).map List.flatten) ((gs'.mapM F₂).map List.flatten)
      ((gs.mapM F₃).map List.flatten)) :
    Record.LeafOriginO Cat K r (((g :: gs).mapM F₁).map List.flatten) (((g' :: gs').mapM F₂).map List.flatten)
      (((g :: gs).mapM F₃).map List.flatten) := by
  rw [List.mapM_cons, List.mapM_cons, List.mapM_cons]
  rcases hg with ⟨h1, h2, h3⟩ | ⟨T, A, T', h1, h2, h3, hJ⟩
  · left; simp [h1, h2, h3]
  · rw [h1, h2, h3]
    rcases hs with ⟨s1, s2, s3⟩ | ⟨U, B, U', s1, s2, s3, hJ'⟩
    · left
      simp only [Option.map_eq_none_iff] at s1 s2 s3
      simp [s1, s2, s3]
    · right
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp s1
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp s2
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp s3
      refine ⟨T ++ u.flatten, A ++ b.flatten, T' ++ u'.flatten, ?_, ?_, ?_, leafOriginJ_append Cat K r hJ hJ'⟩ <;>
        simp [hu, hb, hu']

theorem leafOriginO_segs (k : ℕ) {envT envA envT' : ℕ → Option (List CToken)}
    (henv : ∀ a, Record.LeafOriginO Cat K r (envT a) (envA a) (envT' a)) :
    ∀ (s : ℕ) (segs : List Seg), (∀ L, Sum.inl L ∈ segs → NoMark L) →
      Record.LeafOriginO Cat K r
        ((segs.mapM fun g => match g with | Sum.inl t => some t | Sum.inr a => envT a).map List.flatten)
        (((tagSegsFrom k s segs).mapM fun g => match g with | Sum.inl t => some t | Sum.inr a => envA a).map
          List.flatten)
        ((segs.mapM fun g => match g with | Sum.inl t => some t | Sum.inr a => envT' a).map List.flatten)
  | _, [], _ => Or.inr ⟨[], [], [], rfl, rfl, rfl, leafOriginJ_nil Cat K r⟩
  | s, g :: gs, hlit => by
      simp only [tagSegsFrom]
      refine leafOriginO_cons Cat K r ?_ (leafOriginO_segs k henv (s + 1) gs fun L hL =>
        hlit L (List.mem_cons_of_mem _ hL))
      cases g with
      | inl L => exact Or.inr ⟨L, _, L, rfl, rfl, rfl, leafOriginJ_lit Cat K r k s (hlit L (by simp))⟩
      | inr a => exact henv a

theorem leafOriginJ_spec (k : ℕ) (hs : Record.specNode r k = true) {d dT : CExpr P.R.signature}
    (hd : Cat.nodePlus r.program 𝐥₁ K (r.exprLegs K) (fun _ => none) k (r.exprs.getD k (.cup 0)) = some d)
    (hdT : Cat.nodePlus r.program 𝐥₂ K (r.exprLegs K) (fun _ => none) k (r.exprs.getD k (.cup 0)) = some dT)
    (hrel : LegRel (LegPairAt 𝐥₁ 𝐥₂ k) d dT) :
    Record.LeafOriginJ Cat K r d.tokens (d.tokens.mapIdx fun j _ => tagTok k 0 j) dT.tokens := by
  have hR : ∀ c c', LegPairAt 𝐥₁ 𝐥₂ k c c' → IsLeaf c ∧ IsLeaf c' := by
    rintro c c' ⟨j, o, a, rfl, rfl⟩
    refine ⟨?_, trivial⟩
    unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    split
    · trivial
    · split <;> trivial
  obtain ⟨hc, hF⟩ := LegRel.leaves hR hrel 0
  refine ⟨by simp, by rw [length_filter_leaf, length_filter_leaf, hc], fun p l α hp hα => ?_⟩
  have hmap := getElem?_leavesFrom_map dT p
  rw [hp] at hmap
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hmap
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨hx1, hx2⟩ := hxe
  have hxl : IsLeaf x.2 := isLeaf_of_mem_leavesFrom dT 0 (List.mem_of_getElem? hx)
  have hxt := eq_table_of_nodeTok hxl hx2
  obtain ⟨x', hx', hrx⟩ : ∃ x', (leavesFrom d 0)[p]? = some x' ∧
      (x'.1 = x.1 ∧ ((x'.2 = x.2 ∧ PlainLeaf x'.2) ∨ LegPairAt 𝐥₁ 𝐥₂ k x'.2 x.2)) := by
    have hlt : p < (leavesFrom dT 0).length := (List.getElem?_eq_some_iff.mp hx).1
    have hlt' : p < (leavesFrom d 0).length := by rw [hF.length_eq]; exact hlt
    refine ⟨(leavesFrom d 0)[p], List.getElem?_eq_getElem hlt', ?_⟩
    have := hF.get hlt' hlt
    simp only [List.get_eq_getElem] at this
    rw [List.getElem?_eq_getElem hlt] at hx
    simp only [Option.some.injEq] at hx
    rw [← hx]
    exact this
  rcases hrx.2 with ⟨he, hpl⟩ | ⟨jj, o, a, -, h2⟩
  · rw [he, hxt] at hpl
    simp [PlainLeaf] at hpl
    rw [hpl] at hα
    cases hα
  · rw [hxt] at h2
    simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h2
    refine ⟨k, jj, o, a, d, dT, p, hs, hd, hdT, ?_, h2.1, ?_, rfl⟩
    · have hm := List.mem_of_getElem? hx
      have hxeq : x = (p, Cat.legTag r.program k jj o a) := by
        rw [Prod.ext_iff]
        refine ⟨hx1, ?_⟩
        rw [hxt]
        simp only [PlusCatalogue.legTag, h2.1, h2.2.1, h2.2.2]
      rw [hxeq] at hm
      exact hm
    · have := (List.getElem?_eq_some_iff.mp hp).1
      rw [length_filter_leaf] at this
      omega

theorem orel_cases {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} (h : Option.Rel R x y) :
    (x = none ∧ y = none) ∨ ∃ a b, x = some a ∧ y = some b ∧ R a b := by
  cases h with
  | some h => exact Or.inr ⟨_, _, rfl, rfl, h⟩
  | none => exact Or.inl ⟨rfl, rfl⟩

/-- **The invariant of the leaves of the markers holds at every node**, when it holds at the earlier nodes. -/
theorem leafOriginO_node (k : ℕ) {envT envA envT' : ℕ → Option (List CToken)}
    (henv : ∀ a, Record.LeafOriginO Cat K r (envT a) (envA a) (envT' a)) :
    Record.LeafOriginO Cat K r
      (assemble (Cat.nodeTemplate r.program 𝐥₁ K (r.exprLegs K) k (r.exprs.getD k (.cup 0))) envT)
      (assemble (tagTm k (Record.pubTm Cat K r k (r.exprs.getD k (.cup 0)))) envA)
      (assemble (Cat.nodeTemplate r.program 𝐥₂ K (r.exprLegs K) k (r.exprs.getD k (.cup 0))) envT') := by
  by_cases hsp : SpecForm (r.exprs.getD k (.cup 0))
  · have hs : Record.specNode r k = true := by
      unfold Record.specNode
      rcases hsp with ⟨t, w, h⟩ | ⟨t, s, g, h⟩ | ⟨t, s, g, h⟩ <;> rw [h]
    simp only [Record.pubTm]
    rw [nodeTemplate_spec Cat r.program K 𝐥₁ _ k hsp, nodeTemplate_spec Cat r.program K 𝐥₂ _ k hsp]
    rcases orel_cases (nodePlus_legRelAt Cat r.program (leg₁ := 𝐥₁) (leg₂ := 𝐥₂) K (r.exprLegs K)
      (fun _ => none) (fun _ => none) k _ hsp) with ⟨h1, h2⟩ | ⟨d, dT, h1, h2, hrel⟩
    · left; rw [h1, h2]; simp [assemble, tagTm]
    · right
      refine ⟨d.tokens, d.tokens.mapIdx fun j _ => tagTok k 0 j, dT.tokens, ?_, ?_, ?_,
        leafOriginJ_spec Cat K r k hs h1 h2 hrel⟩ <;> (try rw [h1]) <;> (try rw [h2]) <;> simp [assemble, tagTm, tagSegsFrom]
  · simp only [Record.pubTm]
    rw [← nodeTemplate_ordinary Cat r.program K 𝐥₁ 𝐥₂ _ k hsp]
    cases htm : Cat.nodeTemplate r.program 𝐥₁ K (r.exprLegs K) k (r.exprs.getD k (.cup 0)) with
    | none => left; simp [assemble, tagTm]
    | some segs =>
        simp only [assemble, tagTm, Option.map_some, Option.bind_some]
        exact leafOriginO_segs Cat K r k henv 0 segs (noMark_nodeTemplate Cat r.program K _ _ k hsp htm)

theorem leafOriginO_getD_append {acc₁ accA acc₂ : List (Option (List CToken))}
    (h : ∀ j, Record.LeafOriginO Cat K r (acc₁.getD j none) (accA.getD j none) (acc₂.getD j none))
    {x a y : Option (List CToken)} (hx : Record.LeafOriginO Cat K r x a y) (hl₁ : acc₁.length = accA.length)
    (hl₂ : accA.length = acc₂.length) :
    ∀ j, Record.LeafOriginO Cat K r ((acc₁ ++ [x]).getD j none) ((accA ++ [a]).getD j none)
      ((acc₂ ++ [y]).getD j none) := by
  intro j
  simp only [List.getD_eq_getElem?_getD]
  by_cases hj : j < acc₁.length
  · rw [List.getElem?_append_left hj, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    have := h j
    simpa only [List.getD_eq_getElem?_getD] using this
  · by_cases he : j = acc₁.length
    · subst he
      rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      simpa [← hl₁, ← hl₂] using hx
    · left
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by simp; omega)]
      exact ⟨rfl, rfl, rfl⟩

/-- **The invariant of the leaves of the markers holds along the assembly of all nodes.** -/
theorem leafOriginO_plusFromT : ∀ (i : ℕ) (acc₁ accA acc₂ : List (Option (List CToken))) (es : List ENode),
    (∀ k (hk : k < es.length), r.exprs.getD (i + k) (.cup 0) = es[k]) →
    acc₁.length = accA.length → accA.length = acc₂.length →
    (∀ j, Record.LeafOriginO Cat K r (acc₁.getD j none) (accA.getD j none) (acc₂.getD j none)) →
    ∀ j, Record.LeafOriginO Cat K r
      ((plusFromT (Cat.nodeTemplate r.program 𝐥₁ K (r.exprLegs K)) i acc₁ es).getD j none)
      ((plusFromT (fun k e => tagTm k (Record.pubTm Cat K r k e)) i accA es).getD j none)
      ((plusFromT (Cat.nodeTemplate r.program 𝐥₂ K (r.exprLegs K)) i acc₂ es).getD j none)
  | _, _, _, _, [], _, _, _, h => h
  | i, acc₁, accA, acc₂, e :: rest, hes, hl₁, hl₂, h => by
      simp only [plusFromT]
      have he : r.exprs.getD i (.cup 0) = e := by
        have := hes 0 (by simp)
        simpa using this
      refine leafOriginO_plusFromT (i + 1) _ _ _ rest
        (fun k hk => by
          have := hes (k + 1) (by simp; omega)
          rw [show i + (k + 1) = i + 1 + k by omega] at this
          simpa using this) (by simp [hl₁]) (by simp [hl₂]) ?_
      have hn := leafOriginO_node Cat K r i h
      rw [he] at hn
      exact leafOriginO_getD_append Cat K r h hn hl₁ hl₂

/-- **At the root: the invariant of the leaves of the markers for `D⁺`, its tags and the expansion with markers**,
where the content of the plane of the record has an expansion. -/
theorem leafOrigin_root
    (hsQ : ((Cat.plusFrom r.program 𝐥₁ K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome) :
    Record.LeafOriginJ Cat K r (Record.plusD Cat K r).tokens (Record.pubTags Cat K r)
      (Record.plusTagged Cat K r).2.tokens := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsQ
  have hrel := forall₂_getD (plusFrom_legRel Cat r.program (leg₁ := 𝐥₁) (leg₂ := 𝐥₂) K (r.exprLegs K) r.exprs 0
    List.Forall₂.nil) r.rootNode
  rw [hy] at hrel
  obtain ⟨y₂, hy₂, -⟩ : ∃ y₂, (Cat.plusFrom r.program 𝐥₂ K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some y₂ ∧
      True := by
    rcases orel_cases hrel with ⟨h, -⟩ | ⟨a, b, -, hb, -⟩
    · cases h
    · exact ⟨b, hb, trivial⟩
  have hD : Record.plusD Cat K r = y := by
    simp only [Record.plusD, Record.plusWith, Record.plusWithG, hy, Option.getD_some]
  have hT : (Record.plusTagged Cat K r).2 = y₂ := by
    simp only [Record.plusTagged, Record.plusWithG, hy₂, Option.getD_some]
  have t1 := tokens_plusFrom Cat r.program 𝐥₁ K (r.exprLegs K) 0 [] [] r.exprs rfl (by simp) r.rootNode y hy
  have t2 := tokens_plusFrom Cat r.program 𝐥₂ K (r.exprLegs K) 0 [] [] r.exprs rfl (by simp) r.rootNode y₂ hy₂
  have hO := leafOriginO_plusFromT Cat K r 0 [] [] [] r.exprs (fun k hk => by simp [List.getD_eq_getElem?_getD, hk])
    rfl rfl (fun j => Or.inl ⟨by simp, by simp, by simp⟩) r.rootNode
  rw [t1, t2] at hO
  rcases hO with ⟨h1, -, -⟩ | ⟨T, A, T', h1, h2, h3, hJ⟩
  · cases h1
  · simp only [Option.some.injEq] at h1 h3
    have hA : Record.pubTags Cat K r = A := by
      unfold Record.pubTags
      rw [h2]; rfl
    rw [hD, hT, hA, h1, h3]
    exact hJ

end Origin

/-! ## The hole of a leg read backwards -/

section Holes

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)

set_option hygiene false in
local notation "𝐥₁" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
set_option hygiene false in
local notation "𝐥₂" => Cat.legTag r.program

/-- **Every leg read backwards lies in the hole of its node** (proof of Lemma 14.23): at a context of `D⁺` and the
evaluation expression whose holes carry the sites of the record with their tags, the marker of the leg `k` read
backwards, on the leg `o` of the local tensor `jj` of the node `i`, is a special node `i` whose expansion and
evaluation are a hole of the context, and the leaf of the leg is the leaf `p` of that hole, where the expansion of
the node `i` with a marker on every leg has the marker of the leg. -/
theorem bwdLegHoles
    (hsQ : ((Cat.plusFrom r.program 𝐥₁ K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
    (X : CompressedExpansion P.R.signature) (ws : WordProgram) (ρ : H) (Kc : SiteCtx P.R.signature)
    (hKL : Kc.fillL = Record.plusD Cat K r) {A' : List CToken}
    (hCT : CtxTags (Record.specNode r) (Record.SpecSiteK Cat Ev K 𝐥₁ r) Kc (Record.pubTags Cat K r) A') :
    ∀ k (hk : k < (Record.bwdLegs Cat K r).length),
      ∃ (i jj o : ℕ) (a : Letter) (d d' dT : CExpr P.R.signature) (vbE vbE' oE oE' : ℕ) (ρE : H) (p : ℕ),
        (Record.bwdLegs Cat K r)[k].2.1 = legCode i jj o ∧ Record.specNode r i = true ∧
        CtxHole T X ws Kc 0 0 ρ 0 0 d d' vbE vbE' ρE oE oE' ∧
        Cat.nodePlus r.program 𝐥₁ K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some d ∧
        evalNode Cat Ev K 𝐥₁ r (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some d' ∧
        Cat.nodePlus r.program 𝐥₂ K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) = some dT ∧
        (p, Cat.legTag r.program i jj o a) ∈ leavesFrom dT 0 ∧ (Record.bwdLegs Cat K r)[k].1 = oE + p := by
  intro k hk
  have hm : (Record.bwdLegs Cat K r)[k] ∈ markers (Record.plusTagged Cat K r).2 := by
    have := List.getElem_mem hk
    unfold Record.bwdLegs at this
    exact (List.mem_filter.mp this).1
  generalize (Record.bwdLegs Cat K r)[k] = E at hm ⊢
  unfold markers at hm
  obtain ⟨⟨L, c⟩, hx, hf⟩ := List.mem_filterMap.mp hm
  cases c with
  | table l s t =>
    simp only at hf
    split at hf
    · rename_i hst
      simp only [Option.some.injEq] at hf
      subst hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hst
      obtain ⟨⟨hs2, -⟩, rfl⟩ := hst
      have htok : ((Record.plusTagged Cat K r).2.tokens.filter isLeafTok)[L]? = some (2, l, s, s) := by
        have h1 := getElem?_leavesFrom_map (Record.plusTagged Cat K r).2 L
        rw [getElem?_leavesFrom_of_mem hx] at h1
        simp only [Option.map_some] at h1
        cases hq : ((Record.plusTagged Cat K r).2.tokens.filter isLeafTok)[L]? with
        | none => rw [hq] at h1; simp at h1
        | some t' =>
            rw [hq] at h1
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h1
            rw [← h1]; rfl
      obtain ⟨-, -, hJ⟩ := leafOrigin_root Cat K r hsQ
      obtain ⟨i, jj, o, a, d, dT, q, hspec, hd, hdT, hq, hl, hqd, htag⟩ := hJ L l s htok hs2
      rw [leafTagsOf_mapIdx, List.getElem?_map] at htag
      have hqi : q < (leafIdx d.tokens).length := by
        unfold leafIdx
        rw [length_leafTagsOf (by simp), length_filter_leaf]
        exact hqd
      rw [List.getElem?_eq_getElem hqi, Option.map_some] at htag
      have hL0 : (leafTagsOf Kc.fillL.tokens (Record.pubTags Cat K r))[L]? =
          some (tagTok i 0 (leafIdx d.tokens)[q]) := by rw [hKL]; exact htag
      obtain ⟨e₀, e₀', B, B', vbE, vbE', ρE, oE, oE', hH, hS, -, h1, h2, h3⟩ :=
        hCT.leaf_hole (T := T) (X := X) (ws := ws) (vb := 0) (vb' := 0) (ρ := ρ) (o := 0) (o' := 0) hL0
          (by simpa [tagTok] using hspec)
      obtain ⟨i', -, hp', he', hB, -⟩ := hS
      have h3' := h3
      rw [hB, leafTagsOf_mapIdx, List.getElem?_map] at h3'
      obtain ⟨m', -, hm'⟩ := Option.map_eq_some_iff.mp h3'
      have hii : i' = i := by simp only [tagTok, Prod.mk.injEq] at hm'; exact hm'.1
      subst hii
      have hed : e₀ = d := by rw [hp'] at hd; exact Option.some.inj hd
      subst hed
      have hq2 : (leafTagsOf e₀.tokens (e₀.tokens.mapIdx fun j _ => tagTok i' 0 j))[q]? =
          some (tagTok i' 0 (leafIdx e₀.tokens)[q]) := by
        rw [leafTagsOf_mapIdx, List.getElem?_map, List.getElem?_eq_getElem hqi, Option.map_some]
      rw [hB] at h3
      have hpq := leafTagsOf_tagTok_inj i' e₀.tokens h3 hq2
      exact ⟨i', jj, o, a, e₀, e₀', dT, vbE, vbE', oE, oE', ρE, q, hl, hspec, hH, hp', he', hdT, hq, by
        simp only; omega⟩
    · cases hf
  | _ => simp at hf

end Holes

end SymPlGH.Paper.Section14Record
