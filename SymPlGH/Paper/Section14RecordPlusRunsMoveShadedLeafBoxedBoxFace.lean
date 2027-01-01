module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFaceWords
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFresh
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxRetire
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBlock

/-!
# The runs of the shaded doubled leaf: the box face of the record after the box (proof of Lemma 14.23)

In the record after the box (`Record.slBoxRec`) the fresh crossings of the entries of `V` are crossings by the inverse
passage, so their near sides read the strings of their nodes, and their far sides the duals
(`Record.slBoxRec_itemWord_near`, `Record.slBoxRec_itemWord_far`). Their nodes read the duals of the strings of the
entries of `V` (`slRegroupNodes_word_list`). The regrouped box of the leaf has an expansion that ends on the identity
of its entries (`Record.slBoxR_expAt`). So, when the items `C_r` read the strings of the output list, the box face
reads the strings of the target items of the box, and is tracked and covered (`Record.slBoxRec_trackD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The nodes written for a regrouping read the duals of the strings of the entries**, one by one. -/
theorem slRegroupNodes_word_list {R : Record} : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    (∀ x ∈ cs, x.1 < ws.length) → (∃ more, R.program = (slRegroupNodes ws cs).2 ++ more) →
    (slRegroupNodes ws cs).1.map R.program.word = cs.map (fun x => WordNode.dualWord (crossWord R.program x.1 x.2))
  | _, [], _, _ => rfl
  | ws, x :: xs, hl, hR => by
    simp only [slRegroupNodes] at hR ⊢
    have hp : x.1 < ws.length := hl x List.mem_cons_self
    have hle := slNearNode_length_le ws x.1 x.2
    have ih := slRegroupNodes_word_list (R := R) (slNearNode ws x.1 x.2).2 xs
      (fun y hy => lt_of_lt_of_le (hl y (List.mem_cons_of_mem _ hy)) hle) hR
    obtain ⟨more, hm⟩ := hR
    obtain ⟨more', hm'⟩ := slRegroupNodes_grow (slNearNode ws x.1 x.2).2 xs
    obtain ⟨-, hw⟩ := word_slNearNode (R := R) ws hp x.2 ⟨more' ++ more, by rw [hm, hm', List.append_assoc]⟩
    simp only [List.map_cons, ih, hw]

theorem flatMap_map_sl {α β γ : Type} (l : List α) (f : α → β) (g : β → List γ) :
    (l.map f).flatMap g = l.flatMap fun a => g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

namespace Record

section Fresh

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

theorem slBoxRec_rtrees : (r.slBoxRec ops scale R d N).rtrees =
    (r.slBoxTrees₀ d).map Prod.snd ++
      (r.slBoxPs ops scale R d N).map (fun x => RTree.crossing x.1 x.2 true (.equality .nil)) ++
      (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd) :=
  slBoxRec_trees_fin ops scale r R d N

/-- **A fresh crossing of the record after the box has the inverse passage.** -/
theorem slBoxRec_inv_fresh {x : ℕ × ℕ} (hx : x ∈ r.slBoxPs ops scale R d N) :
    ((r.slBoxRec ops scale R d N).rtrees.map (RTree.invOf x.1)).reduceOption.headD false = true := by
  have hfr := slBoxTrees₀_fresh ops scale r R d N x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [slBoxRec_rtrees, List.map_append, List.map_append, List.reduceOption_append, List.reduceOption_append]
  have h₁ : ((r.slBoxTrees₀ d).map Prod.snd |>.map (RTree.invOf x.1)).reduceOption = [] := by
    simp only [List.reduceOption, List.filterMap_eq_nil_iff, List.mem_map]
    rintro _ ⟨t, ⟨v, hv, rfl⟩, rfl⟩
    refine RTree.invOf_eq_none_sl _ fun hk => hfr ?_
    simp only [List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inl ⟨v.2, ⟨v, hv, rfl⟩, hk⟩
  have h₂ : ∀ b ∈ ((r.slBoxPs ops scale R d N).map (fun x => RTree.crossing x.1 x.2 true (.equality .nil)) |>.map
      (RTree.invOf x.1)).reduceOption, b = true := by
    intro b hb
    simp only [List.reduceOption, List.mem_filterMap, List.mem_map, id] at hb
    obtain ⟨_, ⟨t, ⟨y, -, rfl⟩, rfl⟩, hb⟩ := hb
    simp only [RTree.invOf] at hb
    split at hb
    · exact (Option.some.inj hb).symm
    · simp [RForest.invOf] at hb
  have h₃ : true ∈ ((r.slBoxPs ops scale R d N).map (fun x => RTree.crossing x.1 x.2 true (.equality .nil)) |>.map
      (RTree.invOf x.1)).reduceOption := by
    simp only [List.reduceOption, List.mem_filterMap, List.mem_map, id]
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, by simp [RTree.invOf]⟩
  rw [h₁, List.nil_append]
  generalize ((r.slBoxPs ops scale R d N).map (fun x => RTree.crossing x.1 x.2 true (.equality .nil)) |>.map
      (RTree.invOf x.1)).reduceOption = L at h₂ h₃
  cases L with
  | nil => cases h₃
  | cons b L => simpa using h₂ b List.mem_cons_self

/-- **The near side of a fresh crossing reads the string of its node.** -/
theorem slBoxRec_itemWord_near {x : ℕ × ℕ} (hx : x ∈ r.slBoxPs ops scale R d N) :
    (r.slBoxRec ops scale R d N).itemWord ⟨x.1, some false, x.2⟩ = R.program.word x.2 := by
  unfold Record.itemWord
  simp only
  rw [slBoxRec_inv_fresh ops scale r R d N hx]
  simp [crossWord, dualWord_dualWord, slBoxRec_program]

/-- **The far side of a fresh crossing reads the dual of the string of its node.** -/
theorem slBoxRec_itemWord_far {x : ℕ × ℕ} (hx : x ∈ r.slBoxPs ops scale R d N) :
    (r.slBoxRec ops scale R d N).itemWord ⟨x.1, some true, x.2⟩ = WordNode.dualWord (R.program.word x.2) := by
  unfold Record.itemWord
  simp only
  rw [slBoxRec_inv_fresh ops scale r R d N hx]
  simp [crossWord, slBoxRec_program]

/-- **The near sides of the fresh crossings, backwards, read the strings of the nodes of `V`, backwards.** -/
theorem slBoxRec_near_words :
    (slNearIts (r.slBoxPs ops scale R d N)).reverse.flatMap (r.slBoxRec ops scale R d N).itemWord =
      (r.slNV ops scale d N).1.reverse.flatMap R.program.word := by
  rw [← slBoxPs_snd ops scale r R d N]
  unfold slNearIts
  rw [← List.map_reverse, List.flatMap_map, ← List.map_reverse, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  exact slBoxRec_itemWord_near ops scale r R d N (List.mem_reverse.mp hx)

/-- **The far sides of the fresh crossings read the duals of the strings of the nodes of `V`.** -/
theorem slBoxRec_far_words :
    (slFarIts (r.slBoxPs ops scale R d N)).flatMap (r.slBoxRec ops scale R d N).itemWord =
      (r.slNV ops scale d N).1.flatMap fun q => WordNode.dualWord (R.program.word q) := by
  rw [← slBoxPs_snd ops scale r R d N]
  unfold slFarIts
  rw [List.flatMap_map, List.flatMap_map]
  exact List.flatMap_congr fun x hx => slBoxRec_itemWord_far ops scale r R d N hx

/-- **The nodes of `V` read the duals of the strings of its entries.** -/
theorem slNV_words (hV : ∀ x ∈ r.slV d, x.1 < (r.slBoxR ops scale d N).1.program.length)
    (hNV : ∃ more, R.program = (r.slNV ops scale d N).2 ++ more) :
    (r.slNV ops scale d N).1.map R.program.word =
      (r.slV d).map fun x => WordNode.dualWord (crossWord R.program x.1 x.2) :=
  slRegroupNodes_word_list _ _ hV hNV

/-- **The far sides of the fresh crossings read the strings of the entries of `V`.** -/
theorem slBoxRec_far_string (hV : ∀ x ∈ r.slV d, x.1 < (r.slBoxR ops scale d N).1.program.length)
    (hNV : ∃ more, R.program = (r.slNV ops scale d N).2 ++ more) :
    (slFarIts (r.slBoxPs ops scale R d N)).flatMap (r.slBoxRec ops scale R d N).itemWord =
      itemsString R.program (r.slV d) := by
  rw [slBoxRec_far_words, ← flatMap_map_sl (r.slNV ops scale d N).1 R.program.word WordNode.dualWord,
    slNV_words ops scale r R d N hV hNV, flatMap_map_sl]
  unfold itemsString
  exact List.flatMap_congr fun x _ => dualWord_dualWord _

/-- **The near sides of the fresh crossings, backwards, read the duals of the strings of the entries of `V`,
backwards.** -/
theorem slBoxRec_near_string (hV : ∀ x ∈ r.slV d, x.1 < (r.slBoxR ops scale d N).1.program.length)
    (hNV : ∃ more, R.program = (r.slNV ops scale d N).2 ++ more) :
    (slNearIts (r.slBoxPs ops scale R d N)).reverse.flatMap (r.slBoxRec ops scale R d N).itemWord =
      (r.slV d).reverse.flatMap fun x => WordNode.dualWord (crossWord R.program x.1 x.2) := by
  rw [slBoxRec_near_words]
  have h1 := flatMap_map_sl (r.slNV ops scale d N).1.reverse R.program.word id
  have h2 := flatMap_map_sl (r.slV d).reverse (fun x => WordNode.dualWord (crossWord R.program x.1 x.2)) id
  simp only [id] at h1 h2
  rw [← h1, ← h2, List.map_reverse, List.map_reverse, slNV_words ops scale r R d N hV hNV]

end Fresh

/-! ## The expansion of the regrouped box -/

section Box

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The box of a closed tree has an expansion and no source items**, in a covered well-typed record that extends
it. -/
theorem slBoxOf_expAt (s : Bool) (t : RTree) (N : ℕ) (r : Record) {R : Record}
    (hl : Cat.WordsListed R.program) (hold : Cat.OldWords R.program) (hT : R.WellTyped K) (hcov : R.Covered Cat K)
    (hext : (slBoxOf ops scale s t N r).1.Extends R) :
    (slBoxOf ops scale s t N r).2.node < (slBoxOf ops scale s t N r).1.exprs.length ∧
      ∃ x ta, Record.ExpAt Cat K R (slBoxOf ops scale s t N r).2.node x ta := by
  set n := r.exprs.length with hn
  have hsrc : ∀ src tgt, R.exprLegs K (slBoxOf ops scale s t N r).2.node = some (src, tgt) → src = [] := by
    intro src tgt hl'
    unfold slBoxOf at hext hl'
    rcases Bool.eq_false_or_eq_true t.isEmptyEquality with ht | ht <;>
      simp only [ht, ↓reduceIte, Bool.false_eq_true] at hext hl'
    · have e3 : (slUnitBox ops r).1.exprs[n + 3]? = some (.scalar ops.qConst (n + 2)) :=
        pushExprs_getElem? r [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
          .scalar ops.qConst (n + 2)] 3 _ rfl
      have e2 : (slUnitBox ops r).1.exprs[n + 2]? = some (.fixed ops.unitTag [] []) :=
        pushExprs_getElem? r [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
          .scalar ops.qConst (n + 2)] 2 _ rfl
      have e3' := hext.getElem?_mg e3
      have e2' := hext.getElem?_mg e2
      have hnode : (slUnitBox ops r).2.node = n + 3 := rfl
      rw [hnode] at hl'
      obtain ⟨hj3, hje3⟩ := List.getElem?_eq_some_iff.mp e3'
      obtain ⟨hj2, hje2⟩ := List.getElem?_eq_some_iff.mp e2'
      rw [exprLegs_eq K R _ hj3, hje3] at hl'
      simp only [ENode.legs, show n + 2 < n + 3 by omega, ↓reduceIte] at hl'
      rw [exprLegs_eq K R _ hj2, hje2] at hl'
      simp only [ENode.legs, List.map_nil, Option.some.injEq, Prod.mk.injEq] at hl'
      exact hl'.1.symm
    · have e3 : (slBoxStep ops scale s t N r).1.exprs[n + 3]? = some (.apply (n + 2) n) := by
        unfold slBoxStep; exact pushExprs_getElem? _ _ 3 _ rfl
      have e0 : (slBoxStep ops scale s t N r).1.exprs[n]? = some (.fixed (ops.baseTag N) [] [r.program.length]) := by
        unfold slBoxStep
        have := pushExprs_getElem? ({ r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] } : Record)
          [.fixed (ops.baseTag N) [] [r.program.length], .detached t N, .scalar (scale N) (n + 1), .apply (n + 2) n]
          0 _ rfl
        simpa using this
      have e3' := hext.getElem?_mg e3
      have e0' := hext.getElem?_mg e0
      have hnode : (slBoxStep ops scale s t N r).2.node = n + 3 := rfl
      rw [hnode] at hl'
      obtain ⟨hj3, hje3⟩ := List.getElem?_eq_some_iff.mp e3'
      obtain ⟨hj0, hje0⟩ := List.getElem?_eq_some_iff.mp e0'
      rw [exprLegs_eq K R _ hj3, hje3] at hl'
      simp only [ENode.legs, show n < n + 3 by omega, show n + 2 < n + 3 by omega, ↓reduceIte] at hl'
      obtain ⟨x, hx, hl₁⟩ := Option.bind_eq_some_iff.mp hl'
      obtain ⟨y, -, hl₂⟩ := Option.bind_eq_some_iff.mp hl₁
      rw [exprLegs_eq K R _ hj0, hje0] at hx
      simp only [ENode.legs, List.map_nil, Option.some.injEq] at hx
      split at hl₂
      · simp only [Option.some.injEq, Prod.mk.injEq] at hl₂
        rw [← hl₂.1, ← hx]
      · cases hl₂
  have hlt : (slBoxOf ops scale s t N r).2.node < (slBoxOf ops scale s t N r).1.exprs.length := by
    unfold slBoxOf
    split
    · show n + 3 < (r.pushExprs _).exprs.length; simp [Record.pushExprs_exprs, hn]
    · show n + 3 < (Record.pushExprs _ _).exprs.length; simp [Record.pushExprs_exprs, hn]
  refine ⟨hlt, ?_⟩
  have hltR : (slBoxOf ops scale s t N r).2.node < R.exprs.length := lt_of_lt_of_le hlt hext.length_le
  obtain ⟨src, tgt, hlg, -⟩ := hT _ hltR
  have hs := hsrc src tgt hlg
  subst hs
  obtain ⟨x, hx⟩ := Record.plusAt_some hl hold hT hcov hlg
  exact ⟨x, tgt, hx, hlg⟩

/-- A regrouping along a list of entries, possibly empty, keeps an expansion. -/
theorem slRegroup_expAt' (cs : List (ℕ × Bool)) {rf : Record × BVForm} (hc : rf.2.node < rf.1.exprs.length) :
    rf.1.Extends (slRegroup cs rf).1 ∧ (slRegroup cs rf).2.node < (slRegroup cs rf).1.exprs.length ∧
      ∀ R : Record, (slRegroup cs rf).1.Extends R → R.WellTyped K → ∀ x t,
        Record.ExpAt Cat K R rf.2.node x t → ∃ x' t', Record.ExpAt Cat K R (slRegroup cs rf).2.node x' t' := by
  by_cases hcs : cs = []
  · subst hcs
    have e : slRegroup [] rf = rf := by unfold slRegroup; simp
    rw [e]
    exact ⟨Record.Extends.refl' _, hc, fun _ _ _ x t hx => ⟨x, t, hx⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := slRegroup_expAt (Cat := Cat) (K := K) hcs hc
    exact ⟨h₁, h₂, fun R hR hT x t hx => ⟨_, _, h₃ R hR hT x t hx⟩⟩

/-- **The regrouped box of the leaf ends on the identity of its entries**: in a covered well-typed record that extends
it, along a nonempty output list, its node has an expansion that composes an expansion with the identity of the
nodes of the entries, and those nodes as its target items. -/
theorem slBoxR_expAt (r : Record) (d N : ℕ) {R : Record}
    (hl : Cat.WordsListed R.program) (hold : Cat.OldWords R.program) (hT : R.WellTyped K) (hcov : R.Covered Cat K)
    (hext : (r.slBoxR ops scale d N).1.Extends R)
    (hcs : (r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse ≠ []) :
    ∃ x, Record.ExpAt Cat K R (r.slBoxR ops scale d N).2.node
      (.comp x (Cat.identChainE R.program
        (slRegroupNodes (r.slCoarse ops scale d N).1.program
          ((r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse)).1))
      ((slRegroupNodes (r.slCoarse ops scale d N).1.program
          ((r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse)).1.map (Item.node · false)) := by
  set rb := slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1 with hrb
  set rg := slRegroup (r.slTu₀ d).clearStubs.contour.reverse rb with hrg
  set rc := r.slCoarse ops scale d N with hrc
  have hrc' : rc = slCupChain (r.slRf₂ ops d).1.program
      (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d)) rg := rfl
  set cs := (r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse with hcsd
  have hbr : r.slBoxR ops scale d N = slRegroup cs rc := rfl
  rw [hbr] at hext ⊢
  have hEc : rc.1.Extends (slRegroup cs rc).1 := slRegroup_ext cs rc
  have hEg : rg.1.Extends rc.1 := by rw [hrc']; exact slCupChain_ext _ _ _
  have hEb : rb.1.Extends rg.1 := slRegroup_ext _ rb
  obtain ⟨hltb, x₀, t₀, hx₀⟩ := slBoxOf_expAt (Cat := Cat) ops scale _ _ N _ hl hold hT hcov
    (slExt_trans hEb (slExt_trans hEg (slExt_trans hEc hext)))
  obtain ⟨-, hltg, hexpg⟩ := slRegroup_expAt' (Cat := Cat) (K := K) (r.slTu₀ d).clearStubs.contour.reverse hltb
  obtain ⟨x₁, t₁, hx₁⟩ := hexpg R (slExt_trans hEg (slExt_trans hEc hext)) hT x₀ t₀ hx₀
  have hstep := SLStepE.cupChain (Cat := Cat) (K := K) (r.slRf₂ ops d).1.program
    (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d)) hltg
  rw [← hrc'] at hstep
  obtain ⟨x₂, t₂, -, hx₂⟩ := hstep.exp R (slExt_trans hEc hext) hT x₁ t₁ hx₁
  obtain ⟨-, -, h₃⟩ := slRegroup_expAt (Cat := Cat) (K := K) hcs hstep.lt
  exact ⟨x₂, h₃ R hext hT x₂ t₂ hx₂⟩

end Box

/-! ## The box face -/

section Track

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The box face of the record after the box is tracked and covered**, along a nonempty output list: in a covered
well-typed record `R` that extends the regrouped box of the leaf and the nodes of `V`, when the items `C_r` read the
strings of the output list, the box face reads the items `C_r` and the near sides of the fresh crossings backwards, its
content has the nodes of the entries of the output list as its target items, and it reads their ports by identity
leaves. -/
theorem slBoxRec_trackD (r R : Record) (d N : ℕ)
    (hl : Cat.WordsListed R.program) (hold : Cat.OldWords R.program) (hT : R.WellTyped K) (hcov : R.Covered Cat K)
    (hext : (r.slBoxR ops scale d N).1.Extends R)
    (hNV : ∃ more, R.program = (r.slNV ops scale d N).2 ++ more)
    (hV : ∀ x ∈ r.slV d, x.1 < (r.slRf₂ ops d).1.program.length)
    (hCf : ∀ x ∈ r.slCfine d, x.1 < (r.slRf₂ ops d).1.program.length)
    (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    (hkeyed : ((r.slPreBox ops R d).allItems.map RItem.vacPair).Nodup)
    (hCr : (r.slBoxCr d).flatMap (r.slBoxRec ops scale R d N).itemWord = itemsString R.program (r.slCfine d))
    (hcs : (r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse ≠ []) :
    ∃ tD, Record.FaceTrack K (r.slBoxRec ops scale R d N) r.faces.length
        (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale R d N)).reverse) tD ∧
      PortsOut Cat (r.slBoxRec ops scale R d N).program
        (Record.nodeTagged Cat K (r.slBoxRec ops scale R d N)
          (Record.faceContent (r.slBoxRec ops scale R d N) r.faces.length))
        (Cat.ports (r.slBoxRec ops scale R d N).program tD) := by
  set SB := r.slBoxRec ops scale R d N with hSB
  set cs := (r.slCfine d).map (fun x => (x.1, !x.2)) ++ (r.slV d).reverse with hcsd
  set qs := (slRegroupNodes (r.slCoarse ops scale d N).1.program cs).1 with hqs
  obtain ⟨x, hx, hlg⟩ := slBoxR_expAt (Cat := Cat) ops scale r d N hl hold hT hcov hext hcs
  have hp : SB.program = R.program := rfl
  have he : SB.exprs = R.exprs := rfl
  have hcon : Record.faceContent SB r.faces.length = (r.slBoxR ops scale d N).2.node :=
    slBoxRec_content_box ops scale r R d N
  have hlgS : SB.exprLegs K (Record.faceContent SB r.faces.length) = some ([], qs.map (Item.node · false)) := by
    rw [hcon]; exact hlg
  -- the programs
  have hE₂c : (r.slRf₂ ops d).1.Extends (r.slCoarse ops scale d N).1 :=
    slExt_trans (slBoxOf_ext ops scale _ _ _ _) (slExt_trans (slRegroup_ext _ _) (slCupChain_ext _ _ _))
  have hEcB : (r.slCoarse ops scale d N).1.Extends (r.slBoxR ops scale d N).1 := slRegroup_ext _ _
  have hle₂ : (r.slRf₂ ops d).1.program.length ≤ (r.slCoarse ops scale d N).1.program.length := by
    obtain ⟨m, hm⟩ := hE₂c.program; rw [hm, List.length_append]; omega
  have hleB : (r.slCoarse ops scale d N).1.program.length ≤ (r.slBoxR ops scale d N).1.program.length := by
    obtain ⟨m, hm⟩ := hEcB.program; rw [hm, List.length_append]; omega
  have hRq : ∃ more, R.program = (slRegroupNodes (r.slCoarse ops scale d N).1.program cs).2 ++ more := by
    obtain ⟨more, hm⟩ := hext.program
    exact ⟨more, by rw [hm, Record.slBoxR_eq, slRegroupOut, slRegroup_program]⟩
  have hcsl : ∀ y ∈ cs, y.1 < (r.slCoarse ops scale d N).1.program.length := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact lt_of_lt_of_le (hCf z hz) hle₂
    · exact lt_of_lt_of_le (hV y (List.mem_reverse.mp hy)) hle₂
  have hVB : ∀ y ∈ r.slV d, y.1 < (r.slBoxR ops scale d N).1.program.length := fun y hy =>
    lt_of_lt_of_le (lt_of_lt_of_le (hV y hy) hle₂) hleB
  obtain ⟨hw, -⟩ := slRegroupNodes_words (R := R) _ cs hcsl hRq
  -- the words of the box face
  have hwords : itemsWord SB.program (qs.map (Item.node · false)) =
      (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale R d N)).reverse).flatMap SB.itemWord := by
    rw [hp, hw, List.flatMap_append, List.flatMap_append, hCr,
      slBoxRec_near_string ops scale r R d N hVB hNV]
    congr 1
    rw [List.flatMap_map]
    unfold itemsString
    exact List.flatMap_congr fun y _ => dualWord_crossWord_not _ _ _
  have hnd := slBox_nd ops scale r R d N hW hkeyed
  rw [List.map_append] at hnd
  refine ⟨qs.map (Item.node · false), ⟨by rw [slBoxRec_faces_length]; omega,
    slBoxRec_reading_box ops scale r R d N, hlgS, hwords, (List.nodup_append.mp hnd).2.1⟩, ?_⟩
  have hqne : qs ≠ [] := by
    intro h
    have := slRegroupNodes_fst_length (r.slCoarse ops scale d N).1.program cs
    rw [← hqs, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  obtain ⟨q₀, qs₀, hq₀⟩ := List.exists_cons_of_ne_nil hqne
  rw [hcon, nodeTagged_congr (Cat := Cat) (K := K) hp he, nodeTagged_of_plusAt Cat K hx, hp, ports_nodes_sl,
    ← hqs, hq₀, identChainE_eq_idPorts]
  exact (portsOut_idPorts _).comp x

end Track

end Record

end SymPlGH.Paper.Section14Record
