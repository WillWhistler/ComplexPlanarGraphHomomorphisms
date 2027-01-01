module

public import SymPlGH.Paper.Section14RecordEntranceFormsSoundSteps

/-!
# Juxtapositions and rotations of the entrance with forms return good forms (Lemma 14.21, proof of Lemma 14.23)

A juxtaposition of two nodes with good forms, written with the gather map of the kit (`juxtStep`), and a rotation by
one letter of a node with a good form, across the string of a node of the program, written with the transports of
the kit (`rotStep`), return good forms (`juxtStep_good`, `rotStep_good`). The rotation needs the transports of the
kit read in the orientation of their items (`rotInv = true`): the string of the node `p` closes their source and
opens their target (`rotSide_legs`), so the items of the snake join (`rotMap_legs`).

Proof of Lemma 14.23, `Boxes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ)

/-! ## Juxtaposition -/

/-- **A juxtaposition** of two nodes with good forms, with the gather map of the kit, has a good form. -/
theorem juxtStep_good (hdim : K.A.dim = Kt.dim) (M : MapClosure K.A.dim letters Gen) {f₁ : BVForm}
    {rf : Record × BVForm} (hbw : ∀ s b, bank s b → b ∈ banks → rf.1.program.word (bankNode banks base₀ b) = [K.wire b])
    (hm : ∀ b ∈ f₁.right.toList ++ f₁.left.toList ++ rf.2.right.toList ++ rf.2.left.toList ++
      (ops.gatherR f₁.right f₁.left rf.2.right rf.2.left).toList ++
      (ops.gatherL f₁.right f₁.left rf.2.right rf.2.left).toList, b ∈ banks)
    (h₁ : rf.1.GoodForm K Kt bank Gen f₁) (h₂ : rf.1.GoodForm K Kt bank Gen rf.2) :
    (juxtStep banks base₀ ops f₁ rf).1.GoodForm K Kt bank Gen (juxtStep banks base₀ ops f₁ rf).2 := by
  obtain ⟨r, f₂⟩ := rf
  obtain ⟨hs₁, ht₁, hR₁, hL₁, hG₁, ⟨S₁, T₁, l1₁, l2₁, w1₁, w2₁, o1₁, o2₁⟩, -⟩ := h₁
  obtain ⟨hs₂, ht₂, hR₂, hL₂, hG₂, ⟨S₂, T₂, l1₂, l2₂, w1₂, w2₂, o1₂, o2₂⟩, htyp⟩ := h₂
  simp only at hbw hm hs₂ ht₂ hR₂ hL₂ hG₂ l1₂ l2₂ w1₂ w2₂ o1₂ o2₂ htyp hs₁ ht₁ hG₁ l1₁ l2₁ w1₁ w2₁ o1₁ o2₁ ⊢
  have bR := ops.gather_bankR _ _ _ _ hR₁ hL₁ hR₂ hL₂
  have bL := ops.gather_bankL _ _ _ _ hR₁ hL₁ hR₂ hL₂
  have hm₁ : ∀ b ∈ f₁.right.toList ++ f₁.left.toList, b ∈ banks := fun b hb => hm b (by
    simp only [List.mem_append] at hb ⊢; tauto)
  have hm₂ : ∀ b ∈ f₂.right.toList ++ f₂.left.toList, b ∈ banks := fun b hb => hm b (by
    simp only [List.mem_append] at hb ⊢; tauto)
  have hmg : ∀ b ∈ (ops.gatherR f₁.right f₁.left f₂.right f₂.left).toList ++
      (ops.gatherL f₁.right f₁.left f₂.right f₂.left).toList, b ∈ banks := fun b hb => hm b (by
    simp only [List.mem_append] at hb ⊢; tauto)
  set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set tag := ops.gatherTag f₁.right f₁.left f₂.right f₂.left
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left
  set e₀ : ENode := .fixedMap tag (bankNodes banks base₀ gR gL)
    (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ f₂.right f₂.left)
  set r₁ := r.pushExpr e₀ with hr₁
  set n := r₁.exprs.length with hn
  have hn' : n = r.exprs.length + 1 := by simp [n, r₁]
  set e₁ : ENode := .mtensor f₁.map f₂.map
  set e₂ : ENode := .mcomp r.exprs.length n
  set e₃ : ENode := .scalar ci (n + 1)
  set e₄ : ENode := .juxt f₁.node f₂.node
  have hb : juxtStep banks base₀ ops f₁ (r, f₂) = (r₁.pushExprs [e₁, e₂, e₃, e₄], ⟨n + 3, gR, gL, n + 2⟩) := rfl
  rw [hb]
  dsimp only
  have hp₁ : r₁.program = r.program := rfl
  obtain ⟨bs₁, bt₁⟩ := baseOf_shape ops hR₁ hL₁
  obtain ⟨bs₂, bt₂⟩ := baseOf_shape ops hR₂ hL₂
  obtain ⟨bsg, btg⟩ := baseOf_shape ops bR bL
  have la : ∀ A B : List ℕ, legWord r.program (A ++ B) = legWord r.program A ++ legWord r.program B :=
    fun A B => List.flatMap_append
  have vg : nodeValue K r₁ r.exprs.length = K.fixedVal tag (K.baseWordOf gR gL)
      (K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left) := by
    rw [hr₁, nodeValue_pushExpr_last]
    show (⟨legWord r.program (bankNodes banks base₀ gR gL), legWord r.program (bankNodes banks base₀ f₁.right f₁.left ++
      bankNodes banks base₀ f₂.right f₂.left), K.A.coupon tag (legWord r.program (bankNodes banks base₀ gR gL))
        (legWord r.program (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ f₂.right f₂.left))⟩ :
          NVal) = _
    rw [la, legWord_bankNodes banks base₀ hbw bR bL hmg, legWord_bankNodes banks base₀ hbw hR₁ hL₁ hm₁,
      legWord_bankNodes banks base₀ hbw hR₂ hL₂ hm₂]
    rfl
  have lt₁ : ∀ {i : ℕ}, i < r.exprs.length → nodeValue K r₁ i = nodeValue K r i :=
    fun hi => nodeValue_pushExpr_lt K r e₀ hi
  have hglt : r.exprs.length < r₁.exprs.length := by simp [r₁]
  have key := formSound_juxt (R := gR) (L := gL) (g := r.exprs.length) (ci := ci) hdim (hs₁.pushExpr e₀)
    (hs₂.pushExpr e₀) hglt (ops.gatherC_ne _ _ _ _ hR₁ hL₁ hR₂ hL₂) (ops.gather_const _ _ _ _ hR₁ hL₁ hR₂ hL₂)
    (by rw [lt₁ hs₁.1, lt₁ hs₁.2.1]; exact ht₁) (by rw [lt₁ hs₂.1, lt₁ hs₂.2.1]; exact ht₂)
    (by rw [vg, lt₁ hs₁.2.1, lt₁ hs₂.2.1, hs₁.2.2.1, hs₂.2.2.1, bt₁, bt₂]; rfl)
    (by rw [vg, btg]; rfl) bsg (by rw [vg]; exact ops.gather_sends _ _ _ _ hR₁ hL₁ hR₂ hL₂)
    (by rw [vg]; exact ops.gather_natural _ _ _ _ hR₁ hL₁ hR₂ hL₂)
  have v₀ : nodeValue K (r₁.pushExprs [e₁]) n = (nodeValue K r f₁.map).tensor (nodeValue K r f₂.map) := by
    have := nodeValue_pushExprs_mid K r₁ [] e₁ []
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]
    show (nodeValue K r₁ f₁.map).tensor (nodeValue K r₁ f₂.map) = _
    rw [lt₁ hs₁.2.1, lt₁ hs₂.2.1]
  have v₁ : nodeValue K (r₁.pushExprs [e₁, e₂]) (n + 1) =
      NVal.comp K.A.dim (nodeValue K r₁ r.exprs.length) ((nodeValue K r f₁.map).tensor (nodeValue K r f₂.map)) := by
    have := nodeValue_pushExprs_mid K r₁ [e₁] e₂ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    show NVal.comp K.A.dim (nodeValue K (r₁.pushExprs [e₁]) r.exprs.length) (nodeValue K (r₁.pushExprs [e₁]) n) = _
    rw [nodeValue_pushExprs_lt K r₁ _ hglt, v₀]
  have v₂ : nodeValue K (r₁.pushExprs [e₁, e₂, e₃, e₄]) (n + 2) = NVal.smul (K.const ci)
      (NVal.comp K.A.dim (nodeValue K r₁ r.exprs.length) ((nodeValue K r f₁.map).tensor (nodeValue K r f₂.map))) := by
    rw [show [e₁, e₂, e₃, e₄] = [e₁, e₂, e₃] ++ [e₄] from rfl, nodeValue_pushExprs_prefix K r₁ _ _ (by simp [hn])]
    have := nodeValue_pushExprs_mid K r₁ [e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    show NVal.smul (K.const ci) (nodeValue K (r₁.pushExprs [e₁, e₂]) (n + 1)) = _
    rw [v₁]
  have v₃ : nodeValue K (r₁.pushExprs [e₁, e₂, e₃, e₄]) (n + 3) =
      (nodeValue K r f₁.node).tensor (nodeValue K r f₂.node) := by
    have := nodeValue_pushExprs_mid K r₁ [e₁, e₂, e₃] e₄ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    show (nodeValue K (r₁.pushExprs [e₁, e₂, e₃]) f₁.node).tensor (nodeValue K (r₁.pushExprs [e₁, e₂, e₃]) f₂.node) = _
    rw [nodeValue_pushExprs_lt K r₁ _ (lt_trans hs₁.1 hglt), nodeValue_pushExprs_lt K r₁ _ (lt_trans hs₂.1 hglt),
      lt₁ hs₁.1, lt₁ hs₂.1]
  have elt₁ : ∀ {i : ℕ}, i < r.exprs.length → r₁.exprLegs K i = r.exprLegs K i :=
    fun hi => exprLegs_pushExpr_lt K r e₀ hi
  have lg : r₁.exprLegs K r.exprs.length = some ((bankNodes banks base₀ gR gL).map (Item.node · false),
      (bankNodes banks base₀ f₁.right f₁.left ++ bankNodes banks base₀ f₂.right f₂.left).map (Item.node · false)) := by
    rw [hr₁, exprLegs_pushExpr_last]; rfl
  have L₀ : (r₁.pushExprs [e₁]).exprLegs K n = some (S₁ ++ S₂, T₁ ++ T₂) := by
    have := exprLegs_pushExprs_mid K r₁ [] e₁ []
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]
    show (r₁.exprLegs K f₁.map).bind (fun x => (r₁.exprLegs K f₂.map).map fun y => (x.1 ++ y.1, x.2 ++ y.2)) = _
    rw [elt₁ hs₁.2.1, elt₁ hs₂.2.1, l2₁, l2₂]
    rfl
  have hcond : itemsWord r₁.program ((bankNodes banks base₀ f₁.right f₁.left ++
      bankNodes banks base₀ f₂.right f₂.left).map (Item.node · false)) = itemsWord r₁.program (S₁ ++ S₂) := by
    rw [hp₁, itemsWord_nodes, la, legWord_bankNodes banks base₀ hbw hR₁ hL₁ hm₁, legWord_bankNodes banks base₀ hbw hR₂ hL₂ hm₂,
      entranceItemsWord_append, w2₁, w2₂, hs₁.2.2.1, hs₂.2.2.1, bt₁, bt₂]
  have L₁ : (r₁.pushExprs [e₁, e₂]).exprLegs K (n + 1) =
      some ((bankNodes banks base₀ gR gL).map (Item.node · false), T₁ ++ T₂) := by
    have := exprLegs_pushExprs_mid K r₁ [e₁] e₂ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    show ((r₁.pushExprs [e₁]).exprLegs K r.exprs.length).bind (fun x => ((r₁.pushExprs [e₁]).exprLegs K n).bind
      fun y => if itemsWord r₁.program x.2 = itemsWord r₁.program y.1 then some (x.1, y.2) else none) = _
    rw [exprLegs_pushExprs_lt K r₁ _ hglt, lg, L₀]
    simp only [Option.bind_some]
    rw [if_pos hcond]
  have L₂ : (r₁.pushExprs [e₁, e₂, e₃, e₄]).exprLegs K (n + 2) =
      some ((bankNodes banks base₀ gR gL).map (Item.node · false), T₁ ++ T₂) := by
    rw [show [e₁, e₂, e₃, e₄] = [e₁, e₂, e₃] ++ [e₄] from rfl, exprLegs_pushExprs_prefix K r₁ _ _ (by simp [hn])]
    have := exprLegs_pushExprs_mid K r₁ [e₁, e₂] e₃ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    exact L₁
  have L₃ : (r₁.pushExprs [e₁, e₂, e₃, e₄]).exprLegs K (n + 3) = some ([], T₁ ++ T₂) := by
    have := exprLegs_pushExprs_mid K r₁ [e₁, e₂, e₃] e₄ []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    show ((r₁.pushExprs [e₁, e₂, e₃]).exprLegs K f₁.node).bind
      (fun x => ((r₁.pushExprs [e₁, e₂, e₃]).exprLegs K f₂.node).map fun y => (x.1 ++ y.1, x.2 ++ y.2)) = _
    rw [exprLegs_pushExprs_lt K r₁ _ (lt_trans hs₁.1 hglt), exprLegs_pushExprs_lt K r₁ _ (lt_trans hs₂.1 hglt),
      elt₁ hs₁.1, elt₁ hs₂.1,
      l1₁, l1₂]
    rfl
  have hpr : (r₁.pushExprs [e₁, e₂, e₃, e₄]).program = r.program := Record.pushExprs_program _ _
  have src₁ := src_nil_of_typed htyp hs₁.1 l1₁
  have src₂ := src_nil_of_typed htyp hs₂.1 l1₂
  have obn : ∀ {A B : Option ℕ}, OptBank bank true A → OptBank bank false B →
      (∀ b ∈ A.toList ++ B.toList, b ∈ banks) → OneLetter r.program ((bankNodes banks base₀ A B).map (Item.node · false)) :=
    fun hA hB hmAB => oneLetter_bankNodes banks base₀ hbw hA hB hmAB
  have hwt : (r₁.pushExprs [e₁, e₂, e₃, e₄]).WellTyped K := by
    show (r.pushExprs (e₀ :: [e₁, e₂, e₃, e₄])).WellTyped K
    refine wellTyped_pushExprs htyp _ fun j hj => ?_
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp at hj; omega
    have p3 : ∀ i, i < r₁.exprs.length + 3 → (r₁.pushExprs [e₁, e₂, e₃, e₄]).exprLegs K i =
        (r₁.pushExprs [e₁, e₂, e₃]).exprLegs K i ∧ nodeValue K (r₁.pushExprs [e₁, e₂, e₃, e₄]) i =
        nodeValue K (r₁.pushExprs [e₁, e₂, e₃]) i := fun i hi =>
      ⟨exprLegs_pushExprs_prefix K r₁ [e₁, e₂, e₃] [e₄] (by simpa using hi),
        nodeValue_pushExprs_prefix K r₁ [e₁, e₂, e₃] [e₄] (by simpa using hi)⟩
    have p2 : ∀ i, i < r₁.exprs.length + 2 → (r₁.pushExprs [e₁, e₂, e₃]).exprLegs K i =
        (r₁.pushExprs [e₁, e₂]).exprLegs K i ∧ nodeValue K (r₁.pushExprs [e₁, e₂, e₃]) i =
        nodeValue K (r₁.pushExprs [e₁, e₂]) i := fun i hi =>
      ⟨exprLegs_pushExprs_prefix K r₁ [e₁, e₂] [e₃] (by simpa using hi),
        nodeValue_pushExprs_prefix K r₁ [e₁, e₂] [e₃] (by simpa using hi)⟩
    have p1 : ∀ i, i < r₁.exprs.length + 1 → (r₁.pushExprs [e₁, e₂]).exprLegs K i =
        (r₁.pushExprs [e₁]).exprLegs K i ∧ nodeValue K (r₁.pushExprs [e₁, e₂]) i =
        nodeValue K (r₁.pushExprs [e₁]) i := fun i hi =>
      ⟨exprLegs_pushExprs_prefix K r₁ [e₁] [e₂] (by simpa using hi),
        nodeValue_pushExprs_prefix K r₁ [e₁] [e₂] (by simpa using hi)⟩
    have p0 : ∀ i, i < r₁.exprs.length → (r₁.pushExprs [e₁]).exprLegs K i = r₁.exprLegs K i ∧
        nodeValue K (r₁.pushExprs [e₁]) i = nodeValue K r₁ i := fun i hi =>
      ⟨exprLegs_pushExprs_lt K r₁ [e₁] hi, nodeValue_pushExprs_lt K r₁ [e₁] hi⟩
    show ∃ src tgt, (r₁.pushExprs [e₁, e₂, e₃, e₄]).exprLegs K (r.exprs.length + j) = some (src, tgt) ∧
      itemsWord r.program src = (nodeValue K (r₁.pushExprs [e₁, e₂, e₃, e₄]) (r.exprs.length + j)).src ∧
      itemsWord r.program tgt = (nodeValue K (r₁.pushExprs [e₁, e₂, e₃, e₄]) (r.exprs.length + j)).tgt ∧
      OneLetter r.program src ∧ OneLetter r.program tgt
    rcases this with rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.add_zero]
      rw [(p3 _ (by omega)).1, (p3 _ (by omega)).2, (p2 _ (by omega)).1, (p2 _ (by omega)).2, (p1 _ (by omega)).1,
        (p1 _ (by omega)).2, (p0 _ hglt).1, (p0 _ hglt).2, lg, vg]
      refine ⟨_, _, rfl, ?_, ?_, obn bR bL hmg, ?_⟩
      · rw [itemsWord_nodes, legWord_bankNodes banks base₀ hbw bR bL hmg]; rfl
      · rw [itemsWord_nodes, la, legWord_bankNodes banks base₀ hbw hR₁ hL₁ hm₁, legWord_bankNodes banks base₀ hbw hR₂ hL₂ hm₂]
        rfl
      · rw [List.map_append]; exact (obn hR₁ hL₁ hm₁).append (obn hR₂ hL₂ hm₂)
    · rw [show r.exprs.length + 1 = n by omega, (p3 _ (by omega)).1, (p3 _ (by omega)).2, (p2 _ (by omega)).1,
        (p2 _ (by omega)).2, (p1 _ (by omega)).1, (p1 _ (by omega)).2, L₀, v₀]
      refine ⟨_, _, rfl, ?_, ?_, o1₁.append o1₂, o2₁.append o2₂⟩
      · rw [entranceItemsWord_append, w2₁, w2₂]; rfl
      · rw [entranceItemsWord_append, w1₁, w1₂, ht₁, ht₂]; rfl
    · rw [show r.exprs.length + 2 = n + 1 by omega, (p3 _ (by omega)).1, (p3 _ (by omega)).2, (p2 _ (by omega)).1,
        (p2 _ (by omega)).2, L₁, v₁, vg]
      refine ⟨_, _, rfl, ?_, ?_, obn bR bL hmg, o2₁.append o2₂⟩
      · rw [itemsWord_nodes, legWord_bankNodes banks base₀ hbw bR bL hmg]; rfl
      · rw [entranceItemsWord_append, w1₁, w1₂, ht₁, ht₂]; rfl
    · rw [show r.exprs.length + 3 = n + 2 by omega, L₂, v₂, vg]
      refine ⟨_, _, rfl, ?_, ?_, obn bR bL hmg, o2₁.append o2₂⟩
      · rw [itemsWord_nodes, legWord_bankNodes banks base₀ hbw bR bL hmg]; rfl
      · rw [entranceItemsWord_append, w1₁, w1₂, ht₁, ht₂]; rfl
    · rw [show r.exprs.length + 4 = n + 3 by omega, L₃, v₃]
      refine ⟨_, _, rfl, ?_, ?_, oneLetter_nil _, o2₁.append o2₂⟩
      · show [] = (nodeValue K r f₁.node).src ++ (nodeValue K r f₂.node).src
        rw [src₁, src₂]; rfl
      · rw [entranceItemsWord_append, w1₁, w1₂]; rfl
  refine ⟨key, ?_, bR, bL, ?_, ⟨_, _, L₃, L₂, ?_, ?_, ?_, ?_⟩, hwt⟩
  · rw [v₃, v₂]
    show (nodeValue K r f₁.node).tgt ++ (nodeValue K r f₂.node).tgt =
      (nodeValue K r f₁.map).tgt ++ (nodeValue K r f₂.map).tgt
    rw [ht₁, ht₂]
  · rw [v₂, vg]
    refine M.juxt (K.const ci) ?_ (ops.gather_gen _ _ _ _ hR₁ hL₁ hR₂ hL₂) hG₁ hG₂
    show K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left =
      (nodeValue K r f₁.map).src ++ (nodeValue K r f₂.map).src
    rw [hs₁.2.2.1, hs₂.2.2.1, bt₁, bt₂]
  · rw [hpr, v₃, entranceItemsWord_append, w1₁, w1₂]; rfl
  · rw [hpr, v₂, vg, itemsWord_nodes, legWord_bankNodes banks base₀ hbw bR bL hmg]; rfl
  · rw [hpr]; exact oneLetter_bankNodes banks base₀ hbw bR bL hmg
  · rw [hpr]; exact o2₁.append o2₂

end Steps

end SymPlGH.Paper.Section14Record
