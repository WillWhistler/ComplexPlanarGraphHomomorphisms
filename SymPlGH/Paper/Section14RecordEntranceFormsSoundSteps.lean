module

public import SymPlGH.Paper.Section14RecordEntranceFormsSound

/-!
# The steps of the entrance with forms return good forms (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

A box with its completed map, the cup of a node of the program, a closing, a fixed scalar, a juxtaposition (with the
gather map of the kit) and a rotation by one letter (with the transports of the kit) each return a good form
(`Record.GoodForm`): the box by the form of its completed map, the cup as its own map, and the other steps by the
rules of the forms (`formSound_close`, `formSound_juxt`, `formSound_rotateNodes`), with the items of every new node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

theorem exprLegs_pushExprs_prefix (K : RecordKit) (r : Record) (a b : List ENode) {i : ℕ}
    (hi : i < r.exprs.length + a.length) : (r.pushExprs (a ++ b)).exprLegs K i = (r.pushExprs a).exprLegs K i := by
  rw [Record.pushExprs_append]
  exact exprLegs_pushExprs_lt K _ b (by rw [Record.pushExprs_length]; exact hi)

theorem oneLetter_nil (ws : WordProgram) : OneLetter ws [] := fun _ h => by simp at h

theorem optBank_none_at (bank : Bool → ℕ → Prop) (s : Bool) : OptBank bank s none := fun _ h => by simp at h

theorem src_nil_of_typed {K : RecordKit} {r : Record} (hw : r.WellTyped K) {i : ℕ} (hi : i < r.exprs.length)
    {T : List Item} (hl : r.exprLegs K i = some ([], T)) : (nodeValue K r i).src = [] := by
  obtain ⟨s, t, e, h2, -⟩ := hw i hi
  rw [hl] at e
  cases e
  exact h2.symm

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ)

/-! ## A box with its completed map -/

include ops in
/-- **A box with its completed map** has a good form when the completed map gives the box on the base vectors. -/
theorem boxStep_good {R L : Option ℕ} (tag t : ℕ) (g : List ℕ) (r : Record)
    (hbw : ∀ s b, bank s b → b ∈ banks → r.program.word (bankNode banks base₀ b) = [K.wire b])
    (hR : OptBank bank true R) (hL : OptBank bank false L) (hm : ∀ b ∈ R.toList ++ L.toList, b ∈ banks) (hg : ∀ q ∈ g, (r.program.word q).length = 1)
    (hform : FormOf K.A.dim Kt (K.fixedVal t [] (legWord r.program g)) (K.baseOf R L)
      (K.fixedVal tag (K.baseWordOf R L) (legWord r.program g)))
    (hgen : Gen (K.fixedVal tag (K.baseWordOf R L) (legWord r.program g))) (hw : r.WellTyped K) :
    (boxStep banks base₀ R L tag t g r).1.GoodForm K Kt bank Gen (boxStep banks base₀ R L tag t g r).2 := by
  set e₀ : ENode := .fixedMap tag (bankNodes banks base₀ R L) g
  set e₁ : ENode := .fixed t [] g
  have hb : boxStep banks base₀ R L tag t g r =
      (r.pushExprs [e₀, e₁], ⟨r.exprs.length + 1, R, L, r.exprs.length⟩) := rfl
  rw [hb]
  dsimp only
  have vm : nodeValue K (r.pushExprs [e₀, e₁]) r.exprs.length =
      K.fixedVal tag (K.baseWordOf R L) (legWord r.program g) := by
    have := nodeValue_pushExprs_mid K r [] e₀ [e₁]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]
    show (⟨legWord r.program (bankNodes banks base₀ R L), legWord r.program g,
      K.A.coupon tag (legWord r.program (bankNodes banks base₀ R L)) (legWord r.program g)⟩ : NVal) = _
    rw [legWord_bankNodes banks base₀ hbw hR hL hm]; rfl
  have vn : nodeValue K (r.pushExprs [e₀, e₁]) (r.exprs.length + 1) = K.fixedVal t [] (legWord r.program g) := by
    have := nodeValue_pushExprs_mid K r [e₀] e₁ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]; rfl
  have lm : (r.pushExprs [e₀, e₁]).exprLegs K r.exprs.length =
      some ((bankNodes banks base₀ R L).map (Item.node · false), g.map (Item.node · false)) := by
    have := exprLegs_pushExprs_mid K r [] e₀ [e₁]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]; rfl
  have ln : (r.pushExprs [e₀, e₁]).exprLegs K (r.exprs.length + 1) = some ([], g.map (Item.node · false)) := by
    have := exprLegs_pushExprs_mid K r [e₀] e₁ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]; rfl
  obtain ⟨_, bt⟩ := baseOf_shape ops hR hL
  have hlen : (r.pushExprs [e₀, e₁]).exprs.length = r.exprs.length + 2 := by rw [Record.pushExprs_length]; rfl
  have hwt : (r.pushExprs [e₀, e₁]).WellTyped K := by
    refine wellTyped_pushExprs hw _ fun j hj => ?_
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl
    · simp only [Nat.add_zero]
      exact ⟨_, _, lm, by rw [vm, itemsWord_nodes, legWord_bankNodes banks base₀ hbw hR hL hm]; rfl,
        by rw [vm, itemsWord_nodes]; rfl, oneLetter_bankNodes banks base₀ hbw hR hL hm, oneLetter_nodes hg⟩
    · exact ⟨_, _, ln, by rw [vn]; rfl, by rw [vn, itemsWord_nodes]; rfl, oneLetter_nil _, oneLetter_nodes hg⟩
  refine ⟨⟨by show r.exprs.length + 1 < _; rw [hlen]; omega, by show r.exprs.length < _; rw [hlen]; omega, ?_, ?_⟩, ?_, hR, hL, ?_, ?_, hwt⟩
  · show (nodeValue K _ r.exprs.length).src = (K.baseOf R L).tgt
    rw [vm, bt]; rfl
  · show FormOf K.A.dim Kt (nodeValue K _ (r.exprs.length + 1)) (K.baseOf R L) (nodeValue K _ r.exprs.length)
    rw [vm, vn]; exact hform
  · show (nodeValue K _ (r.exprs.length + 1)).tgt = (nodeValue K _ r.exprs.length).tgt
    rw [vm, vn]; rfl
  · show Gen (nodeValue K _ r.exprs.length)
    rw [vm]; exact hgen
  · refine ⟨_, _, ln, lm, ?_, ?_, ?_, ?_⟩
    · show itemsWord _ _ = (nodeValue K _ (r.exprs.length + 1)).tgt
      rw [vn, Record.pushExprs_program, itemsWord_nodes]; rfl
    · show itemsWord _ _ = (nodeValue K _ r.exprs.length).src
      rw [vm, Record.pushExprs_program, itemsWord_nodes, legWord_bankNodes banks base₀ hbw hR hL hm]; rfl
    · rw [Record.pushExprs_program]; exact oneLetter_bankNodes banks base₀ hbw hR hL hm
    · rw [Record.pushExprs_program]; exact oneLetter_nodes hg

/-! ## The cup of a node of the program -/

/-- **A cup as its own map** has a good form. -/
theorem cupStep_good (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen) (p : ℕ) (r : Record)
    (hp1 : (r.program.word p).length = 1) (hpon : MagicBlocks.OnWord letters (r.program.word p))
    (hw : r.WellTyped K) :
    (cupStep p r).1.GoodForm K Kt bank Gen (cupStep p r).2 := by
  have hb : cupStep p r = (r.pushExprs [.cup p, .cup p], ⟨r.exprs.length + 1, none, none, r.exprs.length⟩) := rfl
  rw [hb]
  dsimp only
  have vm : nodeValue K (r.pushExprs [.cup p, .cup p]) r.exprs.length = NVal.cupOf (r.program.word p) := by
    have := nodeValue_pushExprs_mid K r [] (.cup p) [.cup p]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]; rfl
  have vn : nodeValue K (r.pushExprs [.cup p, .cup p]) (r.exprs.length + 1) = NVal.cupOf (r.program.word p) := by
    have := nodeValue_pushExprs_mid K r [.cup p] (.cup p) []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]; rfl
  have lm : (r.pushExprs [.cup p, .cup p]).exprLegs K r.exprs.length =
      some ([], [Item.node p false, Item.node p true]) := by
    have := exprLegs_pushExprs_mid K r [] (.cup p) [.cup p]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]; rfl
  have ln : (r.pushExprs [.cup p, .cup p]).exprLegs K (r.exprs.length + 1) =
      some ([], [Item.node p false, Item.node p true]) := by
    have := exprLegs_pushExprs_mid K r [.cup p] (.cup p) []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]; rfl
  have hlen : (r.pushExprs [.cup p, .cup p]).exprs.length = r.exprs.length + 2 := by
    rw [Record.pushExprs_length]; rfl
  have oT : OneLetter r.program [Item.node p false, Item.node p true] := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact hp1
    · show (WordNode.dualWord _).length = 1
      rw [length_dualWord', hp1]
  have wT : itemsWord r.program [Item.node p false, Item.node p true] = (NVal.cupOf (r.program.word p)).tgt := by
    simp [itemsWord, Item.word, NVal.cupOf]
  have hwt : (r.pushExprs [.cup p, .cup p]).WellTyped K := by
    refine wellTyped_pushExprs hw _ fun j hj => ?_
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl
    · simp only [Nat.add_zero]
      exact ⟨_, _, lm, by rw [vm]; rfl, by rw [vm]; exact wT, oneLetter_nil _, oT⟩
    · exact ⟨_, _, ln, by rw [vn]; rfl, by rw [vn]; exact wT, oneLetter_nil _, oT⟩
  refine ⟨⟨by show r.exprs.length + 1 < _; rw [hlen]; omega, by show r.exprs.length < _; rw [hlen]; omega, ?_, ?_⟩, ?_, optBank_none_at bank true,
    optBank_none_at bank false, ?_, ⟨[], _, ln, lm, ?_, ?_, oneLetter_nil _, ?_⟩, hwt⟩
  · show (nodeValue K _ r.exprs.length).src = (K.baseOf none none).tgt
    rw [vm]; rfl
  · show FormOf K.A.dim Kt (nodeValue K _ (r.exprs.length + 1)) (K.baseOf none none) (nodeValue K _ r.exprs.length)
    rw [vm, vn, baseOf_none]
    exact FormOf.self rfl (natural_cupOf PL hpon)
  · show (nodeValue K _ (r.exprs.length + 1)).tgt = (nodeValue K _ r.exprs.length).tgt
    rw [vm, vn]
  · show Gen (nodeValue K _ r.exprs.length)
    rw [vm]; exact gen_cupOf M hpon
  · show itemsWord _ _ = (nodeValue K _ (r.exprs.length + 1)).tgt
    rw [vn, Record.pushExprs_program]
    simp [itemsWord, Item.word, NVal.cupOf]
  · show itemsWord _ _ = (nodeValue K _ r.exprs.length).src
    rw [vm]; rfl
  · intro it hit
    rw [Record.pushExprs_program]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact hp1
    · show (WordNode.dualWord _).length = 1
      rw [length_dualWord', hp1]

/-! ## Closing -/

/-- **A closing** of a node with a good form, at the string of `p` followed by its dual, has a good form. -/
theorem closeStep_good (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
    {rf : Record × BVForm} (h : rf.1.GoodForm K Kt bank Gen rf.2) (p : ℕ) {Y₁ Y₂ : Word}
    (hpon : MagicBlocks.OnWord letters (rf.1.program.word p))
    (hv : (nodeValue K rf.1 rf.2.node).tgt =
      Y₁ ++ ((rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p)) ++ Y₂)) :
    (closeStep Y₁.length p rf).1.GoodForm K Kt bank Gen (closeStep Y₁.length p rf).2 := by
  obtain ⟨r, f⟩ := rf
  obtain ⟨hs, ht, hR, hL, hG, ⟨S, T, l1, l2, w1, w2, o1, o2⟩, htyp⟩ := h
  simp only at hs ht hR hL hG l1 l2 w1 w2 o1 o2 hv hpon ⊢
  set c₀ : ENode := .close f.map Y₁.length p
  set c₁ : ENode := .close f.node Y₁.length p
  have hb : closeStep Y₁.length p (r, f) =
      (r.pushExprs [c₀, c₁], ⟨r.exprs.length + 1, f.right, f.left, r.exprs.length⟩) := rfl
  rw [hb]
  dsimp only
  have key := formSound_close hdim PL hs p hpon hv ht.symm
  have vm : nodeValue K (r.pushExprs [c₀, c₁]) r.exprs.length =
      NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K r f.map) := by
    have := nodeValue_pushExprs_mid K r [] c₀ [c₁]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]; rfl
  have vn : nodeValue K (r.pushExprs [c₀, c₁]) (r.exprs.length + 1) =
      NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K r f.node) := by
    have := nodeValue_pushExprs_mid K r [c₀] c₁ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    show NVal.closeOut K.A.dim Y₁.length (r.program.word p).length (nodeValue K (r.pushExprs [c₀]) f.node) = _
    rw [nodeValue_pushExprs_lt K r _ hs.1]
  have hw : itemsWord r.program T = Y₁ ++ ((r.program.word p ++ WordNode.dualWord (r.program.word p)) ++ Y₂) :=
    w1.trans hv
  have lm : (r.pushExprs [c₀, c₁]).exprLegs K r.exprs.length =
      some (S, T.take Y₁.length ++ (T.drop Y₁.length).drop (2 * (r.program.word p).length)) := by
    have := exprLegs_pushExprs_mid K r [] c₀ [c₁]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]
    exact close_legs K r.program _ f.map p l2 o2 hw
  have ln : (r.pushExprs [c₀, c₁]).exprLegs K (r.exprs.length + 1) =
      some ([], T.take Y₁.length ++ (T.drop Y₁.length).drop (2 * (r.program.word p).length)) := by
    have := exprLegs_pushExprs_mid K r [c₀] c₁ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    refine close_legs K r.program _ f.node p ?_ o2 hw
    rw [exprLegs_pushExprs_lt K r _ hs.1]; exact l1
  have wT' : itemsWord r.program (T.take Y₁.length ++ (T.drop Y₁.length).drop (2 * (r.program.word p).length)) =
      (nodeValue K r f.node).tgt.take Y₁.length ++
        (nodeValue K r f.node).tgt.drop (Y₁.length + 2 * (r.program.word p).length) := by
    rw [itemsWord_close _ o2, w1]
  have oT' := (o2.take Y₁.length).append ((o2.drop Y₁.length).drop (2 * (r.program.word p).length))
  have hsrc := src_nil_of_typed htyp hs.1 l1
  have hwt : (r.pushExprs [c₀, c₁]).WellTyped K := by
    refine wellTyped_pushExprs htyp _ fun j hj => ?_
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl
    · simp only [Nat.add_zero]
      refine ⟨_, _, lm, by rw [vm]; exact w2, ?_, o1, oT'⟩
      rw [vm, wT']
      show _ = (nodeValue K r f.map).tgt.take _ ++ (nodeValue K r f.map).tgt.drop _
      rw [ht]
    · exact ⟨_, _, ln, by rw [vn]; exact hsrc.symm, by rw [vn, wT']; rfl, oneLetter_nil _, oT'⟩
  refine ⟨key, ?_, hR, hL, ?_, ⟨S, _, ln, lm, ?_, ?_, ?_, ?_⟩, hwt⟩
  · show (nodeValue K _ (r.exprs.length + 1)).tgt = (nodeValue K _ r.exprs.length).tgt
    rw [vm, vn]
    show (nodeValue K r f.node).tgt.take _ ++ (nodeValue K r f.node).tgt.drop _ =
      (nodeValue K r f.map).tgt.take _ ++ (nodeValue K r f.map).tgt.drop _
    rw [ht]
  · show Gen (nodeValue K _ r.exprs.length)
    rw [vm]; exact M.close hpon (ht.symm.trans hv) hG
  · show itemsWord _ _ = (nodeValue K _ (r.exprs.length + 1)).tgt
    rw [vn, Record.pushExprs_program, itemsWord_close _ o2, w1]; rfl
  · show itemsWord _ _ = (nodeValue K _ r.exprs.length).src
    rw [vm, Record.pushExprs_program]; exact w2
  · rw [Record.pushExprs_program]; exact o1
  · rw [Record.pushExprs_program]; exact (o2.take _).append ((o2.drop _).drop _)

/-! ## A fixed scalar -/

/-- **A fixed scalar** times a node with a good form has a good form. -/
theorem scalarStep_good (M : MapClosure K.A.dim letters Gen) {rf : Record × BVForm}
    (h : rf.1.GoodForm K Kt bank Gen rf.2) (c : ℕ) :
    (scalarStep c rf).1.GoodForm K Kt bank Gen (scalarStep c rf).2 := by
  obtain ⟨r, f⟩ := rf
  obtain ⟨hs, ht, hR, hL, hG, ⟨S, T, l1, l2, w1, w2, o1, o2⟩, htyp⟩ := h
  simp only at hs ht hR hL hG l1 l2 w1 w2 o1 o2 ⊢
  set c₀ : ENode := .scalar c f.map
  set c₁ : ENode := .scalar c f.node
  have hb : scalarStep c (r, f) =
      (r.pushExprs [c₀, c₁], ⟨r.exprs.length + 1, f.right, f.left, r.exprs.length⟩) := rfl
  rw [hb]
  dsimp only
  have vm : nodeValue K (r.pushExprs [c₀, c₁]) r.exprs.length = NVal.smul (K.const c) (nodeValue K r f.map) := by
    have := nodeValue_pushExprs_mid K r [] c₀ [c₁]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]; rfl
  have vn : nodeValue K (r.pushExprs [c₀, c₁]) (r.exprs.length + 1) =
      NVal.smul (K.const c) (nodeValue K r f.node) := by
    have := nodeValue_pushExprs_mid K r [c₀] c₁ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    show NVal.smul (K.const c) (nodeValue K (r.pushExprs [c₀]) f.node) = _
    rw [nodeValue_pushExprs_lt K r _ hs.1]
  have lm : (r.pushExprs [c₀, c₁]).exprLegs K r.exprs.length = some (S, T) := by
    have := exprLegs_pushExprs_mid K r [] c₀ [c₁]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]; exact l2
  have ln : (r.pushExprs [c₀, c₁]).exprLegs K (r.exprs.length + 1) = some ([], T) := by
    have := exprLegs_pushExprs_mid K r [c₀] c₁ []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    show (r.pushExprs [c₀]).exprLegs K f.node = _
    rw [exprLegs_pushExprs_lt K r _ hs.1]; exact l1
  have hlen : (r.pushExprs [c₀, c₁]).exprs.length = r.exprs.length + 2 := by rw [Record.pushExprs_length]; rfl
  have hsrc := src_nil_of_typed htyp hs.1 l1
  have hwt : (r.pushExprs [c₀, c₁]).WellTyped K := by
    refine wellTyped_pushExprs htyp _ fun j hj => ?_
    have : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases this with rfl | rfl
    · simp only [Nat.add_zero]
      exact ⟨_, _, lm, by rw [vm]; exact w2, by rw [vm, w1, ht]; rfl, o1, o2⟩
    · exact ⟨_, _, ln, by rw [vn]; exact hsrc.symm, by rw [vn, w1]; rfl, oneLetter_nil _, o2⟩
  refine ⟨⟨by show r.exprs.length + 1 < _; rw [hlen]; omega, by show r.exprs.length < _; rw [hlen]; omega, ?_, ?_⟩, ?_, hR, hL, ?_,
    ⟨S, T, ln, lm, ?_, ?_, ?_, ?_⟩, hwt⟩
  · show (nodeValue K _ r.exprs.length).src = _
    rw [vm]; exact hs.2.2.1
  · show FormOf K.A.dim Kt (nodeValue K _ (r.exprs.length + 1)) _ (nodeValue K _ r.exprs.length)
    rw [vm, vn]; exact hs.2.2.2.smul _
  · show (nodeValue K _ (r.exprs.length + 1)).tgt = (nodeValue K _ r.exprs.length).tgt
    rw [vm, vn]; exact ht
  · show Gen (nodeValue K _ r.exprs.length)
    rw [vm]; exact M.smul _ hG
  · show itemsWord _ _ = (nodeValue K _ (r.exprs.length + 1)).tgt
    rw [vn, Record.pushExprs_program]; exact w1
  · show itemsWord _ _ = (nodeValue K _ r.exprs.length).src
    rw [vm, Record.pushExprs_program]; exact w2
  · rw [Record.pushExprs_program]; exact o1
  · rw [Record.pushExprs_program]; exact o2

end Steps

end SymPlGH.Paper.Section14Record
