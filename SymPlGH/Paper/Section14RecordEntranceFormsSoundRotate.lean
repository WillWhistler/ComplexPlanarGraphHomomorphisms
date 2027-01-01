module

public import SymPlGH.Paper.Section14RecordEntranceFormsSoundJuxt

/-!
# Rotations of the entrance with forms return good forms (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

A rotation by one letter of a node with a good form, across the string of a node of the program, written with the
transports of the kit (`rotStep`), returns a good form (`rotStep_good`). The transports of the kit are read in the
orientation of their items (`rotInv = true`): the string of the node `p` closes their source and opens their target
(`rotSide_legs`), so the items of the snake join (`rotMap_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

/-- **The items of the snake of a rotation by one letter** across the string `a^∨` of the node `p`. -/
theorem rotMap_legs (K : RecordKit) (ws : WordProgram) (env : ℕ → Option (List Item × List Item)) (tR tL j p : ℕ)
    {AR' AL' AR AL : Word} {S T : List Item} {a : Letter} (hQ : ws.word p = WordNode.dualWord [a])
    (hR : env tR = some (AR'.map Item.wire ++ [Item.node p false], Item.node p false :: AR.map Item.wire))
    (hL : env tL = some (AL'.map Item.wire ++ [Item.node p false], Item.node p false :: AL.map Item.wire))
    (hJ : env j = some (S, T)) (hT : OneLetter ws T) (hTw : (itemsWord ws T).take 1 = [a])
    (hS : itemsWord ws S = AR ++ AL) :
    (ENode.rotMap tR tL j 1).legs K ws env =
      some (AR'.map Item.wire ++ AL'.map Item.wire, T.drop 1 ++ T.take 1) := by
  have hQ1 : (ws.word p).length = 1 := by rw [hQ]; rfl
  have onep : OneLetter ws [Item.node p false] := by
    intro it hit
    simp only [List.mem_singleton] at hit
    subst hit
    exact hQ1
  have wp : itemsWord ws [Item.node p false] = ws.word p := by simp [itemsWord, Item.word]
  have lT : 1 ≤ T.length := by
    rw [← length_itemsWord_ones ws T hT]
    rcases hlen : itemsWord ws T with _ | ⟨b, l⟩
    · rw [hlen] at hTw; simp at hTw
    · simp
  have cJ := splitItems_ones ws 1 T hT lT
  have tw1 : itemsWord ws (T.take 1) = [a] := by rw [itemsWord_take_ones ws 1 T hT, hTw]
  have side : ∀ A' : Word, splitItems ws ((itemsWord ws (A'.map Item.wire ++ [Item.node p false])).length - 1)
      (A'.map Item.wire ++ [Item.node p false]) = some (A'.map Item.wire, [Item.node p false]) := by
    intro A'
    have o : OneLetter ws (A'.map Item.wire ++ [Item.node p false]) := (oneLetter_wires ws A').append onep
    rw [length_itemsWord_ones ws _ o, splitItems_ones ws _ _ o (by simp),
      show (A'.map Item.wire ++ [Item.node p false]).length - 1 = (A'.map Item.wire).length by simp,
      List.take_left, List.drop_left]
  have oL : OneLetter ws (Item.node p false :: AL.map Item.wire) := onep.append (oneLetter_wires ws AL)
  have cLt : splitItems ws 1 (Item.node p false :: AL.map Item.wire) =
      some ([Item.node p false], AL.map Item.wire) := by
    rw [splitItems_ones ws 1 _ oL (by simp)]
    rfl
  have c1 : itemsWord ws [Item.node p false] = WordNode.dualWord (itemsWord ws (T.take 1)) := by
    rw [wp, tw1, hQ]
  have c2 : itemsWord ws (AR'.map Item.wire) ++ itemsWord ws (Item.node p false :: AL.map Item.wire) =
      itemsWord ws (AR'.map Item.wire ++ [Item.node p false]) ++ itemsWord ws (AL.map Item.wire) := by
    simp only [entranceItemsWord_append, itemsWord_cons, itemsWord_wires, wp, Item.word, List.append_assoc]
  have c3 : itemsWord ws (Item.node p false :: AR.map Item.wire) ++ itemsWord ws (AL.map Item.wire) =
      WordNode.dualWord (itemsWord ws (T.take 1)) ++ itemsWord ws S := by
    rw [tw1, ← hQ, hS]
    simp only [itemsWord_cons, itemsWord_wires, Item.word, List.append_assoc]
  have oR : OneLetter ws (Item.node p false :: AR.map Item.wire) := onep.append (oneLetter_wires ws AR)
  have cRt : splitItems ws 1 (Item.node p false :: AR.map Item.wire) =
      some ([Item.node p false], AR.map Item.wire) := by
    rw [splitItems_ones ws 1 _ oR (by simp)]
    rfl
  simp only [ENode.legs, hR, hL, hJ, Option.bind_some, cJ, side, cLt, cRt]
  rw [if_pos ⟨c1, c2, c3, c1, c1, c1⟩]

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ)

/-- **The items of a side of a rotation**: the wire carried across the string of `p`, then `p`; and `p`, then the wire
(the string of `p` alone for an absent side). -/
theorem rotSide_legs (hrot : ops.rotInv = true) (ws : WordProgram) (env : ℕ → Option (List Item × List Item))
    {s : Bool} {p : ℕ} {o : Option ℕ} (ho : OptBank bank s o) (hpon : MagicBlocks.OnWord letters (ws.word p))
    (hp1 : (ws.word p).length = 1) :
    (rotSideNode ops s (ws.word p) p o).legs K ws env =
      some ((optWire K (o.map (ops.rotWire s (ws.word p)))).map Item.wire ++ [Item.node p false],
        Item.node p false :: (optWire K o).map Item.wire) := by
  cases o with
  | none => rfl
  | some b =>
    have hb : bank s b := ho b rfl
    show (ENode.transport p (ops.rotWire s (ws.word p) b) ops.rotInv).legs K ws env = _
    simp only [ENode.legs]
    rw [ops.rot_src s _ b hb hpon, ops.rot_tgt s _ b hb hpon, hrot]
    simp only [kitItems, Bool.not_true, Bool.false_eq_true, if_false, if_true, List.drop_left' hp1,
      List.length_append, hp1, List.length_singleton]
    simp [optWire]

/-- **A rotation by one letter** of a node with a good form, across the string `a^∨` of the node `p` of the program,
with the transports of the kit, has a good form. -/
theorem rotStep_good (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
    (hrot : ops.rotInv = true) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {rf : Record × BVForm}
    (h : rf.1.GoodForm K Kt bank Gen rf.2) (p : ℕ) {a : Letter} {R : Word}
    (hp : rf.1.program.word p = WordNode.dualWord [a]) (hpon : MagicBlocks.OnWord letters (rf.1.program.word p))
    (hv : (nodeValue K rf.1 rf.2.node).tgt = [a] ++ R) :
    (rotStep ops p 1 rf).1.GoodForm K Kt bank Gen (rotStep ops p 1 rf).2 := by
  obtain ⟨r, f⟩ := rf
  obtain ⟨hs, ht, hR, hL, hG, ⟨S, T, l1, l2, w1, w2, o1, o2⟩, htyp⟩ := h
  simp only at hs ht hR hL hG l1 l2 w1 w2 o1 o2 htyp hp hpon hv ⊢
  have hb : rotStep ops p 1 (r, f) = (r.pushExprs (rotateNodes ops r f p 1), rotateForm ops r f p) := rfl
  rw [hb]
  have hJ : (nodeValue K r f.map).tgt = [a] ++ R := ht.symm.trans hv
  obtain ⟨key, vnode, genimp⟩ := formSound_rotateNodes (P := [a]) (R := R) hdim PL ops M hs hR hL hp hpon hv hJ
  simp only [List.length_singleton] at key vnode genimp
  set Q := r.program.word p with hQdef
  have hQ1 : Q.length = 1 := by rw [hp]; rfl
  set n := r.exprs.length with hn
  set eR := rotSideNode ops true Q p f.right
  set eL := rotSideNode ops false Q p f.left
  set eM : ENode := .rotMap n (n + 1) f.map 1
  set eS : ENode := .scalar (ops.rotConst f.right f.left Q) (n + 2)
  set eT : ENode := .rotate f.node 1
  have hl : rotateNodes ops r f p 1 = [eR, eL, eM, eS, eT] := rfl
  have hform : rotateForm ops r f p = ⟨n + 4, f.right.map (ops.rotWire true Q), f.left.map (ops.rotWire false Q),
      n + 3⟩ := rfl
  rw [hform] at key ⊢
  rw [hl] at key vnode genimp ⊢
  dsimp only
  have bR' := optBank_rotWire ops hpon hR
  have bL' := optBank_rotWire ops hpon hL
  obtain ⟨bs, bt⟩ := baseOf_shape ops hR hL
  obtain ⟨bs', bt'⟩ := baseOf_shape ops bR' bL'
  have hpr : (r.pushExprs [eR, eL, eM, eS, eT]).program = r.program := Record.pushExprs_program _ _
  have vR : nodeValue K (r.pushExprs [eR, eL]) n = eR.value K r.program (nodeValue K r) := by
    have := nodeValue_pushExprs_mid K r [] eR [eL]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    exact this
  obtain ⟨sR, tR, -⟩ := rotSide_spec ops M true hpon rfl (nodeValue K r) hR
  obtain ⟨sL, tL, -⟩ := rotSide_spec ops M false hpon rfl (nodeValue K (r.pushExprs [eR])) hL
  have tM : (nodeValue K (r.pushExprs [eR, eL, eM, eS, eT]) (n + 3)).tgt = R ++ [a] := by
    rw [show [eR, eL, eM, eS, eT] = [eR, eL, eM, eS] ++ [eT] from rfl,
      nodeValue_pushExprs_prefix K r _ _ (by simp [hn])]
    have e1 := nodeValue_pushExprs_mid K r [eR, eL, eM] eS []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e1
    rw [e1]
    have e2 := nodeValue_pushExprs_mid K r [eR, eL] eM []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e2
    show (nodeValue K (r.pushExprs [eR, eL, eM]) (n + 2)).tgt = _
    rw [e2]
    show ((nodeValue K (r.pushExprs [eR, eL]) f.map).tgt.drop 1 ++
      WordNode.dualWord ((nodeValue K (r.pushExprs [eR, eL]) n).tgt.take 1)) = _
    rw [nodeValue_pushExprs_lt K r _ hs.2.1, hJ, vR, tR, List.take_left' hQ1, hp, dualWord_dualWord]
    rfl
  have LR : (r.pushExprs [eR, eL, eM]).exprLegs K n =
      some ((optWire K (f.right.map (ops.rotWire true Q))).map Item.wire ++ [Item.node p false],
        Item.node p false :: (optWire K f.right).map Item.wire) := by
    rw [show [eR, eL, eM] = [eR] ++ [eL, eM] from rfl, exprLegs_pushExprs_prefix K r _ _ (by simp [hn])]
    have := exprLegs_pushExprs_mid K r [] eR []
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    rw [this]
    exact rotSide_legs ops hrot r.program _ hR hpon hQ1
  have LL : (r.pushExprs [eR, eL, eM]).exprLegs K (n + 1) =
      some ((optWire K (f.left.map (ops.rotWire false Q))).map Item.wire ++ [Item.node p false],
        Item.node p false :: (optWire K f.left).map Item.wire) := by
    rw [show [eR, eL, eM] = [eR, eL] ++ [eM] from rfl, exprLegs_pushExprs_prefix K r _ _ (by simp [hn])]
    have := exprLegs_pushExprs_mid K r [eR] eL []
    simp only [List.singleton_append, List.length_singleton] at this
    rw [this]
    exact rotSide_legs ops hrot r.program _ hL hpon hQ1
  have hTw : (itemsWord r.program T).take 1 = [a] := by rw [w1, hv]; rfl
  have hS : itemsWord r.program S = optWire K f.right ++ optWire K f.left := by rw [w2, hs.2.2.1, bt]; rfl
  have LM : (r.pushExprs [eR, eL, eM]).exprLegs K (n + 2) =
      some ((optWire K (f.right.map (ops.rotWire true Q))).map Item.wire ++
        (optWire K (f.left.map (ops.rotWire false Q))).map Item.wire, T.drop 1 ++ T.take 1) := by
    have := exprLegs_pushExprs_mid K r [eR, eL] eM []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    refine rotMap_legs K r.program _ n (n + 1) f.map p hp ?_ ?_ ?_ o2 hTw hS
    · rw [← exprLegs_pushExprs_prefix K r [eR, eL] [eM] (by simp [hn])]; exact LR
    · rw [← exprLegs_pushExprs_prefix K r [eR, eL] [eM] (by simp [hn])]; exact LL
    · rw [exprLegs_pushExprs_lt K r _ hs.2.1]; exact l2
  have LS : (r.pushExprs [eR, eL, eM, eS, eT]).exprLegs K (n + 3) =
      some ((optWire K (f.right.map (ops.rotWire true Q))).map Item.wire ++
        (optWire K (f.left.map (ops.rotWire false Q))).map Item.wire, T.drop 1 ++ T.take 1) := by
    rw [show [eR, eL, eM, eS, eT] = [eR, eL, eM, eS] ++ [eT] from rfl,
      exprLegs_pushExprs_prefix K r _ _ (by simp [hn])]
    have := exprLegs_pushExprs_mid K r [eR, eL, eM] eS []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    exact LM
  have lT : 1 ≤ T.length := by
    rw [← length_itemsWord_ones r.program T o2, w1, hv]; simp
  have LT : (r.pushExprs [eR, eL, eM, eS, eT]).exprLegs K (n + 4) = some ([], T.drop 1 ++ T.take 1) := by
    have := exprLegs_pushExprs_mid K r [eR, eL, eM, eS] eT []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    rw [this]
    show ((r.pushExprs [eR, eL, eM, eS]).exprLegs K f.node).bind (fun x =>
      if x.1 = [] then (splitItems r.program 1 x.2).map fun c => (x.1, c.2 ++ c.1) else none) = _
    rw [exprLegs_pushExprs_lt K r _ hs.1, l1]
    simp only [Option.bind_some, if_true, splitItems_ones r.program 1 T o2 lT, Option.map_some]
  have vL : nodeValue K (r.pushExprs [eR, eL]) (n + 1) = eL.value K r.program (nodeValue K (r.pushExprs [eR])) := by
    have := nodeValue_pushExprs_mid K r [eR] eL []
    simp only [List.singleton_append, List.length_singleton] at this
    exact this
  have vM : nodeValue K (r.pushExprs [eR, eL, eM]) (n + 2) =
      snakeVal K.A.dim (optWire K (f.right.map (ops.rotWire true Q)) ++ optWire K (f.left.map (ops.rotWire false Q))) Q R
        (rotG K.A.dim (nodeValue K (r.pushExprs [eR, eL]) n) (nodeValue K (r.pushExprs [eR, eL]) (n + 1))
          (optWire K (f.right.map (ops.rotWire true Q))) (optWire K f.left)) (nodeValue K r f.map) := by
    have e := nodeValue_pushExprs_mid K r [eR, eL] eM []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e
    rw [show n + 2 = r.exprs.length + (0 + 1 + 1) by omega, e]
    rw [value_rotMap K r.program (nodeValue K (r.pushExprs [eR, eL])) (Q := Q)
      (AR' := optWire K (f.right.map (ops.rotWire true Q))) (AL' := optWire K (f.left.map (ops.rotWire false Q)))
      (AR := optWire K f.right) (AL := optWire K f.left) (P := [a]) (R := R) (by rw [vR]; exact sR)
      (by rw [vR]; exact tR) (by rw [vL]; exact sL) (by rw [vL]; exact tL)
      (by rw [nodeValue_pushExprs_lt K r _ hs.2.1]; exact hJ) hQ1 rfl, nodeValue_pushExprs_lt K r _ hs.2.1]
  have hsrc := src_nil_of_typed htyp hs.1 l1
  have onep : OneLetter r.program [Item.node p false] := by
    intro it hit
    simp only [List.mem_singleton] at hit
    subst hit
    exact hQ1
  have wp : itemsWord r.program [Item.node p false] = Q := by simp [itemsWord, Item.word, hQdef]
  have hwt : (r.pushExprs [eR, eL, eM, eS, eT]).WellTyped K := by
    refine wellTyped_pushExprs htyp _ fun j hj => ?_
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp at hj; omega
    have p4 : ∀ i, i < n + 4 → (r.pushExprs [eR, eL, eM, eS, eT]).exprLegs K i =
        (r.pushExprs [eR, eL, eM, eS]).exprLegs K i ∧ nodeValue K (r.pushExprs [eR, eL, eM, eS, eT]) i =
        nodeValue K (r.pushExprs [eR, eL, eM, eS]) i := fun i hi =>
      ⟨exprLegs_pushExprs_prefix K r [eR, eL, eM, eS] [eT] (by simpa [hn] using hi),
        nodeValue_pushExprs_prefix K r [eR, eL, eM, eS] [eT] (by simpa [hn] using hi)⟩
    have p3 : ∀ i, i < n + 3 → (r.pushExprs [eR, eL, eM, eS]).exprLegs K i =
        (r.pushExprs [eR, eL, eM]).exprLegs K i ∧ nodeValue K (r.pushExprs [eR, eL, eM, eS]) i =
        nodeValue K (r.pushExprs [eR, eL, eM]) i := fun i hi =>
      ⟨exprLegs_pushExprs_prefix K r [eR, eL, eM] [eS] (by simpa [hn] using hi),
        nodeValue_pushExprs_prefix K r [eR, eL, eM] [eS] (by simpa [hn] using hi)⟩
    have p2 : ∀ i, i < n + 2 → nodeValue K (r.pushExprs [eR, eL, eM]) i = nodeValue K (r.pushExprs [eR, eL]) i :=
      fun i hi => nodeValue_pushExprs_prefix K r [eR, eL] [eM] (by simpa [hn] using hi)
    rcases this with rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.add_zero]
      rw [(p4 _ (by omega)).1, (p4 _ (by omega)).2, (p3 _ (by omega)).1, (p3 _ (by omega)).2, LR, p2 _ (by omega), vR]
      refine ⟨_, _, rfl, ?_, ?_, (oneLetter_wires _ _).append onep, onep.append (oneLetter_wires _ _)⟩
      · rw [sR, entranceItemsWord_append, itemsWord_wires, wp]
      · rw [tR, itemsWord_cons, itemsWord_wires]; rfl
    · rw [(p4 _ (by omega)).1, (p4 _ (by omega)).2, (p3 _ (by omega)).1, (p3 _ (by omega)).2, LL, p2 _ (by omega),
        vL]
      refine ⟨_, _, rfl, ?_, ?_, (oneLetter_wires _ _).append onep, onep.append (oneLetter_wires _ _)⟩
      · rw [sL, entranceItemsWord_append, itemsWord_wires, wp]
      · rw [tL, itemsWord_cons, itemsWord_wires]; rfl
    · rw [show r.exprs.length + 2 = n + 2 by omega, (p4 _ (by omega)).1, (p4 _ (by omega)).2, (p3 _ (by omega)).1,
        (p3 _ (by omega)).2, LM, vM]
      refine ⟨_, _, rfl, ?_, ?_, (oneLetter_wires _ _).append (oneLetter_wires _ _), (o2.drop 1).append (o2.take 1)⟩
      · rw [entranceItemsWord_append, itemsWord_wires, itemsWord_wires]; rfl
      · rw [entranceItemsWord_append, itemsWord_drop_ones _ _ _ o2, itemsWord_take_ones _ _ _ o2, w1, hv]
        show _ = R ++ WordNode.dualWord (r.program.word p)
        rw [← hQdef, hp, dualWord_dualWord]; rfl
    · rw [show r.exprs.length + 3 = n + 3 by omega]
      refine ⟨_, _, LS, ?_, ?_, (oneLetter_wires _ _).append (oneLetter_wires _ _), (o2.drop 1).append (o2.take 1)⟩
      · rw [key.2.2.1, bt', entranceItemsWord_append, itemsWord_wires, itemsWord_wires]; rfl
      · rw [tM, entranceItemsWord_append, itemsWord_drop_ones _ _ _ o2, itemsWord_take_ones _ _ _ o2, w1, hv]; rfl
    · rw [show r.exprs.length + 4 = n + 4 by omega, LT, vnode]
      refine ⟨_, _, rfl, ?_, ?_, oneLetter_nil _, (o2.drop 1).append (o2.take 1)⟩
      · show [] = (nodeValue K r f.node).src
        rw [hsrc]
      · rw [entranceItemsWord_append, itemsWord_drop_ones _ _ _ o2, itemsWord_take_ones _ _ _ o2, w1]; rfl
  refine ⟨key, ?_, bR', bL', genimp hbl hG, ⟨_, _, LT, LS, ?_, ?_, ?_, ?_⟩, hwt⟩
  · rw [tM, vnode]
    show (nodeValue K r f.node).tgt.drop 1 ++ (nodeValue K r f.node).tgt.take 1 = _
    rw [hv]; rfl
  · rw [hpr, entranceItemsWord_append, itemsWord_drop_ones _ _ _ o2, itemsWord_take_ones _ _ _ o2, w1, vnode]; rfl
  · rw [hpr, entranceItemsWord_append, itemsWord_wires, itemsWord_wires, key.2.2.1, bt']; rfl
  · rw [hpr]; exact (oneLetter_wires _ _).append (oneLetter_wires _ _)
  · rw [hpr]; exact (o2.drop 1).append (o2.take 1)

end Steps

end SymPlGH.Paper.Section14Record
