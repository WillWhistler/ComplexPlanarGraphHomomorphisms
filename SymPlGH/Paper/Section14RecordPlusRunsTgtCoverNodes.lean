module

public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordPlusValueNodes
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The occurrences at the target of the expansion of a node stand at the ports of its items (Lemma 14.40)

In a well-typed covered record whose words are listed, every occurrence of a node of the program in the expansion
with markers of a node `c` of the expressions, whose letters stand at places of its target next to each other, is the
occurrence at those places of the node in one port of the items of the target of `c` (`Record.tgtCover_nodeTagged`,
`Record.tgtBlock_of_target`). The proof goes through the kinds of nodes: a local tensor, a transport or a detached
tree has at its target only identities on the leaves of letters, a cup and an identity stand at their items, and the
other nodes are composites and juxtapositions of the expansions of earlier nodes with identities, cups and caps on the
ports of their items. Ports at the leaves of letters carry no occurrence, so a list of ports may be replaced by one
that agrees with it away from them (`TgtCover.congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## Lists of ports that agree away from the empty ports -/

/-- Two ports with as many letters, equal or both without occurrences of `Q`. -/
def PortAgree (Cat : PlusCatalogue P) (ws : WordProgram) (Q : ℕ) (w w' : ℕ × Bool) : Prop :=
  Cat.plen ws w = Cat.plen ws w' ∧ (w = w' ∨ (portOccs (Cat.plusProgram ws) Q w = [] ∧
    portOccs (Cat.plusProgram ws) Q w' = []))

theorem pLen_of_forall₂ {Q : ℕ} : ∀ {L L' : List (ℕ × Bool)}, List.Forall₂ (PortAgree Cat ws Q) L L' →
    Cat.pLen ws L = Cat.pLen ws L'
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by rw [pLen_cons, pLen_cons, h.1, pLen_of_forall₂ t]

theorem portAgree_forall₂_split {Q : ℕ} {w : ℕ × Bool} {R : List (ℕ × Bool)} :
    ∀ {L W' : List (ℕ × Bool)}, List.Forall₂ (PortAgree Cat ws Q) (L ++ w :: R) W' →
      ∃ L' w' R', W' = L' ++ w' :: R' ∧ List.Forall₂ (PortAgree Cat ws Q) L L' ∧ PortAgree Cat ws Q w w'
  | [], _ :: R', .cons h _ => ⟨[], _, R', rfl, .nil, h⟩
  | _ :: L, x' :: W', .cons h t => by
      obtain ⟨L', w', R', rfl, hL, hw⟩ := portAgree_forall₂_split t
      exact ⟨x' :: L', w', R', rfl, .cons h hL, hw⟩

/-- **The occurrences at the target stand at any list of ports that agrees away from the empty ports.** -/
theorem TgtCover.congr {c : CExpr P.R.signature} {W W' : List (ℕ × Bool)} {Q : ℕ} (h : TgtCover Cat ws c W Q)
    (hW : List.Forall₂ (PortAgree Cat ws Q) W W') : TgtCover Cat ws c W' Q := by
  intro B hB hQ j hadj hj
  obtain ⟨L, w, R, kd, ⟨hWe, hk, hocc, hlet⟩, hpos⟩ := h B hB hQ j hadj hj
  rw [hWe] at hW
  obtain ⟨L', w', R', rfl, hL, hw⟩ := portAgree_forall₂_split hW
  have e : w = w' := by
    rcases hw.2 with e | ⟨h1, -⟩
    · exact e
    · rw [h1] at hk; exact absurd hk List.not_mem_nil
  subst e
  have hpl := pLen_of_forall₂ hL
  exact ⟨L', w, R', kd, ⟨rfl, hk, hocc, fun p hp' => by rw [← hpl]; exact hlet p hp'⟩,
    fun p hp' => by rw [← hpl]; exact hpos p hp'⟩

theorem portAgree_refl (Q : ℕ) (w : ℕ × Bool) : PortAgree Cat ws Q w w := ⟨rfl, .inl rfl⟩

/-! ## The ports of items -/

theorem ports_append (l₁ l₂ : List Item) : Cat.ports ws (l₁ ++ l₂) = Cat.ports ws l₁ ++ Cat.ports ws l₂ := by
  simp [PlusCatalogue.ports]

theorem ports_node (i : ℕ) (b : Bool) : Cat.ports ws [Item.node i b] = [(Cat.flatAddr ws i, b)] := rfl

theorem plen_leafAddr {a : Letter} (ha : a ∈ Cat.letters) (b : Bool) : Cat.plen ws (Cat.leafAddr ws a, b) = 1 := by
  rw [plen_eq, Cat.word_leafAddr ws a ha]; rfl

/-- **The ports of the dual items agree with the dual ports** away from the leaves of letters. -/
theorem portAgree_dualItems {Q : ℕ} (hQn : Q < Cat.n0 ws) (l : List Item) :
    List.Forall₂ (PortAgree Cat ws Q) (dualPorts (Cat.ports ws l)) (Cat.ports ws (dualItems l)) := by
  induction l with
  | nil => exact .nil
  | cons it l ih =>
    have e1 : dualPorts (Cat.ports ws (it :: l)) = dualPorts (Cat.ports ws l) ++ dualPorts (Cat.itemPorts ws it) := by
      simp [dualPorts, PlusCatalogue.ports]
    have e2 : Cat.ports ws (dualItems (it :: l)) = Cat.ports ws (dualItems l) ++ Cat.itemPorts ws (Item.dual it) := by
      simp [dualItems, PlusCatalogue.ports]
    rw [e1, e2]
    refine List.rel_append ih ?_
    cases it with
    | node i b => exact .cons (portAgree_refl Q _) .nil
    | wire a =>
      show List.Forall₂ (PortAgree Cat ws Q) (dualPorts ((Cat.wl a).map fun x => (Cat.leafAddr ws x, false)))
        ((Cat.wl (a.1, !a.2)).map fun x => (Cat.leafAddr ws x, false))
      rw [Cat.wl_dual a]
      simp only [dualPorts, WordNode.dualWord, List.map_reverse, List.map_map]
      refine List.forall₂_reverse_iff.mpr ?_
      refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x hx => ?_))
      have hx₁ : x ∈ Cat.letters := Cat.wl_listed a x hx
      have hx₂ : (x.1, !x.2) ∈ Cat.letters := Cat.letters_dual x hx₁
      refine ⟨?_, .inr ⟨portOccs_leafAddr_nil hx₁ hQn _, portOccs_leafAddr_nil hx₂ hQn _⟩⟩
      simp only [Function.comp_def]
      rw [plen_leafAddr hx₁, plen_leafAddr hx₂]

/-! ## The expansion node after node -/

variable {K : RecordKit}

theorem tgtL_wrapOcc_nil (i j : ℕ) (k : Fin P.R.signature.coupons) (u : Word) :
    tgtL (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i j) k u []) 0 = [] := by
  unfold PlusCatalogue.wrapOcc
  rw [tgtL_comp_zero, tgtL_comp_zero]
  show ((tgtL (Cat.plusProgram ws) (CExpr.identity (Cat.emptyAddr ws, false)) 0).map _).map _ = []
  rw [tgtL_identity, plen_eq, Cat.word_emptyAddr ws]; rfl

theorem tgtL_capPorts_nil (ps : List (ℕ × Bool)) : tgtL (Cat.plusProgram ws) (Cat.capPorts ws ps) 0 = [] := by
  simp [tgtL, runTgt_capPorts]

theorem tgtCover_capPorts (ps : List (ℕ × Bool)) (Q : ℕ) : TgtCover Cat ws (Cat.capPorts ws ps) [] Q :=
  tgtCover_of_nil (tgtL_capPorts_nil ps)

theorem tgtCover_cap (w : ℕ × Bool) (Q : ℕ) : TgtCover Cat ws (.cap w) [] Q := tgtCover_of_nil rfl

theorem length_tgtL_cup (w : ℕ × Bool) :
    (tgtL (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) w) 0).length = Cat.pLen ws [w, dualP w] := by
  rw [tgtL_cup]; simp [length_lts, pLen_cons, plen_dualP, PlusCatalogue.pLen]

theorem tgtCover_default (W : List (ℕ × Bool)) (Q : ℕ) :
    TgtCover Cat ws (.identity (Cat.emptyAddr ws, false)) W Q :=
  tgtCover_of_nil (by rw [tgtL_identity, plen_eq, Cat.word_emptyAddr ws]; rfl)

theorem flatW_letters_listed (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
  intro a ha
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
  exact Cat.wl_listed b a hb

theorem tgtCover_occSelAt {i j : ℕ} {k : Option (Fin P.R.signature.coupons)} {u v : Word}
    (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters) {Q : ℕ} (hQn : Q < Cat.n0 ws)
    (W : List (ℕ × Bool)) :
    TgtCover Cat ws ((Cat.occSelAt ws (Cat.legTag ws) i j k u v).getD (.identity (Cat.emptyAddr ws, false))) W Q := by
  cases k with
  | none => exact tgtCover_default W Q
  | some k =>
    intro B hB hQ
    exact absurd hB (wrapOcc_noOcc hQ hQn i j k u v hu hv B)

variable (Cat K)

/-- **The occurrences at the target of the expansion of a node stand at the ports of its items.** -/
theorem Record.tgtCover_nodeTagged {r : Record} (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {q : ℕ} (hq : q < r.program.length) :
    ∀ c {src tgt : List Item}, r.exprLegs K c = some (src, tgt) →
      TgtCover Cat r.program (Record.nodeTagged Cat K r c) (Cat.ports r.program tgt) (Cat.flatAddr r.program q) := by
  have hQn : Cat.flatAddr r.program q < Cat.n0 r.program := Cat.flatAddr_lt r.program q hq
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro src tgt h
  have hc : c < r.exprs.length := Record.exprLegs_lt h
  have hT : Record.nodeTagged Cat K r c = (r.plusAt Cat (Cat.legTag r.program) K c).getD
      (.identity (Cat.emptyAddr r.program, false)) := rfl
  rw [hT, plusAt_eq _ _ _ _ _ hc]
  rw [exprLegs_eq K r c hc] at h
  have hmem : r.exprs[c] ∈ r.exprs := List.getElem_mem hc
  -- the earlier nodes
  have sub : ∀ a, ∀ x, (if a < c then r.exprLegs K a else none) = some x →
      ∀ X, (if a < c then r.plusAt Cat (Cat.legTag r.program) K a else none) = some X →
      TgtCover Cat r.program X (Cat.ports r.program x.2) (Cat.flatAddr r.program q) ∧
        (tgtL (Cat.plusProgram r.program) X 0).length = Cat.pLen r.program (Cat.ports r.program x.2) := by
    intro a x hx X hX
    by_cases ha : a < c
    · rw [if_pos ha] at hx hX
      have e : Record.nodeTagged Cat K r a = X := by
        show (r.plusAt Cat (Cat.legTag r.program) K a).getD _ = X; rw [hX]; rfl
      refine ⟨e ▸ ih a ha hx, ?_⟩
      have := (Record.nodeTagged_lengths hl hold hwt hcov (src := x.1) (tgt := x.2) hx 0).2
      rw [e] at this
      rw [length_tgtL]; exact this
    · rw [if_neg ha] at hx; cases hx
  have hlegs : ∀ a x, (if a < c then r.exprLegs K a else none) = some x → r.exprLegs K a = some x := by
    intro a x hx; split_ifs at hx; exact hx
  generalize r.exprs[c] = e at h hmem ⊢
  generalize hE : PlusCatalogue.nodePlus Cat r.program (Cat.legTag r.program) K (r.exprLegs K)
    (fun j => if j < c then r.plusAt Cat (Cat.legTag r.program) K j else none) c e = E
  cases E with
  | none => exact tgtCover_default _ _
  | some X =>
  show TgtCover Cat r.program X _ _
  cases e with
  | fixed t s g =>
    simp only [PlusCatalogue.nodePlus] at hE
    have := tgtCover_occSelAt (Cat := Cat) (ws := r.program) (i := c) (j := 0)
      (k := Cat.fixed t (legWord r.program s) (legWord r.program g)) (u := Cat.flatW (legWord r.program s))
      (v := Cat.flatW (legWord r.program g)) (flatW_letters_listed _) (flatW_letters_listed _) hQn (Cat.ports r.program tgt)
    rw [hE, Option.getD_some] at this; exact this
  | fixedMap t s g =>
    simp only [PlusCatalogue.nodePlus] at hE
    have := tgtCover_occSelAt (Cat := Cat) (ws := r.program) (i := c) (j := 0)
      (k := Cat.fixed t (legWord r.program s) (legWord r.program g)) (u := Cat.flatW (legWord r.program s))
      (v := Cat.flatW (legWord r.program g)) (flatW_letters_listed _) (flatW_letters_listed _) hQn (Cat.ports r.program tgt)
    rw [hE, Option.getD_some] at this; exact this
  | cup p =>
    simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hE
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    subst hE
    exact tgtCover_cup (Cat.flatAddr r.program p, false) _
  | ident p =>
    simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hE
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    subst hE
    exact tgtCover_identity (Cat.flatAddr r.program p, false) _
  | juxt a b =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨Xa, hXa, Xb, hXb, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    obtain ⟨ca, la⟩ := sub a x hx Xa hXa
    rw [ports_append]
    exact ca.tensor (sub b y hy Xb hXb).1 la
  | mtensor a b =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨Xa, hXa, Xb, hXb, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    obtain ⟨ca, la⟩ := sub a x hx Xa hXa
    rw [ports_append]
    exact ca.tensor (sub b y hy Xb hXb).1 la
  | placeCup p a n =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨Xa, hXa, la, hla, cc, hcc, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, cc', hcc', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    rw [hlegs a x hx, Option.some.injEq] at hla
    subst hla
    rw [hcc, Option.some.injEq] at hcc'
    subst hcc'
    rw [ports_append, ports_append, List.append_assoc]
    refine TgtCover.comp ((tgtCover_idPorts _ _).tensor ((tgtCover_cup _ _).tensor (tgtCover_idPorts _ _)
      (length_tgtL_cup _)) (length_tgtL_idPorts' Cat _ _ 0))
  | rotate a n =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨Xa, hXa, la, hla, cc, hcc, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h'⟩ := h
    split_ifs at h' with h0
    simp only [Option.map_eq_some_iff] at h'
    obtain ⟨cc', hcc', he⟩ := h'
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    rw [hlegs a x hx, Option.some.injEq] at hla
    subst hla
    rw [hcc, Option.some.injEq] at hcc'
    subst hcc'
    rw [ports_append]
    exact TgtCover.comp (TgtCover.comp ((tgtCover_capPorts _ _).tensor (tgtCover_idPorts _ _)
      (by rw [tgtL_capPorts_nil]; rfl)))
  | close a i p =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨Xa, hXa, la, hla, cc, hcc, d, hd, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, cc', hcc', d', hd', h'⟩ := h
    split_ifs at h' with h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    rw [hlegs a x hx, Option.some.injEq] at hla
    subst hla
    rw [hcc, Option.some.injEq] at hcc'
    subst hcc'
    rw [hd, Option.some.injEq] at hd'
    subst hd'
    rw [ports_append]
    exact TgtCover.comp ((tgtCover_idPorts _ _).tensor ((tgtCover_cap _ _).tensor (tgtCover_idPorts _ _) rfl)
      (length_tgtL_idPorts' Cat _ _ 0))
  | apply m a =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨Xa, hXa, Xm, hXm, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h'⟩ := h
    split_ifs at h' with h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact TgtCover.comp (sub m y hy Xm hXm).1
  | mcomp a b =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨Xa, hXa, Xb, hXb, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h'⟩ := h
    split_ifs at h' with h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact TgtCover.comp (sub b y hy Xb hXb).1
  | scalar s a =>
    simp only [PlusCatalogue.nodePlus] at hE
    simp only [ENode.legs] at h
    exact (sub a (src, tgt) h X hE).1
  | bend a n =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨Xa, hXa, la, hla, cc, hcc, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, cc', hcc', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    rw [hlegs a x hx, Option.some.injEq] at hla
    subst hla
    rw [hcc, Option.some.injEq] at hcc'
    subst hcc'
    rw [ports_append]
    refine TgtCover.comp (((tgtCover_idPorts _ _).congr (portAgree_dualItems hQn cc.1)).tensor
      (sub a x hx Xa hXa).1 ?_)
    rw [length_tgtL_idPorts', pLen_of_forall₂ (portAgree_dualItems hQn cc.1)]
  | transport p w inv =>
    have hcv := hcov _ hmem
    simp only [PlusCatalogue.NodeCovered] at hcv
    obtain ⟨-, hcv⟩ := hcv
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rcases hcv with ⟨M, nn, hwl, hbank, hV, hnn⟩ | ⟨N, nn, rfl, -, hwl, -, -, -, htgt, hnn⟩
    · simp only [PlusCatalogue.nodePlus, hwl, if_pos hbank] at hE
      cases inv with
      | true =>
        simp only [if_true, Option.some.injEq] at hE hV hnn
        subst hE
        have hN : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false) ∈ Cat.letters :=
          Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
        have hW : Cat.ports r.program (kitItems r.program p true (K.transport (r.program.word p) w true).tgt) =
            [(Cat.flatAddr r.program p, false)] ++
              ([(Cat.leafAddr r.program (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) M, false), false)]
                ++ []) := by
          rw [hV.2]
          simp [kitItems, PlusCatalogue.ports, PlusCatalogue.itemPorts, hnn]
        rw [hW]
        refine TgtCover.comp (TgtCover.comp ((tgtCover_identity _ _).tensor
          ((tgtCover_identity _ _).tensor (tgtCover_cap _ _) ?_) ?_))
        · rw [tgtL_identity, length_lts, pLen_single]
        · rw [tgtL_identity, length_lts, pLen_single]
      | false =>
        simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hE hV hnn
        subst hE
        have hN : (Cat.trW (Cat.flatW (r.program.word p)) M, false) ∈ Cat.letters :=
          Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
        have hW : Cat.ports r.program (kitItems r.program p false (K.transport (r.program.word p) w false).tgt) =
            [(Cat.leafAddr r.program (Cat.trW (Cat.flatW (r.program.word p)) M, false), false)] ++
              [(Cat.flatAddr r.program p, false)] := by
          rw [hV.2]
          simp [kitItems, PlusCatalogue.ports, PlusCatalogue.itemPorts, hnn]
        rw [hW]
        refine TgtCover.comp ((tgtCover_of_none ?_).tensor (tgtCover_identity _ _) ?_)
        · rintro B ⟨e, he, -, bp, hbp, -, -⟩
          simp only [leavesFrom, List.mem_singleton] at he
          subst he
          simp [leafPorts] at hbp
        · rw [pLen_single, plen_leafAddr hN]; rfl
    · simp only [PlusCatalogue.nodePlus, hwl] at hE
      split_ifs at hE with hcond
      simp only [Option.some.injEq] at hE
      subst hE
      have hM : (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) N, true) ∈ Cat.letters :=
        Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
      have hW : Cat.ports r.program (kitItems r.program p true (K.transport (r.program.word p) w true).tgt) =
          [] ++ ([(Cat.flatAddr r.program p, false)] ++
            [(Cat.leafAddr r.program (Cat.trW (WordNode.dualWord (Cat.flatW (r.program.word p))) N, true), false)]) := by
        rw [htgt]
        simp [kitItems, PlusCatalogue.ports, PlusCatalogue.itemPorts, hnn]
      rw [hW]
      exact TgtCover.comp (TgtCover.comp ((tgtCover_cap _ _).tensor
        ((tgtCover_identity _ _).tensor (tgtCover_identity _ _) (by rw [tgtL_identity, length_lts, pLen_single])) rfl))
  | detached t w =>
    simp only [ENode.legs, Option.map_eq_some_iff] at h
    obtain ⟨l, hl', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    simp only [PlusCatalogue.nodePlus] at hE
    split at hE
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
      obtain ⟨incl, -, one, -, tm, -, two, htwo, l', hl'', rfl⟩ := hE
      rw [hl', Option.some.injEq] at hl''
      subst hl''
      simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at htwo
      obtain ⟨k, -, rfl⟩ := htwo
      exact TgtCover.comp (TgtCover.comp (TgtCover.comp ((tgtCover_of_nil (W := []) (tgtL_wrapOcc_nil _ _ _ _)).tensor
        (tgtCover_idPorts _ _) (by rw [tgtL_wrapOcc_nil]; rfl))))
    · cases hE
  | rotMap tR tL j k =>
    simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hE
    obtain ⟨xR, -, xL, -, xJ, -, lR, -, lL, -, lJ, hlJ,
      cJ, hcJ, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := hE
    simp only [ENode.legs, Option.bind_eq_some_iff] at h
    obtain ⟨yR, -, yL, -, yJ, hyJ, cJ', hcJ', cR', -, cL', -, cLt', -, cRt', -, h'⟩ := h
    split_ifs at h' with h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    rw [hlegs j yJ hyJ, Option.some.injEq] at hlJ
    subst hlJ
    rw [hcJ, Option.some.injEq] at hcJ'
    subst hcJ'
    rw [ports_append cJ.2 cJ.1]
    show TgtCover Cat r.program _ ([] ++ (Cat.ports r.program cJ.2 ++ Cat.ports r.program cJ.1)) _
    exact TgtCover.comp (TgtCover.comp (TgtCover.comp ((tgtCover_capPorts _ _).tensor
      (tgtCover_idPorts (Cat.flatAddr r.program q) (Cat.ports r.program cJ.2 ++ Cat.ports r.program cJ.1))
      (by rw [tgtL_capPorts_nil]; rfl))))

/-- **An occurrence at the target of the expansion of a node stands at the ports of its items**: when its letters
stand at places `j p` of the target, those of consecutive letters next to each other, it is the occurrence there of
the node in one port of the items. -/
theorem Record.tgtBlock_of_target {r : Record} (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {q : ℕ} (hq : q < r.program.length) {c : ℕ}
    {src tgt : List Item} (h : r.exprLegs K c = some (src, tgt)) {B : OccBlock}
    (hB : OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) (Cat.flatAddr r.program q) B)
    (hQ : 0 < Cat.qLen r.program (Cat.flatAddr r.program q)) {j : ℕ → ℕ}
    (hadj : AdjPlaces (Cat.qLen r.program (Cat.flatAddr r.program q)) j)
    (hj : ∀ p < Cat.qLen r.program (Cat.flatAddr r.program q),
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0)[j p]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p)) :
    ∃ L w R kd, TgtBlockAt (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r c) (Cat.ports r.program tgt)
      (Cat.flatAddr r.program q) B L w R kd ∧
      ∀ p < Cat.qLen r.program (Cat.flatAddr r.program q),
        Cat.pLen r.program L + Cat.occPos r.program (Cat.flatAddr r.program q) kd p = j p :=
  Record.tgtCover_nodeTagged Cat K hl hold hwt hcov hq c h B hB hQ j hadj hj

end SymPlGH.Paper.Section14Record
