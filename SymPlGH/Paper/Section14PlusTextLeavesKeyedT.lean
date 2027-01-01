module

public import SymPlGH.Paper.Section14PlusDiscLeavesKeyed
public import SymPlGH.Paper.Section14PlusRotTextLeaves

/-!
# The expansion of a record is keyed by its keys (Lemma 14.36)

Node after node, the variables of the expansion `D⁺` of a record (`PlusCatalogue.plusFrom`) are keyed by the keys of
the expansion (`textKeysFrom`): a local tensor with its legs by `occKeys`, the tree of a detached tree by `treeKeys`
(its readouts with their absorbed crossings, its equality tensors of three legs), the maps of rotated forms by the
given keys where they are keyed (`RotTextLeavesOK`), and the other nodes by the keys of their arguments.

* `keyed_readoutMap`, `keyed_treeMap`, `keyed_forestMap`: the trees of the detached trees;
* `nodePlus_keyed`: the step at a node;
* `keyedRel_plusFrom`, `textLeavesKeyed`: **the expansion is keyed by its keys** (`TextLeavesKeyed`);
* `textLeavesKeyed_rot`: with the maps of rotated forms keyed by `rotTextKeys`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

/-! ## The trees of the detached trees -/

/-- **A listed readout with its absorbed crossings is keyed by the keys of its readout.** -/
theorem keyed_readoutMap {i : ℕ} {s : Bool} {k j : ℕ}
    (hw : Record.legWords Cat K r i j = some ([Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k))) :
    ∀ (d p : ℕ) (x : CExpr P.R.signature), Cat.readoutMap r.program leg i s k d p j = some x →
      List.Forall₂ (KeyLeaf Cat K r leg) (occKeys leg i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
        (plusVarLeaves x)
  | 0, p, x, h => by
      rw [PlusCatalogue.readoutMap] at h
      exact keyed_occAt hw h
  | d + 1, p, x, h => by
      rw [PlusCatalogue.readoutMap] at h
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, inner, hin, rfl⟩ := h
      simp only [plusVarLeaves, leaves_crossRight, List.nil_append, List.append_nil]
      exact keyed_readoutMap hw d _ inner hin

variable (Lw : List (ℕ × Word × Word))

mutual
/-- **The tree of a subtree is keyed by its keys**, and its counter is that of its keys, when the local tensors of the
subtree have the words of `Record.legWords`. -/
theorem keyed_treeMap {i : ℕ} {s : Bool} (hLw : ∀ e ∈ Lw, Record.legWords Cat K r i e.1 = some e.2) :
    ∀ (t : RTree) (j : ℕ) (x : CExpr P.R.signature) (j' : ℕ),
      Cat.treeMap r.program leg i s t j = some (x, j') → (RTree.localWords Cat s t j).1 ⊆ Lw →
      List.Forall₂ (KeyLeaf Cat K r leg) (treeKeys Cat leg i s t j).1 (plusVarLeaves x) ∧
        j' = (treeKeys Cat leg i s t j).2
  | .equality cs, j, x, j', h, hL => by
      rw [PlusCatalogue.treeMap] at h
      rw [RTree.localWords] at hL
      rw [treeKeys]
      exact keyed_forestMap hLw cs j x j' h hL
  | .crossing _ p inv c, j, x, j', h, hL => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [RTree.localWords] at hL
      rw [treeKeys]
      simp only [plusVarLeaves, leaves_crossRight, List.nil_append, List.append_nil]
      exact keyed_treeMap hLw c j cj.1 cj.2 hcj hL
  | .readout _ k p d, j, x, j', h, hL => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he0, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [RTree.localWords] at hL
      rw [treeKeys]
      exact ⟨keyed_readoutMap (hLw _ (hL List.mem_cons_self)) d p e he0, rfl⟩
  | .corner _, j, x, j', h, _ => by
      rw [PlusCatalogue.treeMap] at h
      exact absurd h (by simp)

/-- **The tree of the further subtrees at an equality tensor is keyed by its keys.** -/
theorem keyed_forestMap {i : ℕ} {s : Bool} (hLw : ∀ e ∈ Lw, Record.legWords Cat K r i e.1 = some e.2) :
    ∀ (cs : RForest) (j : ℕ) (x : CExpr P.R.signature) (j' : ℕ),
      Cat.forestMap r.program leg i s cs j = some (x, j') → (RForest.localWords Cat s cs j).1 ⊆ Lw →
      List.Forall₂ (KeyLeaf Cat K r leg) (forestKeys Cat leg i s cs j).1 (plusVarLeaves x) ∧
        j' = (forestKeys Cat leg i s cs j).2
  | .nil, j, x, j', h, _ => by
      rw [PlusCatalogue.forestMap] at h
      exact absurd h (by simp)
  | .cons t .nil, j, x, j', h, hL => by
      rw [PlusCatalogue.forestMap] at h
      rw [RForest.localWords] at hL
      rw [forestKeys]
      exact keyed_treeMap hLw t j x j' h hL
  | .cons t (.cons t' rest), j, x, j', h, hL => by
      rw [PlusCatalogue.forestMap] at h <;> try (intro hh; cases hh)
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [RForest.localWords] at hL <;> try (intro hh; cases hh)
      have hdupw := hLw _ (hL List.mem_cons_self)
      have h1 : (RTree.localWords Cat s t (j + 1)).1 ⊆ Lw := fun e he =>
        hL (List.mem_cons_of_mem _ (List.mem_append_left _ he))
      obtain ⟨ht1, ht2⟩ := keyed_treeMap hLw t (j + 1) tj.1 tj.2 htj h1
      have hsnd : tj.2 = (RTree.localWords Cat s t (j + 1)).2 := ht2.trans (treeKeys_snd Cat leg i s t (j + 1))
      have h2 : (RForest.localWords Cat s (.cons t' rest) tj.2).1 ⊆ Lw := fun e he =>
        hL (List.mem_cons_of_mem _ (List.mem_append_right _ (by rw [← hsnd]; exact he)))
      obtain ⟨hr1, hr2⟩ := keyed_forestMap hLw (.cons t' rest) tj.2 rj.1 rj.2 hrj h2
      rw [forestKeys] <;> try (intro hh; cases hh)
      rw [← ht2]
      refine ⟨?_, hr2⟩
      have hx := keyed_occAt hdupw hdup
      simp only [plusVarLeaves]
      rw [List.append_assoc]
      exact List.rel_append hx (List.rel_append hr1 ht1)
end

/-! ## The nodes -/

set_option maxHeartbeats 4000000 in
/-- **The expansion of a node is keyed by its keys** when those of the earlier nodes are, the maps of rotated forms
keyed by `rotT` where they are keyed (`RotTextLeavesOK`). -/
theorem nodePlus_keyed (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (hrot : RotTextLeavesOK Cat K r leg rotT) (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hwl : ∀ c : ℕ, Cat.bank c → ∃ a', (c, false) ∈ Cat.wl a')
    (env : ℕ → Option (CExpr P.R.signature)) (envK : ℕ → List PlusVarKey)
    (henv : ∀ j x, env j = some x → List.Forall₂ (KeyLeaf Cat K r leg) (envK j) (plusVarLeaves x)) {i : ℕ}
    {e : ENode} (he : r.exprs.getD i (.cup 0) = e) :
    ∀ {x : CExpr P.R.signature}, Cat.nodePlus r.program leg K (r.exprLegs K) env i e = some x →
      List.Forall₂ (KeyLeaf Cat K r leg) (nodeTextKeys Cat r.program leg K rotT envK i e) (plusVarLeaves x) := by
  intro x h
  cases e with
  | fixed t s g =>
      have h' : Cat.occAt r.program leg i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
          (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some x := h
      obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp h'
      exact keyed_occAt (legWords_fixed Cat K r (Or.inl he) hk) h'
  | fixedMap t s g =>
      have h' : Cat.occAt r.program leg i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
          (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some x := h
      obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp h'
      exact keyed_occAt (legWords_fixed Cat K r (Or.inr he) hk) h'
  | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h; exact .nil
  | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at h
      subst h; exact .nil
  | rotMap tR tL j k =>
      exact (keyed_iff_forall₂ Cat K r leg _ _).mp (hrot env envK
        (fun j x hx => (keyed_iff_forall₂ Cat K r leg _ _).mpr (henv j x hx)) i tR tL j k x he h)
  | juxt a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact List.rel_append (henv a x₁ h₁) (henv b y h₂)
  | mtensor a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact List.rel_append (henv a x₁ h₁) (henv b y h₂)
  | placeCup p a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarLeaves, leaves_idPorts, List.append_nil, List.nil_append]
      exact henv a x₁ h₁
  | rotate a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarLeaves, leaves_idPorts, leaves_cupPorts, leaves_capPorts, List.append_nil,
        List.nil_append]
      exact henv a x₁ h₁
  | close a n p =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, d, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarLeaves, leaves_idPorts, List.append_nil, List.nil_append]
      exact henv a x₁ h₁
  | apply m a =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact List.rel_append (henv a x₁ h₁) (henv m y h₂)
  | mcomp a b =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, y, h₂, rfl⟩ := h
      exact List.rel_append (henv a x₁ h₁) (henv b y h₂)
  | scalar c a =>
      simp only [PlusCatalogue.nodePlus] at h
      exact henv a x h
  | bend a n =>
      simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x₁, h₁, la, -, c, -, rfl⟩ := h
      simp only [nodeTextKeys, plusVarLeaves, leaves_idPorts, leaves_cupPorts, List.append_nil, List.nil_append]
      exact henv a x₁ h₁
  | transport p w inv =>
      simp only [PlusCatalogue.nodePlus] at h
      simp only [nodeTextKeys]
      split at h
      · split_ifs at h with hb hinv
        · simp only [Option.some.injEq] at h
          subst h
          exact .cons ⟨_, rfl, hwl _ (hbank _ _ hb)⟩ .nil
        · simp only [Option.some.injEq] at h
          subst h
          exact .cons ⟨_, rfl, hwl _ (hbank _ _ hb)⟩ .nil
      · split_ifs at h with hc
        obtain ⟨-, -, hb, heq⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        exact .cons ⟨_, rfl, by rw [← heq]; exact hwl _ (hbank _ _ hb)⟩ .nil
      · exact absurd h (by simp)
  | detached t w =>
      simp only [PlusCatalogue.nodePlus] at h
      simp only [nodeTextKeys]
      split at h
      · rename_i m hm
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, -, rfl⟩ := h
        obtain ⟨hle, -, -⟩ := localWords_spec (Cat := Cat) (Cat.side m) t 2
        have hw0 : Record.legWords Cat K r i 0 =
            some (Cat.wl m, [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) := by
          unfold Record.legWords; rw [he]; simp only [hm]; rfl
        have hw1 : Record.legWords Cat K r i 1 = some ([], [Cat.colourLetter (Cat.side m) false]) := by
          unfold Record.legWords; rw [he]; simp only [hm]; rfl
        set e := (RTree.localWords Cat (Cat.side m) t 2).2 with hee
        have hw2 : Record.legWords Cat K r i e =
            some ([Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false], []) := by
          unfold Record.legWords
          rw [he]
          simp only [hm]
          have h0 : e ≠ 0 := by omega
          have h1 : e ≠ 1 := by omega
          simp only [h0, h1, ite_false, ← hee, ite_true]
        obtain ⟨ht1, ht2⟩ := keyed_treeMap (RTree.localWords Cat (Cat.side m) t 2).1
          (fun x hx => legWords_of_mem_localWords Cat K r he hm hx) t 2 tm.1 tm.2 htm (fun _ h => h)
        have hsnd : tm.2 = e := ht2.trans (treeKeys_snd Cat leg i (Cat.side m) t 2)
        rw [hsnd] at htwo
        simp only [hm, detTopKeys]
        rw [← ht2, hsnd]
        simp only [plusVarLeaves, PlusCatalogue.crossLeft, leaves_crossLeftRev, leaves_idPorts, List.nil_append,
          List.append_nil, List.append_assoc]
        exact List.rel_append (keyed_occAt hw0 hincl) (List.rel_append (keyed_occAt hw1 hone)
          (List.rel_append ht1 (keyed_occAt hw2 htwo)))
      · exact absurd h (by simp)

/-! ## Along the expressions -/

/-- Two lists of expansions and of keys, keyed. -/
def KeyedRel (l : List (Option (CExpr P.R.signature))) (lK : List (List PlusVarKey)) : Prop :=
  l.length = lK.length ∧
    ∀ j x, l.getD j none = some x → List.Forall₂ (KeyLeaf Cat K r leg) (lK.getD j []) (plusVarLeaves x)

theorem keyedRel_append {l : List (Option (CExpr P.R.signature))} {lK : List (List PlusVarKey)}
    (h : KeyedRel (Cat := Cat) (K := K) (r := r) (leg := leg) l lK) {o : Option (CExpr P.R.signature)}
    {ks : List PlusVarKey} (ho : ∀ x, o = some x → List.Forall₂ (KeyLeaf Cat K r leg) ks (plusVarLeaves x)) :
    KeyedRel (Cat := Cat) (K := K) (r := r) (leg := leg) (l ++ [o]) (lK ++ [ks]) := by
  refine ⟨by simp [h.1], fun j x hx => ?_⟩
  rcases Nat.lt_trichotomy j l.length with hj | rfl | hj
  · rw [List.getD_append _ _ _ _ hj] at hx
    rw [List.getD_append _ _ _ _ (h.1 ▸ hj)]
    exact h.2 j x hx
  · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self] at hx
    rw [List.getD_append_right _ _ _ _ (h.1 ▸ le_refl _), h.1, Nat.sub_self]
    exact ho x hx
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hx
    exact absurd hx (by simp)

/-- **The expansions of the nodes written along the expressions are keyed by their keys.** -/
theorem keyedRel_plusFrom (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (hrot : RotTextLeavesOK Cat K r leg rotT) (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hwl : ∀ c : ℕ, Cat.bank c → ∃ a', (c, false) ∈ Cat.wl a') :
    ∀ (es : List ENode) (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (accK : List (List PlusVarKey)),
      r.exprs.drop i = es → KeyedRel (Cat := Cat) (K := K) (r := r) (leg := leg) acc accK →
        KeyedRel (Cat := Cat) (K := K) (r := r) (leg := leg) (Cat.plusFrom r.program leg K (r.exprLegs K) i acc es)
          (textKeysFrom Cat r.program leg K rotT i accK es)
  | [], _, _, _, _, h => h
  | e :: rest, i, acc, accK, hd, h => by
      have he : r.exprs.getD i (.cup 0) = e := by
        have := congrArg (fun l => l[0]?) hd
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        rw [List.getD_eq_getElem?_getD, this]; rfl
      rw [PlusCatalogue.plusFrom, textKeysFrom]
      refine keyedRel_plusFrom rotT hrot hbank hwl rest (i + 1) _ _ ?_ (keyedRel_append h fun x hx => ?_)
      · rw [← List.drop_drop, hd]; rfl
      · exact nodePlus_keyed rotT hrot hbank hwl _ _ h.2 he hx

variable (Cat K r)

/-- **The expansion of a record is keyed by its keys** (`TextLeavesKeyed`), when the transports keep bank currents in
the bank and every bank current read forwards is a letter of a wire. -/
theorem textLeavesKeyed (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hwl : ∀ c : ℕ, Cat.bank c → ∃ a', (c, false) ∈ Cat.wl a') :
    TextLeavesKeyed Cat K r rotT := by
  intro hrot x hx
  exact (keyed_iff_forall₂ Cat K r _ _ _).mpr ((keyedRel_plusFrom rotT hrot hbank hwl r.exprs 0 [] [] rfl
    ⟨rfl, fun j x hx => by simp at hx⟩).2 r.rootNode x hx)

/-- **The expansion of a record is keyed by its keys with the maps of rotated forms keyed by `rotTextKeys`**, when the
transports keep bank currents in the bank and every bank current read forwards is a letter of a wire. -/
theorem textLeavesKeyed_rot (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hwl : ∀ c : ℕ, Cat.bank c → ∃ a', (c, false) ∈ Cat.wl a') (x : CExpr P.R.signature)
    (hx : (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some x) :
    Keyed Cat K r (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) x
      (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r) :=
  textLeavesKeyed Cat K r _ hbank hwl (rotTextKeys_ok Cat K r _ hbank hwl) x hx

end SymPlGH.Paper.Section14Record
