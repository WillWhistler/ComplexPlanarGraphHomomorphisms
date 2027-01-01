module

public import SymPlGH.Paper.Section14PlusDiscLeavesParts

/-!
# The term of the disc of the root is keyed by its keys (Lemma 14.36, with Lemma 14.43)

Node after node along the expressions of a record (`partsFrom`, `discKeysFrom`), the parts of every node in the family
of discs are keyed by their keys (`PartsKeyed`): the term of the disc, of the discs and legs of the construction (C1),
and of the local tensor in the port. A fixed node is its local tensor with its legs; a detached tree is its last local
tensor and the disc of its tree (`keyed_detachedDisc`); a map of a rotated form is keyed where the maps of rotated
forms are (`RotDiscLeavesOK`); every other node rearranges the parts of earlier nodes with identities, cups of the
kinds, wraps and pairings, which have no variables. So the term of the disc of the node `root` is keyed by its keys
(`discLeavesKeyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊𝐝" => plusKinds Cat r.program
/-- The variable leaves of a composite of parts of the record. -/
local notation "𝐏𝐓" => plusTermLeaves Cat r.program
local notation "𝐊𝐋" => KeyLeaf Cat K r leg

/-! ## The counters of the local tensors of a tree -/

mutual
theorem treeKeys_snd (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ),
    (treeKeys Cat leg i s t j).2 = (RTree.localWords Cat s t j).2
  | .equality cs, j => by rw [treeKeys, RTree.localWords]; exact forestKeys_snd i s cs j
  | .crossing _ _ _ c, j => by rw [treeKeys, RTree.localWords]; exact treeKeys_snd i s c j
  | .readout _ k _ d, j => by rw [treeKeys, RTree.localWords]
  | .corner _, j => by rw [treeKeys, RTree.localWords]

theorem forestKeys_snd (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    (forestKeys Cat leg i s cs j).2 = (RForest.localWords Cat s cs j).2
  | .nil, j => by rw [forestKeys, RForest.localWords]
  | .cons t .nil, j => by rw [forestKeys, RForest.localWords]; exact treeKeys_snd i s t j
  | .cons t (.cons t' rest), j => by
      rw [forestKeys, RForest.localWords] <;> try (intro hh; cases hh)
      simp only
      rw [treeKeys_snd i s t (j + 1)]
      exact forestKeys_snd i s (.cons t' rest) _
end

/-! ## The discs of the detached trees -/

section Detached

variable {Cat K r leg}

/-- **A listed readout with its absorbed crossings is keyed by the keys of its readout.** -/
theorem keyed_detRead {i : ℕ} {s : Bool} {k j : ℕ}
    (hw : Record.legWords Cat K r i j = some ([Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k))) :
    ∀ (d p : ℕ) (G : List ℕ) (D : Disc Letter (Section14Composite.Piece P)),
      detRead Cat r.program leg i s k d p j G = some D →
      List.Forall₂ 𝐊𝐋 (occKeys leg i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
        (𝐏𝐓 (Disc.term 𝐊𝐝 D))
  | 0, p, G, D, h => by
      simp only [detRead, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      have h' := keyed_occAt hw (show Cat.occAt r.program leg i j _ _ _ = some e from he)
      simpa [readDisc0, readCapPiece, Section14Composite.readPiece, Disc.term, Body.term, termLeaves_comp,
        termLeaves_tensor, termLeaves_ident,
        plusVarLeaves,
        plusVarLeaves_eq_nil (plusVarCount_crossLeft Cat r.program s false _)] using h'
  | d + 1, p, G, D, h => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xz, -, D', hD', rfl⟩ := h
      rw [termLeaves_crossWraps]
      exact keyed_detRead hw d _ _ D' hD'

variable (Lw : List (ℕ × Word × Word))

mutual
/-- **The disc of a subtree is keyed by its keys**, and its counter is that of its keys, when the local tensors of the
subtree have the words of `Record.legWords`. -/
theorem keyed_detTree {i : ℕ} {s : Bool} (hLw : ∀ e ∈ Lw, Record.legWords Cat K r i e.1 = some e.2) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Section14Composite.Piece P)) (j' : ℕ),
      detTree Cat r.program leg i s t j G = some (D, j') → (RTree.localWords Cat s t j).1 ⊆ Lw →
      List.Forall₂ 𝐊𝐋 (treeKeys Cat leg i s t j).1 (𝐏𝐓 (Disc.term 𝐊𝐝 D)) ∧ j' = (treeKeys Cat leg i s t j).2
  | .equality cs, j, G, D, j', h, hL => by
      rw [detTree] at h
      rw [RTree.localWords] at hL
      rw [treeKeys]
      exact keyed_detForest hLw cs j G D j' h hL
  | .crossing _ p inv c, j, G, D, j', h, hL => by
      rw [detTree, Option.map_eq_some_iff] at h
      obtain ⟨dc, hdc, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [RTree.localWords] at hL
      rw [treeKeys, termLeaves_crossWraps]
      exact keyed_detTree hLw c j _ dc.1 dc.2 hdc hL
  | .readout _ k p d, j, G, D, j', h, hL => by
      rw [detTree, Option.map_eq_some_iff] at h
      obtain ⟨D₀, hD₀, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [RTree.localWords] at hL
      rw [treeKeys]
      exact ⟨keyed_detRead (hLw _ (hL List.mem_cons_self)) d p G D₀ hD₀, rfl⟩
  | .corner _, j, G, D, j', h, _ => by
      rw [detTree] at h
      exact absurd h (by simp)

/-- **The disc of the further subtrees at an equality tensor is keyed by its keys.** -/
theorem keyed_detForest {i : ℕ} {s : Bool} (hLw : ∀ e ∈ Lw, Record.legWords Cat K r i e.1 = some e.2) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Section14Composite.Piece P)) (j' : ℕ),
      detForest Cat r.program leg i s cs j G = some (D, j') → (RForest.localWords Cat s cs j).1 ⊆ Lw →
      List.Forall₂ 𝐊𝐋 (forestKeys Cat leg i s cs j).1 (𝐏𝐓 (Disc.term 𝐊𝐝 D)) ∧
        j' = (forestKeys Cat leg i s cs j).2
  | .nil, j, G, D, j', h, _ => by
      rw [detForest] at h
      exact absurd h (by simp)
  | .cons t .nil, j, G, D, j', h, hL => by
      rw [detForest] at h
      rw [RForest.localWords] at hL
      rw [forestKeys]
      exact keyed_detTree hLw t j G D j' h hL
  | .cons t (.cons t' rest), j, G, D, j', h, hL => by
      rw [detForest] at h <;> try (intro hh; cases hh)
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [RForest.localWords] at hL <;> try (intro hh; cases hh)
      have hdupw := hLw _ (hL List.mem_cons_self)
      have h1 : (RTree.localWords Cat s t (j + 1)).1 ⊆ Lw := fun e he =>
        hL (List.mem_cons_of_mem _ (List.mem_append_left _ he))
      obtain ⟨ht1, ht2⟩ := keyed_detTree hLw t (j + 1) _ tj.1 tj.2 htj h1
      have hsnd : tj.2 = (RTree.localWords Cat s t (j + 1)).2 := ht2.trans (treeKeys_snd Cat leg i s t (j + 1))
      have h2 : (RForest.localWords Cat s (.cons t' rest) tj.2).1 ⊆ Lw := fun e he =>
        hL (List.mem_cons_of_mem _ (List.mem_append_right _ (by rw [← hsnd]; exact he)))
      obtain ⟨hr1, hr2⟩ := keyed_detForest hLw (.cons t' rest) tj.2 G rj.1 rj.2 hrj h2
      rw [forestKeys] <;> try (intro hh; cases hh)
      rw [← ht2]
      refine ⟨?_, hr2⟩
      have hx := keyed_occAt hdupw hdup
      have hterm : 𝐏𝐓 (Disc.term 𝐊𝐝 (eqDisc Cat r.program s dup rj.1 tj.1)) =
          plusVarLeaves dup ++ (𝐏𝐓 (Disc.term 𝐊𝐝 rj.1) ++ 𝐏𝐓 (Disc.term 𝐊𝐝 tj.1)) := by
        simp [eqDisc, dupCupPiece, Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident,
          plusVarLeaves]
      rw [hterm, List.append_assoc]
      exact List.rel_append hx (List.rel_append hr1 ht1)
end

/-- **The disc of a detached tree is keyed by its keys**: its last local tensor (the inclusion, the equality tensors
of one and two legs), then its tree. -/
theorem keyed_detachedDisc {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hm : (K.detached t r.program w).src = [m]) {G : List ℕ}
    {Δ : Disc Letter (Section14Composite.Piece P)} (h : detachedDisc Cat r.program leg i m t G = some Δ) :
    List.Forall₂ 𝐊𝐋 ((detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).1 ++
        (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.1 ++
        (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.2 ++
        (treeKeys Cat leg i (Cat.side m) t 2).1) (𝐏𝐓 (Disc.term 𝐊𝐝 Δ)) := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨incl, hincl, one, hone, dt, hdt, two, htwo, rfl⟩ := h
  obtain ⟨hle, hb, -⟩ := localWords_spec (Cat := Cat) (Cat.side m) t 2
  have hw0 : Record.legWords Cat K r i 0 =
      some (Cat.wl m, [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) := by
    unfold Record.legWords; rw [hi]; simp only [hm]; rfl
  have hw1 : Record.legWords Cat K r i 1 = some ([], [Cat.colourLetter (Cat.side m) false]) := by
    unfold Record.legWords; rw [hi]; simp only [hm]; rfl
  set e := (RTree.localWords Cat (Cat.side m) t 2).2 with he
  have hw2 : Record.legWords Cat K r i e =
      some ([Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false], []) := by
    unfold Record.legWords
    rw [hi]
    simp only [hm]
    have h0 : e ≠ 0 := by omega
    have h1 : e ≠ 1 := by omega
    simp only [h0, h1, ite_false, ← he, ite_true]
  obtain ⟨ht1, ht2⟩ := keyed_detTree (RTree.localWords Cat (Cat.side m) t 2).1
    (fun x hx => legWords_of_mem_localWords Cat K r hi hm hx) t 2 G dt.1 dt.2 hdt (fun _ h => h)
  have hsnd : dt.2 = e := ht2.trans (treeKeys_snd Cat leg i (Cat.side m) t 2)
  rw [hsnd] at htwo
  rw [← ht2, hsnd]
  have hterm : 𝐏𝐓 (Disc.term 𝐊𝐝 (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl
      one two))) (.disc dt.1 .nil))) = plusVarLeaves incl ++ plusVarLeaves one ++ plusVarLeaves two ++
        𝐏𝐓 (Disc.term 𝐊𝐝 dt.1) := by
    simp [topPiece, Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, plusVarLeaves]
  rw [hterm]
  exact List.rel_append (List.rel_append (List.rel_append (keyed_occAt hw0 hincl) (keyed_occAt hw1 hone))
    (keyed_occAt hw2 htwo)) ht1

end Detached

/-! ## The parts of the nodes -/

/-- **The parts of a node keyed by their keys**: the term of its disc, of the discs and legs of its construction (C1),
and of the local tensor in its port. -/
abbrev PartsKeyed (np : NodeParts P) (kp : KeyParts) : Prop :=
  (∀ Δ, np.disc = some Δ → List.Forall₂ 𝐊𝐋 kp.disc (𝐏𝐓 (Disc.term 𝐊𝐝 Δ))) ∧
    (∀ b, np.body = some b → List.Forall₂ 𝐊𝐋 kp.body (𝐏𝐓 (Body.term 𝐊𝐝 b))) ∧
    ∀ t, np.port = some t → List.Forall₂ 𝐊𝐋 kp.port (𝐏𝐓 t)

section Nodes

variable {Cat K r leg}

theorem partsKeyed_none (kp : KeyParts) : PartsKeyed Cat K r leg ⟨none, none, none⟩ kp :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem partsKeyed_discParts {Δ : Disc Letter (Section14Composite.Piece P)} {ks : List PlusVarKey}
    (h : List.Forall₂ 𝐊𝐋 ks (𝐏𝐓 (Disc.term 𝐊𝐝 Δ))) :
    PartsKeyed Cat K r leg (discParts Δ) (KeyParts.ofDisc ks) := by
  refine ⟨fun Δ' h' => ?_, fun b h' => ?_, fun t h' => by cases h'⟩
  · cases h'; exact h
  · cases h'
    simpa [KeyParts.ofDisc, Body.term, termLeaves_tensor, termLeaves_ident] using h

theorem partsKeyed_compParts {na nm : NodeParts P} {ka km : KeyParts} (ha : PartsKeyed Cat K r leg na ka)
    (hm : PartsKeyed Cat K r leg nm km) :
    PartsKeyed Cat K r leg (compParts Cat r.program na nm) (KeyParts.comp ka km) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs
    · refine partsKeyed_discParts ?_
      simp only [Disc.term, termLeaves_comp]
      exact List.rel_append (ha.2.2 l hl) (hm.2.1 b hb)
    · exact partsKeyed_none _
  · exact partsKeyed_none _

set_option maxHeartbeats 4000000 in
/-- **The parts of a node are keyed by its keys** when those of the earlier nodes are, the nodes not yet written have
no parts, and the parts read for the choice of a regrouping are those of the earlier nodes. -/
theorem partsKeyed_node (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (G : List ℕ) (env : ℕ → NodeParts P) (envK : ℕ → KeyParts)
    (penv : ℕ → NodeParts P) (henv : ∀ j, PartsKeyed Cat K r leg (env j) (envK j)) {i : ℕ}
    (hpenv : ∀ j < i, penv j = env j) (hnone : ∀ j, i ≤ j → env j = ⟨none, none, none⟩) {e : ENode}
    (he : r.exprs[i]? = some e)
    (hrm : ∀ tR tL j k, e = .rotMap tR tL j k →
      PartsKeyed Cat K r leg (nodeParts Cat r.program leg K (r.exprLegs K) G env i (.rotMap tR tL j k))
        (nodeDiscKeys Cat r.program leg K (r.exprLegs K) rotD penv envK i (.rotMap tR tL j k))) :
    PartsKeyed Cat K r leg (nodeParts Cat r.program leg K (r.exprLegs K) G env i e)
      (nodeDiscKeys Cat r.program leg K (r.exprLegs K) rotD penv envK i e) := by
  have hget : r.exprs.getD i (.cup 0) = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
  cases e with
  | fixed t s g =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i x hx
        have hx' : Cat.occAt r.program leg i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
            (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some x := hx
        obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp hx'
        have hw := legWords_fixed Cat K r (Or.inl hget) hk
        have hkx := keyed_occAt hw hx'
        refine ⟨fun Δ h => ?_, fun b h => ?_, fun t' h => ?_⟩ <;> cases h <;>
          simpa [localParts, localPiece, Disc.term, Body.term, termLeaves_comp, termLeaves_tensor,
            termLeaves_ident] using hkx
      · exact partsKeyed_none _
  | fixedMap t s g =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i x hx
        have hx' : Cat.occAt r.program leg i 0 (Cat.fixed t (legWord r.program s) (legWord r.program g))
            (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g)) = some x := hx
        obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp hx'
        have hw := legWords_fixed Cat K r (Or.inr hget) hk
        have hkx := keyed_occAt hw hx'
        refine ⟨fun Δ h => ?_, fun b h => ?_, fun t' h => ?_⟩ <;> cases h <;>
          simpa [localParts, localPiece, Disc.term, Body.term, termLeaves_comp, termLeaves_tensor,
            termLeaves_ident] using hkx
      · exact partsKeyed_none _
  | cup p =>
      simp only [nodeParts, nodeDiscKeys]
      refine ⟨fun Δ h => ?_, fun b h => ?_, fun t' h => ?_⟩ <;> cases h <;>
        simp [Disc.term, Body.term, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
  | ident p =>
      simp only [nodeParts, nodeDiscKeys]
      refine ⟨(fun Δ h => by cases h), fun b h => ?_, fun t' h => ?_⟩ <;> cases h <;>
        simp [Body.term, termLeaves_tensor, termLeaves_ident]
  | juxt a b =>
      simp only [nodeParts, nodeDiscKeys]
      refine ⟨fun Δ h => ?_, fun bb h => ?_, (fun t' h => by cases h)⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        simp only [Disc.term, Body.term, termLeaves_tensor, termLeaves_ident, List.append_nil]
        exact List.rel_append ((henv a).1 da hda) ((henv b).1 db hdb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := h
        rw [termLeaves_bodyAppend]
        exact List.rel_append ((henv a).2.1 ba hba) ((henv b).2.1 bb' hbb)
  | mtensor a b =>
      simp only [nodeParts, nodeDiscKeys]
      refine ⟨fun Δ h => ?_, fun bb h => ?_, fun t' h => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, rfl⟩ := h
        simp only [Disc.term, Body.term, termLeaves_tensor, termLeaves_ident, List.append_nil]
        exact List.rel_append ((henv a).1 da hda) ((henv b).1 db hdb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := h
        rw [termLeaves_bodyAppend]
        exact List.rel_append ((henv a).2.1 ba hba) ((henv b).2.1 bb' hbb)
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨pa, hpa, pb, hpb, rfl⟩ := h
        exact List.rel_append ((henv a).2.2 pa hpa) ((henv b).2.2 pb hpb)
  | placeCup p a n =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · refine ⟨fun Δ h => ?_, fun bb h => ?_, fun t' h => ?_⟩
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨da, hda, rfl⟩ := h
          rw [termLeaves_insertCups]
          exact (henv a).1 da hda
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨da, hda, rfl⟩ := h
          simp only [Body.term, termLeaves_tensor, termLeaves_ident, List.append_nil]
          rw [termLeaves_insertCups]
          exact (henv a).1 da hda
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨t₀, ht₀, h⟩ := h
          cases t₀ with
          | ident w =>
              simp only [portCup, Option.some.injEq] at h
              subst h
              have h0 := (henv a).2.2 _ ht₀
              rw [termLeaves_ident] at h0
              rw [List.forall₂_nil_right_iff.mp h0]
              simp [termLeaves_tensor, termLeaves_ident, termLeaves_cup]
          | _ => simp [portCup] at h
      · exact partsKeyed_none _
  | rotate a k =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i da c hda _
        refine partsKeyed_discParts ?_
        have hcap : plusVarLeaves (Cat.capPorts r.program
            (Section14Composite.leafPorts Cat r.program (discLetters Cat r.program c.1))) = [] :=
          plusVarLeaves_eq_nil (plusVarCount_capPorts Cat r.program _)
        simp only [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_atom, hcap,
          List.append_nil, List.nil_append]
        rw [termLeaves_wrapItems]
        exact (henv a).1 da hda
      · exact partsKeyed_none _
  | close a n p =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i da cd hda _
        refine partsKeyed_discParts ?_
        simp only [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_atom, plusVarLeaves,
          List.append_nil, List.nil_append]
        exact (henv a).1 da hda
      · exact partsKeyed_none _
  | apply m a =>
      simp only [nodeParts, nodeDiscKeys]
      exact partsKeyed_compParts (henv a) (henv m)
  | mcomp a b =>
      simp only [nodeParts, nodeDiscKeys]
      by_cases hab : a < i ∧ b < i
      · rw [hpenv a hab.1, hpenv b hab.2]
        unfold regroupParts
        split
        · rename_i Δ t T hΔ ht hT
          simp only [hΔ, ht, hT]
          split_ifs
          · exact partsKeyed_discParts ((henv a).1 Δ hΔ)
          · exact partsKeyed_compParts (henv a) (henv b)
        · rename_i hno
          split
          · rename_i Δ t T hΔ ht hT
            exfalso; exact hno Δ t T hΔ ht hT
          · exact partsKeyed_compParts (henv a) (henv b)
      · have hnp : regroupParts Cat r.program (env a) (env b) ((r.exprLegs K b).map Prod.snd) = ⟨none, none, none⟩ := by
          rcases not_and_or.mp hab with ha | hb
          · rw [hnone a (Nat.le_of_not_lt ha)]
            rfl
          · rw [hnone b (Nat.le_of_not_lt hb)]
            unfold regroupParts compParts
            split <;> simp_all
        rw [hnp]
        exact partsKeyed_none _
  | scalar c a =>
      simp only [nodeParts, nodeDiscKeys]
      exact henv a
  | bend a n =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i da c hda _
        refine partsKeyed_discParts ?_
        simp only [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup,
          List.append_nil, List.nil_append]
        exact (henv a).1 da hda
      · exact partsKeyed_none _
  | transport p w inv =>
      simp only [nodeParts]
      exact partsKeyed_none _
  | detached t w =>
      simp only [nodeParts, nodeDiscKeys]
      split
      · rename_i m hm
        simp only [hm]
        split
        · rename_i Δ hΔ
          exact partsKeyed_discParts (keyed_detachedDisc hget hm hΔ)
        · exact partsKeyed_none _
      · exact partsKeyed_none _
  | rotMap tR tL j k => exact hrm tR tL j k rfl

/-- **The parts of the map of a rotated form are keyed by its keys** when those of the earlier nodes are and the maps of
rotated forms are keyed (`RotDiscLeavesOK`). -/
theorem partsKeyed_rotMap (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (hrot : RotDiscLeavesOK Cat K r leg rotD) (G : List ℕ) (env : ℕ → NodeParts P) (envK : ℕ → KeyParts)
    (penv : ℕ → NodeParts P) (henv : ∀ j, PartsKeyed Cat K r leg (env j) (envK j)) {i tR tL j k : ℕ}
    (hget : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) :
    PartsKeyed Cat K r leg (nodeParts Cat r.program leg K (r.exprLegs K) G env i (.rotMap tR tL j k))
      (nodeDiscKeys Cat r.program leg K (r.exprLegs K) rotD penv envK i (.rotMap tR tL j k)) := by
  simp only [nodeParts, nodeDiscKeys]
  split
  · rename_i Δ hΔ
    refine partsKeyed_discParts ?_
    cases hdj : (env j).disc with
    | none =>
        rw [hdj] at hΔ
        simp [rotMapDisc] at hΔ
    | some Δj =>
        rw [hdj] at hΔ
        have hk := (henv j).1 Δj hdj
        have h := hrot i tR tL j k Δj Δ (envK j).disc hget ((keyed_iff_forall₂ Cat K r leg _ _).mpr hk) hΔ
        exact (keyed_iff_forall₂ Cat K r leg _ _).mp h
  · exact partsKeyed_none _

end Nodes

/-! ## Node after node -/

section From

variable {Cat K r leg}

theorem partsFrom_prefix (G : List ℕ) : ∀ (rest : List ENode) (i : ℕ) (acc : List (NodeParts P)),
    acc <+: partsFrom Cat r.program leg K (r.exprLegs K) G i acc rest
  | [], _, _ => List.prefix_refl _
  | e :: rest, i, acc => by
      rw [partsFrom]
      exact (List.prefix_append acc _).trans (partsFrom_prefix G rest (i + 1) _)

theorem partsKeyed_append {acc : List (NodeParts P)} {accK : List KeyParts} (hl : accK.length = acc.length)
    (h : ∀ j, PartsKeyed Cat K r leg (acc.getD j ⟨none, none, none⟩) (accK.getD j ⟨[], [], []⟩))
    {np : NodeParts P} {kp : KeyParts} (hn : PartsKeyed Cat K r leg np kp) :
    ∀ j, PartsKeyed Cat K r leg ((acc ++ [np]).getD j ⟨none, none, none⟩) ((accK ++ [kp]).getD j ⟨[], [], []⟩) := by
  intro j
  rcases Nat.lt_trichotomy j acc.length with hj | rfl | hj
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ (hl ▸ hj)]
    exact h j
  · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self,
      List.getD_append_right _ _ _ _ (hl ▸ le_refl _), hl, Nat.sub_self]
    exact hn
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact partsKeyed_none _

/-- **The parts of the nodes written along the expressions are keyed by their keys**, the parts read for the choice of
a regrouping being those of the finished list `F`. -/
theorem partsKeyed_partsFrom (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (hrot : RotDiscLeavesOK Cat K r leg rotD) (G : List ℕ) (F : List (NodeParts P)) :
    ∀ (rest : List ENode) (i : ℕ) (acc : List (NodeParts P)) (accK : List KeyParts), acc.length = i →
      accK.length = i → r.exprs.drop i = rest → partsFrom Cat r.program leg K (r.exprLegs K) G i acc rest = F →
      (∀ j, PartsKeyed Cat K r leg (acc.getD j ⟨none, none, none⟩) (accK.getD j ⟨[], [], []⟩)) →
      ∀ j, PartsKeyed Cat K r leg
        ((partsFrom Cat r.program leg K (r.exprLegs K) G i acc rest).getD j ⟨none, none, none⟩)
        ((discKeysFrom Cat r.program leg K (r.exprLegs K) rotD (fun j => F.getD j ⟨none, none, none⟩) i accK
          rest).getD j
          ⟨[], [], []⟩)
  | [], i, acc, accK, _, _, _, _, h => by simpa [partsFrom, discKeysFrom] using h
  | e :: rest, i, acc, accK, hi, hk, hd, hF, h => by
      have he : r.exprs[i]? = some e := by
        have := congrArg (fun l => l[0]?) hd
        simpa [List.getElem?_drop] using this
      have hpre := partsFrom_prefix (Cat := Cat) (K := K) (r := r) (leg := leg) G (e :: rest) i acc
      rw [hF] at hpre
      have hpenv : ∀ j < i, F.getD j ⟨none, none, none⟩ = acc.getD j ⟨none, none, none⟩ := by
        intro j hj
        obtain ⟨l, hl⟩ := hpre
        rw [← hl, List.getD_append _ _ _ _ (hi ▸ hj)]
      have hnone : ∀ j, i ≤ j → acc.getD j ⟨none, none, none⟩ = ⟨none, none, none⟩ := fun j hj =>
        List.getD_eq_default _ _ (by omega)
      have hget : r.exprs.getD i (.cup 0) = e := by rw [List.getD_eq_getElem?_getD, he]; rfl
      have hn := partsKeyed_node rotD G (fun j => acc.getD j ⟨none, none, none⟩)
        (fun j => accK.getD j ⟨[], [], []⟩) (fun j => F.getD j ⟨none, none, none⟩) h hpenv hnone he
        (fun tR tL j k hrm => partsKeyed_rotMap rotD hrot G _ _ _ h (hrm ▸ hget))
      rw [partsFrom, discKeysFrom]
      rw [partsFrom] at hF
      refine partsKeyed_partsFrom rotD hrot G F rest (i + 1) _ _ (by simp [hi]) (by simp [hk]) ?_ hF
        (partsKeyed_append (hk.trans hi.symm) h hn)
      rw [← List.drop_drop, hd]
      rfl

end From

/-- **The term of the disc of the node `root` is keyed by its keys** (Lemma 14.36, with Lemma 14.43), with the legs of
the discs, where the maps of rotated forms are. -/
theorem discLeavesKeyed (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (root : ℕ) :
    DiscLeavesKeyed Cat K r rotD root := by
  intro hrot Δ hΔ
  have h := partsKeyed_partsFrom (Cat := Cat) (K := K) (r := r) (leg := Record.discLeg Cat K r) rotD hrot
    (Record.gapPlan Cat K r) _ r.exprs 0 [] [] rfl rfl rfl rfl (fun j => by simpa using partsKeyed_none _) root
  exact (keyed_iff_forall₂ Cat K r _ _ _).mpr (h.1 Δ hΔ)

end SymPlGH.Paper.Section14Record
