module

public import SymPlGH.Paper.Section14PlusHidKeyTok
public import SymPlGH.Paper.Section14PlusRotKeys
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain

/-!
# The keys of the expansion from the templates of its nodes (Lemma 14.36)

The tokens of the keys of the expansion of a record (`Record.textKeys`, `keyTok`) are written one node after the other,
as the tokens of the expansion are (`Cat.nodeTemplate`, `assemble`): the template of the keys of a node
(`keyTemplate`) has the tokens of its own keys and the references to the earlier nodes whose keys it takes. A side of
the map of a rotated form is either the transport past the ports (its own keys) or the given expression (a reference),
as its expression is (`sideSegK`, `PlusCatalogue.sideIsCore`).

* `sideSegK_assemble`, `keyTemplate_assemble`: the template with the tokens of the keys of the earlier nodes in place of
  their references gives the tokens of the keys of the node;
* `segRefs_keyTemplate`: a template reads only the references of its node, each at most as often;
* `textKeysFrom_tok`: **the tokens of the keys of all nodes are the fold over the templates**, where every node refers
  only to earlier nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item))

/-- **The segment of the keys of a side of the map of a rotated form**: the tokens of the keys of the transport past
the ports `D` where the side is that transport, the reference to the given expression `t` otherwise. -/
def sideSegK (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ) : Seg :=
  if ok = true ∧ Cat.sideIsCore ws D wires tgtWires = true then
    .inl ((sideKeys Cat ws i s D ok wires tgtWires []).map keyTok)
  else .inr t

/-- **The keys of a side are those of the transport or those of the given expression.** -/
theorem sideKeys_cases (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (xk : List PlusVarKey) :
    (ok = true ∧ Cat.sideIsCore ws D wires tgtWires = true ∧
      sideKeys Cat ws i s D ok wires tgtWires xk = sideKeys Cat ws i s D ok wires tgtWires []) ∨
    (¬ (ok = true ∧ Cat.sideIsCore ws D wires tgtWires = true) ∧ sideKeys Cat ws i s D ok wires tgtWires xk = xk) := by
  cases ok
  · right; simp [sideKeys]
  rcases wires with _ | ⟨it, _ | ⟨it', rest⟩⟩ <;> rcases tgtWires with _ | ⟨jt, _ | ⟨jt', rest'⟩⟩ <;>
    (try cases it) <;> (try cases jt) <;> simp [PlusCatalogue.sideIsCore, sideKeys]
  rename_i a b
  rcases hw : Cat.wl a with _ | ⟨⟨N, _ | _⟩, _ | ⟨_, _⟩⟩ <;> simp
  · by_cases hc : Cat.bank N ∧ Cat.wl b = [(Cat.trF ws (dualPorts D) N, false)]
    · exact Or.inl ⟨hc, by simp [hc]⟩
    · exact Or.inr ⟨fun h1 h2 => hc ⟨h1, h2⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  · by_cases hc : (Cat.inclusion (Cat.side a) a).isSome = true ∧
        Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
        Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
        Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)]
    · exact Or.inl ⟨hc, by simp [hc]⟩
    · exact Or.inr ⟨fun h1 h2 h3 h4 => hc ⟨h1, h2, h3, h4⟩, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc⟩

/-- The value of a segment over the tokens of the earlier nodes. -/
def hidSegVal (envT : ℕ → Option (List CToken)) : Seg → Option (List CToken)
  | .inl t => some t
  | .inr a => envT a

theorem assemble_eq_segVal (segs : List Seg) (envT : ℕ → Option (List CToken)) :
    assemble (some segs) envT = (segs.mapM (hidSegVal envT)).map List.flatten := by
  unfold assemble
  simp only [Option.bind_some]
  congr 2

/-- **The segment of the keys of a side gives the tokens of its keys**, where the given expression has the tokens of
its keys. -/
theorem sideSegK_assemble (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ)
    (envT : ℕ → Option (List CToken)) (xk : List PlusVarKey) (ht : envT t = some (xk.map keyTok)) :
    hidSegVal envT (sideSegK Cat ws i s D ok wires tgtWires t) =
      some ((sideKeys Cat ws i s D ok wires tgtWires xk).map keyTok) := by
  rcases sideKeys_cases Cat ws i s D ok wires tgtWires xk with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [h3]; unfold sideSegK; rw [ite_eq_left ⟨h1, h2⟩]; rfl
  · rw [h2]; unfold sideSegK; rw [ite_eq_right h1]; exact ht

/-- **The template of the keys of a node**: the references to the earlier nodes whose keys it takes, the tokens of its
own keys, and at the map of a rotated form the segments of its two sides and the reference to its map. -/
def keyTemplate (i : ℕ) : ENode → Option (List Seg)
  | .rotMap tR tL j k =>
      match legs tR, legs tL, legs j with
      | some lR, some lL, some lJ =>
          match splitItems ws k lJ.2, splitItems ws ((itemsWord ws lR.1).length - k) lR.1,
              splitItems ws ((itemsWord ws lL.1).length - k) lL.1, splitItems ws k lL.2, splitItems ws k lR.2 with
          | some cJ, some cR, some cL, some cLt, some cRt =>
              some [sideSegK Cat ws i false (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL,
                sideSegK Cat ws i true (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR,
                .inr j]
          | _, _, _, _, _ => some []
      | _, _, _ => some []
  | .juxt a b => some [.inr a, .inr b]
  | .mtensor a b => some [.inr a, .inr b]
  | .mcomp a b => some [.inr a, .inr b]
  | .apply m a => some [.inr a, .inr m]
  | .placeCup _ a _ => some [.inr a]
  | .rotate a _ => some [.inr a]
  | .close a _ _ => some [.inr a]
  | .scalar _ a => some [.inr a]
  | .bend a _ => some [.inr a]
  | e => some [.inl ((nodeTextKeys Cat ws leg K (rotTextKeys Cat ws legs) (fun _ => []) i e).map keyTok)]

/-- The segment of a side is its own tokens or the reference to the given expression. -/
theorem sideSegK_inl_or (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ) :
    (∃ x, sideSegK Cat ws i s D ok wires tgtWires t = .inl x) ∨ sideSegK Cat ws i s D ok wires tgtWires t = .inr t := by
  unfold sideSegK
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- **A template of the keys reads only the references of its node**, each at most as often. -/
theorem segRefs_keyTemplate (i : ℕ) (e : ENode) : (segRefs (keyTemplate Cat ws leg K legs i e)).Subperm e.refs := by
  cases e
  case rotMap tR tL j k =>
    simp only [keyTemplate, ENode.refs]
    split
    · split
      · rename_i cJ cR cL cLt cRt _ _ _ _ _
        rcases sideSegK_inl_or Cat ws i false (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2
            tL with ⟨x, hx⟩ | hx <;>
          rcases sideSegK_inl_or Cat ws i true (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2
            tR with ⟨y, hy⟩ | hy <;> rw [hx, hy] <;> simp only [segRefs, List.filterMap_cons, List.filterMap_nil]
        · exact (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))).subperm
        · exact (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))).subperm
        · exact (List.Sublist.cons _ (List.Sublist.refl _)).subperm
        · exact (List.Perm.swap tR tL [j]).subperm
      · simp [segRefs]
    · simp [segRefs]
  all_goals simp [keyTemplate, segRefs, ENode.refs]
  all_goals exact List.Subperm.refl _

/-- **The template of the keys of a node with the tokens of the keys of the earlier nodes in place of its references
gives the tokens of the keys of the node.** -/
theorem keyTemplate_assemble (i : ℕ) (e : ENode) (env : ℕ → List PlusVarKey) (envT : ℕ → Option (List CToken))
    (henv : ∀ a ∈ e.refs, envT a = some ((env a).map keyTok)) :
    assemble (keyTemplate Cat ws leg K legs i e) envT =
      some ((nodeTextKeys Cat ws leg K (rotTextKeys Cat ws legs) env i e).map keyTok) := by
  cases e
  case rotMap tR tL j k =>
    simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at henv
    obtain ⟨hR, hL, hJ⟩ := henv
    simp only [keyTemplate, nodeTextKeys, rotTextKeys]
    rcases legs tR with _ | lR <;> rcases legs tL with _ | lL <;> rcases legs j with _ | lJ <;>
      try (simp [assemble]; done)
    dsimp only
    rcases splitItems ws k lJ.2 with _ | cJ <;> rcases splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR <;>
      rcases splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL <;>
      rcases splitItems ws k lL.2 with _ | cLt <;> rcases splitItems ws k lR.2 with _ | cRt <;> try (simp [assemble]; done)
    dsimp only
    have e1 := sideSegK_assemble Cat ws i false (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1
      cLt.2 tL envT (env tL) hL
    have e2 := sideSegK_assemble Cat ws i true (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1
      cRt.2 tR envT (env tR) hR
    rw [assemble_eq_segVal]
    simp only [List.mapM_cons, List.mapM_nil, e1, e2]
    simp [hidSegVal, hJ]
  all_goals simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    false_imp_iff, implies_true] at henv
  all_goals first
    | (obtain ⟨h1, h2⟩ := henv; simp [keyTemplate, assemble, nodeTextKeys, h1, h2])
    | (simp [keyTemplate, assemble, nodeTextKeys, henv])

/-- **The tokens of the keys of all nodes of a list are the fold over their templates**, where every node refers only
to earlier nodes. -/
theorem textKeysFrom_tok : ∀ (i : ℕ) (acc : List (List PlusVarKey)) (es : List ENode), acc.length = i →
    (∀ k (hk : k < es.length), ∀ a ∈ es[k].refs, a < i + k) →
    (textKeysFrom Cat ws leg K (rotTextKeys Cat ws legs) i acc es).map (fun l => some (l.map keyTok)) =
      (templatesFrom (keyTemplate Cat ws leg K legs) i es).foldl assembleStep
        (acc.map fun l => some (l.map keyTok))
  | _, _, [], _, _ => rfl
  | i, acc, e :: es, hlen, hback => by
      rw [textKeysFrom, templatesFrom_cons, List.foldl_cons]
      have hstep : assembleStep (acc.map fun l => some (l.map keyTok)) (keyTemplate Cat ws leg K legs i e) =
          (acc ++ [nodeTextKeys Cat ws leg K (rotTextKeys Cat ws legs) (fun j => acc.getD j []) i e]).map
            (fun l => some (l.map keyTok)) := by
        unfold assembleStep
        rw [keyTemplate_assemble Cat ws leg K legs i e (fun j => acc.getD j []) _ ?_, List.map_append]
        · rfl
        · intro a ha
          have hlt : a < acc.length := by have := hback 0 (by simp) a (by simpa using ha); omega
          rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getD_eq_getElem _ _ hlt]
      rw [hstep]
      apply textKeysFrom_tok (i + 1) _ es (by simp [hlen])
      intro k hk a ha
      have := hback (k + 1) (by simp; omega) a (by simpa using ha)
      omega

end SymPlGH.Paper.Section14Record
