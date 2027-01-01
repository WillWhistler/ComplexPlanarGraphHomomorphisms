module

public import SymPlGH.Paper.Section14RecordPlusPositions
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The positions of the table are polynomially many (Lemma 14.34)

The runs of the expansion `D⁺` grow at a rotation by two reads for each port of the transported string, the first
items of the target of the map (`PlusCatalogue.rotReads`). A port of an item is one port of a node or one leaf for
each letter of a wire, so with every wire spelled in at most `W` letters these reads are at most `2 W` for each item
at the legs of the map. The items at the legs of a node are at most its own items (`localItems`: those of a fixed
tensor, a cup, an identity, a placed cup, a map `β` and a map `φ_ψ`) and the items of the nodes that it uses
(`Record.itemsAt_le`), at most `k + 16 g + 4` for each node at a record of the run (`Record.localItems_le`, `k` the
arity of the kit).

The weight `runs + 2 W (n - i) items` of the node `i` of `n` nodes is then at most `B + 2 W n C` more than the weights
of the nodes that it uses (`Record.potential_le`), so the runs of the content are at most `n (B + 2 W n C)`
(`Record.runs_plusAt_le_bound`). With at most `160 |G|²` nodes and fewer than `8 |G|` nodes in every detached tree,
the positions are at most `(2880 (P.arity + P.numbers + 1) + 51200 W (k + 20)) (|G| + 1)⁵`
(`Record.plusWith_positions_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open scoped BigOperators

variable {P : PlusData}

/-! ## The items at the legs of a node -/

/-- The items at the legs of a node of an environment (`0` where it has none). -/
def envItems (env : ℕ → Option (List Item × List Item)) (j : ℕ) : ℕ :=
  match env j with
  | some x => x.1.length + x.2.length
  | none => 0

theorem envItems_some {env : ℕ → Option (List Item × List Item)} {j : ℕ} {x : List Item × List Item}
    (h : env j = some x) : envItems env j = x.1.length + x.2.length := by
  simp [envItems, h]

theorem splitItems_length (ws : WordProgram) :
    ∀ (n : ℕ) (l : List Item) (c : List Item × List Item), splitItems ws n l = some c →
      c.1.length + c.2.length = l.length
  | n, [], c, h => by
      unfold splitItems at h
      split at h
      · cases h; rfl
      · cases h
  | n, it :: l, c, h => by
      unfold splitItems at h
      split at h
      · cases h; simp
      · split at h
        · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
          have := splitItems_length ws _ l c' hc'
          simp only [List.length_cons]
          omega
        · cases h

theorem length_dualItems (l : List Item) : (dualItems l).length = l.length := by
  simp [dualItems]

/-- **The own items of a node**: those of a fixed tensor, a cup, an identity, a placed cup, a map `β` and a map `φ_ψ`;
the other nodes carry the items of the nodes that they use. -/
def localItems (K : RecordKit) (ws : WordProgram) : ENode → ℕ
  | .fixed _ s g => s.length + g.length
  | .fixedMap _ s g => s.length + g.length
  | .cup _ => 2
  | .ident _ => 2
  | .placeCup _ _ _ => 2
  | .transport p w inv => (kitItems ws p (!inv) (K.transport (ws.word p) w inv).src).length +
      (kitItems ws p inv (K.transport (ws.word p) w inv).tgt).length
  | .detached t w => (K.detached t ws w).src.length + (t.items.map List.length).getD 0
  | _ => 0

/-- **The items at the legs of a node** are at most its own items and the items at the legs of the nodes that it
uses. -/
theorem legs_items (K : RecordKit) (ws : WordProgram) (env : ℕ → Option (List Item × List Item)) :
    ∀ (e : ENode) (L : List Item × List Item), e.legs K ws env = some L →
      L.1.length + L.2.length ≤ localItems K ws e + (e.refs.map (envItems env)).sum := by
  intro e L h
  cases e with
  | fixed t s g =>
      simp only [ENode.legs, Option.some.injEq] at h; subst h
      simp [localItems, ENode.refs]
  | fixedMap t s g =>
      simp only [ENode.legs, Option.some.injEq] at h; subst h
      simp [localItems, ENode.refs]
  | cup p =>
      simp only [ENode.legs, Option.some.injEq] at h; subst h
      simp [localItems, ENode.refs]
  | ident p =>
      simp only [ENode.legs, Option.some.injEq] at h; subst h
      simp [localItems, ENode.refs]
  | transport p w inv =>
      simp only [ENode.legs, Option.some.injEq] at h; subst h
      simp [localItems, ENode.refs]
  | detached t w =>
      simp only [ENode.legs, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, rfl⟩ := h
      simp [localItems, ENode.refs, hl, length_dualItems]
  | juxt a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hx,
        envItems_some hy, localItems, List.length_append]
      omega
  | mtensor a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hx,
        envItems_some hy, localItems, List.length_append]
      omega
  | placeCup p a i =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, c, hc, rfl⟩ := h
      have := splitItems_length ws _ _ _ hc
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hx,
        localItems, List.length_append, List.length_cons, List.length_nil]
      omega
  | rotate a k =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, h⟩ := h
      split_ifs at h
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      have := splitItems_length ws _ _ _ hc
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hx,
        localItems, List.length_append]
      omega
  | close a i p =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, c, hc, d, hd, h⟩ := h
      split_ifs at h
      cases h
      have := splitItems_length ws _ _ _ hc
      have := splitItems_length ws _ _ _ hd
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hx,
        localItems, List.length_append]
      omega
  | apply mm a =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      split_ifs at h
      cases h
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hx,
        envItems_some hy, localItems]
      omega
  | mcomp a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      split_ifs at h
      cases h
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hx,
        envItems_some hy, localItems]
      omega
  | scalar c a =>
      simp only [ENode.legs] at h
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some h, localItems]
      omega
  | bend a k =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, c, hc, rfl⟩ := h
      have := splitItems_length ws _ _ _ hc
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hx,
        localItems, List.length_append, length_dualItems]
      omega
  | rotMap tR tL j k =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, -, cRt, -, h⟩ := h
      split_ifs at h
      cases h
      have := splitItems_length ws _ _ _ hcJ
      have := splitItems_length ws _ _ _ hcR
      have := splitItems_length ws _ _ _ hc_l
      simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, envItems_some hxR,
        envItems_some hxL, envItems_some hxJ, localItems, List.length_append]
      omega

mutual
/-- **The items of the string that leaves a tree are at most two for each node.** -/
theorem items_length_le : ∀ (t : RTree) (l : List Item), t.items = some l → l.length ≤ 2 * t.nodes
  | .equality cs, l, h => by
      have := items_forest_length_le cs l h; simp only [RTree.nodes]; omega
  | .crossing _ p inv c, l, h => by
      simp only [RTree.items, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      have := items_length_le c l' hl'
      split <;> simp [RTree.nodes] <;> omega
  | .readout _ _ _ _, l, h => by
      simp only [RTree.items, Option.some.injEq] at h; subst h; simp [RTree.nodes]
  | .corner _, l, h => by simp [RTree.items] at h

theorem items_forest_length_le : ∀ (cs : RForest) (l : List Item), cs.items = some l → l.length ≤ 2 * cs.nodes
  | .nil, l, h => by simp only [RForest.items, Option.some.injEq] at h; subst h; simp
  | .cons t rest, l, h => by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := h
      have := items_length_le t l₁ h₁
      have := items_forest_length_le rest l₂ h₂
      simp only [RForest.nodes, List.length_append]; omega
end

theorem plusLength_le_legWord (ws : WordProgram) (hne : ∀ p < ws.length, ws.word p ≠ []) :
    ∀ s : List ℕ, (∀ p ∈ s, p < ws.length) → s.length ≤ (legWord ws s).length
  | [], _ => by simp
  | p :: s, hs => by
      have h1 := plusLength_le_legWord ws hne s fun q hq => hs q (List.mem_cons_of_mem _ hq)
      have h2 : 0 < (ws.word p).length := List.length_pos_iff.mpr (hne p (hs p List.mem_cons_self))
      simp only [legWord, List.flatMap_cons, List.length_append, List.length_cons] at h1 ⊢
      omega

theorem ports_length_le (Cat : PlusCatalogue P) (ws : WordProgram) {W : ℕ} (hW1 : 1 ≤ W)
    (hW : ∀ a, (Cat.wl a).length ≤ W) : ∀ l : List Item, (Cat.ports ws l).length ≤ W * l.length
  | [] => by simp [PlusCatalogue.ports]
  | it :: l => by
      have ih := ports_length_le Cat ws hW1 hW l
      have e : Cat.ports ws (it :: l) = Cat.itemPorts ws it ++ Cat.ports ws l := by simp [PlusCatalogue.ports]
      have hit : (Cat.itemPorts ws it).length ≤ W := by
        cases it with
        | node i b => simpa [PlusCatalogue.itemPorts] using hW1
        | wire a => simpa [PlusCatalogue.itemPorts] using hW a
      rw [e, List.length_append, List.length_cons, Nat.mul_succ]
      omega

namespace Record

variable (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (r : Record)

/-- The items at the legs of the node at an address (`0` where it has none). -/
def itemsAt (i : ℕ) : ℕ := envItems (r.exprLegs K) i

variable {Cat leg K r}

theorem itemsAt_le (i : ℕ) (hi : i < r.exprs.length) :
    r.itemsAt K i ≤ localItems K r.program r.exprs[i] + ((r.exprs[i]).refs.map (r.itemsAt K)).sum := by
  unfold itemsAt
  cases h : r.exprLegs K i with
  | none => simp [envItems, h]
  | some L =>
      rw [envItems_some h]
      rw [exprLegs_eq K r i hi] at h
      refine (legs_items K r.program _ _ L h).trans (Nat.add_le_add_left (List.sum_le_sum fun j _ => ?_) _)
      unfold envItems
      by_cases hj : j < i
      · simp only [hj, ↓reduceIte, le_refl]
      · simp only [hj, ↓reduceIte]; exact Nat.zero_le _

/-- **The items of a node of a record of the run are few**: at most `k + 16 g + 4`, `k` the arity of the kit. -/
theorem localItems_le (hinv : RunInv K r) (hcov : r.Covered Cat K) {g : ℕ} (hd : r.DetachedSmall g) (i : ℕ)
    (hi : i < r.exprs.length) : localItems K r.program r.exprs[i] ≤ K.arity + 16 * g + 4 := by
  have hmem := List.getElem_mem hi
  have hA := hinv.fixedArity _ hmem
  have hB := hinv.exprsBelow _ hmem
  have hC := hcov _ hmem
  have hD := hd _ hmem
  generalize r.exprs[i] = e at hA hB hC hD
  cases e with
  | fixed t s g' =>
      have h1 := plusLength_le_legWord r.program hinv.wordsNonempty s hB.1
      have h2 := plusLength_le_legWord r.program hinv.wordsNonempty g' hB.2
      simp only at hA
      simp only [localItems]; omega
  | fixedMap t s g' =>
      have h1 := plusLength_le_legWord r.program hinv.wordsNonempty s hB.1
      have h2 := plusLength_le_legWord r.program hinv.wordsNonempty g' hB.2
      simp only at hA
      simp only [localItems]; omega
  | transport p w inv =>
      obtain ⟨-, hC⟩ := hC
      have key : (kitItems r.program p (!inv) (K.transport (r.program.word p) w inv).src).length +
          (kitItems r.program p inv (K.transport (r.program.word p) w inv).tgt).length = 4 := by
        rcases hC with ⟨M, nn, -, -, hst, -⟩ | ⟨N, nn, hinv', -, -, -, -, hs, ht, -⟩
        · cases inv
          · simp only [Bool.false_eq_true, ↓reduceIte] at hst
            rw [hst.1, hst.2]
            simp [kitItems]
          · simp only [↓reduceIte] at hst
            rw [hst.1, hst.2]
            simp [kitItems]
        · subst hinv'
          rw [hs, ht]
          simp [kitItems]
      simp only [localItems, key]; omega
  | detached t w =>
      obtain ⟨m, hm, -⟩ := hC
      have hn := hD t w rfl
      simp only [localItems, hm, List.length_singleton]
      cases hl : t.items with
      | none => simp
      | some l =>
          have := items_length_le t l hl
          simp; omega
  | cup p => simp only [localItems]; omega
  | ident p => simp only [localItems]; omega
  | placeCup p a n => simp only [localItems]; omega
  | _ => simp only [localItems]; omega

end Record

/-! ## The weight of the runs -/

namespace Record

variable {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {r : Record}

variable (Cat leg K r) in
/-- **The weight of the node `i`**: its runs, and `2 W` for each item at its legs and each later node. -/
def potential (W i : ℕ) : ℕ := plusRunsAt Cat leg K r i + 2 * W * (r.exprs.length - i) * r.itemsAt K i

section Weight

variable (hleg : PlusCatalogue.ReaderLegs leg) (hback : r.ExprsBackward) {W : ℕ} (hW1 : 1 ≤ W)
  (hW : ∀ a, (Cat.wl a).length ≤ W) {C : ℕ}
  (hloc : ∀ (i : ℕ) (hi : i < r.exprs.length), localItems K r.program r.exprs[i] ≤ C) {g : ℕ} (hd : r.DetachedSmall g)
include hleg hback hW1 hW hloc hd

/-- **The weight of a node is at most `B + 2 W n C` more than the weights of the nodes that it uses**, `B` the
runs of the local tensors of a node. -/
theorem potential_le (i : ℕ) (hi : i < r.exprs.length) :
    r.potential Cat leg K W i ≤ ((P.arity + 1) * (2 + 16 * g) + 2 * W * r.exprs.length * C) +
      ((r.exprs[i]).refs.map (r.potential Cat leg K W)).sum := by
  have h1 := plusRunsAt_le (Cat := Cat) (K := K) hleg hback i hi
  have h2 := itemsAt_le (K := K) i hi
  have hl := localAt_le r g hd i
  have hc := hloc i hi
  have hb' := hback i hi
  have key : r.rotAt Cat K i + ((r.exprs[i]).refs.map fun j => 2 * W * (r.exprs.length - i) * r.itemsAt K j).sum ≤
      ((r.exprs[i]).refs.map fun j => 2 * W * (r.exprs.length - j) * r.itemsAt K j).sum := by
    unfold rotAt
    rw [List.getD_eq_getElem _ _ hi]
    generalize r.exprs[i] = e at hb'
    cases e
    case rotMap tR tL j k =>
        simp only [ENode.refs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have htR := hb' tR (by simp [ENode.refs])
        have htL := hb' tL (by simp [ENode.refs])
        have hj := hb' j (by simp [ENode.refs])
        have hrot : Cat.rotReads r.program (r.exprLegs K) (.rotMap tR tL j k) ≤ 2 * W * r.itemsAt K j := by
          simp only [PlusCatalogue.rotReads]
          split
          next cJ hm =>
            obtain ⟨lJ, hlJ, hcJ⟩ := Option.bind_eq_some_iff.mp hm
            have e1 := ports_length_le Cat r.program hW1 hW cJ.1
            have e2 := splitItems_length _ _ _ _ hcJ
            have e3 : r.itemsAt K j = lJ.1.length + lJ.2.length := envItems_some hlJ
            have e4 : W * cJ.1.length ≤ W * (lJ.1.length + lJ.2.length) := Nat.mul_le_mul_left _ (by omega)
            rw [e3]
            calc 2 * (Cat.ports r.program cJ.1).length ≤ 2 * (W * (lJ.1.length + lJ.2.length)) := by omega
              _ = 2 * W * (lJ.1.length + lJ.2.length) := by ring
          next => exact Nat.zero_le _
        have a1 : 2 * W * (r.exprs.length - i) * r.itemsAt K tR ≤ 2 * W * (r.exprs.length - tR) * r.itemsAt K tR :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        have a2 : 2 * W * (r.exprs.length - i) * r.itemsAt K tL ≤ 2 * W * (r.exprs.length - tL) * r.itemsAt K tL :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        have a3 : 2 * W * (r.exprs.length - i) * r.itemsAt K j + 2 * W * r.itemsAt K j ≤
            2 * W * (r.exprs.length - j) * r.itemsAt K j := by
          calc 2 * W * (r.exprs.length - i) * r.itemsAt K j + 2 * W * r.itemsAt K j =
                2 * W * (r.exprs.length - i + 1) * r.itemsAt K j := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        omega
    all_goals
      simp only [PlusCatalogue.rotReads, Nat.zero_add]
      exact List.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := hb' j hj; omega))
  have hs1 : 2 * W * (r.exprs.length - i) * r.itemsAt K i ≤ 2 * W * (r.exprs.length - i) * C +
      ((r.exprs[i]).refs.map fun j => 2 * W * (r.exprs.length - i) * r.itemsAt K j).sum := by
    calc 2 * W * (r.exprs.length - i) * r.itemsAt K i ≤
          2 * W * (r.exprs.length - i) * (C + ((r.exprs[i]).refs.map (r.itemsAt K)).sum) :=
          Nat.mul_le_mul_left _ (h2.trans (Nat.add_le_add_right hc _))
      _ = _ := by rw [Nat.mul_add, List.sum_map_mul_left]
  have hs2 : 2 * W * (r.exprs.length - i) * C ≤ 2 * W * r.exprs.length * C :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hsum : ((r.exprs[i]).refs.map (r.potential Cat leg K W)).sum =
      ((r.exprs[i]).refs.map (plusRunsAt Cat leg K r)).sum +
        ((r.exprs[i]).refs.map fun j => 2 * W * (r.exprs.length - j) * r.itemsAt K j).sum := by
    unfold potential
    rw [List.sum_map_add]
  have hA : (P.arity + 1) * r.localAt i ≤ (P.arity + 1) * (2 + 16 * g) := Nat.mul_le_mul_left _ hl
  unfold runWeight at h1
  show plusRunsAt Cat leg K r i + 2 * W * (r.exprs.length - i) * r.itemsAt K i ≤ _
  omega

/-- **The weight of a node is at most `B + 2 W n C` for each node below it.** -/
theorem potential_le_below : ∀ (f i : ℕ), i < f →
    r.potential Cat leg K W i ≤ ((P.arity + 1) * (2 + 16 * g) + 2 * W * r.exprs.length * C) * (r.below f i).length
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, i, hi => by
    rcases Nat.lt_or_ge i r.exprs.length with hl | hl
    · have h₁ := potential_le hleg hback hW1 hW hloc hd i hl
      have hb : r.below (f + 1) i = i :: ((r.exprs.getD i (.cup 0)).refs).flatMap (r.below f) := rfl
      have hg : r.exprs.getD i (.cup 0) = r.exprs[i] := List.getD_eq_getElem _ _ hl
      rw [hb, hg, List.length_cons, List.length_flatMap, Nat.mul_succ, ← List.sum_map_mul_left]
      have h₂ : ((r.exprs[i]).refs.map (r.potential Cat leg K W)).sum ≤
          ((r.exprs[i]).refs.map fun c =>
            ((P.arity + 1) * (2 + 16 * g) + 2 * W * r.exprs.length * C) * (r.below f c).length).sum := by
        apply List.sum_le_sum
        intro c hc
        exact potential_le_below f c (by have := hback i hl c hc; omega)
      omega
    · have hnone : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD i none = none := by
        apply List.getD_eq_default
        rw [Cat.length_plusFrom r.program K (r.exprLegs K)]
        simp only [List.length_nil, Nat.zero_add]
        exact hl
      unfold potential plusRunsAt PlusCatalogue.envRuns
      simp only [hnone, Nat.sub_eq_zero_of_le hl, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
      exact Nat.zero_le _

/-- **The runs of the content are at most `n (B + 2 W n C)`**, when the nodes below it are visited once each. -/
theorem runs_plusAt_le_bound (i : ℕ) (hnd : (r.below (r.exprs.length + 1) i).Nodup) :
    plusRunsAt Cat leg K r i ≤
      r.exprs.length * ((P.arity + 1) * (2 + 16 * g) + 2 * W * r.exprs.length * C) := by
  rcases Nat.lt_or_ge i r.exprs.length with hi | hi
  · have h₁ := potential_le_below hleg hback hW1 hW hloc hd (r.exprs.length + 1) i (by omega)
    have hsub : (r.below (r.exprs.length + 1) i).toFinset ⊆ Finset.range r.exprs.length := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have := below_le_pos hback (r.exprs.length + 1) i hi x hx
      simp only [Finset.mem_range]; omega
    have h₂ : (r.below (r.exprs.length + 1) i).length ≤ r.exprs.length := by
      rw [← List.toFinset_card_of_nodup hnd]
      simpa using Finset.card_le_card hsub
    have h₃ : plusRunsAt Cat leg K r i ≤ r.potential Cat leg K W i := Nat.le_add_right _ _
    calc plusRunsAt Cat leg K r i ≤ _ := h₃.trans h₁
      _ ≤ _ := Nat.mul_le_mul_left _ h₂ |>.trans_eq (Nat.mul_comm _ _)
  · have hnone : (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs).getD i none = none := by
      apply List.getD_eq_default
      rw [Cat.length_plusFrom r.program K (r.exprLegs K)]
      simp only [List.length_nil, Nat.zero_add]
      exact hi
    unfold plusRunsAt PlusCatalogue.envRuns
    simp only [hnone]
    exact Nat.zero_le _

end Weight

end Record

/-! ## The positions -/

namespace Record

variable (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

theorem poly_items (g W k n : ℕ) (hn : n ≤ 160 * g ^ 2) :
    n * (2 * W * n * (k + 16 * g + 4)) ≤ 51200 * W * (k + 20) * (g + 1) ^ 5 := by
  have h1 : n * n ≤ 25600 * (g + 1) ^ 4 := by
    have : n * n ≤ (160 * g ^ 2) * (160 * g ^ 2) := Nat.mul_le_mul hn hn
    have h2 : g ^ 4 ≤ (g + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ g) 4
    nlinarith
  have h3 : k + 16 * g + 4 ≤ (k + 20) * (g + 1) := by nlinarith
  calc n * (2 * W * n * (k + 16 * g + 4)) = 2 * W * (n * n) * (k + 16 * g + 4) := by ring
    _ ≤ 2 * W * (25600 * (g + 1) ^ 4) * ((k + 20) * (g + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h3
    _ = 51200 * W * (k + 20) * (g + 1) ^ 5 := by ring

theorem poly_local (g n : ℕ) (hn : n ≤ 160 * g ^ 2) : n * (2 + 16 * g) ≤ 2880 * (g + 1) ^ 5 := by
  have h1 : n * (2 + 16 * g) ≤ 160 * g ^ 2 * (2 + 16 * g) := Nat.mul_le_mul_right _ hn
  have h2 : 160 * g ^ 2 * (2 + 16 * g) ≤ 2880 * (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have h3 : (g + 1) ^ 3 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by omega)
  omega

/-- **The positions of the table are polynomially many** (Lemma 14.34): at a record of the run with at most `160 g²`
nodes of the expressions (`Bounded g r`), covered by the catalogue, the nodes below the root visited once each,
detached trees of fewer than `8 g` nodes, and every wire spelled in at most `W` letters, the runs and the leaves times
the numbers of the family of the expansion `D⁺` are at most `(2880 (P.arity + P.numbers + 1) + 51200 W (k + 20))
(g + 1)⁵`, `k` the arity of the kit. -/
theorem plusWith_positions_le (starts : ℕ → ℕ → ℕ → Bool) (g W : ℕ) (hb : Bounded g r) (hd : r.DetachedSmall g)
    (hnd : (r.below (r.exprs.length + 1) r.rootNode).Nodup) (hinv : RunInv K r) (hcov : r.Covered Cat K)
    (hW1 : 1 ≤ W) (hW : ∀ a, (Cat.wl a).length ≤ W) :
    P.runs (Record.plusWith Cat starts K r).2 + P.leaves (Record.plusWith Cat starts K r).2 * P.numbers ≤
      (2880 * (P.arity + P.numbers + 1) + 51200 * W * (K.arity + 20)) * (g + 1) ^ 5 := by
  have hleg := stdLegS_readerLegs Cat r (Record.fwdOut Cat K r) starts
  have hback := hinv.exprBackward
  have hl := plusWithG_leaves (Cat := Cat) (K := K) (r := r) hleg hback hnd g hd
  have hre := runs_plusAt_le_bound (Cat := Cat) (K := K) (r := r) hleg hback hW1 hW (localItems_le hinv hcov hd) hd
    r.rootNode hnd
  have hr : P.runs (Record.plusWithG Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K r).2 ≤
      r.exprs.length * ((P.arity + 1) * (2 + 16 * g) + 2 * W * r.exprs.length * (K.arity + 16 * g + 4)) := by
    unfold plusRunsAt PlusCatalogue.envRuns at hre
    simp only [Record.plusWithG]
    split at hre
    · rename_i x hx
      have hx : (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
          r.exprs).getD r.rootNode none = some x := hx
      rw [hx, Option.getD_some]
      exact hre
    · rename_i hx
      have hx : (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
          r.exprs).getD r.rootNode none = none := hx
      rw [hx, Option.getD_none]
      simp
  unfold Record.plusWith
  set L := P.leaves (Record.plusWithG Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K r).2
  set R := P.runs (Record.plusWithG Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K r).2
  set n := r.exprs.length
  have hn : n ≤ 160 * g ^ 2 := hb.2.2
  have hX := poly_local g n hn
  have hY := poly_items g W K.arity n hn
  have e1 : R ≤ (P.arity + 1) * (n * (2 + 16 * g)) + n * (2 * W * n * (K.arity + 16 * g + 4)) := by
    calc R ≤ _ := hr
      _ = _ := by ring
  have e2 : L * P.numbers ≤ n * (2 + 16 * g) * P.numbers := Nat.mul_le_mul_right _ hl
  have e3 : (P.arity + 1) * (n * (2 + 16 * g)) + n * (2 + 16 * g) * P.numbers ≤
      (P.arity + P.numbers + 1) * (2880 * (g + 1) ^ 5) := by
    calc (P.arity + 1) * (n * (2 + 16 * g)) + n * (2 + 16 * g) * P.numbers =
          (P.arity + P.numbers + 1) * (n * (2 + 16 * g)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hX
  calc R + L * P.numbers ≤ (P.arity + P.numbers + 1) * (2880 * (g + 1) ^ 5) +
        51200 * W * (K.arity + 20) * (g + 1) ^ 5 := by omega
    _ = _ := by ring

/-- **The positions of the table of `D⁺`** (Lemma 14.34): for a closed expansion, one for each run and one for each
leaf and each number of the family, and at most `(2880 (P.arity + P.numbers + 1) + 51200 W (k + 20)) (g + 1)⁵` of
them. -/
theorem plusWith_positions (starts : ℕ → ℕ → ℕ → Bool) (g W : ℕ) (hb : Bounded g r) (hd : r.DetachedSmall g)
    (hnd : (r.below (r.exprs.length + 1) r.rootNode).Nodup) (hinv : RunInv K r) (hcov : r.Covered Cat K)
    (hW1 : 1 ≤ W) (hW : ∀ a, (Cat.wl a).length ≤ W)
    {E : Σ u v, SymPlGH.Evaluation.Odd.Record.Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars P.X (Record.plusWith Cat starts K r).1 (Record.plusWith Cat starts K r).2 = some (E, ps)) :
    (∑ j : Fin ps.length, P.width (Record.plusWith Cat starts K r).2 j) =
        P.runs (Record.plusWith Cat starts K r).2 + P.leaves (Record.plusWith Cat starts K r).2 * P.numbers ∧
      P.runs (Record.plusWith Cat starts K r).2 + P.leaves (Record.plusWith Cat starts K r).2 * P.numbers ≤
        (2880 * (P.arity + P.numbers + 1) + 51200 * W * (K.arity + 20)) * (g + 1) ^ 5 :=
  ⟨P.width_sum _ _ h, plusWith_positions_le Cat K r starts g W hb hd hnd hinv hcov hW1 hW⟩

end Record

end SymPlGH.Paper.Section14Record
