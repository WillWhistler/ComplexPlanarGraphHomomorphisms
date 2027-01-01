module

public import SymPlGH.Paper.Section14RecordMoveShadedInvFaces
public import SymPlGH.Paper.Section14RecordMoveM2InvKeys

/-!
# The shaded bigon on records: the keys of the trees after the move (Lemma 14.9(a), proof of Lemma 14.23)

The keys of the trees of a record lie below the bound `b` (`Record.sbKeyBound`) and are distinct. After the shaded
bigon the trees are the other vertex trees, the surviving hanging trees, and the normal forms `nx`, `ny` of the
re-rooted trees of `x` and `y` with the grafts in place of the corners of `P_x` and `Q_y`. Re-rooting keeps a key or
moves it to `b + key` (`sb_rerootAt_keys`); the graft at `P_x` has the key `2b` and the keys of the trees of the left
side (`xgR_keys_subperm`), the graft at `Q_y` keys from `2b + 1` on and the keys of the trees of the right side
(`ygR_keys_subperm`); a tree in place of a corner leaf met once adds its keys (`RTree.keys_count_substCorner`); the
normal form keeps keys or writes fresh ones (`RTree.norm_keys`). So the keys after the move are distinct
(`Record.sb_keysNodup`, `Record.sbF_keysNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Keys of the parts -/

mutual
/-- **The keys of a tree with a tree in place of a corner leaf**: those of the tree and those of the new tree, once for
each occurrence of the leaf. -/
theorem RTree.keys_count_substCorner (k : ℕ) (s : RTree) : ∀ (t : RTree) (x : ℕ),
    (RTree.sbSubstCorner k s t).keys.count x = t.keys.count x + t.cornerNames.count k * s.keys.count x
  | .equality cs, x => by
    simp only [RTree.sbSubstCorner, RTree.keys, RTree.cornerNames]
    exact RForest.keys_count_substCorner k s cs x
  | .crossing key p inv c, x => by
    simp only [RTree.sbSubstCorner, RTree.keys, RTree.cornerNames, List.count_cons]
    rw [RTree.keys_count_substCorner k s c x]
    ring
  | .readout _ _ _ _, x => by simp [RTree.sbSubstCorner, RTree.keys, RTree.cornerNames]
  | .corner c, x => by
    simp only [RTree.sbSubstCorner, RTree.cornerNames]
    split
    · next h => subst h; simp [RTree.keys]
    · next h => simp [RTree.keys, h]

/-- The keys of a forest with a tree in place of a corner leaf. -/
theorem RForest.keys_count_substCorner (k : ℕ) (s : RTree) : ∀ (cs : RForest) (x : ℕ),
    (cs.sbSubstCorner k s).keys.count x = cs.keys.count x + cs.cornerNames.count k * s.keys.count x
  | .nil, x => by simp [RForest.sbSubstCorner, RForest.keys, RForest.cornerNames]
  | .cons t rest, x => by
    simp only [RForest.sbSubstCorner, RForest.keys, RForest.cornerNames, List.count_append]
    rw [RTree.keys_count_substCorner k s t x, RForest.keys_count_substCorner k s rest x]
    ring
end

theorem RForest.keys_ofListS : ∀ ts : List RTree, (RForest.ofListS ts).keys = ts.flatMap RTree.keys
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.keys, RForest.keys_ofListS ts]

/-- The keys of the trees of the left side of a list of hanging trees. -/
def leftKeys (fs : List (Bool × RTree)) : List ℕ := (fs.filter fun f => !f.1).flatMap fun f => f.2.keys

/-- The keys of the trees of the right side of a list of hanging trees. -/
def rightKeys (fs : List (Bool × RTree)) : List ℕ := (fs.filter fun f => f.1).flatMap fun f => f.2.keys

/-- **The keys of the graft at `P_x`**: its key and those of the trees of the left side. -/
theorem xgR_keys_subperm (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    (xgR key p fs).keys.Subperm (key :: leftKeys fs) := by
  have e : (RTree.equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd))).keys = leftKeys fs := by
    simp only [RTree.keys, RForest.keys_ofListS, List.flatMap_map, leftKeys]
  cases p with
  | some p =>
    simp only [xgR, RTree.keys]
    rw [← e]
    rfl
  | none =>
    simp only [xgR]
    rw [e]
    exact List.Subperm.cons_right _ (List.Subperm.refl _)

/-- **The keys of the graft at `Q_y`**: keys of the list `ks` and those of the trees of the right side. -/
theorem ygR_keys_subperm : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)),
    ks.length = ns.length → (ygR fs ks ns).keys.Subperm (ks ++ rightKeys fs)
  | [], ks, ns, _ => by simp [ygR, RTree.keys, RForest.keys]
  | f :: fs, ks, ns, hl => by
    unfold ygR
    split
    · next hf =>
      have ih := ygR_keys_subperm fs ks ns hl
      simp only [RTree.keys, RForest.keys, List.append_nil]
      have e : rightKeys (f :: fs) = f.2.keys ++ rightKeys fs := by simp [rightKeys, hf]
      rw [e]
      refine (List.Subperm.append (List.Subperm.refl f.2.keys) ih).trans (List.Perm.subperm ?_)
      exact perm_of_count fun x => by simp only [List.count_append]; omega
    · next hf =>
      have e : rightKeys (f :: fs) = rightKeys fs := by simp [rightKeys, hf]
      rw [e]
      have hl' : ks.tail.length = ns.tail.length := by simp [hl]
      have ih := ygR_keys_subperm fs ks.tail ns.tail hl'
      split
      · next p hp =>
        obtain ⟨k₀, ks', rfl⟩ : ∃ k₀ ks', ks = k₀ :: ks' := by
          cases ks with
          | nil => cases ns with
            | nil => simp at hp
            | cons _ _ => simp at hl
          | cons k₀ ks' => exact ⟨k₀, ks', rfl⟩
        simp only [RTree.keys, List.headD_cons, List.cons_append]
        exact (List.subperm_cons k₀).mpr ih
      · exact ih.trans (List.Subperm.append (List.tail_sublist ks).subperm (List.Subperm.refl _))

/-- **The keys of a re-rooted vertex tree**: kept, or moved to `b + key`. -/
theorem sb_rerootAt_keys (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → c.sbCname r' ∈ v.2.cornerNames) :
    ∃ l₁ l₂ : List ℕ, v.2.keys.Perm (l₁ ++ l₂) ∧ (sbRerootAt c b v r').1.2.keys.Perm (l₁ ++ l₂.map (b + ·)) := by
  unfold sbRerootAt
  split
  · exact ⟨v.2.keys, [], by simp, by simp⟩
  · next h =>
    obtain ⟨l₁, l₂, h₁, h₂⟩ := RTree.keys_rerootIn b (c.sbCname r') v.2 (.corner (c.sbCname v.1)) (hk h)
    exact ⟨l₁, l₂, h₁, by simpa [RTree.keys] using h₂⟩

theorem count_map_add (b κ : ℕ) (l : List ℕ) :
    (l.map (b + ·)).count κ = if b ≤ κ then l.count (κ - b) else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    split <;> split <;> simp_all <;> omega

/-! ## The assembly of the keys -/

/-- **Keys from five disjoint parts below `b`, read twice**: the keys of a first tree are keys of the second part,
keys of it moved by `b`, the key `2b`, keys of the fourth part or fresh keys in `[F₀, F₁)`; those of a second tree are
keys of the third part, keys of it moved by `b`, keys in `[2b + 1, F₀)`, keys of the fifth part or keys from `F₁` on.
With the first part they are distinct. -/
theorem keys_assemble {b F₀ F₁ : ℕ} {O KX KY Lf Rg A B : List ℕ} (hnd : (O ++ KX ++ KY ++ Lf ++ Rg).Nodup)
    (hlt : ∀ κ ∈ O ++ KX ++ KY ++ Lf ++ Rg, κ < b) (hF : 2 * b + 1 ≤ F₀) (hF₁ : F₀ ≤ F₁) (hA : A.Nodup)
    (hB : B.Nodup)
    (cA : ∀ κ ∈ A, κ ∈ KX ∨ (b ≤ κ ∧ κ - b ∈ KX) ∨ κ = 2 * b ∨ κ ∈ Lf ∨ (F₀ ≤ κ ∧ κ < F₁))
    (cB : ∀ κ ∈ B, κ ∈ KY ∨ (b ≤ κ ∧ κ - b ∈ KY) ∨ (2 * b + 1 ≤ κ ∧ κ < F₀) ∨ κ ∈ Rg ∨ F₁ ≤ κ) :
    (O ++ A ++ B).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro κ
  have h1 := List.nodup_iff_count_le_one.mp hnd κ
  have h2 := List.nodup_iff_count_le_one.mp hnd (κ - b)
  have hA1 := List.nodup_iff_count_le_one.mp hA κ
  have hB1 := List.nodup_iff_count_le_one.mp hB κ
  have l1 : 0 < (O ++ KX ++ KY ++ Lf ++ Rg).count κ → κ < b := fun h => hlt κ (List.count_pos_iff.mp h)
  have l2 : 0 < (O ++ KX ++ KY ++ Lf ++ Rg).count (κ - b) → κ - b < b :=
    fun h => hlt _ (List.count_pos_iff.mp h)
  have cA' : 0 < A.count κ → 0 < KX.count κ ∨ (b ≤ κ ∧ 0 < KX.count (κ - b)) ∨ κ = 2 * b ∨ 0 < Lf.count κ ∨
      (F₀ ≤ κ ∧ κ < F₁) := by
    intro h
    rcases cA κ (List.count_pos_iff.mp h) with h | h | h | h | h
    · exact Or.inl (List.count_pos_iff.mpr h)
    · exact Or.inr (Or.inl ⟨h.1, List.count_pos_iff.mpr h.2⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.count_pos_iff.mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have cB' : 0 < B.count κ → 0 < KY.count κ ∨ (b ≤ κ ∧ 0 < KY.count (κ - b)) ∨ (2 * b + 1 ≤ κ ∧ κ < F₀) ∨
      0 < Rg.count κ ∨ F₁ ≤ κ := by
    intro h
    rcases cB κ (List.count_pos_iff.mp h) with h | h | h | h | h
    · exact Or.inl (List.count_pos_iff.mpr h)
    · exact Or.inr (Or.inl ⟨h.1, List.count_pos_iff.mpr h.2⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (List.count_pos_iff.mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  simp only [List.count_append] at h1 h2 l1 l2 ⊢
  omega

/-! ## The keys after the move -/

namespace Record

variable {r : Record} {d : ℕ}

/-- The keys of the vertex trees other than those of `x` and `y`. -/
def sbOtherVKeys (r : Record) (d : ℕ) : List ℕ :=
  (((List.range r.vertexTrees.length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy)).map
    fun k => r.vertexTrees.getD k (0, .equality .nil)).flatMap fun v => v.2.keys

/-- The keys of the surviving hanging trees. -/
def sbOtherSKeys (r : Record) (d : ℕ) : List ℕ :=
  (r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.flatMap fun f => f.2.keys

theorem rtrees_keys (R : Record) : R.rtrees.flatMap RTree.keys =
    R.vertexTrees.flatMap (fun v => v.2.keys) ++ R.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys := by
  show R.trees.flatMap RTree.keys = _
  simp only [Record.trees, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]

theorem leftRight_perm (fs : List (Bool × RTree)) :
    (fs.flatMap fun f => f.2.keys).Perm (leftKeys fs ++ rightKeys fs) := by
  have h := (List.filter_append_perm (fun f : Bool × RTree => !f.1) fs).flatMap_right fun f => f.2.keys
  rw [List.flatMap_append] at h
  simp only [Bool.not_not] at h
  exact h.symm

section Shape

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

omit hI in
/-- **The keys of the record before the move, by parts**: the other vertex trees, the surviving hanging trees, the
trees of `x` and `y`, the trees of the left side and of the right side of `J I`. -/
theorem sb_old_keys_perm : (r.rtrees.flatMap RTree.keys).Perm (sbOtherVKeys r d ++ sbOtherSKeys r d ++
    (r.sbX d).keys ++ (r.sbY d).keys ++ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
    rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) := by
  rw [rtrees_keys]
  have hv := flatMap_perm_two r.vertexTrees (fun v => v.2.keys) (0, .equality .nil) h.ix_lt h.iy_lt h.ix_ne
  have hs : (r.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys).Perm
      (sbOtherSKeys r d ++ (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
        rightKeys ((r.sbParts d).J ++ (r.sbParts d).I))) := by
    have h₁ := ((List.filter_append_perm (fun s : ℕ × List (Bool × RTree) => ubKeep r.graph d s.1)
      r.stretches).flatMap_right fun s => s.2.flatMap fun f => f.2.keys).symm
    rw [List.flatMap_append] at h₁
    refine h₁.trans (List.Perm.append_left _ ?_)
    have e : ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap fun s => s.2.flatMap fun f => f.2.keys) =
        ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).flatMap fun f => f.2.keys := by
      rw [List.flatMap_assoc]
    rw [e]
    exact (h.removed.flatMap_right _).trans (leftRight_perm _)
  refine (hv.append hs).trans (perm_of_count fun x => ?_)
  simp only [sbOtherVKeys, Record.sbX, Record.sbY, List.count_append]
  omega

omit hI in
/-- **The keys of the record after the move, by parts**: the other vertex trees, the surviving hanging trees and the
two normal forms. -/
theorem sb_new_keys_perm : ((r.sb d).rtrees.flatMap RTree.keys).Perm (sbOtherVKeys r d ++ sbOtherSKeys r d ++
    (r.sbParts d).nx.1.keys ++ (r.sbParts d).ny.1.keys) := by
  rw [rtrees_keys, Record.sb_vertexTrees, Record.sb_stretches]
  set V := r.vertexTrees
  set V' := (V.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, (r.sbParts d).nx.1)).set (r.sbParts d).iy
    ((r.sbParts d).vy.1.1, (r.sbParts d).ny.1) with hV'
  have hl : V'.length = V.length := by simp [hV']
  have hv := flatMap_perm_two V' (fun v => v.2.keys) (0, .equality .nil) (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have hgx : V'.getD (r.sbParts d).ix (0, .equality .nil) = ((r.sbParts d).vx.1.1, (r.sbParts d).nx.1) := by
    rw [hV', list_getD_set_ne _ _ _ h.ix_ne.symm, List.getD_eq_getElem _ _ (by simpa using h.ix_lt),
      List.getElem_set_self]
  have hgy : V'.getD (r.sbParts d).iy (0, .equality .nil) = ((r.sbParts d).vy.1.1, (r.sbParts d).ny.1) := by
    rw [hV', List.getD_eq_getElem _ _ (by simpa using h.iy_lt), List.getElem_set_self]
  have hgo : ∀ k, k ≠ (r.sbParts d).ix → k ≠ (r.sbParts d).iy →
      V'.getD k (0, .equality .nil) = V.getD k (0, .equality .nil) := by
    intro k h₁ h₂
    rw [hV', list_getD_set_ne _ _ _ (Ne.symm h₂), list_getD_set_ne _ _ _ (Ne.symm h₁)]
  have ho : (((List.range V'.length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy)).map
      fun k => V'.getD k (0, .equality .nil)).flatMap (fun v => v.2.keys) = sbOtherVKeys r d := by
    rw [hl, sbOtherVKeys]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact hgo k hk.2.1 hk.2.2
  rw [hgx, hgy, ho] at hv
  have e₁ : ((V'.map fun v => (rankBelow (ubKeep r.graph d) v.1, v.2)).flatMap fun v => v.2.keys) =
      V'.flatMap fun v => v.2.keys := by simp [List.flatMap_map]
  have e₂ : (((r.stretches.filter fun s => ubKeep r.graph d s.1).map
      fun s => (rankBelow (ubKeep r.graph d) s.1, s.2)).flatMap fun s => s.2.flatMap fun f => f.2.keys) =
      sbOtherSKeys r d := by simp [sbOtherSKeys, List.flatMap_map]
  rw [e₁, e₂]
  refine (hv.append_right _).trans (perm_of_count fun x => ?_)
  simp only [List.count_append]
  omega

/-- The old keys, by parts, are distinct and below the bound. -/
theorem sb_old_parts : (sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++
    leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup ∧
    ∀ κ ∈ sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++
      leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I),
      κ < r.sbKeyBound := by
  have hp := sb_old_keys_perm h
  refine ⟨hp.nodup_iff.mp hI.keysNodup, fun κ hκ => ?_⟩
  obtain ⟨t, ht, hκt⟩ := List.mem_flatMap.mp (hp.symm.subset hκ)
  exact r.keys_lt_sbKeyBound t ht κ hκt

/-- **The keys of the new tree at `x` before its normal form**: distinct, below the fresh key, and each a key of the
old tree of `x`, one moved by `b`, the key `2b` or a key of a tree of the left side. -/
theorem sb_pre_x_keys :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys.Nodup ∧
    ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys,
      κ ∈ (r.sbX d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbX d).keys) ∨ κ = 2 * r.sbKeyBound ∨
        κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  set b := r.sbKeyBound
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX
  have hvx : (r.sbParts d).vx = sbRerootAt r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) := rfl
  rw [← hvx] at h₂
  have hX : (r.sbX d).keys = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys := rfl
  rw [← hX] at h₁
  have hxg := xgR_keys_subperm (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have hxg' : (r.sbParts d).xg = xgR (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  rw [← hxg'] at hxg
  have hcount := RTree.keys_count_substCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2
  rw [h.cornerP] at hcount
  have mem : ∀ κ, κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).keys ↔ κ ∈ (r.sbParts d).vx.1.2.keys ∨ κ ∈ (r.sbParts d).xg.keys := by
    intro κ
    rw [← List.count_pos_iff, hcount, ← List.count_pos_iff, ← List.count_pos_iff]
    omega
  refine ⟨?_, fun κ hκ => ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro κ
    rw [hcount, one_mul, h₂.count_eq, List.count_append, count_map_add]
    have c₁ := h₁.count_eq κ
    have c₁' := h₁.count_eq (κ - b)
    have cg := hxg.count_le κ
    rw [List.count_cons] at cg
    have n₁ := List.nodup_iff_count_le_one.mp hnd κ
    have n₂ := List.nodup_iff_count_le_one.mp hnd (κ - b)
    have lt₁ : 0 < (r.sbX d).keys.count κ → κ < b := fun hc =>
      hlt κ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.count_pos_iff.mp hc)))))
    have lt₂ : 0 < (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ → κ < b := fun hc =>
      hlt κ (by simp only [List.mem_append]; exact Or.inl (Or.inr (List.count_pos_iff.mp hc)))
    have lt₃ : 0 < (r.sbX d).keys.count (κ - b) → κ - b < b := fun hc =>
      hlt _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.count_pos_iff.mp hc)))))
    simp only [List.count_append] at c₁ c₁' n₁ n₂
    by_cases hb : b ≤ κ
    · simp only [hb, ↓reduceIte]
      split_ifs at cg with hk
      · have := beq_iff_eq.mp hk
        omega
      · omega
    · simp only [hb, ↓reduceIte]
      split_ifs at cg with hk
      · have := beq_iff_eq.mp hk
        omega
      · omega
  · rcases (mem κ).mp hκ with hv | hg
    · rcases List.mem_append.mp (h₂.subset hv) with h' | h'
      · exact Or.inl (h₁.symm.subset (List.mem_append_left _ h'))
      · obtain ⟨κ', hκ', rfl⟩ := List.mem_map.mp h'
        exact Or.inr (Or.inl ⟨by omega, by simpa using h₁.symm.subset (List.mem_append_right _ hκ')⟩)
    · rcases List.mem_cons.mp (hxg.subset hg) with rfl | h'
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr h'))

/-- **The keys of the new tree at `y` before its normal form**: distinct, and each a key of the old tree of `y`, one
moved by `b`, a key of the graft from `2b + 1` on, or a key of a tree of the right side. -/
theorem sb_pre_y_keys :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys.Nodup ∧
    ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys,
      κ ∈ (r.sbY d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbY d).keys) ∨
        (2 * r.sbKeyBound + 1 ≤ κ ∧ κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ∨
        κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  set b := r.sbKeyBound
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph b (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY
  have hvy : (r.sbParts d).vy = sbRerootAt r.graph b (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) := rfl
  rw [← hvy] at h₂
  have hY : (r.sbY d).keys = (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys := rfl
  rw [← hY] at h₁
  set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
  have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
  have hyg' : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 := rfl
  rw [← hyg'] at hyg
  have hksn : ks.Nodup := List.nodup_range.map fun i j hij => by simpa using hij
  have hksm : ∀ κ, 0 < ks.count κ → 2 * b + 1 ≤ κ ∧ κ < 2 * b + 1 + (r.sbParts d).sL.1.length := by
    intro κ hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp hc)
    have := List.mem_range.mp hi
    omega
  have hcount := RTree.keys_count_substCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2
  rw [h.cornerQ] at hcount
  have mem : ∀ κ, κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).keys ↔ κ ∈ (r.sbParts d).vy.1.2.keys ∨ κ ∈ (r.sbParts d).yg.keys := by
    intro κ
    rw [← List.count_pos_iff, hcount, ← List.count_pos_iff, ← List.count_pos_iff]
    omega
  refine ⟨?_, fun κ hκ => ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro κ
    rw [hcount, one_mul, h₂.count_eq, List.count_append, count_map_add]
    have c₁ := h₁.count_eq κ
    have c₁' := h₁.count_eq (κ - b)
    have cg := hyg.count_le κ
    rw [List.count_append] at cg
    have kk := List.nodup_iff_count_le_one.mp hksn κ
    have km := hksm κ
    have n₁ := List.nodup_iff_count_le_one.mp hnd κ
    have n₂ := List.nodup_iff_count_le_one.mp hnd (κ - b)
    have lt₁ : 0 < (r.sbY d).keys.count κ → κ < b := fun hc =>
      hlt κ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr (List.count_pos_iff.mp hc))))
    have lt₂ : 0 < (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ → κ < b := fun hc =>
      hlt κ (by simp only [List.mem_append]; exact Or.inr (List.count_pos_iff.mp hc))
    have lt₃ : 0 < (r.sbY d).keys.count (κ - b) → κ - b < b := fun hc =>
      hlt _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr (List.count_pos_iff.mp hc))))
    simp only [List.count_append] at c₁ c₁' n₁ n₂
    by_cases hb : b ≤ κ
    · simp only [hb, ↓reduceIte]; omega
    · simp only [hb, ↓reduceIte]; omega
  · rcases (mem κ).mp hκ with hv | hg
    · rcases List.mem_append.mp (h₂.subset hv) with h' | h'
      · exact Or.inl (h₁.symm.subset (List.mem_append_left _ h'))
      · obtain ⟨κ', hκ', rfl⟩ := List.mem_map.mp h'
        exact Or.inr (Or.inl ⟨by omega, by simpa using h₁.symm.subset (List.mem_append_right _ hκ')⟩)
    · rcases List.mem_append.mp (hyg.subset hg) with h' | h'
      · exact Or.inr (Or.inr (Or.inl (hksm κ (List.count_pos_iff.mpr h'))))
      · exact Or.inr (Or.inr (Or.inr h'))

/-- **The keys of the trees after the shaded bigon are distinct.** -/
theorem sb_keysNodup : ((r.sb d).rtrees.flatMap RTree.keys).Nodup := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hlt' : ∀ κ, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ < b := by
    intro κ hκ
    refine hlt κ ?_
    simp only [List.mem_append]
    tauto
  have hXlt : ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).keys, κ < F₀ := by
    intro κ hκ
    rcases hXm κ hκ with h' | h' | h' | h'
    · have := hlt' κ (Or.inl h'); omega
    · have := hlt' _ (Or.inl h'.2); omega
    · omega
    · have := hlt' κ (Or.inr (Or.inr (Or.inl h'))); omega
  obtain ⟨nA, cA, hF₁⟩ := RTree.norm_keys _ ((r.sbParts d).sLL.2, F₀) hXn hXlt
  have hnx : (r.sbParts d).nx = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, F₀) := rfl
  rw [← hnx] at nA cA hF₁
  have hYlt : ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).keys, κ < (r.sbParts d).nx.2.1.2 := by
    intro κ hκ
    have : F₀ ≤ (r.sbParts d).nx.2.1.2 := hF₁
    rcases hYm κ hκ with h' | h' | h' | h'
    · have := hlt' κ (Or.inr (Or.inl h')); omega
    · have := hlt' _ (Or.inr (Or.inl h'.2)); omega
    · omega
    · have := hlt' κ (Or.inr (Or.inr (Or.inr h'))); omega
  obtain ⟨nB, cB, -⟩ := RTree.norm_keys _ (r.sbParts d).nx.2.1 hYn hYlt
  have hny : (r.sbParts d).ny = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).norm (r.sbParts d).nx.2.1 := rfl
  rw [← hny] at nB cB
  refine (sb_new_keys_perm h).nodup_iff.mpr (keys_assemble hnd hlt (by omega) hF₁ nA nB (fun κ hκ => ?_)
    (fun κ hκ => ?_))
  · rcases cA κ hκ with h' | h'
    · rcases hXm κ h' with h'' | h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr (Or.inl h''))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h'')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · rcases cB κ hκ with h' | h'
    · rcases hYm κ h' with h'' | h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr (Or.inl h''))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h'')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h'.1)))

/-- **The keys of the trees after the shaded bigon with its forms are distinct.** -/
theorem sbF_keysNodup (ops : KitFormOps K Kt letters bank Gen) :
    ((r.sbF d ops).rtrees.flatMap RTree.keys).Nodup :=
  sb_keysNodup hI h

end Shape

end Record

end SymPlGH.Paper.Section14Record
