module

public import SymPlGH.Hardness.Sorted.CyclesLadderNet
public import SymPlGH.Hardness.Sorted.PolynomialsFactor
public import SymPlGH.Hardness.Sorted.CyclesMirror

/-!
# Ladder networks are cycle-connected

The factorization of plane networks (`Net.factorization_of_cycleConnected`)
needs every link on a cycle with another link and the links connected
under lying on a common cycle. For a network with one constraint
(`LNet`) every cycle through the constraint enters and leaves it by two
legs (`HCyc`: the legs `q` then `p`, the variables in between, the inner
links joining them). The collars of `LNet.extend` lift these cycles by
inserting the new variables next to the constraint, and each rung lies on
the triangle of the constraint and its two ends. Starting from all legs
at one variable, every ladder with at least two legs is cycle-connected
(`cycleConnected_ladderP`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open scoped Classical

variable {n : ℕ}

namespace LNet

variable (L : LNet n)

/-- An inner link joins two variables. -/
def JoinsIn (b : L.Inner) (x y : L.V) : Prop := (L.src b = x ∧ L.tgt b = y) ∨ (L.src b = y ∧ L.tgt b = x)

/-- **A cycle through the constraint**: out by the leg `q`, through the
variables `vs` joined by the inner links `mid`, back by the leg `p`. -/
structure HCyc where
  q : Fin n
  p : Fin n
  vs : List L.V
  mid : List L.Inner
  hqp : q ≠ p
  len : mid.length + 1 = vs.length
  vnodup : vs.Nodup
  mnodup : mid.Nodup
  first : L.legTgt q = vs[0]'(by omega)
  last : L.legTgt p = vs[mid.length]'(by omega)
  chain : ∀ (t : ℕ) (h : t < mid.length), L.JoinsIn mid[t] (vs[t]'(by omega)) (vs[t + 1]'(by omega))

namespace HCyc

variable {L} (C : L.HCyc)

/-- The vertices of the cycle: the constraint, then the variables. -/
def vtx (t : Fin (C.mid.length + 2)) : Unit ⊕ L.V :=
  if h : t.val = 0 then .inl () else .inr (C.vs[t.val - 1]'(by have := C.len; omega))

/-- The links of the cycle: the leg `q`, the inner links, the leg `p`. -/
def lnk (t : Fin (C.mid.length + 2)) : Fin n ⊕ L.Inner :=
  if h0 : t.val = 0 then .inl C.q else if h : t.val ≤ C.mid.length then .inr (C.mid[t.val - 1]'(by omega))
    else .inl C.p

/-- The vertices of a ladder cycle are distinct. -/
theorem vtx_inj : Function.Injective C.vtx := by
  intro s t h
  unfold vtx at h
  apply Fin.ext
  split_ifs at h with hs ht ht <;>
    first
    | omega
    | (have := (C.vnodup.getElem_inj_iff).mp (Sum.inr_injective h); omega)

/-- The links of a ladder cycle are distinct. -/
theorem lnk_inj : Function.Injective C.lnk := by
  intro s t h
  unfold lnk at h
  apply Fin.ext
  have hqp := C.hqp
  have hs := s.2
  have ht := t.2
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;>
    first
    | omega
    | (simp at h; first | exact absurd h hqp | exact absurd h.symm hqp | omega)
    | (have := (C.mnodup.getElem_inj_iff).mp (Sum.inr_injective h); omega)

/-- Consecutive vertices of a ladder cycle are joined by the corresponding link. -/
theorem joins (t : Fin (C.mid.length + 2)) : L.net.Joins (C.lnk t) (C.vtx t) (C.vtx (Net.nxt t)) := by
  rcases t with ⟨t, ht⟩
  have hlen := C.len
  by_cases h0 : t = 0
  · subst h0
    have e1 : Net.nxt (⟨0, ht⟩ : Fin (C.mid.length + 2)) = ⟨1, by omega⟩ :=
      Fin.ext (by simp only [Net.nxt]; exact Nat.mod_eq_of_lt (by omega))
    rw [e1]
    left
    simp only [lnk, vtx, ↓reduceDIte, one_ne_zero, Nat.sub_self]
    exact ⟨rfl, by simp only [net, Sum.elim_inl]; rw [C.first]⟩
  · by_cases hm : t ≤ C.mid.length
    · have e1 : Net.nxt (⟨t, ht⟩ : Fin (C.mid.length + 2)) = ⟨t + 1, by omega⟩ :=
        Fin.ext (by simp only [Net.nxt]; exact Nat.mod_eq_of_lt (by omega))
      rw [e1]
      simp only [lnk, vtx, h0, hm, ↓reduceDIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
      have hc := C.chain (t - 1) (by omega)
      simp only [Nat.sub_add_cancel (show 1 ≤ t by omega)] at hc
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        constructor
        · simp only [net, Sum.elim_inr]
          rw [h1]
        · simp only [net, Sum.elim_inr]
          rw [h2]
      · right
        constructor
        · simp only [net, Sum.elim_inr]
          rw [h1]
        · simp only [net, Sum.elim_inr]
          rw [h2]
    · have ht' : t = C.mid.length + 1 := by omega
      subst ht'
      have e1 : Net.nxt (⟨C.mid.length + 1, ht⟩ : Fin (C.mid.length + 2)) = ⟨0, by omega⟩ :=
        Fin.ext (by simp only [Net.nxt]; exact Nat.mod_self _)
      rw [e1]
      right
      simp only [lnk, vtx, h0, hm, ↓reduceDIte, Nat.add_sub_cancel]
      exact ⟨rfl, by simp only [net, Sum.elim_inl]; rw [C.last]⟩

/-- The cycle of the network. -/
def toCycle : L.net.Cycle :=
  ⟨C.mid.length + 2, by omega, C.vtx, C.lnk, C.vtx_inj, C.lnk_inj, C.joins⟩

/-- Two distinct links of a ladder cycle lie on a common cycle. -/
theorem on_cycle {a b : Fin n ⊕ L.Inner} (ha : ∃ t, C.lnk t = a) (hb : ∃ t, C.lnk t = b)
    (hab : a ≠ b) : L.net.OnCycle a b := by
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨t', rfl⟩ := hb
  exact ⟨C.toCycle, t, t', fun h => hab (by rw [h]), rfl, rfl⟩

end HCyc

/-- Cycles through the constraint between any two legs, and through every
inner link. -/
def Good : Prop :=
  (∀ q p : Fin n, q ≠ p → ∃ C : L.HCyc, C.q = q ∧ C.p = p) ∧ ∀ b : L.Inner, ∃ C : L.HCyc, b ∈ C.mid

/-- In `Fin n` with `n ≥ 2`, every element has a different one. -/
theorem exists_ne (hn : 2 ≤ n) (k : Fin n) : ∃ k' : Fin n, k ≠ k' := by
  by_cases h : k.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by rw [e])⟩

section Extend

variable {X : Type} [Fintype X] (rung : X → Fin n × Fin n)

/-- The new variable of a collar on the leg `k`. -/
abbrev newVar (k : Fin n) : (L.extend X rung).V := Sum.inr k
/-- An old variable in a collar. -/
abbrev oldVar (v : L.V) : (L.extend X rung).V := Sum.inl v
/-- The old leg `k` as an inner link of a collar. -/
abbrev oldLeg (k : Fin n) : (L.extend X rung).Inner := Sum.inl (Sum.inl k)
/-- An old inner link in a collar. -/
abbrev oldIn (b : L.Inner) : (L.extend X rung).Inner := Sum.inl (Sum.inr b)
/-- A rung of a collar. -/
abbrev rungIn (x : X) : (L.extend X rung).Inner := Sum.inr x

/-- The new variables of the extended ladder are injective. -/
theorem newVar_inj : Function.Injective (L.newVar rung) := fun _ _ h => Sum.inr_injective h
/-- The embedding of old variables into the extended ladder is injective. -/
theorem oldVar_inj : Function.Injective (L.oldVar rung) := fun _ _ h => Sum.inl_injective h
/-- The embedding of old legs into the extended ladder is injective. -/
theorem oldLeg_inj : Function.Injective (L.oldLeg rung) :=
  fun _ _ h => Sum.inl_injective (Sum.inl_injective h)
/-- The embedding of old inner links into the extended ladder is injective. -/
theorem oldIn_inj : Function.Injective (L.oldIn rung) :=
  fun _ _ h => Sum.inr_injective (Sum.inl_injective h)
/-- New variables of the extended ladder are distinct from old ones. -/
theorem newVar_ne_oldVar (k : Fin n) (v : L.V) : L.newVar rung k ≠ L.oldVar rung v :=
  fun h => Sum.inr_ne_inl h
/-- Old legs and old inner links of the extended ladder are distinct. -/
theorem oldLeg_ne_oldIn (k : Fin n) (b : L.Inner) : L.oldLeg rung k ≠ L.oldIn rung b :=
  fun h => Sum.inl_ne_inr (Sum.inl_injective h)

/-- In the extension, each old leg joins the new variable to the old target. -/
theorem joinsIn_oldLeg (k : Fin n) :
    (L.extend X rung).JoinsIn (L.oldLeg rung k) (L.newVar rung k) (L.oldVar rung (L.legTgt k)) :=
  Or.inl ⟨rfl, rfl⟩

/-- In the extension, each old inner link joins the images of its old ends. -/
theorem joinsIn_oldIn {b : L.Inner} {x y : L.V} (h : L.JoinsIn b x y) :
    (L.extend X rung).JoinsIn (L.oldIn rung b) (L.oldVar rung x) (L.oldVar rung y) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp [extend, oldIn, oldVar, h1], by simp [extend, oldIn, oldVar, h2]⟩
  · exact Or.inr ⟨by simp [extend, oldIn, oldVar, h1], by simp [extend, oldIn, oldVar, h2]⟩

/-- In the extension, each rung joins its two new variables. -/
theorem joinsIn_rungIn (x : X) :
    (L.extend X rung).JoinsIn (L.rungIn rung x) (L.newVar rung (rung x).1)
      (L.newVar rung (rung x).2) :=
  Or.inl ⟨rfl, rfl⟩

/-- Joining is symmetric. -/
theorem joinsIn_symm {M : LNet n} {b : M.Inner} {x y : M.V} (h : M.JoinsIn b x y) :
    M.JoinsIn b y x := h.symm

variable {L} in
/-- **A cycle through the constraint lifted through a collar.** -/
def HCyc.lift (C : L.HCyc) : (L.extend X rung).HCyc where
  q := C.q
  p := C.p
  vs := L.newVar rung C.q :: (C.vs.map (L.oldVar rung) ++ [L.newVar rung C.p])
  mid := L.oldLeg rung C.q :: (C.mid.map (L.oldIn rung) ++ [L.oldLeg rung C.p])
  hqp := C.hqp
  len := by
    have := C.len
    simp only [List.length_cons, List.length_append, List.length_map]
    omega
  vnodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or, not_exists, not_and]
      exact ⟨fun v _ h => L.newVar_ne_oldVar rung _ _ h.symm,
        fun h => C.hqp (L.newVar_inj rung h)⟩
    · refine List.Nodup.append (C.vnodup.map (L.oldVar_inj rung)) (List.nodup_singleton _) ?_
      simp only [List.disjoint_singleton, List.mem_map, not_exists, not_and]
      exact fun v _ h => L.newVar_ne_oldVar rung _ _ h.symm
  mnodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or, not_exists, not_and]
      exact ⟨fun b _ h => L.oldLeg_ne_oldIn rung _ _ h.symm,
        fun h => C.hqp (L.oldLeg_inj rung h)⟩
    · refine List.Nodup.append (C.mnodup.map (L.oldIn_inj rung)) (List.nodup_singleton _) ?_
      simp only [List.disjoint_singleton, List.mem_map, not_exists, not_and]
      exact fun b _ h => L.oldLeg_ne_oldIn rung _ _ h.symm
  first := rfl
  last := by
    have := C.len
    simp only [List.length_cons, List.length_append, List.length_map]
    rw [List.getElem_cons_succ, List.getElem_append_right (by simp <;> omega)]
    simp
    rfl
  chain := by
    intro t ht
    have hlen := C.len
    have ht2 : t ≤ C.mid.length + 1 := by simpa using ht
    rcases t with _ | t
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp <;> omega)]
      simp only [List.getElem_map]
      rw [← C.first]
      exact L.joinsIn_oldLeg rung C.q
    · simp only [List.getElem_cons_succ]
      by_cases hm : t < C.mid.length
      · rw [List.getElem_append_left (by simp <;> omega), List.getElem_append_left (by simp <;> omega),
          List.getElem_append_left (by simp <;> omega)]
        simp only [List.getElem_map]
        exact L.joinsIn_oldIn rung (C.chain t hm)
      · have ht' : t = C.mid.length := by omega
        subst ht'
        rw [List.getElem_append_right (by simp <;> omega), List.getElem_append_left (by simp <;> omega),
          List.getElem_append_right (by simp <;> omega)]
        simp only [List.getElem_map, List.length_map, Nat.sub_self, List.getElem_singleton]
        rw [← C.last]
        exact joinsIn_symm (L.joinsIn_oldLeg rung C.p)

/-- The triangle of a rung. -/
def rungCyc (x : X) (hx : (rung x).1 ≠ (rung x).2) : (L.extend X rung).HCyc where
  q := (rung x).1
  p := (rung x).2
  vs := [L.newVar rung (rung x).1, L.newVar rung (rung x).2]
  mid := [L.rungIn rung x]
  hqp := hx
  len := rfl
  vnodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, and_true]
    exact fun h => hx (L.newVar_inj rung h)
  mnodup := List.nodup_singleton _
  first := rfl
  last := rfl
  chain := by
    intro t ht
    simp only [List.length_singleton] at ht
    have : t = 0 := by omega
    subst this
    exact L.joinsIn_rungIn rung x

/-- **Collars keep a network good.** -/
theorem good_extend (hn : 2 ≤ n) (hG : L.Good) (hr : ∀ x, (rung x).1 ≠ (rung x).2) :
    (L.extend X rung).Good := by
  refine ⟨fun q p hqp => ?_, fun b => ?_⟩
  · obtain ⟨C, rfl, rfl⟩ := hG.1 q p hqp
    exact ⟨C.lift rung, rfl, rfl⟩
  · rcases b with (k | b) | x
    · obtain ⟨k', hk⟩ := exists_ne hn k
      obtain ⟨C, rfl, -⟩ := hG.1 k k' hk
      exact ⟨C.lift rung, List.mem_cons_self⟩
    · obtain ⟨C, hb⟩ := hG.2 b
      exact ⟨C.lift rung, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem (f := L.oldIn rung) hb))⟩
    · exact ⟨L.rungCyc rung x (hr x), List.mem_singleton_self _⟩

end Extend

end LNet

/-! ### The one-constraint and the gluing networks -/

end SymPlGH.Hardness.Sorted.Cycles
