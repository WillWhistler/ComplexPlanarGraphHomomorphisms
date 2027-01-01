module

public import SymPlGH.Paper.Section14RecordDenotes
public import SymPlGH.Paper.Section14RecordP1Bits

/-!
# The line of a tree computed on its tokens (proof of Lemma 14.22)

The line of a tree of a record, from the tables of the nodes of the program (`gEvalT`), is computed by one step
function on the tokens of the tree (`TreeEval.step`), with a stack of open equality tensors and crossings: a token
opens a node; a finished value returns to the open node above it; a readout leaf peels its absorbed crossings along
the program and then applies their tables to the line of its readout. From the tokens of a tree, the steps reach the
line of the tree (`run_code`), in a number of steps linear in the tokens and the depths of the readouts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

namespace TreeEval

/-- The two tables of a node: of its string and of its dual. -/
abbrev Pair := List ℕ × List ℕ

/-- **The data of the evaluation**: the tables of the nodes of the program, the tables off the program, the line of the
empty product, the table of an equality tensor, the lines of the readouts, and the program. -/
structure Ctx where
  tabs : List Pair
  idP : Pair
  unitS : ℕ
  copyS : ℕ → ℕ → ℕ
  decS : ℕ → ℕ
  ws : WordProgram

variable (c : Ctx)

/-- The entry of a table at a line. -/
def tabAt (tab : List ℕ) (i : ℕ) : ℕ := tab.getD i 0

/-- The table of a node: of its string, or of its dual. -/
def tabOf (p : ℕ) (dual : Bool) : List ℕ := if dual then (c.tabs.getD p c.idP).2 else (c.tabs.getD p c.idP).1

/-- The absorbed crossings of a readout leaf as nodes of the program. -/
def gPeel (ws : WordProgram) : ℕ → ℕ → List ℕ × ℕ
  | p, 0 => ([], p)
  | p, d + 1 =>
    match nodeAt ws p with
    | .cat l x =>
      match nodeAt ws l with
      | .cat _ z => (x :: (gPeel ws z d).1, (gPeel ws z d).2)
      | _ => ([], p)
    | _ => ([], p)

mutual
/-- **The line of a tree.** -/
def gEvalT : RTree → ℕ
  | .equality cs => gEvalF cs c.unitS
  | .crossing _ p inv ch => tabAt (tabOf c p (!inv)) (gEvalT ch)
  | .readout _ k p d => (gPeel c.ws p d).1.foldr (fun x acc => tabAt (tabOf c x true) acc) (c.decS k)
  | .corner _ => c.unitS

/-- The line of the trees of a forest in front of a line. -/
def gEvalF : RForest → ℕ → ℕ
  | .nil, acc => acc
  | .cons t rest, acc => gEvalF rest (c.copyS (gEvalT t) acc)
end

/-! ## The machine -/

/-- **The state of the evaluation**: the tokens left, the open nodes (`(0, r, a)` an equality tensor with `r` trees
left and the line `a` so far, `(1, p, i)` a crossing by the node `p` with orientation `i`), the mode (`0` reading
tokens, `1` peeling, `2` applying the peeled tables) with its registers, the peeled nodes, a finished line, and the
answer. -/
structure St where
  rest : List ℕ
  stack : List (ℕ × ℕ × ℕ)
  mode : ℕ
  p : ℕ
  d : ℕ
  v : ℕ
  xs : List ℕ
  pend : Option ℕ
  res : Option ℕ

/-- The step of a finished line returning to the open nodes. -/
def retStep (s : St) (v : ℕ) : St :=
  match s.stack with
  | [] => { s with pend := none, res := some v }
  | (f, r, a) :: S =>
    if f = 0 then
      if r ≤ 1 then { s with stack := S, pend := some (c.copyS v a) }
      else { s with stack := (0, r - 1, c.copyS v a) :: S, pend := none }
    else { s with stack := S, pend := some (tabAt (tabOf c r (a == 0)) v) }

/-- The step of peeling. -/
def peelStep (s : St) : St :=
  if s.d = 0 then { s with mode := 2 } else
    match nodeAt c.ws s.p with
    | .cat l x =>
      match nodeAt c.ws l with
      | .cat _ z => { s with p := z, d := s.d - 1, xs := x :: s.xs }
      | _ => { s with mode := 2 }
    | _ => { s with mode := 2 }

/-- The step of applying a peeled table. -/
def applyStep (s : St) : St :=
  match s.xs with
  | [] => { s with mode := 0, pend := some s.v }
  | x :: xs => { s with v := tabAt (tabOf c x true) s.v, xs := xs }

/-- The step of reading a token. -/
def tokenStep (s : St) : St :=
  match s.rest with
  | [] => s
  | t :: R =>
    if t = 0 then
      if R.getD 0 0 = 0 then { s with rest := R.drop 1, pend := some c.unitS }
      else { s with rest := R.drop 1, stack := (0, R.getD 0 0, c.unitS) :: s.stack }
    else if t = 1 then { s with rest := R.drop 3, stack := (1, R.getD 1 0, R.getD 2 0) :: s.stack }
    else if t = 2 then
      { s with rest := R.drop 4, mode := 1, p := R.getD 2 0, d := R.getD 3 0, v := c.decS (R.getD 1 0), xs := [] }
    else { s with rest := R.drop 1, pend := some c.unitS }

/-- **One step of the evaluation.** -/
def step (s : St) : St :=
  match s.pend with
  | some v => retStep c s v
  | none => if s.mode = 1 then peelStep c s else if s.mode = 2 then applyStep c s else tokenStep c s

/-! ## The steps reach the line of the tree -/

/-- A state reaches another in at most `m` steps. -/
def Reaches (s s' : St) (m : ℕ) : Prop := ∃ k ≤ m, (step c)^[k] s = s'

theorem Reaches.trans {c : Ctx} {s s' s'' : St} {m m' : ℕ} (h : Reaches c s s' m) (h' : Reaches c s' s'' m') :
    Reaches c s s'' (m + m') := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨k', hk', rfl⟩ := h'
  exact ⟨k' + k, by omega, by rw [Function.iterate_add_apply]⟩

theorem Reaches.one (s : St) : Reaches c s (step c s) 1 := ⟨1, le_refl _, rfl⟩

theorem Reaches.trans_eq {c : Ctx} {s s' s'' : St} {m : ℕ} (h : Reaches c s s' m) (e : s' = s'') : Reaches c s s'' m :=
  e ▸ h

theorem Reaches.mono {c : Ctx} {s s' : St} {m m' : ℕ} (h : Reaches c s s' m) (hm : m ≤ m') : Reaches c s s' m' := by
  obtain ⟨k, hk, e⟩ := h
  exact ⟨k, hk.trans hm, e⟩

theorem Reaches.ofStep {s s' : St} (e : step c s = s') : Reaches c s s' 1 := ⟨1, le_refl _, e⟩

theorem Reaches.refl (s : St) : Reaches c s s 0 := ⟨0, le_refl _, rfl⟩

/-! ### Single steps -/

variable (R : List ℕ) (S : List (ℕ × ℕ × ℕ)) (p d v : ℕ) (xs : List ℕ)

theorem step_ret_nil (u : ℕ) : step c ⟨R, [], 0, p, d, v, xs, some u, none⟩ = ⟨R, [], 0, p, d, v, xs, none, some u⟩ :=
  rfl

theorem step_ret_last (u a : ℕ) : step c ⟨R, (0, 1, a) :: S, 0, p, d, v, xs, some u, none⟩ =
    ⟨R, S, 0, p, d, v, xs, some (c.copyS u a), none⟩ := by
  simp [step, retStep]

theorem step_ret_more (u a r : ℕ) (hr : 2 ≤ r) : step c ⟨R, (0, r, a) :: S, 0, p, d, v, xs, some u, none⟩ =
    ⟨R, (0, r - 1, c.copyS u a) :: S, 0, p, d, v, xs, none, none⟩ := by
  simp [step, retStep, show ¬ r ≤ 1 by omega]

theorem step_ret_cross (u q : ℕ) (inv : Bool) : step c ⟨R, (1, q, inv.toNat) :: S, 0, p, d, v, xs, some u, none⟩ =
    ⟨R, S, 0, p, d, v, xs, some (tabAt (tabOf c q (!inv)) u), none⟩ := by
  cases inv <;> simp [step, retStep]

theorem step_peel_zero : step c ⟨R, S, 1, p, 0, v, xs, none, none⟩ = ⟨R, S, 2, p, 0, v, xs, none, none⟩ := by
  simp [step, peelStep]

theorem step_peel_fail (dd : ℕ) (h : ∀ l x, nodeAt c.ws p = .cat l x → ∀ y z, nodeAt c.ws l ≠ .cat y z) :
    step c ⟨R, S, 1, p, dd + 1, v, xs, none, none⟩ = ⟨R, S, 2, p, dd + 1, v, xs, none, none⟩ := by
  simp only [step, peelStep, if_true, Nat.add_one_ne_zero, if_false]
  rcases h1 : nodeAt c.ws p with _ | _ | ⟨l, x⟩ | _ <;> simp only []
  rcases h2 : nodeAt c.ws l with _ | _ | ⟨y, z⟩ | _ <;> simp only []
  exact absurd h2 (h l x h1 y z)

theorem step_peel_cat (dd l x y z : ℕ) (h1 : nodeAt c.ws p = .cat l x) (h2 : nodeAt c.ws l = .cat y z) :
    step c ⟨R, S, 1, p, dd + 1, v, xs, none, none⟩ = ⟨R, S, 1, z, dd, v, x :: xs, none, none⟩ := by
  simp [step, peelStep, h1, h2]

theorem step_apply_nil : step c ⟨R, S, 2, p, d, v, [], none, none⟩ = ⟨R, S, 0, p, d, v, [], some v, none⟩ := by
  simp [step, applyStep]

theorem step_apply_cons (x : ℕ) : step c ⟨R, S, 2, p, d, v, x :: xs, none, none⟩ =
    ⟨R, S, 2, p, d, tabAt (tabOf c x true) v, xs, none, none⟩ := by
  simp [step, applyStep]

/-! ### Runs -/

theorem gPeel_length_le : ∀ (dd q : ℕ), (gPeel c.ws q dd).1.length ≤ dd
  | 0, _ => by simp [gPeel]
  | dd + 1, q => by
      simp only [gPeel]
      split
      · split
        · simp only [List.length_cons]; have := gPeel_length_le dd ‹_›; omega
        · simp
      · simp

/-- The peeling, from the node `p` with `d` steps left. -/
theorem reaches_peel (v : ℕ) : ∀ (dd q : ℕ) (xs : List ℕ), ∃ q' d', Reaches c ⟨R, S, 1, q, dd, v, xs, none, none⟩
      ⟨R, S, 2, q', d', v, (gPeel c.ws q dd).1.reverse ++ xs, none, none⟩ (dd + 1)
  | 0, q, xs => ⟨q, 0, ((Reaches.ofStep c (step_peel_zero c R S q v xs)).mono (by omega)).trans_eq (by simp [gPeel])⟩
  | dd + 1, q, xs => by
      by_cases hc : ∃ l x y z, nodeAt c.ws q = .cat l x ∧ nodeAt c.ws l = .cat y z
      · obtain ⟨l, x, y, z, h1, h2⟩ := hc
        obtain ⟨q', d', h⟩ := reaches_peel v dd z (x :: xs)
        refine ⟨q', d', ((Reaches.ofStep c (step_peel_cat c R S q v xs dd l x y z h1 h2)).trans h).mono
          (by omega) |>.trans_eq ?_⟩
        simp [gPeel, h1, h2]
      · have h : ∀ l x, nodeAt c.ws q = .cat l x → ∀ y z, nodeAt c.ws l ≠ .cat y z :=
          fun l x h1 y z h2 => hc ⟨l, x, y, z, h1, h2⟩
        refine ⟨q, dd + 1, ((Reaches.ofStep c (step_peel_fail c R S q v xs dd h)).mono (by omega)).trans_eq ?_⟩
        have : (gPeel c.ws q (dd + 1)).1 = [] := by
          simp only [gPeel]
          rcases h1 : nodeAt c.ws q with _ | _ | ⟨l, x⟩ | _ <;> simp only []
          rcases h2 : nodeAt c.ws l with _ | _ | ⟨y, z⟩ | _ <;> simp only []
          exact absurd h2 (h l x h1 y z)
        simp [this]

/-- The application of the peeled tables. -/
theorem reaches_apply (q dd : ℕ) : ∀ (xs : List ℕ) (v : ℕ), Reaches c ⟨R, S, 2, q, dd, v, xs, none, none⟩
      ⟨R, S, 0, q, dd, xs.foldl (fun acc x => tabAt (tabOf c x true) acc) v, [],
        some (xs.foldl (fun acc x => tabAt (tabOf c x true) acc) v), none⟩ (xs.length + 1)
  | [], v => Reaches.ofStep c (step_apply_nil c R S q dd v)
  | x :: xs, v => ((Reaches.ofStep c (step_apply_cons c R S q dd v xs x)).trans
      (reaches_apply q dd xs (tabAt (tabOf c x true) v))).mono (by simp; omega)

/-- The depths of the readouts of a tree. -/
def depthSum : RTree → ℕ
  | .equality cs => depthSumF cs
  | .crossing _ _ _ ch => depthSum ch
  | .readout _ _ _ dd => dd
  | .corner _ => 0
where
  /-- The depths of the readouts of a forest. -/
  depthSumF : RForest → ℕ
  | .nil => 0
  | .cons t rest => depthSum t + depthSumF rest

theorem RTree.one_le_code_length (t : RTree) : 1 ≤ t.code.length := by
  cases t <;> simp [RTree.code]

mutual
/-- **The tokens of a tree lead to its line**, returned to the open nodes below. -/
theorem reaches_code : ∀ (t : RTree) (R : List ℕ) (S : List (ℕ × ℕ × ℕ)) (p d v : ℕ),
    ∃ p' d' v', Reaches c ⟨t.code ++ R, S, 0, p, d, v, [], none, none⟩
      ⟨R, S, 0, p', d', v', [], some (gEvalT c t), none⟩ (4 * t.code.length + 2 * depthSum t - 1)
  | .equality .nil, R, S, p, d, v => by
      refine ⟨p, d, v, (Reaches.ofStep c ?_).mono (by simp [RTree.code]; omega)⟩
      simp [step, tokenStep, RTree.code, RForest.code, RForest.length, gEvalT, gEvalF]
  | .equality (.cons t rest), R, S, p, d, v => by
      have e : step c ⟨RTree.code (.equality (.cons t rest)) ++ R, S, 0, p, d, v, [], none, none⟩ =
          ⟨(RForest.cons t rest).code ++ R, (0, (RForest.cons t rest).length, c.unitS) :: S, 0, p, d, v, [],
            none, none⟩ := by
        simp [step, tokenStep, RTree.code, RForest.length]
      obtain ⟨p', d', v', h1⟩ := reaches_forest (.cons t rest) (by simp [RForest.length]) R S c.unitS p d v
      refine ⟨p', d', v', ((Reaches.ofStep c e).trans h1).mono ?_ |>.trans_eq (by simp [gEvalT])⟩
      simp only [RTree.code, depthSum, List.length_cons]
      omega
  | .crossing key q inv ch, R, S, p, d, v => by
      have e : step c ⟨RTree.code (.crossing key q inv ch) ++ R, S, 0, p, d, v, [], none, none⟩ =
          ⟨ch.code ++ R, (1, q, inv.toNat) :: S, 0, p, d, v, [], none, none⟩ := by
        simp [step, tokenStep, RTree.code]
      obtain ⟨p', d', v', h1⟩ := reaches_code ch R ((1, q, inv.toNat) :: S) p d v
      refine ⟨p', d', v', (((Reaches.ofStep c e).trans h1).trans
        (Reaches.ofStep c (step_ret_cross c R S p' d' v' [] _ q inv))).mono ?_ |>.trans_eq (by simp [gEvalT])⟩
      simp only [RTree.code, depthSum, List.length_cons]
      omega
  | .readout key k q dd, R, S, p, d, v => by
      have e : step c ⟨RTree.code (.readout key k q dd) ++ R, S, 0, p, d, v, [], none, none⟩ =
          ⟨R, S, 1, q, dd, c.decS k, [], none, none⟩ := by
        simp [step, tokenStep, RTree.code]
      obtain ⟨q', d', h1⟩ := reaches_peel c R S (c.decS k) dd q []
      have h2 := reaches_apply c R S q' d' ((gPeel c.ws q dd).1.reverse ++ []) (c.decS k)
      have hl := gPeel_length_le c dd q
      refine ⟨q', d', ((gPeel c.ws q dd).1.reverse ++ []).foldl (fun acc x => tabAt (tabOf c x true) acc) (c.decS k),
        (((Reaches.ofStep c e).trans h1).trans h2).mono ?_ |>.trans_eq ?_⟩
      · simp [RTree.code, depthSum]; omega
      · simp [gEvalT, List.foldl_reverse]
  | .corner cc, R, S, p, d, v => by
      refine ⟨p, d, v, (Reaches.ofStep c ?_).mono (by simp [RTree.code]; omega)⟩
      simp [step, tokenStep, RTree.code, gEvalT]

/-- **The tokens of a forest lead to the line of its trees** in front of a line, with the equality tensor open. -/
theorem reaches_forest : ∀ (cs : RForest), 1 ≤ cs.length → ∀ (R : List ℕ) (S : List (ℕ × ℕ × ℕ)) (a p d v : ℕ),
    ∃ p' d' v', Reaches c ⟨cs.code ++ R, (0, cs.length, a) :: S, 0, p, d, v, [], none, none⟩
      ⟨R, S, 0, p', d', v', [], some (gEvalF c cs a), none⟩ (4 * cs.code.length + 2 * depthSum.depthSumF cs)
  | .nil, h, _, _, _, _, _, _ => by simp [RForest.length] at h
  | .cons t .nil, _, R, S, a, p, d, v => by
      obtain ⟨p1, d1, v1, h1⟩ := reaches_code t R ((0, 1, a) :: S) p d v
      have ht := RTree.one_le_code_length t
      refine ⟨p1, d1, v1, ?_⟩
      have h := h1.trans (Reaches.ofStep c (step_ret_last c R S p1 d1 v1 [] (gEvalT c t) a))
      simp only [RForest.code, RForest.length, List.append_nil, Nat.zero_add, depthSum.depthSumF, Nat.add_zero,
        gEvalF] at h ⊢
      exact h.mono (by omega)
  | .cons t (.cons u rest'), _, R, S, a, p, d, v => by
      have hlen : (RForest.cons t (.cons u rest')).length = (RForest.cons u rest').length + 1 := rfl
      have h2l : 2 ≤ (RForest.cons t (.cons u rest')).length := by simp [RForest.length]
      obtain ⟨p1, d1, v1, h1⟩ := reaches_code t ((RForest.cons u rest').code ++ R)
        ((0, (RForest.cons t (.cons u rest')).length, a) :: S) p d v
      have h2 := Reaches.ofStep c (step_ret_more c ((RForest.cons u rest').code ++ R) S p1 d1 v1 [] (gEvalT c t) a
        _ h2l)
      rw [hlen, Nat.add_sub_cancel] at h2
      have ht := RTree.one_le_code_length t
      obtain ⟨p2, d2, v2, h3⟩ := reaches_forest (.cons u rest') (by simp [RForest.length]) R S
        (c.copyS (gEvalT c t) a) p1 d1 v1
      refine ⟨p2, d2, v2, ?_⟩
      have h := (h1.trans h2).trans h3
      rw [hlen]
      have e : (RForest.cons t (.cons u rest')).code ++ R = t.code ++ ((RForest.cons u rest').code ++ R) := by
        simp [RForest.code]
      rw [e]
      refine (h.trans_eq (by simp [gEvalF])).mono ?_
      simp only [RForest.code, depthSum.depthSumF, List.length_append]
      omega
end

/-- **From the tokens of a tree, the answer is the line of the tree** after at most `3 t + 2 d + 1` steps, and it
stays. -/
theorem iterate_code (t : RTree) (m : ℕ) (hm : 4 * t.code.length + 2 * depthSum t ≤ m) :
    ((step c)^[m] ⟨t.code, [], 0, 0, 0, 0, [], none, none⟩).res = some (gEvalT c t) := by
  obtain ⟨p', d', v', k, hk, hs⟩ := reaches_code c t [] [] 0 0 0
  have ht := RTree.one_le_code_length t
  rw [List.append_nil] at hs
  have hfix : ∀ j, (step c)^[j] (⟨[], [], 0, p', d', v', [], none, some (gEvalT c t)⟩ : St) =
      ⟨[], [], 0, p', d', v', [], none, some (gEvalT c t)⟩ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [step, tokenStep]
  have h1 : (step c)^[k + 1] (⟨t.code, [], 0, 0, 0, 0, [], none, none⟩ : St) =
      ⟨[], [], 0, p', d', v', [], none, some (gEvalT c t)⟩ := by
    rw [Function.iterate_succ_apply', hs, step_ret_nil]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + (k + 1) := ⟨m - (k + 1), by omega⟩
  rw [Function.iterate_add_apply, h1, hfix]

end TreeEval

end SymPlGH.Paper.Section14Record
