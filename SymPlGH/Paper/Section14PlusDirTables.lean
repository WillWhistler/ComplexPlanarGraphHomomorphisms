module

public import SymPlGH.Paper.Section14PlusDirNodes
public import Mathlib.Data.List.GetD

/-!
# The tables of the recursion along the program (proof of Lemma 14.36, Lemma 14.37 for a string)

The recursion threaded through the letters of a node (`stringRun`, `stringNext`) is computed once for each node and
each value of the bijection of the names, the state and the datum, from the tables of the children (the proof of Lemma
14.37, Rule 2: "for a node `Y`, a bijection `a`, … the station, the direction and the exponents that result are
computed once"). Here everything is coded by numbers: the bijections, the states, the data and the names by their
indices in finite types. The table of a node is one list of numbers, the values of the run at every key, then those of
the state at the inside (`dirTable` layout: `runIdx`, `nextIdx`); the entry of a node gives its kind, its children, the
codes of the bijections of its slots and of its name (`nodeEntry`). One step appends the table of the next node, read
off its entry and the tables before it (`dirTableStep`); after the steps over the nodes in order, every table holds the
codes of the runs and of the states (`dirTableSteps_good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations

/-! ## Lists of keys -/

section Keys

/-- An entry of a list of lists of one length `m`, indexed from the front. -/
theorem getD_flatMap_range_uniform {α : Type*} (d : α) (n m : ℕ) (f : ℕ → List α) (hf : ∀ i, (f i).length = m)
    {i j : ℕ} (hi : i < n) (hj : j < m) : ((List.range n).flatMap f).getD (i * m + j) d = (f i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range n).flatMap f).length = n * m := by
        rw [List.length_flatMap]
        simp only [hf, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
      rcases Nat.lt_or_ge i n with h | h
      · have : i * m + j < n * m := by
          calc i * m + j < i * m + m := by omega
            _ = (i + 1) * m := by ring
            _ ≤ n * m := Nat.mul_le_mul_right _ h
        rw [List.getD_append _ _ _ _ (hlen ▸ this), ih h]
      · have hin : i = n := by omega
        subst hin
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left]

theorem length_flatMap_range_uniform {α : Type*} (n m : ℕ) (f : ℕ → List α) (hf : ∀ i, (f i).length = m) :
    ((List.range n).flatMap f).length = n * m := by
  rw [List.length_flatMap]
  simp only [hf, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

/-- **The keys of four coordinates** below `n₁, n₂, n₃, n₄`, in lexicographic order. -/
def keys4 (n₁ n₂ n₃ n₄ : ℕ) : List (List ℕ) :=
  (List.range n₁).flatMap fun b => (List.range n₂).flatMap fun a => (List.range n₃).flatMap fun s =>
    (List.range n₄).map fun d => [b, a, s, d]

/-- **The keys of three coordinates** below `n₁, n₂, n₃`, in lexicographic order. -/
def keys3 (n₁ n₂ n₃ : ℕ) : List (List ℕ) :=
  (List.range n₁).flatMap fun b => (List.range n₂).flatMap fun a => (List.range n₃).map fun s => [b, a, s]

theorem length_keys4 (n₁ n₂ n₃ n₄ : ℕ) : (keys4 n₁ n₂ n₃ n₄).length = n₁ * (n₂ * (n₃ * n₄)) := by
  unfold keys4
  rw [length_flatMap_range_uniform _ (n₂ * (n₃ * n₄)) _ fun b => by
    rw [length_flatMap_range_uniform _ (n₃ * n₄) _ fun a => by
      rw [length_flatMap_range_uniform _ n₄ _ fun s => by simp]]]

theorem length_keys3 (n₁ n₂ n₃ : ℕ) : (keys3 n₁ n₂ n₃).length = n₁ * (n₂ * n₃) := by
  unfold keys3
  rw [length_flatMap_range_uniform _ (n₂ * n₃) _ fun b => by
    rw [length_flatMap_range_uniform _ n₃ _ fun a => by simp]]

theorem getD_keys4 {n₁ n₂ n₃ n₄ b a s d : ℕ} (hb : b < n₁) (ha : a < n₂) (hs : s < n₃) (hd : d < n₄) :
    (keys4 n₁ n₂ n₃ n₄).getD (((b * n₂ + a) * n₃ + s) * n₄ + d) [] = [b, a, s, d] := by
  unfold keys4
  have e : ((b * n₂ + a) * n₃ + s) * n₄ + d = b * (n₂ * (n₃ * n₄)) + ((a * n₃ + s) * n₄ + d) := by ring
  have h2 : (a * n₃ + s) * n₄ + d = a * (n₃ * n₄) + (s * n₄ + d) := by ring
  have hlt1 : (a * n₃ + s) * n₄ + d < n₂ * (n₃ * n₄) := by
    have : (a * n₃ + s) * n₄ + d < (a * n₃ + s + 1) * n₄ := by nlinarith
    calc (a * n₃ + s) * n₄ + d < (a * n₃ + s + 1) * n₄ := this
      _ ≤ (a * n₃ + n₃) * n₄ := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * (n₃ * n₄) := by ring
      _ ≤ n₂ * (n₃ * n₄) := Nat.mul_le_mul_right _ ha
  have hlt2 : s * n₄ + d < n₃ * n₄ := by
    calc s * n₄ + d < (s + 1) * n₄ := by nlinarith
      _ ≤ n₃ * n₄ := Nat.mul_le_mul_right _ hs
  rw [e, getD_flatMap_range_uniform _ _ _ _ (fun b => length_flatMap_range_uniform _ (n₃ * n₄) _ fun a =>
      length_flatMap_range_uniform _ n₄ _ fun s => by simp) hb hlt1, h2,
    getD_flatMap_range_uniform _ _ _ _ (fun a => length_flatMap_range_uniform _ n₄ _ fun s => by simp) ha hlt2,
    getD_flatMap_range_uniform _ _ _ _ (fun s => by simp) hs hd]
  simp [List.getD_eq_getElem?_getD, hd]

theorem getD_keys3 {n₁ n₂ n₃ b a s : ℕ} (hb : b < n₁) (ha : a < n₂) (hs : s < n₃) :
    (keys3 n₁ n₂ n₃).getD ((b * n₂ + a) * n₃ + s) [] = [b, a, s] := by
  unfold keys3
  have e : (b * n₂ + a) * n₃ + s = b * (n₂ * n₃) + (a * n₃ + s) := by ring
  have hlt1 : a * n₃ + s < n₂ * n₃ := by
    calc a * n₃ + s < (a + 1) * n₃ := by nlinarith
      _ ≤ n₂ * n₃ := Nat.mul_le_mul_right _ ha
  rw [e, getD_flatMap_range_uniform _ _ _ _ (fun b => length_flatMap_range_uniform _ n₃ _ fun a => by simp) hb hlt1,
    getD_flatMap_range_uniform _ _ _ _ (fun a => by simp) ha hs]
  simp [List.getD_eq_getElem?_getD, hs]

end Keys

/-! ## The tables of the nodes -/

section Tables

variable (nG nS nD : ℕ) (mulT actT stepT nextT : List ℕ → ℕ)

/-- The place of the run at the key `(b, a, s, d)` in the table of a node. -/
def runIdx (b a s d : ℕ) : ℕ := ((b * nG + a) * nS + s) * nD + d

/-- The place of the state at the inside at the key `(b, a, s)` in the table of a node, after the runs. -/
def nextIdx (b a s : ℕ) : ℕ := 2 * (nG * (nS * nD)) + ((b * nG + a) * nS + s)

/-- The run read off the tables `st` at the node `Y'` and the key `(b, a, s, d)`. -/
def lookRun (st : List (List ℕ)) (Y' b a s d : ℕ) : ℕ := (st.getD Y' []).getD (runIdx nG nS nD b a s d) 0

/-- The state at the inside read off the tables `st` at the node `Y'` and the key `(b, a, s)`. -/
def lookNext (st : List (List ℕ)) (Y' b a s : ℕ) : ℕ := (st.getD Y' []).getD (nextIdx nG nS nD b a s) 0

/-- **The run of the next node at a key**, read off its entry `e` (kind, children, codes of the bijections of the slots
and of the name) and the tables `st` of the nodes before it: a letter by its step at the name moved by `a`; a
concatenation read directly by its first part outside at the run of its second part from the state at the inside of
the first, read as its dual the other way round, the bijections moved by those of the slots; a dual by its node read
the other way; the other nodes change nothing. -/
def valRun (e : List ℕ) (st : List (List ℕ)) (k : List ℕ) : ℕ :=
  let b := k.getD 0 0
  let a := k.getD 1 0
  let s := k.getD 2 0
  let d := k.getD 3 0
  if e.getD 0 0 = 1 then stepT [e.getD 1 0, actT [a, e.getD 5 0], b, s, d]
  else if e.getD 0 0 = 2 then
    if b = 0 then
      lookRun nG nS nD st (e.getD 1 0) 0 (mulT [a, e.getD 3 0]) s
        (lookRun nG nS nD st (e.getD 2 0) 0 (mulT [a, e.getD 4 0])
          (lookNext nG nS nD st (e.getD 1 0) 0 (mulT [a, e.getD 3 0]) s) d)
    else
      lookRun nG nS nD st (e.getD 2 0) 1 (mulT [a, e.getD 4 0]) s
        (lookRun nG nS nD st (e.getD 1 0) 1 (mulT [a, e.getD 3 0])
          (lookNext nG nS nD st (e.getD 2 0) 1 (mulT [a, e.getD 4 0]) s) d)
  else if e.getD 0 0 = 3 then lookRun nG nS nD st (e.getD 1 0) (1 - b) (mulT [a, e.getD 3 0]) s d
  else d

/-- **The state at the inside of the next node at a key**, as `valRun`. -/
def valNext (e : List ℕ) (st : List (List ℕ)) (k : List ℕ) : ℕ :=
  let b := k.getD 0 0
  let a := k.getD 1 0
  let s := k.getD 2 0
  if e.getD 0 0 = 1 then nextT [e.getD 1 0, actT [a, e.getD 5 0], b, s]
  else if e.getD 0 0 = 2 then
    if b = 0 then
      lookNext nG nS nD st (e.getD 2 0) 0 (mulT [a, e.getD 4 0])
        (lookNext nG nS nD st (e.getD 1 0) 0 (mulT [a, e.getD 3 0]) s)
    else
      lookNext nG nS nD st (e.getD 1 0) 1 (mulT [a, e.getD 3 0])
        (lookNext nG nS nD st (e.getD 2 0) 1 (mulT [a, e.getD 4 0]) s)
  else if e.getD 0 0 = 3 then lookNext nG nS nD st (e.getD 1 0) (1 - b) (mulT [a, e.getD 3 0]) s
  else s

/-- **The table of the next node**: the runs at all keys, then the states at the inside. -/
def nodeTable (e : List ℕ) (st : List (List ℕ)) : List ℕ :=
  (keys4 2 nG nS nD).map (valRun nG nS nD mulT actT stepT e st) ++
    (keys3 2 nG nS).map (valNext nG nS nD mulT actT nextT e st)

/-- **One step**: the table of the next node appended. -/
def dirTableStep (p : List (List ℕ) × List ℕ) : List (List ℕ) :=
  p.1 ++ [nodeTable nG nS nD mulT actT stepT nextT p.2 p.1]

variable {nG nS nD}

theorem runIdx_lt {b a s d : ℕ} (hb : b < 2) (ha : a < nG) (hs : s < nS) (hd : d < nD) :
    runIdx nG nS nD b a s d < 2 * (nG * (nS * nD)) := by
  unfold runIdx
  have h1 : ((b * nG + a) * nS + s) * nD + d < ((b * nG + a) * nS + s + 1) * nD := by nlinarith
  have h2 : (b * nG + a) * nS + s + 1 ≤ (b * nG + a + 1) * nS := by nlinarith
  have h3 : b * nG + a + 1 ≤ (b + 1) * nG := by nlinarith
  calc ((b * nG + a) * nS + s) * nD + d < ((b * nG + a) * nS + s + 1) * nD := h1
    _ ≤ (b * nG + a + 1) * nS * nD := Nat.mul_le_mul_right _ h2
    _ ≤ (b + 1) * nG * nS * nD := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
    _ ≤ 2 * nG * nS * nD := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
    _ = 2 * (nG * (nS * nD)) := by ring

theorem lookRun_table {mulT actT stepT nextT : List ℕ → ℕ} (e : List ℕ) (st : List (List ℕ)) {b a s d : ℕ}
    (hb : b < 2) (ha : a < nG) (hs : s < nS) (hd : d < nD) :
    (nodeTable nG nS nD mulT actT stepT nextT e st).getD (runIdx nG nS nD b a s d) 0 =
      valRun nG nS nD mulT actT stepT e st [b, a, s, d] := by
  have hl : (keys4 2 nG nS nD).length = 2 * (nG * (nS * nD)) := length_keys4 _ _ _ _
  have hlt := runIdx_lt (nG := nG) (nS := nS) (nD := nD) hb ha hs hd
  unfold nodeTable
  rw [List.getD_append _ _ _ _ (by rw [List.length_map, hl]; exact hlt), List.getD_eq_getElem _ _
    (by rw [List.length_map, hl]; exact hlt), List.getElem_map]
  congr 1
  have := getD_keys4 (n₁ := 2) (n₂ := nG) (n₃ := nS) (n₄ := nD) hb ha hs hd
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hlt)] at this
  exact this

theorem lookNext_table {mulT actT stepT nextT : List ℕ → ℕ} (e : List ℕ) (st : List (List ℕ)) {b a s : ℕ}
    (hb : b < 2) (ha : a < nG) (hs : s < nS) :
    (nodeTable nG nS nD mulT actT stepT nextT e st).getD (nextIdx nG nS nD b a s) 0 =
      valNext nG nS nD mulT actT nextT e st [b, a, s] := by
  have hl : (keys4 2 nG nS nD).length = 2 * (nG * (nS * nD)) := length_keys4 _ _ _ _
  have hl3 : (keys3 2 nG nS).length = 2 * (nG * nS) := length_keys3 _ _ _
  have hlt : (b * nG + a) * nS + s < 2 * (nG * nS) := by
    have h1 : (b * nG + a) * nS + s < (b * nG + a + 1) * nS := by nlinarith
    have h2 : b * nG + a + 1 ≤ 2 * nG := by nlinarith
    calc (b * nG + a) * nS + s < (b * nG + a + 1) * nS := h1
      _ ≤ 2 * nG * nS := Nat.mul_le_mul_right _ h2
      _ = 2 * (nG * nS) := by ring
  unfold nodeTable nextIdx
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hl]; omega), List.length_map, hl,
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by rw [List.length_map, hl3]; exact hlt), List.getElem_map]
  congr 1
  have := getD_keys3 (n₁ := 2) (n₂ := nG) (n₃ := nS) hb ha hs
  rw [List.getD_eq_getElem _ _ (by rw [hl3]; exact hlt)] at this
  exact this

end Tables

/-! ## The tables hold the runs -/

section Good

variable {nG nS nD nN : ℕ} {mulT actT stepT nextT : List ℕ → ℕ}
  (D : RibbonDiagram) {Z G Nm S Δ : Type*} [Group G] [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (next : ℕ × Nm × Bool → S → S) (step : ℕ × Nm × Bool → S → Δ → Δ)
  (encG : G → Fin nG) (encN : Nm → Fin nN) (encS : S → Fin nS) (encD : Δ → Fin nD)

/-- **The entry of a node** at the point `z`: its kind (`1` a leaf, `2` a concatenation of earlier nodes, `3` a dual of an
earlier node, `0` otherwise), its children, the codes of the bijections of its slots and the code of its name. -/
def nodeEntry (fac : ℕ → ℕ) (z : Z) (Y : ℕ) : List ℕ :=
  match D.progNode Y with
  | .leaf => [1, fac Y, 0, 0, 0, (encN (nu Y z) : ℕ)]
  | .cat Y₁ Y₂ =>
      if Y₁ < Y ∧ Y₂ < Y then
        [2, Y₁, Y₂, (encG (D.bSlot (lv z) Y 0 Y₁) : ℕ), (encG (D.bSlot (lv z) Y 1 Y₂) : ℕ), 0]
      else [0, 0, 0, 0, 0, 0]
  | .dual Y₁ => if Y₁ < Y then [3, Y₁, 0, (encG (D.bSlot (lv z) Y 0 Y₁) : ℕ), 0, 0] else [0, 0, 0, 0, 0, 0]
  | .empty => [0, 0, 0, 0, 0, 0]

/-- **The tables hold the runs and the states** of the nodes before their length, at the codes of every key. -/
def TablesGood (z : Z) (st : List (List ℕ)) : Prop :=
  ∀ Y < st.length, (∀ (b : Bool) (a : G) (s : S) (d : Δ),
      lookRun nG nS nD st Y b.toNat (encG a) (encS s) (encD d) = encD (stringRun D lv nu next step b Y a z s d)) ∧
    ∀ (b : Bool) (a : G) (s : S),
      lookNext nG nS nD st Y b.toNat (encG a) (encS s) = encS (stringNext D lv nu next b Y a z s)

variable {D lv nu next step encG encN encS encD}

theorem lookRun_append_lt {st : List (List ℕ)} {t : List ℕ} {Y : ℕ} (h : Y < st.length) (b a s d : ℕ) :
    lookRun nG nS nD (st ++ [t]) Y b a s d = lookRun nG nS nD st Y b a s d := by
  simp only [lookRun, List.getD_append _ _ _ _ h]

theorem lookNext_append_lt {st : List (List ℕ)} {t : List ℕ} {Y : ℕ} (h : Y < st.length) (b a s : ℕ) :
    lookNext nG nS nD (st ++ [t]) Y b a s = lookNext nG nS nD st Y b a s := by
  simp only [lookNext, List.getD_append _ _ _ _ h]

theorem stringStages_late {z : Z} {Y : ℕ} (h : ∀ Y₁ Y₂, D.progNode Y = .cat Y₁ Y₂ → ¬ (Y₁ < Y ∧ Y₂ < Y))
    (h' : ∀ Y₁, D.progNode Y = .dual Y₁ → ¬ Y₁ < Y) (hl : D.progNode Y ≠ .leaf) (b : Bool) (a : G) :
    stringStages D lv nu b Y a z = [] := by
  rw [stringStages]
  cases hY : D.progNode Y with
  | empty => rfl
  | leaf => exact absurd hY hl
  | cat Y₁ Y₂ => simp only [h Y₁ Y₂ hY, ↓reduceDIte]
  | dual Y₁ => simp only [h' Y₁ hY, ↓reduceDIte]

variable (hmul : ∀ a g : G, mulT [(encG a : ℕ), (encG g : ℕ)] = encG (a * g))
  (hact : ∀ (a : G) (x : Nm), actT [(encG a : ℕ), (encN x : ℕ)] = encN (a • x))
  (fac : ℕ → ℕ)
  (hstep : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S) (d : Δ),
    stepT [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ), (encD d : ℕ)] = encD (step (Y, x, b) s d))
  (hnext : ∀ (Y : ℕ) (x : Nm) (b : Bool) (s : S),
    nextT [fac Y, (encN x : ℕ), b.toNat, (encS s : ℕ)] = encS (next (Y, x, b) s))
include hmul hact hstep hnext

set_option maxHeartbeats 1600000 in
/-- **One step keeps the tables holding the runs**: the table of the node `st.length`, read off its entry and the
tables before it, holds its runs and its states. -/
theorem dirTableStep_good (z : Z) {st : List (List ℕ)} (hst : TablesGood D lv nu next step encG encS encD z st) :
    TablesGood D lv nu next step encG encS encD z
      (dirTableStep nG nS nD mulT actT stepT nextT (st, nodeEntry D lv nu encG encN fac z st.length)) := by
  intro Y hY
  simp only [dirTableStep, List.length_append, List.length_singleton] at hY
  rcases Nat.lt_or_ge Y st.length with hlt | hge
  · refine ⟨fun b a s d => ?_, fun b a s => ?_⟩
    · simp only [dirTableStep]
      rw [lookRun_append_lt hlt]
      exact (hst Y hlt).1 b a s d
    · simp only [dirTableStep]
      rw [lookNext_append_lt hlt]
      exact (hst Y hlt).2 b a s
  have hYe : Y = st.length := by omega
  subst hYe
  have hb : ∀ b : Bool, b.toNat < 2 := fun b => by cases b <;> decide
  have hget : (st ++ [nodeTable nG nS nD mulT actT stepT nextT (nodeEntry D lv nu encG encN fac z st.length) st]).getD
      st.length [] = nodeTable nG nS nD mulT actT stepT nextT (nodeEntry D lv nu encG encN fac z st.length) st := by
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  have R0 : ∀ Y' < st.length, ∀ a s d, lookRun nG nS nD st Y' 0 (encG a) (encS s) (encD d) =
      encD (stringRun D lv nu next step false Y' a z s d) := fun Y' h a s d => by
    simpa using (hst Y' h).1 false a s d
  have R1 : ∀ Y' < st.length, ∀ a s d, lookRun nG nS nD st Y' 1 (encG a) (encS s) (encD d) =
      encD (stringRun D lv nu next step true Y' a z s d) := fun Y' h a s d => by
    simpa using (hst Y' h).1 true a s d
  have N0 : ∀ Y' < st.length, ∀ a s, lookNext nG nS nD st Y' 0 (encG a) (encS s) =
      encS (stringNext D lv nu next false Y' a z s) := fun Y' h a s => by
    simpa using (hst Y' h).2 false a s
  have N1 : ∀ Y' < st.length, ∀ a s, lookNext nG nS nD st Y' 1 (encG a) (encS s) =
      encS (stringNext D lv nu next true Y' a z s) := fun Y' h a s => by
    simpa using (hst Y' h).2 true a s
  refine ⟨fun b a s d => ?_, fun b a s => ?_⟩
  · simp only [dirTableStep, lookRun, hget]
    rw [lookRun_table _ _ (hb b) (encG a).isLt (encS s).isLt (encD d).isLt]
    unfold valRun
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    cases hY : D.progNode st.length with
    | leaf =>
        simp only [nodeEntry, hY, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, hact, hstep]
        rw [stringRun_leaf hY]
    | cat Y₁ Y₂ =>
        by_cases hc : Y₁ < st.length ∧ Y₂ < st.length
        · simp only [nodeEntry, hY, hc, and_self, ↓reduceDIte, List.getD_cons_zero, List.getD_cons_succ,
            OfNat.ofNat_ne_one, ↓reduceIte, hmul]
          cases b
          · simp only [Bool.toNat_false, ↓reduceIte]
            rw [N0 Y₁ hc.1, R0 Y₂ hc.2, R0 Y₁ hc.1, stringRun_cat hY hc.1 hc.2]
          · simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte]
            rw [N1 Y₂ hc.2, R1 Y₁ hc.1, R1 Y₂ hc.2, stringRun_cat_dual hY hc.1 hc.2]
        · simp only [nodeEntry, hY, hc, ↓reduceDIte, List.getD_cons_zero, zero_ne_one, OfNat.zero_ne_ofNat,
            ↓reduceIte]
          rw [stringRun, stringStages_late (fun _ _ h => by rw [hY] at h; cases h; exact hc)
            (fun _ h => by rw [hY] at h; cases h) (by rw [hY]; exact fun h => by cases h) b a]
          rfl
    | dual Y₁ =>
        by_cases hc : Y₁ < st.length
        · simp only [nodeEntry, hY, hc, ↓reduceDIte, List.getD_cons_zero, List.getD_cons_succ,
            OfNat.ofNat_ne_one, ↓reduceIte, hmul]
          rw [stringRun_dual hY hc]
          cases b
          · simpa using R1 Y₁ hc _ s d
          · simpa using R0 Y₁ hc _ s d
        · simp only [nodeEntry, hY, hc, ↓reduceDIte, List.getD_cons_zero, zero_ne_one, OfNat.zero_ne_ofNat,
            ↓reduceIte]
          rw [stringRun, stringStages_late (fun _ _ h => by rw [hY] at h; cases h)
            (fun _ h => by rw [hY] at h; cases h; exact hc) (by rw [hY]; exact fun h => by cases h) b a]
          rfl
    | empty =>
        simp only [nodeEntry, hY, List.getD_cons_zero, zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte]
        rw [stringRun_empty hY]
  · simp only [dirTableStep, lookNext, hget]
    rw [lookNext_table _ _ (hb b) (encG a).isLt (encS s).isLt]
    unfold valNext
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    cases hY : D.progNode st.length with
    | leaf =>
        simp only [nodeEntry, hY, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, hact, hnext]
        rw [stringNext_leaf hY]
    | cat Y₁ Y₂ =>
        by_cases hc : Y₁ < st.length ∧ Y₂ < st.length
        · simp only [nodeEntry, hY, hc, and_self, ↓reduceDIte, List.getD_cons_zero, List.getD_cons_succ,
            OfNat.ofNat_ne_one, ↓reduceIte, hmul]
          cases b
          · simp only [Bool.toNat_false, ↓reduceIte]
            rw [N0 Y₁ hc.1, N0 Y₂ hc.2, stringNext_cat hY hc.1 hc.2]
          · simp only [Bool.toNat_true, one_ne_zero, ↓reduceIte]
            rw [N1 Y₂ hc.2, N1 Y₁ hc.1, stringNext_cat_dual hY hc.1 hc.2]
        · simp only [nodeEntry, hY, hc, ↓reduceDIte, List.getD_cons_zero, zero_ne_one, OfNat.zero_ne_ofNat,
            ↓reduceIte]
          rw [stringNext, stringStages_late (fun _ _ h => by rw [hY] at h; cases h; exact hc)
            (fun _ h => by rw [hY] at h; cases h) (by rw [hY]; exact fun h => by cases h) b a]
          rfl
    | dual Y₁ =>
        by_cases hc : Y₁ < st.length
        · simp only [nodeEntry, hY, hc, ↓reduceDIte, List.getD_cons_zero, List.getD_cons_succ,
            OfNat.ofNat_ne_one, ↓reduceIte, hmul]
          rw [stringNext_dual hY hc]
          cases b
          · simpa using N1 Y₁ hc _ s
          · simpa using N0 Y₁ hc _ s
        · simp only [nodeEntry, hY, hc, ↓reduceDIte, List.getD_cons_zero, zero_ne_one, OfNat.zero_ne_ofNat,
            ↓reduceIte]
          rw [stringNext, stringStages_late (fun _ _ h => by rw [hY] at h; cases h)
            (fun _ h => by rw [hY] at h; cases h; exact hc) (by rw [hY]; exact fun h => by cases h) b a]
          rfl
    | empty =>
        simp only [nodeEntry, hY, List.getD_cons_zero, zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte]
        rw [stringNext_empty hY]

omit hmul hact hstep hnext in
theorem length_dirTableStep (p : List (List ℕ) × List ℕ) :
    (dirTableStep nG nS nD mulT actT stepT nextT p).length = p.1.length + 1 := by
  simp [dirTableStep]

/-- **The steps over the nodes in order** from no table. -/
def dirTableSteps (nG nS nD : ℕ) (mulT actT stepT nextT : List ℕ → ℕ) (entries : List (List ℕ)) : List (List ℕ) :=
  entries.foldl (fun st e => dirTableStep nG nS nD mulT actT stepT nextT (st, e)) []

/-- **After the steps over the first `n` nodes, the tables hold their runs and states** (the proof of Lemma 14.37,
Rule 2: each node computed once, from its children). -/
theorem dirTableSteps_good (z : Z) (n : ℕ) :
    (dirTableSteps nG nS nD mulT actT stepT nextT ((List.range n).map (nodeEntry D lv nu encG encN fac z))).length = n ∧
      TablesGood D lv nu next step encG encS encD z
        (dirTableSteps nG nS nD mulT actT stepT nextT ((List.range n).map (nodeEntry D lv nu encG encN fac z))) := by
  induction n with
  | zero => exact ⟨rfl, fun Y hY => absurd hY (by simp [dirTableSteps])⟩
  | succ n ih =>
      obtain ⟨hl, hg⟩ := ih
      have e : dirTableSteps nG nS nD mulT actT stepT nextT ((List.range (n + 1)).map (nodeEntry D lv nu encG encN fac z)) =
          dirTableStep nG nS nD mulT actT stepT nextT
            (dirTableSteps nG nS nD mulT actT stepT nextT ((List.range n).map (nodeEntry D lv nu encG encN fac z)),
              nodeEntry D lv nu encG encN fac z n) := by
        simp only [dirTableSteps, List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      rw [e]
      refine ⟨by rw [length_dirTableStep, hl], ?_⟩
      have := dirTableStep_good hmul hact fac hstep hnext z hg
      rw [hl] at this
      exact this

end Good

end SymPlGH.Paper.Section14Record
