module

public import SymPlGH.Paper.RealHadamard.EulerRun

/-!
# Prefix sums from the codes of a run

The data of a prefix sum written with natural numbers: the edge list of a graph code, the
shores, the coded steps of a run, the number of steps already undone, the colours read, and
the list of present vertices whose colours are still unread (at most two, the unread part of
one menu). `codePrefixValue` computes, from these codes alone, `q^(r+c)` times the sum, over
the colourings of the unread vertices, of the product over the remaining edge occurrences
with endpoints read through the representatives. `codePrefixValue_eq` identifies it with the
prefix sum of the free `H` sum.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

/-- A step coded by naturals: a tag (`0` parallel pair, `1` isolated vertex, `2` degree two)
followed by `z`, `u`, `v`, `e₁`, `e₂` (unused entries are zero). -/
abbrev StepCode := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The code of a step of a run on a graph with vertices `Fin n` and edges `Fin m`. -/
def EulerStep.code {n m : ℕ} : EulerStep (Fin n) (Fin m) → StepCode
  | .parallel e f => (0, 0, 0, 0, e, f)
  | .isolated z => (1, z, 0, 0, 0, 0)
  | .degreeTwo z u v e₁ e₂ => (2, z, u, v, e₁, e₂)

/-- One coded step applied to a representative: `v` becomes `u` at a degree-two step. -/
def relabelStep (x : ℕ) (s : StepCode) : ℕ :=
  if s.1 = 2 ∧ x = s.2.2.2.1 then s.2.2.1 else x

/-- The representative of a vertex after the coded steps. -/
def codeRep (codes : List StepCode) (x : ℕ) : ℕ := codes.foldl relabelStep x

/-- The edge occurrences deleted by one coded step. -/
def stepGone (s : StepCode) : List ℕ :=
  if s.1 = 1 then [] else [s.2.2.2.2.1, s.2.2.2.2.2]

/-- The edge occurrences deleted by the coded steps. -/
def codeGone (codes : List StepCode) : List ℕ := codes.flatMap stepGone

/-- `1` for a step that sums a variable menu (isolated vertex or degree two), else `0`. -/
def stepCount (s : StepCode) : ℕ := if s.1 = 0 then 0 else 1

/-- The number `r + c` of menus of the coded steps. -/
def codeCount (codes : List StepCode) : ℕ := (codes.map stepCount).sum

variable {q : ℕ}

/-- The entry `H(i, j)`, and `0` off the index range. -/
def hEntry (H : Matrix (Fin q) (Fin q) ℤ) (i j : ℕ) : ℤ :=
  if h : i < q ∧ j < q then H ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The edge factor between `x` and `y` with shores and colours read from lists. -/
def codeFactor (H : Matrix (Fin q) (Fin q) ℤ) (sides : List Bool) (col : List ℕ)
    (x y : ℕ) : ℤ :=
  if sides.getD x false = false then hEntry H (col.getD x 0) (col.getD y 0)
  else hEntry H (col.getD y 0) (col.getD x 0)

/-- The factor of the indexed edge occurrence `p`: `1` once deleted, else the edge factor
with endpoints read through the representatives. -/
def codeEdgeFactor (H : Matrix (Fin q) (Fin q) ℤ) (sides : List Bool) (codes : List StepCode)
    (col : List ℕ) (p : ℕ × (ℕ × ℕ)) : ℤ :=
  if p.1 ∈ codeGone codes then 1
  else codeFactor H sides col (codeRep codes p.2.1) (codeRep codes p.2.2)

/-- The product over the remaining edge occurrences, with endpoints read through the
representatives. -/
def codeProduct (H : Matrix (Fin q) (Fin q) ℤ) (edges : List (ℕ × ℕ)) (sides : List Bool)
    (codes : List StepCode) (col : List ℕ) : ℤ :=
  ((edges.mapIdx fun i e => (i, e)).map (codeEdgeFactor H sides codes col)).prod

/-- The colour lists completing `col` at the unread vertices, for at most two of them. -/
def completions (q : ℕ) (col : List ℕ) : List ℕ → List (List ℕ)
  | [] => [col]
  | [u] => (List.range q).map fun d => col.set u d
  | [u, w] => (List.range q).flatMap fun d => (List.range q).map fun c => (col.set u d).set w c
  | _ => []

/-- The prefix sum computed from codes: after the first `k` coded steps, `q^(r+c)` times
the sum over the completions at the unread vertices of the product over the remaining edge
occurrences. -/
def codePrefixValue (H : Matrix (Fin q) (Fin q) ℤ) (edges : List (ℕ × ℕ)) (sides : List Bool)
    (codes : List StepCode) (k : ℕ) (col : List ℕ) (unread : List ℕ) : ℤ :=
  (q : ℤ) ^ codeCount (codes.take k) *
    ((completions q col unread).map (codeProduct H edges sides (codes.take k))).sum

section Replay

variable {n m : ℕ}

theorem codeRep_cons (s : StepCode) (codes : List StepCode) (x : ℕ) :
    codeRep (s :: codes) x = codeRep codes (relabelStep x s) := rfl

theorem FlatState.run_rep (ss : List (EulerStep (Fin n) (Fin m))) :
    ∀ (S : FlatState (Fin n) (Fin m)) (x : Fin n),
      ((S.run ss).rep x).val = codeRep (ss.map EulerStep.code) (S.rep x).val := by
  induction ss with
  | nil => intro S x; rfl
  | cons s ss ih =>
    intro S x
    rw [FlatState.run, ih, List.map_cons, codeRep_cons]
    congr 1
    cases s with
    | parallel e f => simp [FlatState.next, relabelStep, EulerStep.code]
    | isolated z => simp [FlatState.next, relabelStep, EulerStep.code]
    | degreeTwo z u v e₁ e₂ =>
      simp only [FlatState.next, relabelStep, EulerStep.code, true_and]
      by_cases h : S.rep x = v
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (Fin.ext h'))]

theorem FlatState.mem_run_gone (ss : List (EulerStep (Fin n) (Fin m))) :
    ∀ (S : FlatState (Fin n) (Fin m)) (e : Fin m),
      e ∈ (S.run ss).gone ↔ e ∈ S.gone ∨ e.val ∈ codeGone (ss.map EulerStep.code) := by
  induction ss with
  | nil => intro S e; simp [FlatState.run, codeGone]
  | cons s ss ih =>
    intro S e
    rw [FlatState.run, ih]
    simp only [List.map_cons, codeGone, List.flatMap_cons, List.mem_append] at *
    cases s with
    | parallel e₁ e₂ =>
      simp only [FlatState.next, Finset.mem_insert, stepGone, EulerStep.code]
      simp only [Fin.ext_iff, show ((0 : ℕ) = 1) = False from by decide, ite_false,
        List.mem_cons, List.not_mem_nil, or_false]
      tauto
    | isolated z =>
      simp [FlatState.next, stepGone, EulerStep.code]
    | degreeTwo z u v e₁ e₂ =>
      simp only [FlatState.next, Finset.mem_insert, stepGone, EulerStep.code]
      simp only [Fin.ext_iff, show ((2 : ℕ) = 1) = False from by decide, ite_false,
        List.mem_cons, List.not_mem_nil, or_false]
      tauto

theorem FlatState.codeCount_map (ss : List (EulerStep (Fin n) (Fin m))) :
    codeCount (ss.map EulerStep.code) = FlatState.merges ss + FlatState.isolates ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [codeCount, FlatState.merges, FlatState.isolates, List.map_cons, List.map_map,
      List.sum_cons] at ih ⊢
    rw [ih]
    cases s <;> simp [stepCount, EulerStep.code, EulerStep.merges, EulerStep.isolates] <;> ring

theorem FlatState.LegalRun.take {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : MultiGraph V E} :
    ∀ {S : FlatState V E} {ss : List (EulerStep V E)} (k : ℕ), FlatState.LegalRun G S ss →
      FlatState.LegalRun G S (ss.take k)
  | _, [], _, _ => by simp [FlatState.LegalRun]
  | _, _ :: _, 0, _ => by simp [FlatState.LegalRun]
  | _, _ :: _, k + 1, h => ⟨h.1, FlatState.LegalRun.take k h.2⟩

end Replay

section Values

variable {H : Matrix (Fin q) (Fin q) ℤ}

theorem hEntry_fin (i j : Fin q) : hEntry H i.val j.val = H i j := by
  simp [hEntry, i.2, j.2]

theorem mapIdx_pair_eq (l : List (ℕ × ℕ)) :
    l.mapIdx (fun i e => (i, e)) = (List.finRange l.length).map fun i => (i.val, l.get i) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem getD_ofFn_val {n : ℕ} {α : Type} (f : Fin n → α) (d : α) (x : Fin n) :
    (List.ofFn f).getD x.val d = f x := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The product computed from codes is the flat product. -/
theorem codeProduct_eq (g : GraphCode) (hg : g.Valid) (side : Fin g.vertices → Bool)
    (ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length))) (a : Fin g.vertices → Fin q) :
    codeProduct H g.edges (List.ofFn side) (ss.map EulerStep.code)
        (List.ofFn fun y => (a y).val) =
      flatProduct (g.toGraph hg) H side (FlatState.initial.run ss) a := by
  rw [codeProduct, mapIdx_pair_eq, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn,
    flatProduct, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Function.comp, codeEdgeFactor]
  by_cases he : e.val ∈ codeGone (ss.map EulerStep.code)
  · have hgo : e ∈ (FlatState.initial.run ss : FlatState _ _).gone := by
      rw [FlatState.mem_run_gone]; exact Or.inr he
    rw [ite_eq_left he, ite_eq_right (not_not.mpr hgo)]
  · have hgo : e ∉ (FlatState.initial.run ss : FlatState _ _).gone := by
      rw [FlatState.mem_run_gone]; simp [FlatState.initial, he]
    rw [ite_eq_right he, ite_eq_left hgo]
    simp only [codeFactor, FlatState.src, FlatState.dst]
    have hs : codeRep (ss.map EulerStep.code) (g.edges.get e).1 =
        ((FlatState.initial.run ss : FlatState _ _).rep ((g.toGraph hg).src e)).val := by
      rw [FlatState.run_rep]; rfl
    have hd : codeRep (ss.map EulerStep.code) (g.edges.get e).2 =
        ((FlatState.initial.run ss : FlatState _ _).rep ((g.toGraph hg).dst e)).val := by
      rw [FlatState.run_rep]; rfl
    rw [hs, hd, getD_ofFn_val, getD_ofFn_val, getD_ofFn_val, sidedFactor]
    split_ifs <;> exact hEntry_fin _ _

theorem set_ofFn_val {n : ℕ} (a : Fin n → Fin q) (u : Fin n) (d : Fin q) :
    (List.ofFn fun y => (a y).val).set u.val d.val =
      List.ofFn fun y => (Function.update a u d y).val := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_set, List.getElem_ofFn]
    by_cases h : u.val = i
    · subst h; simp
    · rw [ite_eq_right h, Function.update_of_ne]
      exact fun h' => h (by rw [← h'])

/-- The colourings agreeing with `β` off at most two listed vertices. -/
def completionFns {n : ℕ} (β : Fin n → Fin q) : List (Fin n) → List (Fin n → Fin q)
  | [] => [β]
  | [u] => (List.finRange q).map fun d => Function.update β u d
  | [u, w] => (List.finRange q).flatMap fun d =>
      (List.finRange q).map fun c => Function.update (Function.update β u d) w c
  | _ => []

theorem completions_eq {n : ℕ} (β : Fin n → Fin q) (U : List (Fin n)) :
    completions q (List.ofFn fun y => (β y).val) (U.map Fin.val) =
      (completionFns β U).map fun a => List.ofFn fun y => (a y).val := by
  match U with
  | [] => rfl
  | [u] =>
    simp only [List.map_cons, List.map_nil, completions, completionFns, List.map_map]
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun d _ => set_ofFn_val β u d
  | [u, w] =>
    simp only [List.map_cons, List.map_nil, completions, completionFns]
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun d _ => ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp]
    rw [set_ofFn_val β u d, set_ofFn_val _ w c]
  | _ :: _ :: _ :: _ => rfl

theorem completionFns_nodup {n : ℕ} (β : Fin n → Fin q) (U : List (Fin n)) (hU : U.Nodup) :
    (completionFns β U).Nodup := by
  match U, hU with
  | [], _ => exact List.nodup_singleton _
  | [u], _ =>
    refine (List.nodup_finRange q).map fun d d' h => ?_
    simpa using congrFun h u
  | [u, w], hU =>
    have huw : u ≠ w := by simpa using hU
    refine List.nodup_flatMap.mpr ⟨fun d _ => (List.nodup_finRange q).map fun c c' h => ?_, ?_⟩
    · simpa using congrFun h w
    · refine (List.nodup_finRange q).pairwise_of_forall_ne fun d _ d' _ hdd' => ?_
      rw [Function.onFun, List.disjoint_left]
      intro a ha ha'
      simp only [List.mem_map, List.mem_finRange, true_and] at ha ha'
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨c', hc'⟩ := ha'
      have := congrFun hc' u
      simp [Function.update_of_ne huw] at this
      exact hdd' this.symm
  | _ :: _ :: _ :: _, _ => exact List.nodup_nil

theorem completionFns_toFinset {n : ℕ} (β : Fin n → Fin q) (U : List (Fin n)) (hU : U.Nodup)
    (hlen : U.length ≤ 2) :
    (completionFns β U).toFinset =
      Finset.univ.filter fun a => ∀ y, y ∉ U.toFinset → a y = β y := by
  ext a
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  match U, hU, hlen with
  | [], _, _ =>
    simp only [completionFns, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      forall_const]
    exact funext_iff
  | [u], _, _ =>
    simp only [completionFns, List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
    constructor
    · rintro ⟨d, rfl⟩ y hy
      exact Function.update_of_ne hy _ _
    · intro h
      refine ⟨a u, funext fun y => ?_⟩
      by_cases hy : y = u
      · subst hy; simp
      · rw [Function.update_of_ne hy, h y hy]
  | [u, w], hU, _ =>
    simp only [completionFns, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    constructor
    · rintro ⟨d, c, rfl⟩ y ⟨hyu, hyw⟩
      rw [Function.update_of_ne hyw, Function.update_of_ne hyu]
    · intro h
      refine ⟨a u, a w, funext fun y => ?_⟩
      by_cases hyw : y = w
      · subst hyw; simp
      · rw [Function.update_of_ne hyw]
        by_cases hyu : y = u
        · subst hyu; simp
        · rw [Function.update_of_ne hyu, h y ⟨hyu, hyw⟩]
  | _ :: _ :: _ :: _, _, hlen => simp at hlen

/-- **The prefix sum from codes.** For a legal run on a graph code, after its first `k` steps
let `U` be a list of at most two distinct present vertices whose colours are unread, and let
`β` give the colours read at the other present vertices. The value computed from the codes is
the prefix sum: the sum, over all colourings agreeing with `β` at the read present vertices,
of the product of the edge factors of the original graph. -/
theorem codePrefixValue_eq (hH : IsRealHadamard H) (g : GraphCode) (hg : g.Valid)
    {side : Fin g.vertices → Bool} (hside : (g.toGraph hg).ProperSide side)
    {ss : List (EulerStep (Fin g.vertices) (Fin g.edges.length))}
    (hss : FlatState.LegalRun (g.toGraph hg) FlatState.initial ss) (k : ℕ)
    (β : Fin g.vertices → Fin q) (U : List (Fin g.vertices)) (hU : U.Nodup)
    (hUA : ∀ u ∈ U, u ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive)
    (hlen : U.length ≤ 2) :
    codePrefixValue H g.edges (List.ofFn side) (ss.map EulerStep.code) k
        (List.ofFn fun y => (β y).val) (U.map Fin.val) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin g.vertices → Fin q =>
          ∀ y ∈ (FlatState.initial.run (ss.take k) : FlatState _ _).alive \ U.toFinset,
            a y = β y),
        ∏ e, sidedFactor H side a ((g.toGraph hg).src e) ((g.toGraph hg).dst e) := by
  set A := (FlatState.initial.run (ss.take k) : FlatState _ _).alive with hA
  have hsub : U.toFinset ⊆ A := fun u hu => hUA u (List.mem_toFinset.mp hu)
  have h1 := (hss.take k).sum_prefix hH hside (A \ U.toFinset) Finset.sdiff_subset β
  rw [Finset.sdiff_sdiff_eq_self hsub] at h1
  have h2 : codePrefixValue H g.edges (List.ofFn side) (ss.map EulerStep.code) k
      (List.ofFn fun y => (β y).val) (U.map Fin.val) =
      (q : ℤ) ^ (FlatState.merges (ss.take k) + FlatState.isolates (ss.take k)) *
        ∑ a' ∈ Finset.univ.filter (fun a' : Fin g.vertices → Fin q =>
            ∀ y, y ∉ U.toFinset → a' y = β y),
          flatProduct (g.toGraph hg) H side (FlatState.initial.run (ss.take k)) a' := by
    rw [codePrefixValue, ← List.map_take,
      FlatState.codeCount_map, ← completionFns_toFinset β U hU hlen,
      List.sum_toFinset _ (completionFns_nodup β U hU), completions_eq, List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    exact codeProduct_eq g hg side (ss.take k) a
  rw [h2]
  convert h1.symm

end Values

end SymPlGH.Paper.RealHadamard
