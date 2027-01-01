module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerPinned
public import SymPlGH.Paper.Witnesses.PinnedIsingFaceShores

/-!
# Ising prefix sums along the dual-tree schedule: the value

For Lemma 49.4, the stage of the spins, with Theorem 48.2. Fix a plane input, a site
rule at its vertices and a word `u` of spins read one axis at a time in the
reading order of the components (`globalOrder`). For one axis, the spins read
by `u` pin a prefix of the reading order (`axisPins`). The pinned Ising sum of
that axis, with sign insertions at the free sites, is the product over the
components of a factor computed at the stage of the schedule of the pins of
the component (`axisValue_eq`): the known weights of the deleted edges, whose
ends are pinned, times the pinned Ising sum of the stage graph, which has every
pinned vertex on one face, or the sum over the spins of a single vertex when
the stage has no edge (`componentSum_eq`).

The stage graph keeps every edge at a free vertex, so a free vertex keeps the
site of its original degree; the factor reads the site of every vertex from a
list given with the stage (`sitePairs`), not from the degree in the stage. The
evaluation of a stage graph is a parameter `eval` with the property
`StageEvaluator`: it computes the pinned Ising sum of any pinned plane input
with two colours, the sites read from the list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Paper.Witnesses
open scoped BigOperators

/-! ### Pins as spins -/

/-- The spin of the vertex `v` of a spin word `u` read one axis at a time in the
reading order `order` of `n` vertices: bit `ν * n + p` of `u` is the spin of
axis `ν` at the vertex `order[p]`; none when `u` is shorter. -/
def isingPin (order : List ℕ) (n : ℕ) (u : List Bool) (v : Fin n) (ν : ℕ) : Option Bool :=
  let i := ν * n + order.idxOf v.val
  if h : i < u.length then some u[i] else none

/-- The spin pinned at a vertex by a list of pins `(vertex, colour)`: the first
pin of the vertex, spin `1` when its colour is `1`. -/
def natPin (pins : List (ℕ × ℕ)) (v : ℕ) : Option Bool :=
  (pinOfList pins v).map fun c => decide (c = 1)

/-- The pins of axis `ν` read by `u`: the vertex `order[p]` with the colour of bit
`ν * n + p`, for the positions `p` that `u` reaches. -/
def axisPins (order : List ℕ) (n : ℕ) (u : List Bool) (ν : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).filter fun p => decide (ν * n + p < u.length)).map fun p =>
    (order.getD p 0, if u.getD (ν * n + p) false then 1 else 0)

theorem find?_key_of_mem {X : Type} {pins : List (ℕ × X)} (hnd : (pins.map Prod.fst).Nodup)
    {p : ℕ × X} (hp : p ∈ pins) : pins.find? (fun q => decide (q.1 = p.1)) = some p := by
  induction pins with
  | nil => simp at hp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.find?_cons]
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp
    · have hne : a.1 ≠ p.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hp')
      simp [hne, ih hnd.2 hp']

theorem pinOfList_of_mem {X : Type} {pins : List (ℕ × X)} (hnd : (pins.map Prod.fst).Nodup)
    {p : ℕ × X} (hp : p ∈ pins) : pinOfList pins p.1 = some p.2 := by
  unfold pinOfList
  rw [find?_key_of_mem hnd hp]
  rfl

theorem pinOfList_of_not_mem {X : Type} {pins : List (ℕ × X)} {v : ℕ}
    (h : v ∉ pins.map Prod.fst) : pinOfList pins v = none := by
  unfold pinOfList
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp he
  simp only [decide_eq_true_eq] at he
  exact h (he ▸ List.mem_map_of_mem hp)

theorem pinColour_of_mem {pins : List (ℕ × ℕ)} (hnd : (pins.map Prod.fst).Nodup)
    {p : ℕ × ℕ} (hp : p ∈ pins) : pinColour pins p.1 = p.2 := by
  unfold pinColour
  rw [List.headD_eq_head?_getD, List.head?_filter, find?_key_of_mem hnd hp]
  rfl

/-- The local pins of a component read its vertices through the vertex list. -/
theorem pinOfList_localPins (xs : List ℕ) (hnd : xs.Nodup) (pins : List (ℕ × ℕ)) {i : ℕ}
    (hi : i < xs.length) : pinOfList (localPins xs pins) i = pinOfList pins (xs.getD i 0) := by
  unfold pinOfList localPins
  rw [List.find?_map, List.find?_filter, Option.map_map]
  congr 1
  congr 1
  funext p
  have key : (p.1 ∈ xs ∧ xs.idxOf p.1 = i) ↔ p.1 = xs.getD i 0 := by
    constructor
    · rintro ⟨hm, rfl⟩
      rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]
    · intro h
      rw [h]
      exact ⟨by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi,
        idxOf_getD_of_nodup hnd hi⟩
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact decide_eq_decide.2 key

theorem natPin_localPins (xs : List ℕ) (hnd : xs.Nodup) (pins : List (ℕ × ℕ)) {i : ℕ}
    (hi : i < xs.length) : natPin (localPins xs pins) i = natPin pins (xs.getD i 0) := by
  unfold natPin
  rw [pinOfList_localPins xs hnd pins hi]

theorem axisPins_range (n ν : ℕ) (u : List Bool) :
    (List.range n).filter (fun p => decide (ν * n + p < u.length)) =
      List.range (min n (u.length - ν * n)) := by
  rw [← filter_range_lt_eq n _ (min_le_left _ _)]
  refine List.filter_congr fun p hp => ?_
  rw [List.mem_range] at hp
  simp only [decide_eq_decide]
  omega

/-- The pinned vertices of an axis are a prefix of the reading order. -/
theorem axisPins_fst (order : List ℕ) (n : ℕ) (hlen : order.length = n) (u : List Bool) (ν : ℕ) :
    (axisPins order n u ν).map Prod.fst = order.take (min n (u.length - ν * n)) := by
  unfold axisPins
  rw [axisPins_range, List.map_map]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take]
    omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_take]
    simp only [List.length_map, List.length_range] at h1
    rw [List.getD_eq_getElem _ _ (by omega)]

theorem axisPins_snd_lt (order : List ℕ) (n : ℕ) (u : List Bool) (ν : ℕ) :
    ∀ p ∈ axisPins order n u ν, p.2 < 2 := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  dsimp only
  split_ifs <;> omega

/-- The pins of an axis give the spins of the word. -/
theorem natPin_axisPins (order : List ℕ) (n : ℕ) (hperm : order.Perm (List.range n)) (u : List Bool)
    (ν : ℕ) (v : Fin n) : natPin (axisPins order n u ν) v.val = isingPin order n u v ν := by
  have hnd : order.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hlen : order.length = n := by rw [hperm.length_eq, List.length_range]
  have hmem : v.val ∈ order := hperm.mem_iff.2 (List.mem_range.2 v.2)
  have hidx : order.idxOf v.val < order.length := List.idxOf_lt_length_of_mem hmem
  have hkn : ((axisPins order n u ν).map Prod.fst).Nodup := by
    rw [axisPins_fst order n hlen]
    exact hnd.sublist (List.take_sublist _ _)
  dsimp only [isingPin]
  split_ifs with h
  · have hp : (v.val, if u.getD (ν * n + order.idxOf v.val) false then 1 else 0) ∈
        axisPins order n u ν := by
      unfold axisPins
      refine List.mem_map.2 ⟨order.idxOf v.val, List.mem_filter.2 ⟨List.mem_range.2 (by omega),
        by simpa using h⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
    unfold natPin
    rw [pinOfList_of_mem hkn hp, List.getD_eq_getElem _ _ h]
    simp
  · unfold natPin
    rw [pinOfList_of_not_mem]
    · rfl
    intro hv
    rw [axisPins_fst order n hlen] at hv
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 hv
    rw [List.length_take] at hj
    rw [List.getElem_take] at hjv
    have : order.idxOf v.val = j := by
      rw [← hjv]
      exact List.Nodup.idxOf_getElem hnd j _
    omega

/-! ### Sites read from a list -/

/-- The site bits of the vertices `xs` of a component, on their local
positions, as pairs `(vertex, bit)`. -/
def sitePairs (site : ℕ → Bool) (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.map fun v => (v, if site v then 1 else 0)

theorem sideAt_sitePairs (site : ℕ → Bool) (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    sideAt (sitePairs site xs) i = site (xs.getD i 0) := by
  unfold sideAt sitePairs PlanarHom.PfaffianList.lookup
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  cases h : site xs[i] <;> simp [h]

/-! ### The factor of a component -/

variable {K : Type} [Field K]

/-- The Ising weight of an edge between colours `a` and `b`. -/
def isingEntry (κ : K) (a b : ℕ) : K := if a = b then 1 else κ

/-- The product of the Ising weights of the edges deleted at the stage of the
pins `lp`, read at the pinned colours of their ends. -/
def isingDeleted (κ : K) (x : RawComponent) (lp : List (ℕ × ℕ)) : K :=
  ((stageEdges x (stageReads x lp)).map fun e =>
    isingEntry κ (pinColour lp (x.2.1.getD e (0, 0)).1) (pinColour lp (x.2.1.getD e (0, 0)).2)).prod

/-- The mixed code of the stage graph of the pins `lp`. -/
def stageMixed (x : RawComponent) (lp : List (ℕ × ℕ)) : PlanarHom.Complexity.MixedCode :=
  (stageCode x (stageReads x lp)).toPlanarHomMixedCode

/-- The sum over the spins of a single vertex: `1` when it is pinned, and
`1 ± 1` by its site when it is free. -/
def singleValue (sp lp : List (ℕ × ℕ)) : K :=
  if lp = [] then (if sideAt sp 0 then 0 else 2) else 1

/-- The factor of a component at the stage of its pins `lp`, with sites `sp`:
the weights of the deleted edges times the evaluation of the stage graph, or
the sum over the spins of its single vertex when it has no edge. -/
def componentValue (κ : K)
    (eval : (PlanarHom.Complexity.MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ) → K)
    (x : RawComponent) (lp sp : List (ℕ × ℕ)) : K :=
  isingDeleted κ x lp * (if 0 < (stageCode x (stageReads x lp)).edges.length then
    eval ((stageMixed x lp, lp), sp) else singleValue sp lp)

/-- **An evaluator of pinned Ising sums on one face**: on the mixed code and
the pins of a pinned plane input with two colours, and a list of site pairs, it
gives the pinned Ising sum with coupling `κ`, sites read from the list, and the
spin of a pinned vertex its colour. -/
def StageEvaluator (κ : K)
    (eval : (PlanarHom.Complexity.MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ) → K) : Prop :=
  ∀ (input : PinnedFaceInput 2) (sp : List (ℕ × ℕ)),
    eval ((input.graph.toPlanarHomMixedCode, input.pinPairs), sp) =
      pinnedSiteIsingSum (input.graph.toGraph input.valid) κ (fun v => sideAt sp v.val)
        (fun v => natPin input.pinPairs v.val)

theorem single_sum (sp lp : List (ℕ × ℕ)) (hlt : ∀ p ∈ lp, p.1 < 1) :
    (∑ τ : Fin 1 → Fin 2, ∏ i, pinnedSiteWeight (K := K) (sideAt sp i.val) (natPin lp i.val) (τ i))
        =
      singleValue sp lp := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  simp only [Equiv.funUnique_symm_apply, Fin.prod_univ_one, Fin.val_zero, uniqueElim_const]
  unfold singleValue
  cases lp with
  | nil =>
    have : natPin [] 0 = none := rfl
    rw [this, ite_eq_left rfl]
    unfold pinnedSiteWeight pinnedBitWeight
    cases sideAt sp 0 <;> norm_num
  | cons p l =>
    have hp : p.1 = 0 := by have := hlt p (by simp); omega
    have : natPin (p :: l) 0 = some (decide (p.2 = 1)) := by
      unfold natPin pinOfList
      simp [hp]
    rw [this, ite_eq_right (List.cons_ne_nil _ _)]
    unfold pinnedSiteWeight pinnedBitWeight
    cases decide (p.2 = 1) <;> simp

/-- The Ising sum of a stage graph is the Ising sum over the vertices of the
component with the product over the edges not deleted. -/
theorem stage_unaryIsingSum (κ : K) (c : PlaneComponent) (k : ℕ) (h : (stageCode c.raw k).Valid)
    (wt : Fin c.graph.vertices → Fin 2 → K) :
    unaryIsingSum ((stageCode c.raw k).toGraph h) κ wt =
      ∑ τ : Fin c.graph.vertices → Fin 2, (∏ i, wt i (τ i)) *
        ∏ e ∈ Finset.univ.filter (fun e : Fin c.graph.edges.length => e.val ∉ stageEdges c.raw k),
          if τ ((codeGraph c.graph c.valid).src e) = τ ((codeGraph c.graph c.valid).dst e)
            then (1 : K) else κ := by
  classical
  unfold unaryIsingSum
  refine Finset.sum_congr rfl fun τ _ => congrArg (fun x => (∏ i, wt i (τ i)) * x) ?_
  let F : Fin c.graph.edges.length → K := fun e =>
    if τ ((codeGraph c.graph c.valid).src e) = τ ((codeGraph c.graph c.valid).dst e) then 1 else κ
  have hsrc : ∀ i : Fin (stageCode c.raw k).edges.length,
      (((stageCode c.raw k).toGraph h).src i).val =
        ((codeGraph c.graph c.valid).src ((keptEquiv c k).symm i).1).val := by
    intro i
    simp [codeGraph, GraphCode.toGraph, stageCode_getElem]
  have hdst : ∀ i : Fin (stageCode c.raw k).edges.length,
      (((stageCode c.raw k).toGraph h).dst i).val =
        ((codeGraph c.graph c.valid).dst ((keptEquiv c k).symm i).1).val := by
    intro i
    simp [codeGraph, GraphCode.toGraph, stageCode_getElem]
  refine (Finset.prod_congr rfl fun e _ => ?_).trans ((Fintype.prod_equiv (keptEquiv c k).symm
    (fun e => F ((keptEquiv c k).symm e).1) (fun f => F f.1) (fun _ => rfl)).trans
      (Finset.prod_subtype _ (fun e => ?_) F).symm)
  · simp only [F]
    rw [show ((stageCode c.raw k).toGraph h).src e =
        (codeGraph c.graph c.valid).src ((keptEquiv c k).symm e).1 from Fin.ext (hsrc e),
      show ((stageCode c.raw k).toGraph h).dst e =
        (codeGraph c.graph c.valid).dst ((keptEquiv c k).symm e).1 from Fin.ext (hdst e)]
  · simp [mem_stageEdges_iff]

/-- **The pinned Ising sum of a component at its stage** (Theorem 48.2, for Ising sums with sign
insertions). If the pins of a component are the
first vertices of its reading order, each with a colour `0` or `1`, its Ising
sum with the unary weights of the sites `sp` and the pins `lp` is its factor
at the stage of the pins. -/
theorem componentSum_eq (κ : K)
    (eval : (PlanarHom.Complexity.MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ) → K)
    (heval : StageEvaluator κ eval) (c : PlaneComponent) (lp sp : List (ℕ × ℕ)) (m : ℕ)
    (hlp : ∀ p ∈ lp, p.1 < c.graph.vertices ∧ p.2 < 2)
    (hkeys : lp.map Prod.fst = (readingOrder c.raw).take m) (hpos : 0 < c.graph.vertices) :
    (∑ τ : Fin c.graph.vertices → Fin 2,
      (∏ i, pinnedSiteWeight (sideAt sp i.val) (natPin lp i.val) (τ i)) *
        ∏ e, if τ ((codeGraph c.graph c.valid).src e) = τ ((codeGraph c.graph c.valid).dst e)
          then (1 : K) else κ) =
      componentValue κ eval c.raw lp sp := by
  classical
  have hperm := (schedule_read_spec c).1
  have hnd : (readingOrder c.raw).Nodup := hperm.nodup_iff.2 List.nodup_range
  have hlen : (readingOrder c.raw).length = c.raw.1 := by
    rw [hperm.length_eq, List.length_range]
    rfl
  have hkn : (lp.map Prod.fst).Nodup := hkeys ▸ hnd.sublist (List.take_sublist _ _)
  have hreads := stageReads_of_take c.raw hnd hlen lp m hkeys
  set k := stageReads c.raw lp with hk
  have hall : ∀ v ∈ (readingOrder c.raw).take k, ∃ p ∈ lp, p.1 = v := by
    intro v hv
    rw [hreads] at hv
    have hv' : v ∈ (readingOrder c.raw).take m := by
      rw [← hlen, ← List.take_take, List.take_length] at hv
      exact hv
    rw [← hkeys] at hv'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv'
    exact ⟨p, hp, rfl⟩
  set S := stageEdges c.raw k with hSdef
  obtain ⟨hSnd, hSe⟩ := (schedule_read_spec c).2 k
  let w : (Fin c.graph.vertices → Fin 2) → K := fun τ =>
    ∏ i, pinnedSiteWeight (sideAt sp i.val) (natPin lp i.val) (τ i)
  let F : (Fin c.graph.vertices → Fin 2) → Fin c.graph.edges.length → K := fun τ e =>
    if τ ((codeGraph c.graph c.valid).src e) = τ ((codeGraph c.graph c.valid).dst e) then 1 else κ
  -- a colouring of nonzero weight has the pinned colours at the read vertices
  have hcolour : ∀ τ, w τ ≠ 0 → ∀ v ∈ (readingOrder c.raw).take k, ∀ hv : v < c.graph.vertices,
      (τ ⟨v, hv⟩).val = pinColour lp v := by
    intro τ hw v hv hvn
    obtain ⟨p, hp, rfl⟩ := hall v hv
    have hne := Finset.prod_ne_zero_iff.1 hw ⟨p.1, hvn⟩ (Finset.mem_univ _)
    have hpin : natPin lp p.1 = some (decide (p.2 = 1)) := by
      unfold natPin
      rw [pinOfList_of_mem hkn hp]
      rfl
    rw [pinColour_of_mem hkn hp]
    simp only [hpin, pinnedSiteWeight, pinnedBitWeight] at hne
    have h2 := (hlp p hp).2
    have hτ := (τ ⟨p.1, hvn⟩).isLt
    split_ifs at hne with heq
    · have hiff := decide_eq_decide.1 heq
      rw [Fin.ext_iff, Fin.val_one] at hiff
      by_cases h1 : p.2 = 1
      · rw [h1]; exact hiff.2 h1
      · have := mt hiff.1 h1
        omega
    · exact absurd rfl hne
  have hdel : ∀ τ, w τ * ∏ e ∈ Finset.univ.filter (fun e : Fin c.graph.edges.length => e.val ∈ S),
      F τ e = w τ * isingDeleted κ c.raw lp := by
    intro τ
    by_cases hw : w τ = 0
    · rw [hw, zero_mul, zero_mul]
    congr 1
    unfold isingDeleted
    rw [← hk, ← hSdef, ← prod_filter_val_mem S hSnd (fun e he => (hSe e he).1)]
    refine Finset.prod_congr rfl fun e he => ?_
    have heS : e.val ∈ S := (Finset.mem_filter.1 he).2
    have hends := (hSe e.val heS).2
    have hget : c.raw.2.1.getD e.val (0, 0) = c.graph.edges.get e := by
      change c.graph.edges.getD e.val (0, 0) = _
      rw [List.getD_eq_getElem _ _ e.2]
      rfl
    have hm1 : (c.graph.edges.get e).1 ∈ edgeEnds c.raw e.val := by
      unfold edgeEnds
      rw [hget]
      simp
    have hm2 : (c.graph.edges.get e).2 ∈ edgeEnds c.raw e.val := by
      unfold edgeEnds
      rw [hget]
      simp
    have h1 := hcolour τ hw _ (hends _ hm1) ((c.valid e).1)
    have h2 := hcolour τ hw _ (hends _ hm2) ((c.valid e).2)
    rw [hget]
    simp only [F, codeGraph, GraphCode.toGraph]
    unfold isingEntry
    rw [← h1, ← h2]
    exact if_congr Fin.ext_iff rfl rfl
  have hsplit : (∑ τ, w τ * ∏ e, F τ e) = isingDeleted κ c.raw lp *
      ∑ τ, w τ * ∏ e ∈ Finset.univ.filter (fun e : Fin c.graph.edges.length => e.val ∉ S),
          F τ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => e.val ∈ S), ← mul_assoc,
      hdel τ]
    ring
  change (∑ τ, w τ * ∏ e, F τ e) = _
  rw [hsplit]
  unfold componentValue
  congr 1
  split_ifs with hm
  · have hv := heval (lpStageInput stage_rows_spec stage_face_spec schedule_read_spec c lp hlp hm) sp
    rw [show (lpStageInput stage_rows_spec stage_face_spec schedule_read_spec c lp hlp hm).pinPairs = lp
      from finPins_map c lp hlp] at hv
    rw [show eval ((stageMixed c.raw lp, lp), sp) = _ from hv]
    exact (stage_unaryIsingSum κ c k _ _).symm
  · have hm0 : (stageCode c.raw k).edges.length = 0 := Nat.eq_zero_of_not_pos hm
    have hall' : ∀ e : Fin c.graph.edges.length, e.val ∈ S := by
      intro e
      by_contra he
      have hkept : e.val ∈ keptEdges c.raw S := by
        unfold keptEdges
        exact List.mem_filter.2 ⟨List.mem_range.2 e.2, by simpa using he⟩
      have : (keptEdges c.raw S).length = 0 := by simpa [stageCode] using hm0
      rw [List.length_eq_zero_iff] at this
      rw [this] at hkept
      simp at hkept
    have hone : ∀ τ, ∏ e ∈ Finset.univ.filter (fun e : Fin c.graph.edges.length => e.val ∉ S),
        F τ e = 1 :=
      fun τ => Finset.prod_eq_one fun e he => absurd (hall' e) (Finset.mem_filter.1 he).2
    simp only [hone, mul_one, w]
    have hle : c.graph.vertices ≤ 1 := (stage_face_spec c k).2.2.2 hm0
    have h1 : c.graph.vertices = 1 := by omega
    have hlt : ∀ p ∈ lp, p.1 < 1 := fun p hp => h1 ▸ (hlp p hp).1
    revert hlt
    generalize c.graph.vertices = n at h1 ⊢
    subst h1
    intro hlt
    exact single_sum sp lp hlt

/-! ### The axis value -/

/-- The value of one axis computed from the components: the product of their
factors at the stages of their pins, the sites read through the vertex
lists. -/
def axisValue (κ : K) (eval : (PlanarHom.Complexity.MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ) → K)
    (site : ℕ → Bool) (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) : K :=
  ((componentRecords G).map fun t =>
    componentValue κ eval t.2 (localPins t.1 pins) (sitePairs site t.1)).prod

/-- **The pinned Ising sum of an axis along the dual-tree schedule** (for Lemma 49.4, the stage of the spins, and
Theorem 48.2). For a site rule `site` at the
vertices, the pinned Ising sum of a plane input with coupling `κ`, a sign at
every free site and the spins of axis `ν` read by `u` in the reading order, is
the product over the components of their factors at the stages of the pins. -/
theorem axisValue_eq (κ : K)
    (eval : (PlanarHom.Complexity.MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ) → K)
    (heval : StageEvaluator κ eval) (site : ℕ → Bool) (G : PlaneGraphInput) (u : List Bool)
    (ν : ℕ) :
    axisValue κ eval site G (axisPins (globalOrder (componentRecords G)) G.val.vertices u ν) =
      pinnedSiteIsingSum (G.val.toGraph (Classical.choose G.property)) κ (fun v => site v.val)
        (fun v => isingPin (globalOrder (componentRecords G)) G.val.vertices u v ν) := by
  classical
  set order := globalOrder (componentRecords G)
  set n := G.val.vertices
  set P := axisPins order n u ν with hPdef
  have horder : order.Perm (List.range n) :=
    isReadingOrder_globalOrder component_split schedule_read_spec G
  have hlen : order.length = n := by rw [horder.length_eq, List.length_range]
  have hP := axisPins_fst order n hlen u ν
  obtain ⟨Ks, hKs, hw⟩ := componentSplit_weighted G
  have h := hw (q := 2) (R := K) (fun v c => pinnedSiteWeight (site v) (natPin P v) c)
    (fun a b => if a = b then 1 else κ)
  have hcomp : ∀ Kt ∈ Ks.zip (componentRecords G),
      componentValue κ eval Kt.2.2 (localPins Kt.2.1 P) (sitePairs site Kt.2.1) =
        ∑ τ : Fin Kt.1.graph.vertices → Fin 2,
          (∏ i, pinnedSiteWeight (site (Kt.2.1.getD i.val 0)) (natPin P (Kt.2.1.getD i.val 0))
              (τ i)) *
            ∏ e, if τ ((codeGraph Kt.1.graph Kt.1.valid).src e) =
              τ ((codeGraph Kt.1.graph Kt.1.valid).dst e) then (1 : K) else κ := by
    intro Kt hKt
    obtain ⟨hraw, hmem⟩ := zip_raw hKs Kt hKt
    have hn : Kt.2.1.length = Kt.1.graph.vertices := by
      rw [← component_split.vertices G _ hmem, ← hraw]
      rfl
    have hnt : Kt.2.1.Nodup := component_split.nodup G _ hmem
    have hlp : ∀ p ∈ localPins Kt.2.1 P, p.1 < Kt.1.graph.vertices ∧ p.2 < 2 := by
      intro p hp
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hp0m, hp0x⟩ := List.mem_filter.1 hp0
      have hmem0 : p0.1 ∈ Kt.2.1 := by simpa using hp0x
      exact ⟨hn ▸ List.idxOf_lt_length_of_mem hmem0, axisPins_snd_lt order n u ν p0 hp0m⟩
    obtain ⟨m, hm⟩ := localPins_fst_eq_take component_split schedule_read_spec G P _ hP hmem
    rw [← hraw] at hm
    have hpos : 0 < Kt.1.graph.vertices := by
      rw [← hn]
      exact List.length_pos_of_ne_nil (component_split.nonempty G _ hmem)
    rw [← hraw, ← componentSum_eq κ eval heval Kt.1 _ _ m hlp hm hpos]
    refine Finset.sum_congr rfl fun τ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : i.val < Kt.2.1.length := by rw [hn]; exact i.isLt
    rw [sideAt_sitePairs site _ hi, natPin_localPins _ hnt P hi]
  unfold axisValue
  rw [← map_zip_snd hKs, List.map_congr_left hcomp, ← h]
  unfold pinnedSiteIsingSum unaryIsingSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [natPin_axisPins order n horder u ν v]

end SymPlGH.Paper.RealHadamard
