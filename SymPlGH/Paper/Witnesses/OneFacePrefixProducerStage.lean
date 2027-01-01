module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerWords
public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerSums
public import SymPlGH.Paper.Witnesses.OneFaceScheduleStatement

/-!
# The pinned sum of one component at a stage of the schedule

Let a plane component carry prescribed colours at some of its vertices, and
let `k` be the least number such that every prescribed vertex is among the
first `k` vertices of the reading order (`stageReads`). If every one of these
first `k` vertices is prescribed, the pinned sum of the component is the
product of the weights of the edges deleted at that stage, read at the
prescribed colours, and the pinned value of the stage (Section 48):
the hypothesis evaluates it when the stage has an edge; otherwise the stage is
one vertex and the pinned value counts the colours agreeing with every pin
(`componentPinnedSum_eq_stage`).

The record of the stage, `stageRecord`, is the record of the pinned input of
the stage (`pinRecord_stageInput`). The pinned value of a record does not
depend on the input chosen for it (`pinnedRecordValue_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement

/-! ### Records determine pinned values -/

theorem pinnedValue_congr_record {q : ℕ} (P : Presentation q) (a b : PinnedFaceInput q)
    (h : a.pinRecord = b.pinRecord) : pinnedValue P a = pinnedValue P b := by
  have hg : a.graph = b.graph := congrArg Prod.fst h
  have hp : a.pins.map (fun p => (p.1.val, p.2.val)) = b.pins.map (fun p => (p.1.val, p.2.val)) :=
    congrArg (fun r : FaceRecord => r.2.2.2) h
  cases a with
  | mk ga va ra ca za fa pa cfa =>
  cases b with
  | mk gb vb rb cb zb fb pb cfb =>
  simp only at hg hp
  subst hg
  have hpins : pa = pb := by
    refine List.map_injective_iff.2 ?_ hp
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (Fin.ext hxy.1) (Fin.ext hxy.2)
  subst hpins
  rfl

theorem pinnedRecordValue_eq {q : ℕ} (P : Presentation q) (input : PinnedFaceInput q)
    {r : FaceRecord}
    (h : IsPinnedRecord q r) (hr : input.pinRecord = r) :
    pinnedRecordValue P ⟨r, h⟩ = pinnedValue P input :=
  pinnedValue_congr_record P _ _ ((Classical.choose_spec h).trans hr.symm)

/-! ### Stage data from prescribed colours -/

/-- The number of vertices read at the stage of the prescribed colours `lp`:
the least `k` such that every prescribed vertex is among the first `k` read. -/
def stageReads (x : RawComponent) (lp : List (ℕ × ℕ)) : ℕ :=
  ((List.range x.1).filter fun i => lp.any fun p => decide (i ≤ (readingOrder x).idxOf p.1)).length

/-- The colour prescribed at a vertex by its first pin. -/
def pinColour (lp : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((lp.filter fun p => decide (p.1 = v)).headD (0, 0)).2

/-- The matrix entry at two colour values, zero off the colours. -/
def entryAt {q : ℕ} (P : Presentation q) (a b : ℕ) : P.field.K :=
  if h : a < q ∧ b < q then P.interaction.table ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- The product of the weights of the deleted edges at the prescribed colours. -/
def deletedWeight {q : ℕ} (P : Presentation q) (x : RawComponent) (lp : List (ℕ × ℕ)) : P.field.K :=
  ((stageEdges x (stageReads x lp)).map fun e =>
    entryAt P (pinColour lp (x.2.1.getD e (0, 0)).1) (pinColour lp (x.2.1.getD e (0, 0)).2)).prod

/-- The number of colours agreeing with every pin. -/
def colourCount (q : ℕ) (lp : List (ℕ × ℕ)) : ℕ :=
  ((List.range q).filter fun c => lp.all fun p => decide (p.2 = c)).length

/-- The record of the stage of the prescribed colours `lp`. -/
def stageRecord (x : RawComponent) (lp : List (ℕ × ℕ)) : FaceRecord :=
  (stageCode x (stageReads x lp), (stageRows x (stageReads x lp),
    (stageFaceDart x (stageReads x lp), lp)))

theorem pin_mem_take_stageReads (K : PlaneComponent) (hS : ScheduleReadSpec) (lp : List (ℕ × ℕ))
    (hlt : ∀ p ∈ lp, p.1 < K.graph.vertices) :
    ∀ p ∈ lp, p.1 ∈ (readingOrder K.raw).take (stageReads K.raw lp) := by
  intro p hp
  have hperm := (hS K).1
  have hmem : p.1 ∈ readingOrder K.raw := hperm.mem_iff.2 (List.mem_range.2 (hlt p hp))
  have hidx := List.idxOf_lt_length_of_mem hmem
  have hlen : (readingOrder K.raw).length = K.graph.vertices := by
    rw [hperm.length_eq, List.length_range]
  have hle : (readingOrder K.raw).idxOf p.1 + 1 ≤ stageReads K.raw lp := by
    unfold stageReads
    have hsub : List.Sublist (List.range ((readingOrder K.raw).idxOf p.1 + 1))
        (List.range K.raw.1) :=
      List.range_sublist.2 (by change _ ≤ K.graph.vertices; omega)
    have hf := (hsub.filter fun i => lp.any fun p => decide
        (i ≤ (readingOrder K.raw).idxOf p.1)).length_le
    rw [List.filter_eq_self.2 (fun i hi => by
      rw [List.any_eq_true]
      exact ⟨p, hp, by rw [List.mem_range] at hi; simp; omega⟩), List.length_range] at hf
    exact hf
  rw [List.mem_iff_getElem]
  refine ⟨(readingOrder K.raw).idxOf p.1, ?_, ?_⟩
  · rw [List.length_take]; omega
  · rw [List.getElem_take]; exact List.getElem_idxOf hidx

/-- The pins of a component as pairs of a vertex and a colour. -/
def finPins {q : ℕ} (K : PlaneComponent) (lp : List (ℕ × ℕ))
    (h : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q) : List (Fin K.graph.vertices × Fin q) :=
  lp.pmap (fun p hp => (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)) h

theorem finPins_map {q : ℕ} (K : PlaneComponent) (lp : List (ℕ × ℕ))
    (h : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q) :
    (finPins K lp h).map (fun p => (p.1.val, p.2.val)) = lp := by
  unfold finPins
  rw [List.map_pmap]
  simp

theorem mem_finPins {q : ℕ} (K : PlaneComponent) (lp : List (ℕ × ℕ))
    (h : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q) (p : Fin K.graph.vertices × Fin q) :
    p ∈ finPins K lp h ↔ (p.1.val, p.2.val) ∈ lp := by
  unfold finPins
  rw [List.mem_pmap]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hp
    exact ⟨_, hp, rfl⟩

variable (hR : StageRowsSpec) (hF : StageFaceSpec hR)

/-- The pinned input of the stage of the prescribed colours `lp`. -/
def lpStageInput {q : ℕ} (hS : ScheduleReadSpec) (K : PlaneComponent) (lp : List (ℕ × ℕ))
    (h : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q)
    (hm : 0 < (stageCode K.raw (stageReads K.raw lp)).edges.length) : PinnedFaceInput q :=
  stageInput hR hF K (stageReads K.raw lp) (finPins K lp h)
    (fun p hp => pin_mem_take_stageReads K hS lp (fun p hp => (h p hp).1) _
      ((mem_finPins K lp h p).1 hp)) hm

theorem pinRecord_stageInput {q : ℕ} (hS : ScheduleReadSpec) (K : PlaneComponent)
    (lp : List (ℕ × ℕ))
    (h : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q)
    (hm : 0 < (stageCode K.raw (stageReads K.raw lp)).edges.length) :
    (lpStageInput hR hF hS K lp h hm).pinRecord = stageRecord K.raw lp := by
  unfold lpStageInput stageInput stageRecord PinnedFaceInput.pinRecord
  simp only
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (finPins_map K lp h)))
  simp only
  rw [← (hR K (stageReads K.raw lp)).2.2.2, List.map_ofFn]
  rfl

include hR hF in
theorem isPinnedRecord_stageRecord {q : ℕ} (hS : ScheduleReadSpec) (K : PlaneComponent)
    (lp : List (ℕ × ℕ)) (h : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q)
    (hm : 0 < (stageCode K.raw (stageReads K.raw lp)).edges.length) :
    IsPinnedRecord q (stageRecord K.raw lp) :=
  ⟨_, pinRecord_stageInput hR hF hS K lp h hm⟩


/-! ### The pinned sum of a component -/

/-- The pinned sum of a plane component: the sum over its colourings agreeing
with the prescribed colours `lp` of the product of one matrix entry per edge
occurrence. -/
def componentPinnedSum {q : ℕ} (P : Presentation q) (K : PlaneComponent) (lp : List (ℕ × ℕ)) :
    P.field.K := by
  classical
  exact ∑ τ : Fin K.graph.vertices → Fin q, if Agrees τ lp then
    ∏ e : Fin K.graph.edges.length, P.interaction.table (τ ((codeGraph K.graph K.valid).src e))
      (τ ((codeGraph K.graph K.valid).dst e)) else 0

theorem exists_pinColour (lp : List (ℕ × ℕ)) (v : ℕ) (h : ∃ p ∈ lp, p.1 = v) :
    ∃ p ∈ lp, p.1 = v ∧ pinColour lp v = p.2 := by
  unfold pinColour
  cases hf : lp.filter (fun p => decide (p.1 = v)) with
  | nil =>
    obtain ⟨p, hp, hpv⟩ := h
    have : p ∈ lp.filter (fun p => decide (p.1 = v)) := List.mem_filter.2 ⟨hp, by simp [hpv]⟩
    rw [hf] at this
    simp at this
  | cons p0 t =>
    have : p0 ∈ lp.filter (fun p => decide (p.1 = v)) := by rw [hf]; simp
    obtain ⟨hp0, hv⟩ := List.mem_filter.1 this
    exact ⟨p0, hp0, by simpa using hv, rfl⟩

theorem agrees_iff_finPins {q : ℕ} (K : PlaneComponent) (lp : List (ℕ × ℕ))
    (h : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q) (τ : Fin K.graph.vertices → Fin q) :
    Agrees τ lp ↔ ∀ p ∈ finPins K lp h, τ p.1 = p.2 := by
  constructor
  · intro hA p hp
    obtain ⟨_, hv⟩ := hA _ ((mem_finPins K lp h p).1 hp)
    exact Fin.ext hv
  · intro hA p hp
    refine ⟨(h p hp).1, ?_⟩
    have := hA (⟨p.1, (h p hp).1⟩, ⟨p.2, (h p hp).2⟩) ((mem_finPins K lp h _).2 hp)
    exact congrArg Fin.val this

theorem prod_filter_val_mem {M : Type} [CommMonoid M] {m : ℕ} (S : List ℕ) (hnd : S.Nodup)
    (hlt : ∀ e ∈ S, e < m) (g : ℕ → M) :
    ∏ e ∈ Finset.univ.filter (fun e : Fin m => e.val ∈ S), g e.val = (S.map g).prod := by
  rw [← List.prod_toFinset g hnd]
  have hmap : (Finset.univ.filter (fun e : Fin m => e.val ∈ S)).map Fin.valEmbedding =
      S.toFinset := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      List.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact he
    · intro hx
      exact ⟨⟨x, hlt x hx⟩, hx, rfl⟩
  rw [← hmap, Finset.prod_map]
  rfl

theorem length_filter_range_eq_card (q : ℕ) (p : ℕ → Bool) :
    ((List.range q).filter p).length = (Finset.univ.filter fun c : Fin q => p c.val =
        true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter p)]
  have hmap : (Finset.univ.filter fun c : Fin q => p c.val = true).map Fin.valEmbedding =
      ((List.range q).filter p).toFinset := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.2, hc⟩
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x, hx⟩, hp, rfl⟩
  rw [← hmap, Finset.card_map]

open scoped Classical in
theorem sum_agrees_one {q : ℕ} {R : Type} [CommSemiring R] (lp : List (ℕ × ℕ))
    (hlt : ∀ p ∈ lp, p.1 < 1) :
    (∑ τ : Fin 1 → Fin q, if Agrees τ lp then (1 : R) else 0) = (colourCount q lp : R) := by
  classical
  rw [← (Equiv.funUnique (Fin 1) (Fin q)).symm.sum_comp]
  have hiff : ∀ c : Fin q, Agrees ((Equiv.funUnique (Fin 1) (Fin q)).symm c) lp ↔
      (lp.all fun p => decide (p.2 = c.val)) = true := by
    intro c
    simp only [Agrees, List.all_eq_true, decide_eq_true_eq, Equiv.funUnique_symm_apply]
    constructor
    · intro hA p hp
      obtain ⟨_, hv⟩ := hA p hp
      exact hv.symm
    · intro hA p hp
      exact ⟨hlt p hp, (hA p hp).symm⟩
  simp only [fun c => if_congr (hiff c) (rfl : (1 : R) = 1) (rfl : (0 : R) = 0)]
  rw [Finset.sum_boole, colourCount, length_filter_range_eq_card]

variable {hR hF}

/-- **The pinned sum of a component at its stage** (Section 48). If
every one of the first `k` vertices read is prescribed, `k` the stage of the
prescribed colours, the pinned sum is the weight of the deleted edges times
the pinned value of the stage when it has an edge, and times the number of
colours agreeing with every pin when it has none. -/
theorem componentPinnedSum_eq_stage {q : ℕ} (P : Presentation q) (hV : StageValueSpec hR hF)
    (hS : ScheduleReadSpec) (K : PlaneComponent) (lp : List (ℕ × ℕ))
    (h : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q)
    (hall : ∀ v ∈ (readingOrder K.raw).take (stageReads K.raw lp), ∃ p ∈ lp, p.1 = v)
    (hn : 0 < K.graph.vertices) :
    componentPinnedSum P K lp = deletedWeight P K.raw lp *
      (if hm : 0 < (stageCode K.raw (stageReads K.raw lp)).edges.length then
        pinnedValue P (lpStageInput hR hF hS K lp h hm) else (colourCount q lp : P.field.K)) := by
  classical
  set k := stageReads K.raw lp with hk
  set S := stageEdges K.raw k with hSdef
  obtain ⟨hnd, hSe⟩ := (hS K).2 k
  let f : (Fin K.graph.vertices → Fin q) → Fin K.graph.edges.length → P.field.K := fun τ e =>
    P.interaction.table (τ ((codeGraph K.graph K.valid).src e))
        (τ ((codeGraph K.graph K.valid).dst e))
  have hdel : ∀ τ, Agrees τ lp →
      ∏ e ∈ Finset.univ.filter (fun e : Fin K.graph.edges.length => e.val ∈ S), f τ e =
        deletedWeight P K.raw lp := by
    intro τ hA
    have hcol : ∀ v ∈ (readingOrder K.raw).take k, ∀ hv : v < K.graph.vertices,
        ((τ ⟨v, hv⟩ : Fin q) : ℕ) = pinColour lp v := by
      intro v hv hvn
      obtain ⟨p, hp, hpv, hc⟩ := exists_pinColour lp v (hall v hv)
      obtain ⟨_, hτ⟩ := hA p hp
      rw [hc, ← hτ]
      subst hpv
      rfl
    unfold deletedWeight
    rw [← hk, ← hSdef, ← prod_filter_val_mem S hnd (fun e he => (hSe e he).1)]
    refine Finset.prod_congr rfl fun e he => ?_
    have heS : e.val ∈ S := (Finset.mem_filter.1 he).2
    have hends := (hSe e.val heS).2
    have hget : K.raw.2.1.getD e.val (0, 0) = K.graph.edges.get e := by
      change K.graph.edges.getD e.val (0, 0) = _
      rw [List.getD_eq_getElem _ _ e.2]
      rfl
    have hm1 : (K.graph.edges.get e).1 ∈ edgeEnds K.raw e.val := by
      unfold edgeEnds
      rw [hget]
      simp
    have hm2 : (K.graph.edges.get e).2 ∈ edgeEnds K.raw e.val := by
      unfold edgeEnds
      rw [hget]
      simp
    have h1 := hcol _ (hends _ hm1) ((K.valid e).1)
    have h2 := hcol _ (hends _ hm2) ((K.valid e).2)
    rw [hget]
    simp only [f, codeGraph, GraphCode.toGraph]
    unfold entryAt
    rw [← h1, ← h2, dite_eq_left ⟨Fin.is_lt _, Fin.is_lt _⟩]
  have hsplit : componentPinnedSum P K lp = deletedWeight P K.raw lp *
      ∑ τ : Fin K.graph.vertices → Fin q, if Agrees τ lp then
        ∏ e ∈ Finset.univ.filter (fun e : Fin K.graph.edges.length => e.val ∉ S), f τ e else 0 := by
    unfold componentPinnedSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with hA
    · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => e.val ∈ S), hdel τ hA]
    · rw [mul_zero]
  rw [hsplit]
  congr 1
  split_ifs with hm
  · have hv := hV P K k (finPins K lp h)
      (fun p hp => pin_mem_take_stageReads K hS lp (fun p hp => (h p hp).1) _
        ((mem_finPins K lp h p).1 hp)) hm
    unfold lpStageInput
    rw [hv]
    refine Finset.sum_congr rfl fun τ _ => if_congr (agrees_iff_finPins K lp h τ) rfl rfl
  · have hm0 : (stageCode K.raw k).edges.length = 0 := Nat.eq_zero_of_not_pos hm
    have hall' : ∀ e : Fin K.graph.edges.length, e.val ∈ S := by
      intro e
      by_contra he
      have hkept : e.val ∈ keptEdges K.raw S := by
        unfold keptEdges
        exact List.mem_filter.2 ⟨List.mem_range.2 e.2, by simpa using he⟩
      have : (keptEdges K.raw S).length = 0 := by simpa [stageCode] using hm0
      rw [List.length_eq_zero_iff] at this
      rw [this] at hkept
      simp at hkept
    have hone : ∀ τ, ∏ e ∈ Finset.univ.filter (fun e : Fin K.graph.edges.length => e.val ∉ S),
        f τ e = 1 :=
      fun τ => Finset.prod_eq_one fun e he => absurd (hall' e) (Finset.mem_filter.1 he).2
    simp only [hone]
    have hle : K.graph.vertices ≤ 1 := (hF K k).2.2.2 hm0
    have h1 : K.graph.vertices = 1 := by omega
    have hlt : ∀ p ∈ lp, p.1 < 1 := fun p hp => h1 ▸ (h p hp).1
    revert hlt
    generalize K.graph.vertices = n at h1 ⊢
    subst h1
    intro hlt
    exact sum_agrees_one lp hlt

end SymPlGH.Paper.Witnesses
