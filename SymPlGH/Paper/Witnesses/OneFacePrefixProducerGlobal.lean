module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerSplit
public import SymPlGH.Paper.Witnesses.OneFaceEmbed

/-!
# The pinned sum of a plane input over its components

The pinned sum of a plane input is the product over its components of their
pinned sums, each with the pins at its vertices on its local vertex numbers
(`pinnedGraphSum_eq_prod`). When the pinned vertices are the first vertices of
the reading order, each component is at a stage of its schedule whose read
vertices are all pinned, and its pinned sum is the weight of its deleted edges
times the pinned value of the stage (`pinnedGraphSum_eq_prod_stage`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation

theorem zip_raw {Ks : List PlaneComponent} {recs : List ComponentRecord}
    (h : Ks.map PlaneComponent.raw = recs.map Prod.snd) :
    ∀ Kt ∈ Ks.zip recs, Kt.1.raw = Kt.2.2 ∧ Kt.2 ∈ recs := by
  induction Ks generalizing recs with
  | nil => simp
  | cons K Ks ih =>
    cases recs with
    | nil => simp at h
    | cons t recs =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro Kt hKt
      rw [List.zip_cons_cons, List.mem_cons] at hKt
      rcases hKt with rfl | hKt
      · exact ⟨h.1, by simp⟩
      · obtain ⟨h1, h2⟩ := ih h.2 Kt hKt
        exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem map_zip_snd {Ks : List PlaneComponent} {recs : List ComponentRecord}
    (h : Ks.map PlaneComponent.raw = recs.map Prod.snd) {β : Type} (g : ComponentRecord → β) :
    (Ks.zip recs).map (fun Kt => g Kt.2) = recs.map g := by
  have hl : Ks.length = recs.length := by
    simpa using congrArg List.length h
  have e : (fun Kt : PlaneComponent × ComponentRecord => g Kt.2) = g ∘ Prod.snd := rfl
  rw [e, ← List.map_map, List.map_snd_zip (by omega)]

variable {q : ℕ} (P : Presentation q)

open scoped Classical in
theorem prod_boole_agrees {n : ℕ} (σ : Fin n → Fin q) (pins : List (ℕ × ℕ))
    (hlt : ∀ p ∈ pins, p.1 < n) {R : Type} [CommSemiring R] :
    (∏ v : Fin n, (if ∀ p ∈ pins, p.1 = v.val → p.2 = (σ v).val then (1 : R) else 0)) =
      if Agrees σ pins then 1 else 0 := by
  classical
  rw [Finset.prod_boole]
  have hiff : (∀ v ∈ (Finset.univ : Finset (Fin n)), ∀ p ∈ pins, p.1 = v.val → p.2 = (σ v).val) ↔
      Agrees σ pins := by
    constructor
    · intro h p hp
      exact ⟨hlt p hp, (h ⟨p.1, hlt p hp⟩ (Finset.mem_univ _) p hp rfl).symm⟩
    · intro h v _ p hp hpv
      obtain ⟨hl, hv⟩ := h p hp
      rw [← hv]
      congr 2
      exact Fin.ext hpv
  by_cases hA : Agrees σ pins
  · rw [ite_eq_left (hiff.2 hA), ite_eq_left hA]
  · rw [ite_eq_right (mt hiff.1 hA), ite_eq_right hA]

open scoped Classical in
theorem prod_boole_localPins {n : ℕ} (xs : List ℕ) (hnd : xs.Nodup) (hn : xs.length = n)
    (τ : Fin n → Fin q) (pins : List (ℕ × ℕ)) {R : Type} [CommSemiring R] :
    (∏ i : Fin n, (if ∀ p ∈ pins, p.1 = xs.getD i.val 0 → p.2 = (τ i).val then (1 : R) else 0)) =
      if Agrees τ (localPins xs pins) then 1 else 0 := by
  classical
  rw [Finset.prod_boole]
  subst hn
  have hiff : (∀ i ∈ (Finset.univ : Finset (Fin xs.length)), ∀ p ∈ pins, p.1 = xs.getD i.val 0 →
      p.2 = (τ i).val) ↔ Agrees τ (localPins xs pins) := by
    constructor
    · intro h p' hp'
      unfold localPins at hp'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨hpmem, hpx⟩ := List.mem_filter.1 hp
      have hmem : p.1 ∈ xs := by simpa using hpx
      have hidx := List.idxOf_lt_length_of_mem hmem
      refine ⟨hidx, ?_⟩
      have := h ⟨xs.idxOf p.1, hidx⟩ (Finset.mem_univ _) p hpmem (by
        simp only
        rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx])
      exact this.symm
    · intro h i _ p hp hpv
      have hmem : p.1 ∈ xs := by
        rw [hpv, List.getD_eq_getElem _ _ i.2]
        exact List.getElem_mem _
      have hloc : (xs.idxOf p.1, p.2) ∈ localPins xs pins :=
        List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using hmem⟩, rfl⟩
      obtain ⟨_, hv⟩ := h _ hloc
      have hi : xs.idxOf p.1 = i.val := by
        rw [hpv]
        exact idxOf_getD_of_nodup hnd i.2
      rw [← hv]
      congr 2
      exact Fin.ext hi
  by_cases hA : Agrees τ (localPins xs pins)
  · rw [ite_eq_left (hiff.2 hA), ite_eq_left hA]
  · rw [ite_eq_right (mt hiff.1 hA), ite_eq_right hA]

/-- **The pinned sum over the components** of a plane input. -/
theorem pinnedGraphSum_eq_prod (G : PlaneGraphInput) (pins : List (ℕ × ℕ))
    (hlt : ∀ p ∈ pins, p.1 < G.val.vertices) :
    ∃ Ks : List PlaneComponent, Ks.map PlaneComponent.raw = (componentRecords G).map Prod.snd ∧
      pinnedGraphSum P G pins = ((Ks.zip (componentRecords G)).map fun Kt =>
        componentPinnedSum P Kt.1 (localPins Kt.2.1 pins)).prod := by
  classical
  obtain ⟨Ks, hKs, hw⟩ := componentSplit_weighted G
  refine ⟨Ks, hKs, ?_⟩
  have h := hw (R := P.field.K) (fun v c => if ∀ p ∈ pins, p.1 = v → p.2 = c.val then 1 else 0)
    P.interaction.table
  unfold pinnedGraphSum
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [prod_boole_agrees σ pins hlt]
    split_ifs <;> simp
  · congr 1
    refine List.map_congr_left fun Kt hKt => ?_
    obtain ⟨hraw, hmem⟩ := zip_raw hKs Kt hKt
    have hn : Kt.2.1.length = Kt.1.graph.vertices := by
      rw [← component_split.vertices G _ hmem, ← hraw]
      rfl
    unfold componentPinnedSum
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [prod_boole_localPins Kt.2.1 (component_split.nodup G _ hmem) hn τ pins]
    split_ifs <;> simp

/-! ### Components at their stages -/

/-- The pinned value of the stage record, through the hypothesis on records. -/
def oracleValue (x : RawComponent) (lp : List (ℕ × ℕ)) : P.field.K := by
  classical
  exact if h : IsPinnedRecord q (stageRecord x lp) then pinnedRecordValue P ⟨_, h⟩ else 0

/-- The value of a component at the stage of its pins: the weight of the
deleted edges times the pinned value of the stage, or times the number of
colours agreeing with every pin when the stage has no edge. -/
def stageValue (x : RawComponent) (lp : List (ℕ × ℕ)) : P.field.K :=
  deletedWeight P x lp * (if 0 < (stageCode x (stageReads x lp)).edges.length then
    oracleValue P x lp else (colourCount q lp : P.field.K))

variable {hR : StageRowsSpec} {hF : StageFaceSpec hR}

/-- **The pinned sum at the stages of the components** (Section 48):
when the pinned vertices are the first vertices of the reading order and the
pinned colours are colours, the pinned sum of a plane input is the product of
the values of its components at the stages of their pins. -/
theorem pinnedGraphSum_eq_stages (hV : StageValueSpec hR hF) (hS : ScheduleReadSpec)
    (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) (K0 : ℕ)
    (hpins : pins.map Prod.fst = (globalOrder (componentRecords G)).take K0)
    (hcol : ∀ p ∈ pins, p.2 < q) :
    pinnedGraphSum P G pins =
      ((componentRecords G).map fun t => stageValue P t.2 (localPins t.1 pins)).prod := by
  classical
  have hlt : ∀ p ∈ pins, p.1 < G.val.vertices := by
    intro p hp
    have hm : p.1 ∈ (globalOrder (componentRecords G)).take K0 := by
      rw [← hpins]; exact List.mem_map_of_mem hp
    have := (isReadingOrder_globalOrder component_split hS G).subset (List.mem_of_mem_take hm)
    simpa using this
  obtain ⟨Ks, hKs, h⟩ := pinnedGraphSum_eq_prod P G pins hlt
  rw [h, ← map_zip_snd hKs (fun t => stageValue P t.2 (localPins t.1 pins))]
  congr 1
  refine List.map_congr_left fun Kt hKt => ?_
  obtain ⟨hraw, hmem⟩ := zip_raw hKs Kt hKt
  set K := Kt.1
  set t := Kt.2
  set lp := localPins t.1 pins
  have hn : t.1.length = K.graph.vertices := by
    rw [← component_split.vertices G _ hmem, ← hraw]
    rfl
  have hh : ∀ p ∈ lp, p.1 < K.graph.vertices ∧ p.2 < q := by
    intro p hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hp0m, hp0x⟩ := List.mem_filter.1 hp0
    have hmem0 : p0.1 ∈ t.1 := by simpa using hp0x
    exact ⟨hn ▸ List.idxOf_lt_length_of_mem hmem0, hcol p0 hp0m⟩
  have hperm := (hS K).1
  have hnd : (readingOrder K.raw).Nodup := hperm.nodup_iff.2 List.nodup_range
  have hlen : (readingOrder K.raw).length = K.raw.1 := by
    rw [hperm.length_eq, List.length_range]
    rfl
  obtain ⟨m, hm⟩ := localPins_fst_eq_take component_split hS G pins K0 hpins hmem
  rw [← hraw] at hm
  have hreads := stageReads_of_take K.raw hnd hlen lp m hm
  have hall : ∀ v ∈ (readingOrder K.raw).take (stageReads K.raw lp), ∃ p ∈ lp, p.1 = v := by
    intro v hv
    rw [hreads] at hv
    have hv' : v ∈ (readingOrder K.raw).take m := by
      rw [← hlen, ← List.take_take, List.take_length] at hv
      exact hv
    rw [← hm] at hv'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv'
    exact ⟨p, hp, rfl⟩
  have hpos : 0 < K.graph.vertices := by
    rw [← hn]
    exact List.length_pos_of_ne_nil (component_split.nonempty G _ hmem)
  rw [componentPinnedSum_eq_stage P hV hS K lp hh hall hpos]
  unfold stageValue
  rw [← hraw]
  congr 1
  split_ifs with hm1
  · unfold oracleValue
    have hrec := isPinnedRecord_stageRecord hR hF hS K lp hh hm1
    rw [dite_eq_left hrec, pinnedRecordValue_eq P _ hrec
        (pinRecord_stageInput hR hF hS K lp hh hm1)]
  · rfl

end SymPlGH.Paper.Witnesses
