module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerProgram
public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerGlobal

/-!
# The pinned weight sums in polynomial time

Under pinned one-face evaluation, the sum of the colour weights of the
colourings agreeing with prescribed colours at the first vertices of the
reading order is computed in polynomial time (Section 48): the
components are evaluated at the stages of their pins, the hypothesis
evaluating each stage with an edge; the product of their values is the pinned
sum of the input, and the scaled coordinate `j` of it is the integer sum
(`pinnedValueInt_eq`, `fp_pinnedValueInt`). Colours that are not colours give
zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines

/-- Bit encodings of the machine interface. -/
local notation "Bits" => PlanarHom.Complexity.BitEncoding

/-- A plane input with pins, in bits. -/
abbrev inPinsBits : Bits (PlaneGraphInput × List (ℕ × ℕ)) := publicInputBits.prod pinsBits

/-- A component record with pins, in bits. -/
abbrev itemBits : Bits (ComponentRecord × List (ℕ × ℕ)) := componentRecordBits.prod pinsBits

/-! ### Pins on the components -/

/-- The pins with colours reduced below `q`; none when `q = 0`. -/
def sanitizePins (q : ℕ) (pins : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if q = 0 then [] else pins.map fun p => (p.1, p.2 % q)

theorem sanitizePins_of_lt {q : ℕ} {pins : List (ℕ × ℕ)} (h : ∀ p ∈ pins, p.2 < q) :
    sanitizePins q pins = pins := by
  unfold sanitizePins
  split_ifs with hq
  · subst hq
    cases pins with
    | nil => rfl
    | cons p _ => exact absurd (h p (by simp)) (Nat.not_lt_zero _)
  · conv_rhs => rw [← List.map_id pins]
    exact List.map_congr_left fun p hp => by rw [Nat.mod_eq_of_lt (h p hp)]; rfl

theorem sanitizePins_lt {q : ℕ} (pins : List (ℕ × ℕ)) : ∀ p ∈ sanitizePins q pins, p.2 < q := by
  unfold sanitizePins
  split_ifs with hq
  · simp
  · intro p hp
    obtain ⟨p0, _, rfl⟩ := List.mem_map.1 hp
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hq)

theorem fp_sanitizePins (q : ℕ) : FP pinsBits pinsBits (sanitizePins q) := by
  by_cases hq : q = 0
  · exact (fp_const pinsBits pinsBits []).congr fun pins => by simp [sanitizePins, hq]
  · have he : FP (BitEncoding.nat.prod BitEncoding.nat) (BitEncoding.nat.prod BitEncoding.nat)
        (fun p => (p.1, p.2 % q)) :=
      (fp_fst _ _).pair (PlanarHom.RadialPotts.Numeric.fp_mod (fp_snd _ _)
          (fp_const _ BitEncoding.nat q))
    exact (PlanarHom.ListMapMachines.fp_map _ _ _ he).congr fun pins => by simp [sanitizePins, hq]

theorem fp_localPins : FP (BitEncoding.nat.list.prod pinsBits) pinsBits
    (fun w => localPins w.1 w.2) := by
  let PB := BitEncoding.nat.prod BitEncoding.nat
  have hpred : FP (BitEncoding.nat.list.prod PB) BitEncoding.bool (fun w => decide (w.2.1 ∈ w.1)) :=
    (((fp_snd BitEncoding.nat.list PB).comp (fp_fst _ _)).pair
        (fp_fst BitEncoding.nat.list PB)).comp
      PlanarHom.GraphComponentMachines.fp_mem
  have hf := ((fp_fst _ _).pair
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext BitEncoding.nat.list PB _ hpred))
  have helem : FP (BitEncoding.nat.list.prod PB) PB (fun w => (w.1.idxOf w.2.1, w.2.2)) :=
    ((((fp_snd BitEncoding.nat.list PB).comp (fp_fst _ _)).pair
        (fp_fst BitEncoding.nat.list PB)).comp
      PlanarHom.GraphComponentMachines.fp_index).pair ((fp_snd _ _).comp (fp_snd _ _))
  exact (hf.comp (PlanarHom.ListContextMachines.fp_mapWithContext _ PB PB _ helem)).congr fun w =>
      rfl

/-- The components of a plane input with their pins. -/
def componentItems (q : ℕ) (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) :
    List (ComponentRecord × List (ℕ × ℕ)) :=
  (componentRecords G).map fun t => (t, localPins t.1 (sanitizePins q pins))

theorem fp_componentItems (q : ℕ) :
    FP inPinsBits itemBits.list (fun z => componentItems q z.1 z.2) := by
  have hrecs := (fp_fst publicInputBits pinsBits).comp component_split.polytime
  have hpins := (fp_snd publicInputBits pinsBits).comp (fp_sanitizePins q)
  have helem : FP (pinsBits.prod componentRecordBits) itemBits
      (fun w => (w.2, localPins w.2.1 w.1)) :=
    (fp_snd _ _).pair ((((fp_snd pinsBits componentRecordBits).comp (fp_fst _ _)).pair
      (fp_fst _ _)).comp fp_localPins)
  exact ((hpins.pair hrecs).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext _ _ itemBits _ helem)).congr fun z => rfl

theorem fp_itemView : FP itemBits rawPinsBits (fun it => (it.1.2, it.2)) :=
  ((fp_fst componentRecordBits pinsBits).comp (fp_snd _ _)).pair (fp_snd _ _)

/-- A component item whose stage has an edge. -/
def itemHasEdge (it : ComponentRecord × List (ℕ × ℕ)) : Bool :=
  decide (0 < (stageCode it.1.2 (stageReads it.1.2 it.2)).edges.length)

theorem fp_itemHasEdge (D : SchedulePrograms) : FP itemBits BitEncoding.bool itemHasEdge :=
  fp_itemView.comp (fp_stageHasEdge D)

/-! ### The records of the stages with an edge -/

variable {hR : StageRowsSpec}

theorem isPinnedRecord_of_item (hF : StageFaceSpec hR) (hS : ScheduleReadSpec) (q : ℕ)
    (G : PlaneGraphInput)
    (pins : List (ℕ × ℕ)) :
    ∀ it ∈ (componentItems q G pins).filter itemHasEdge, IsPinnedRecord q
        (stageRecord it.1.2 it.2) := by
  intro it hit
  obtain ⟨hit, he⟩ := List.mem_filter.1 hit
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hit
  obtain ⟨Ks, hKs⟩ := exists_component component_split G
  obtain ⟨K, _, hK⟩ := exists_component_of_mem hKs ht
  have hn : t.1.length = K.graph.vertices := by
    rw [← component_split.vertices G _ ht, ← hK]
    rfl
  have hh : ∀ p ∈ localPins t.1 (sanitizePins q pins), p.1 < K.graph.vertices ∧ p.2 < q := by
    intro p hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hp0m, hp0x⟩ := List.mem_filter.1 hp0
    have hmem0 : p0.1 ∈ t.1 := by simpa using hp0x
    exact ⟨hn ▸ List.idxOf_lt_length_of_mem hmem0, sanitizePins_lt pins p0 hp0m⟩
  have hm : 0 < (stageCode K.raw (stageReads K.raw
      (localPins t.1 (sanitizePins q pins)))).edges.length := by
    rw [hK]
    simpa [itemHasEdge] using he
  have := isPinnedRecord_stageRecord hR hF hS K _ hh hm
  rw [hK] at this
  exact this

/-- The records of the stages with an edge, as records of pinned inputs. -/
def edgeRecords (hF : StageFaceSpec hR) (hS : ScheduleReadSpec) (q : ℕ) (G : PlaneGraphInput)
    (pins : List (ℕ × ℕ)) : List {r // IsPinnedRecord q r} :=
  ((componentItems q G pins).filter itemHasEdge).pmap (fun it h => ⟨stageRecord it.1.2 it.2, h⟩)
    (isPinnedRecord_of_item hF hS q G pins)

theorem list_restrict_encode {α : Type} (e : Bits α) (p : α → Prop) (xs : List {a // p a}) :
    (e.restrict p).list.encode xs = e.list.encode (xs.map Subtype.val) := by
  simp only [BitEncoding.list, List.length_map, List.map_map]
  rfl

theorem fp_edgeRecords (D : SchedulePrograms) (hF : StageFaceSpec hR) (hS : ScheduleReadSpec)
    (q : ℕ) :
    FP inPinsBits (pinRecordBits.restrict (IsPinnedRecord q)).list
      (fun z => edgeRecords hF hS q z.1 z.2) := by
  have hf := (fp_componentItems q).comp
    (PlanarHom.ListFilterMachines.fp_filter itemBits itemHasEdge (fp_itemHasEdge D))
  have hm := hf.comp (PlanarHom.ListMapMachines.fp_map itemBits pinRecordBits _
    (fp_itemView.comp (fp_stageRecord D)))
  refine hm.transportOutput fun z => ?_
  rw [list_restrict_encode]
  congr 1
  unfold edgeRecords
  rw [List.map_pmap, List.pmap_eq_map]
  rfl

theorem pmap_eq_map_of_eq {α β : Type} {p : α → Prop} (f : ∀ a, p a → β) (g : α → β) (l : List α)
    (H : ∀ a ∈ l, p a) (hfg : ∀ a h, f a h = g a) : l.pmap f H = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.pmap, hfg, ih]

theorem prod_map_split {α M : Type} [CommMonoid M] (l : List α) (p : α → Bool) (W O C : α → M) :
    (l.map fun a => W a * (if p a then O a else C a)).prod =
      ((l.filter p).map O).prod * (l.map W).prod * ((l.filter fun a => !p a).map C).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : p a
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, ha, ite_true, Bool.not_true,
        Bool.false_eq_true, ite_false, ih]
      ac_rfl
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, ha, Bool.false_eq_true, ite_false,
        Bool.not_false, ite_true, ih]
      ac_rfl

variable {q : ℕ} (P : Presentation q)

/-- Field values in the fixed basis. -/
local notation "KBits" => numberFieldEncoding P.field.planarHomBasis

/-- The product of the values of the components at the stages of their pins. -/
def itemsValue (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) : P.field.K :=
  ((componentItems q G pins).map fun it => stageValue P it.1.2 it.2).prod

theorem fp_itemsValue (D : SchedulePrograms) (hF : StageFaceSpec hR) (hS : ScheduleReadSpec)
    (h : PinnedOneFaceEvaluation P) :
    FP inPinsBits KBits (fun z => itemsValue P z.1 z.2) := by
  have hO := ((fp_edgeRecords D hF hS q).comp (PlanarHom.ListMapMachines.fp_map _ KBits _
    (fp_pinnedRecordValue P h)))
  have hOp := ((fp_const inPinsBits KBits 1).pair hO).comp
    (PlanarHom.MaterializedFieldListMachines.fp_fold_product _)
  have hW := (fp_componentItems q).comp (PlanarHom.ListMapMachines.fp_map itemBits KBits _
    (fp_itemView.comp (fp_deletedWeight P D)))
  have hWp := ((fp_const inPinsBits KBits 1).pair hW).comp
    (PlanarHom.MaterializedFieldListMachines.fp_fold_product _)
  have hnot : FP itemBits BitEncoding.bool (fun it => !itemHasEdge it) :=
    (((fp_itemHasEdge D).pair (fp_const _ BitEncoding.bool true)).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun p => !p.1)).congr fun it => rfl
  have hC := ((fp_componentItems q).comp (PlanarHom.ListFilterMachines.fp_filter itemBits _
      hnot)).comp
    (PlanarHom.ListMapMachines.fp_map itemBits KBits _ ((fp_snd _ _).comp (fp_castColourCount P)))
  have hCp := ((fp_const inPinsBits KBits 1).pair hC).comp
    (PlanarHom.MaterializedFieldListMachines.fp_fold_product _)
  have hall := ((hOp.pair hWp).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication _)).pair
      hCp |>.comp
    (PlanarHom.FixedFieldArithmetic.fp_multiplication _)
  refine hall.congr fun z => ?_
  simp only [Function.comp_apply, one_mul]
  unfold itemsValue stageValue
  have e : (componentItems q z.1 z.2).map (fun it => deletedWeight P it.1.2 it.2 *
      (if 0 < (stageCode it.1.2 (stageReads it.1.2 it.2)).edges.length then oracleValue P it.1.2
          it.2
        else (colourCount q it.2 : P.field.K))) =
      (componentItems q z.1 z.2).map (fun it => deletedWeight P it.1.2 it.2 *
      (if itemHasEdge it then oracleValue P it.1.2 it.2 else
          (colourCount q it.2 : P.field.K))) := by
    refine List.map_congr_left fun it _ => ?_
    simp [itemHasEdge]
  rw [e, prod_map_split]
  congr 3
  unfold edgeRecords
  rw [List.map_pmap]
  refine pmap_eq_map_of_eq _ _ _ _ fun it hit => ?_
  unfold oracleValue
  rw [dite_eq_left hit]

end SymPlGH.Paper.Witnesses
