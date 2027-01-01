module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerSplit
public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerCodes

/-!
# Polynomial-time stages of one component

For a raw plane component `x` and prescribed colours `lp` on its local vertex
numbers, the reading order, the stage, the weight of the deleted edges, the
record of the stage and the count of the colours agreeing with every pin are
computed in polynomial time from the schedule programs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines

/-- Bit encodings of the machine interface. -/
local notation "Bits" => PlanarHom.Complexity.BitEncoding

/-- Pins as pairs of naturals, in bits. -/
abbrev pinsBits : Bits (List (ℕ × ℕ)) := (BitEncoding.nat.prod BitEncoding.nat).list

/-- A raw component with pins, in bits. -/
abbrev rawPinsBits : Bits (RawComponent × List (ℕ × ℕ)) := rawComponentBits.prod pinsBits

/-- The stage data in bits. -/
abbrev stageBits : Bits (List ℕ × (((ℕ × List (ℕ × ℕ)) × List (List (ℕ × Bool))) × (ℕ × Bool))) :=
  BitEncoding.nat.list.prod (((BitEncoding.unaryNat.prod
      (BitEncoding.nat.prod BitEncoding.nat).list).prod
    (BitEncoding.nat.prod BitEncoding.bool).list.list).prod (BitEncoding.nat.prod BitEncoding.bool))

theorem FP.ofLocalProgram_toFin {α β : Type} {ea : Bits α} {eb : SymPlGH.BitEncoding β}
    (prog : SymPlGH.Complexity.Structured.Program α β ea.toFinEncoding eb) :
    FP ea (BitEncoding.ofLocal eb) prog.run :=
  FP.transportInput (ea := ea) id (fun _ => rfl) (FP.ofLocalProgram prog)

theorem fp_readingOrder (D : SchedulePrograms) :
    FP rawComponentBits BitEncoding.nat.list readingOrder :=
  ((FP.ofLocalProgram_toFin D.order).comp readsAs_nat.list).congr fun x => by
    simp [D.order_run]

theorem readsAs_stageData :
    ReadsAs stageDataBits stageBits :=
  readsAs_nat.list.prod (((readsAs_unary.prod (readsAs_nat.prod readsAs_nat).list).prod
    (readsAs_nat.prod readsAs_bool).list.list).prod (readsAs_nat.prod readsAs_bool))

theorem fp_stageData (D : SchedulePrograms) : FP (rawComponentBits.prod BitEncoding.nat) stageBits
    (fun z => stageData z.1 z.2) := by
  have hin : FP (rawComponentBits.prod BitEncoding.nat)
      (BitEncoding.ofLocal (SymPlGH.prodBitEncoding rawComponentBits.toFinEncoding
          SymPlGH.natBitEncoding))
      id :=
    (PlanarHom.LocalProductRecode.fp_recode rawComponentBits BitEncoding.nat).transportOutput
      fun _ => rfl
  have h := (hin.comp (FP.ofLocalProgram D.stage)).comp (readsAs_stageData)
  exact h.congr fun z => by simp [D.stage_run]

/-! ### The number of vertices read -/

theorem fp_stageReads (D : SchedulePrograms) : FP rawPinsBits BitEncoding.nat
    (fun z => stageReads z.1 z.2) := by
  have hraw := fp_fst rawComponentBits pinsBits
  have hlp := fp_snd rawComponentBits pinsBits
  have hro := hraw.comp (fp_readingOrder D)
  have hn : FP rawPinsBits BitEncoding.unaryNat (fun z => z.1.1) :=
    hraw.comp (fp_fst _ _)
  have hrange := hn.comp PlanarHom.UnaryArithmeticMachines.fp_range
  -- the test of a position `i` against the pins, in the context `(lp, order)`
  let C := pinsBits.prod BitEncoding.nat.list
  have hctx : FP rawPinsBits C (fun z => (z.2, readingOrder z.1)) := hlp.pair hro
  -- one pin against `(i, order)`
  have hone : FP ((BitEncoding.nat.prod BitEncoding.nat.list).prod
      (BitEncoding.nat.prod BitEncoding.nat))
      BitEncoding.bool (fun w => decide (w.1.1 ≤ w.1.2.idxOf w.2.1)) := by
    have hi := (fp_fst (BitEncoding.nat.prod BitEncoding.nat.list)
        (BitEncoding.nat.prod BitEncoding.nat)).comp
      (fp_fst BitEncoding.nat BitEncoding.nat.list)
    have hidx := (((fp_snd _ _).comp (fp_fst BitEncoding.nat BitEncoding.nat)).pair
      ((fp_fst _ _).comp (fp_snd BitEncoding.nat BitEncoding.nat.list))).comp
        PlanarHom.GraphComponentMachines.fp_index
    have hs := PlanarHom.RadialPotts.Numeric.fp_add hidx
      (fp_const _ BitEncoding.nat 1)
    exact (PlanarHom.RadialPotts.Numeric.fp_lt hi hs).congr fun w => by
      simp only [Function.comp_apply, decide_eq_decide]
      omega
  have htest : FP (C.prod BitEncoding.nat) BitEncoding.bool
      (fun w => w.1.1.any fun p => decide (w.2 ≤ w.1.2.idxOf p.1)) := by
    have hctx2 : FP (C.prod BitEncoding.nat) (BitEncoding.nat.prod BitEncoding.nat.list)
        (fun w => (w.2, w.1.2)) :=
      (fp_snd C BitEncoding.nat).pair ((fp_fst C BitEncoding.nat).comp (fp_snd _ _))
    have hlist := (fp_fst C BitEncoding.nat).comp (fp_fst _ _)
    have hm := (hctx2.pair hlist).comp
      (PlanarHom.ListContextMachines.fp_mapWithContext _ _ BitEncoding.bool _ hone)
    have ha := hm.comp (PlanarHom.ListPredicateMachines.fp_any BitEncoding.bool id (fp_id _))
    exact ha.congr fun w => by
      simp only [Function.comp_apply, List.any_map]
      rfl
  have hf := (hctx.pair hrange).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext C BitEncoding.nat _ htest)
  exact (hf.comp (PlanarHom.Complexity.ListCodecMachines.fp_length BitEncoding.nat)).congr fun z =>
      rfl


/-! ### Colours of pins, matrix entries and the deleted edges -/

theorem fp_pinColour : FP (pinsBits.prod BitEncoding.nat) BitEncoding.nat
    (fun w => pinColour w.1 w.2) := by
  let PB := BitEncoding.nat.prod BitEncoding.nat
  have hpred : FP (BitEncoding.nat.prod PB) BitEncoding.bool (fun w => decide (w.2.1 = w.1)) :=
    PlanarHom.RadialPotts.Numeric.fp_eq ((fp_snd BitEncoding.nat PB).comp (fp_fst _ _))
      (fp_fst BitEncoding.nat PB)
  have hswap : FP (pinsBits.prod BitEncoding.nat) (BitEncoding.nat.prod pinsBits)
      (fun w => (w.2, w.1)) :=
    (fp_snd _ _).pair (fp_fst _ _)
  have hf := hswap.comp (PlanarHom.ListContextFilterMachines.fp_filterWithContext BitEncoding.nat PB
      _ hpred)
  have hh := (hf.comp (PlanarHom.ListDecompositionMachines.fp_headD PB (0, 0))).comp (fp_snd _ _)
  exact hh.congr fun w => rfl

variable {q : ℕ} (P : Presentation q)

/-- Field values in the fixed basis. -/
local notation "KBits" => numberFieldEncoding P.field.planarHomBasis

theorem fp_K_finset_sum {α ι : Type} [DecidableEq ι] (ea : Bits α) (s : Finset ι)
    (f : ι → α → P.field.K) (hf : ∀ i ∈ s, FP ea KBits (f i)) :
    FP ea KBits (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => exact (fp_const ea _ 0).congr fun a => by simp
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact ((h1.pair h2).comp (PlanarHom.FixedFieldArithmetic.fp_addition _)).congr fun a => by
      simp [Finset.sum_insert hi]

theorem entryAt_eq_sum (a b : ℕ) :
    entryAt P a b = ∑ x : Fin q, ∑ y : Fin q,
      if a = x.val ∧ b = y.val then P.interaction.table x y else 0 := by
  classical
  unfold entryAt
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h.1⟩, Finset.sum_eq_single ⟨b, h.2⟩]
    · simp
    · intro y _ hy
      rw [ite_eq_right]
      rintro ⟨_, hb⟩
      exact hy (Fin.ext hb.symm)
    · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right]
      rintro ⟨ha, _⟩
      exact hx (Fin.ext ha.symm)
    · simp
  · symm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h ⟨x.2, y.2⟩

theorem fp_entryAt : FP (BitEncoding.nat.prod BitEncoding.nat) KBits
    (fun w => entryAt P w.1 w.2) := by
  classical
  refine (fp_K_finset_sum P _ Finset.univ _ fun x _ => fp_K_finset_sum P _ Finset.univ _ fun y _ =>
      ?_).congr
    fun w => (entryAt_eq_sum P w.1 w.2).symm
  have ht := PlanarHom.RadialPotts.Numeric.fp_and
    (PlanarHom.RadialPotts.Numeric.fp_eq (fp_fst BitEncoding.nat BitEncoding.nat)
      (fp_const _ BitEncoding.nat x.val))
    (PlanarHom.RadialPotts.Numeric.fp_eq (fp_snd BitEncoding.nat BitEncoding.nat)
      (fp_const _ BitEncoding.nat y.val))
  exact FP.ite ht (fp_const _ _ _) (fp_const _ _ 0)

theorem fp_deletedWeight (D : SchedulePrograms) : FP rawPinsBits KBits
    (fun z => deletedWeight P z.1 z.2) := by
  let PB := BitEncoding.nat.prod BitEncoding.nat
  -- the deleted edges
  have hk := fp_stageReads D
  have hS : FP rawPinsBits BitEncoding.nat.list (fun z => stageEdges z.1 (stageReads z.1 z.2)) :=
    (((fp_fst rawComponentBits pinsBits).pair hk).comp (fp_stageData D)).comp (fp_fst _ _)
  -- the weight of one deleted edge in the context `(edges, lp)`
  let C := PB.list.prod pinsBits
  have hend : FP (C.prod BitEncoding.nat) PB (fun w => w.1.1.getD w.2 (0, 0)) :=
    (((fp_fst C BitEncoding.nat).comp (fp_fst _ _)).pair (fp_snd C BitEncoding.nat)).comp
      (PlanarHom.FisherCodeMachines.fp_getD PB (0, 0))
  have hlp : FP (C.prod BitEncoding.nat) pinsBits (fun w => w.1.2) :=
    (fp_fst C BitEncoding.nat).comp (fp_snd _ _)
  have hc1 := (hlp.pair (hend.comp (fp_fst _ _))).comp fp_pinColour
  have hc2 := (hlp.pair (hend.comp (fp_snd _ _))).comp fp_pinColour
  have hw := (hc1.pair hc2).comp (fp_entryAt P)
  have hctx : FP rawPinsBits C (fun z => (z.1.2.1, z.2)) :=
    ((fp_fst rawComponentBits pinsBits).comp ((fp_snd _ _).comp (fp_fst _ _))).pair
      (fp_snd rawComponentBits pinsBits)
  have hm := (hctx.pair hS).comp (PlanarHom.ListContextMachines.fp_mapWithContext C BitEncoding.nat
      _ _ hw)
  have hp := ((fp_const rawPinsBits KBits 1).pair hm).comp
    (PlanarHom.MaterializedFieldListMachines.fp_fold_product _)
  exact hp.congr fun z => by
    simp only [Function.comp_apply, one_mul]
    rfl

/-! ### The number of colours agreeing with every pin -/

theorem colourCount_le (lp : List (ℕ × ℕ)) : colourCount q lp ≤ q := by
  unfold colourCount
  exact (List.length_filter_le _ _).trans (List.length_range).le

theorem cast_colourCount_eq_sum (lp : List (ℕ × ℕ)) :
    (colourCount q lp : P.field.K) = ∑ c ∈ Finset.range (q + 1),
      if colourCount q lp = c then (c : P.field.K) else 0 := by
  rw [Finset.sum_eq_single (colourCount q lp)]
  · simp
  · intro c _ hc
    rw [ite_eq_right]
    exact fun h => absurd h.symm hc
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (colourCount_le lp))) h

theorem fp_colourCount : FP pinsBits BitEncoding.nat (colourCount q) := by
  let PB := BitEncoding.nat.prod BitEncoding.nat
  -- one pin against a colour: is its colour different
  have hone : FP (BitEncoding.nat.prod PB) BitEncoding.bool (fun w => !decide (w.2.2 = w.1)) := by
    have he := PlanarHom.RadialPotts.Numeric.fp_eq ((fp_snd BitEncoding.nat PB).comp (fp_snd _ _))
      (fp_fst BitEncoding.nat PB)
    exact ((he.pair (fp_const _ BitEncoding.bool true)).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun p => !p.1)).congr fun w => rfl
  have htest : FP (pinsBits.prod BitEncoding.nat) BitEncoding.bool
      (fun w => w.1.all fun p => decide (p.2 = w.2)) := by
    have hm := ((fp_snd pinsBits BitEncoding.nat).pair (fp_fst pinsBits BitEncoding.nat)).comp
      (PlanarHom.ListContextMachines.fp_mapWithContext BitEncoding.nat PB BitEncoding.bool _ hone)
    have ha := hm.comp (PlanarHom.ListPredicateMachines.fp_any BitEncoding.bool id (fp_id _))
    have hn := (ha.pair (fp_const _ BitEncoding.bool true)).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun p => !p.1)
    refine hn.congr fun w => ?_
    rw [Bool.eq_iff_iff]
    simp [List.all_eq_true]
  have hf := ((fp_id pinsBits).pair (fp_const pinsBits BitEncoding.nat.list (List.range q))).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext pinsBits BitEncoding.nat _ htest)
  exact (hf.comp (PlanarHom.Complexity.ListCodecMachines.fp_length BitEncoding.nat)).congr fun lp =>
      rfl

theorem fp_castColourCount : FP pinsBits KBits (fun lp => (colourCount q lp : P.field.K)) := by
  refine (fp_K_finset_sum P _ (Finset.range (q + 1)) _ fun c _ => ?_).congr
    fun lp => (cast_colourCount_eq_sum P lp).symm
  exact FP.ite (PlanarHom.RadialPotts.Numeric.fp_eq fp_colourCount (fp_const _ BitEncoding.nat c))
    (fp_const _ _ _) (fp_const _ _ 0)

/-! ### The record of the stage -/

theorem fp_stageRecord (D : SchedulePrograms) : FP rawPinsBits pinRecordBits
    (fun z => stageRecord z.1 z.2) := by
  have hk := fp_stageReads D
  have hd : FP rawPinsBits stageBits (fun z => stageData z.1 (stageReads z.1 z.2)) :=
    ((fp_fst rawComponentBits pinsBits).pair hk).comp (fp_stageData D)
  have hcode := (hd.comp (fp_snd _ _)).comp ((fp_fst _ _).comp (fp_fst _ _))
  have hrows := (hd.comp (fp_snd _ _)).comp ((fp_fst _ _).comp (fp_snd _ _))
  have hdart := (hd.comp (fp_snd _ _)).comp (fp_snd _ _)
  have hgraph : FP rawPinsBits pinGraphBits (fun z => stageCode z.1 (stageReads z.1 z.2)) :=
    hcode.transportOutput fun z => rfl
  exact (hgraph.pair (hrows.pair (hdart.pair (fp_snd rawComponentBits pinsBits)))).congr fun z =>
      rfl

theorem fp_stageHasEdge (D : SchedulePrograms) : FP rawPinsBits BitEncoding.bool
    (fun z => decide (0 < (stageCode z.1 (stageReads z.1 z.2)).edges.length)) := by
  have hk := fp_stageReads D
  have hd : FP rawPinsBits stageBits (fun z => stageData z.1 (stageReads z.1 z.2)) :=
    ((fp_fst rawComponentBits pinsBits).pair hk).comp (fp_stageData D)
  have hedges := ((hd.comp (fp_snd _ _)).comp ((fp_fst _ _).comp (fp_fst _ _))).comp (fp_snd _ _)
  have hl := hedges.comp (PlanarHom.Complexity.ListCodecMachines.fp_length _)
  exact PlanarHom.RadialPotts.Numeric.fp_lt (fp_const _ BitEncoding.nat 0) hl

end SymPlGH.Paper.Witnesses
