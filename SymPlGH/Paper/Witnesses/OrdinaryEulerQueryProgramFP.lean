module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerQueryProgramCorrect
public import SymPlGH.Paper.Witnesses.OrdinaryEulerQueryProgramCodes
public import SymPlGH.Paper.Witnesses.OrdinaryEulerPathsProgramRead

/-!
# The pinned query of the sorted sheet in polynomial time

The list pipeline `rawQueryRecord` is computed in polynomial time from the plain data of a pinned
plane input (`fp_rawQueryRecord`), and so from its bits (`fp_queryRecord`). The rows tables, the
centred rows and the face emitter are structured programs; their inputs and outputs are converted
to the machine codes in polynomial time. The copies of the emitted edges, the leaf counts and the
leaves are list maps; the leaves at a vertex are at most the half period plus the number of edges,
so they are a filter of a range of that length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.ProjectingSpider
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines PlanarHom.RadialPotts.Numeric

local notation "Bits" => PlanarHom.Complexity.BitEncoding

abbrev N_ordinaryEulerQueryProgramFP := BitEncoding.nat
abbrev B_ordinaryEulerQueryProgramFP := BitEncoding.bool
abbrev U_ordinaryEulerQueryProgramFP := BitEncoding.unaryNat
abbrev OrdinaryEulerQueryProgramFP.NP := N_ordinaryEulerQueryProgramFP.prod N_ordinaryEulerQueryProgramFP
open OrdinaryEulerQueryProgramFP

namespace QueryRaw

variable (period T₂ : ℕ)

/-! ### The leaves as plain lists -/

/-- The roots of the leaves, as numbers. -/
def leafList (r : PathsData) : List ℕ :=
  (List.range (sorted period r).leftVertices).flatMap fun v => List.replicate
      (leafCountN period T₂ r v) v

theorem rootList_map_val (l : ℕ) (c : ℕ → ℕ) :
    (Leaves.rootList l c).map Fin.val = (List.range l).flatMap fun v => List.replicate (c v) v := by
  unfold Leaves.rootList
  rw [List.map_flatMap]
  simp only [List.map_replicate]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem addLeaves_eq (Q : SymPlGH.TwoSorted.GraphCode) (c : ℕ → ℕ) :
    Leaves.addLeaves Q c = ⟨Q.leftVertices, Q.rightVertices +
        ((List.range Q.leftVertices).flatMap fun v =>
      List.replicate (c v) v).length, Q.edges ++ ((List.range Q.leftVertices).flatMap fun v =>
        List.replicate (c v) v).zipIdx.map fun p => (p.1, Q.rightVertices + p.2)⟩ := by
  have hL := rootList_map_val Q.leftVertices c
  unfold Leaves.addLeaves Leaves.withLeaves
  rw [← hL]
  congr 1
  · rw [List.length_map]
  · congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getElem_zipIdx]

/-- The leafed query, with the leaves read off the list of their roots. -/
theorem leafQuery_eq (r : PathsData) :
    leafQuery period T₂ r = ⟨(sorted period r).leftVertices, (sorted period r).rightVertices +
        (leafList period T₂ r).length,
      (sorted period r).edges ++ (leafList period T₂ r).zipIdx.map fun p =>
          (p.1, (sorted period r).rightVertices + p.2)⟩ :=
  addLeaves_eq _ _

/-! ### Bounded copies -/

theorem filter_range_lt (k : ℕ) : ∀ M, k ≤ M → (List.range M).filter (fun i => decide (i < k)) =
    List.range k
  | 0, h => by simp at h; subst h; rfl
  | M + 1, h => by
      rw [List.range_succ, List.filter_append]
      by_cases hk : k = M + 1
      · subst hk
        simp only [List.filter_singleton, lt_add_one, decide_true, Bool.cond_true]
        rw [List.filter_eq_self.mpr (fun i hi => by have := List.mem_range.mp hi; simp; omega),
            ← List.range_succ]
      · rw [filter_range_lt k M (by omega)]
        simp; omega

theorem replicate_eq_filter (k M x : ℕ) (h : k ≤ M) :
    List.replicate k x = ((List.range M).filter fun i => decide (i < k)).map fun _ => x := by
  rw [filter_range_lt k M h, List.map_const', List.length_range]

theorem copies_reverse (k M x : ℕ) (h : k ≤ M) :
    (((List.range M).reverse.filter fun i => decide (i < k)).map fun _ => x) =
        List.replicate k x := by
  rw [List.filter_reverse, List.map_reverse, ← replicate_eq_filter k M x h, List.reverse_replicate]

/-- A bound on the leaf counts. -/
def leafBound (r : PathsData) : ℕ := T₂ + (graphOf r).edges.length

theorem leafCountN_le (r : PathsData) (v : ℕ) : leafCountN period T₂ r v ≤ leafBound T₂ r := by
  unfold leafCountN leafBound
  have hd : degreeN (graphOf r) v ≤ 2 * (graphOf r).edges.length := by
    unfold degreeN
    have := List.length_filter_le (fun e : ℕ × ℕ => decide (e.1 = v)) (graphOf r).edges
    have := List.length_filter_le (fun e : ℕ × ℕ => decide (e.2 = v)) (graphOf r).edges
    omega
  rcases Nat.eq_zero_or_pos T₂ with h0 | hpos
  · subst h0
    split_ifs
    · simp
    · simp; omega
    · simp
  · split_ifs
    · omega
    · have := Nat.mod_lt (degreeN (graphOf r) v / 2 + (T₂ - 1) * leftDegreeN (sorted period r) v)
          hpos; omega
    · have := Nat.mod_lt ((T₂ - 1) * leftDegreeN (sorted period r) v) hpos; omega

end QueryRaw

/-! ### The emitted graph in polynomial time -/

namespace QueryRaw

variable (period T₂ : ℕ)

abbrev Dc_ordinaryEulerQueryProgramFP := PlanarHom.PlanarityRotationCode.dartCode

theorem fp_graphVertices : FP pathsDataBits U_ordinaryEulerQueryProgramFP (fun r : PathsData => (graphOf r).vertices) :=
  (PathsData.fp_code.comp MixedCode.fp_vertices).congr fun _ => rfl

theorem fp_graphEdges : FP pathsDataBits NP.list (fun r : PathsData => (graphOf r).edges) :=
  (PathsData.fp_code.comp fp_mixedGraphCodeEdges).congr fun _ => rfl

theorem fp_faceDart : FP pathsDataBits Dc_ordinaryEulerQueryProgramFP (fun r : PathsData => r.1.2) :=
  (fp_fst _ _).comp (fp_snd _ _)

theorem fp_pins : FP pathsDataBits NP.list (fun r : PathsData => r.2) := fp_snd _ _

theorem fp_rawDartNumber : FP Dc_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP rawDartNumber := by
  have hb : FP Dc_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP (fun a : ℕ × Bool => if a.2 then 1 else 0) :=
    ((fp_snd N_ordinaryEulerQueryProgramFP B_ordinaryEulerQueryProgramFP).pair ((fp_const _ N_ordinaryEulerQueryProgramFP 1).pair (fp_const _ N_ordinaryEulerQueryProgramFP 0))).comp
        (PlanarHom.ConditionalMachines.fp_select N_ordinaryEulerQueryProgramFP)
  exact (fp_add (fp_mul (fp_const _ N_ordinaryEulerQueryProgramFP 2) (fp_fst N_ordinaryEulerQueryProgramFP B_ordinaryEulerQueryProgramFP)) hb).congr fun _ => rfl

theorem fp_emitterInput : FP pathsDataBits
    (BitEncoding.ofLocal reverseFaceEmitterInputBits) emitterInput := by
  have hn := fp_graphVertices.comp writesAs_unary
  have he := fp_graphEdges.comp (WritesAs.list (writesAs_nat.prod writesAs_nat))
  have hs : FP pathsDataBits (BitEncoding.ofLocal (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding))
      (fun _ => ([] : List Bool)) := fp_const _ _ _
  have ht := (PathsData.fp_rows.comp (WritesAs.list
      (WritesAs.list (writesAs_nat.prod writesAs_bool)))).comp
    (FP.ofLocalProgram rowsTablesProgram)
  have hd := (fp_faceDart.comp fp_rawDartNumber).comp writesAs_nat
  have hin := fp_localPair hn (fp_localPair (fp_localPair (fp_localPair he hs) ht) hd)
  refine (hin.comp (FP.ofLocalProgram centralRowsProgram)).congr fun r => ?_
  simp only [Function.comp_apply, id_eq, rowsTablesProgram_run]
  rfl

theorem fp_emitted : FP pathsDataBits (BitEncoding.ofLocal reverseFaceEmitterOutputBits) emitted :=
  (fp_emitterInput.comp (FP.ofLocalProgram reverseFaceEmitterProgram)).congr fun r =>
    reverseFaceEmitterProgram_run (emitterInput r)

attribute [local irreducible] emitted

/-- The local codes of the parts of the emitter output. -/
abbrev countsBits := SymPlGH.prodBitEncoding SymPlGH.unaryNatBitEncoding SymPlGH.unaryNatBitEncoding
abbrev armsBits := SymPlGH.listBitEncoding (SymPlGH.prodBitEncoding
  (SymPlGH.prodBitEncoding SymPlGH.natBitEncoding SymPlGH.natBitEncoding) SymPlGH.boolBitEncoding)
abbrev ledgerBits := SymPlGH.prodBitEncoding SymPlGH.unaryNatBitEncoding countsBits
abbrev bodyBits := SymPlGH.prodBitEncoding armsBits ledgerBits

theorem fp_emittedCountsLocal : FP pathsDataBits (BitEncoding.ofLocal countsBits)
    (fun r => (emitted r).1) :=
  fp_emitted.comp (FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst countsBits
      bodyBits))

theorem fp_emittedCounts : FP pathsDataBits (U_ordinaryEulerQueryProgramFP.prod U_ordinaryEulerQueryProgramFP) (fun r => (emitted r).1) :=
  fp_emittedCountsLocal.comp (readsAs_unary.prod readsAs_unary)

theorem fp_emittedArms : FP pathsDataBits (NP.prod B_ordinaryEulerQueryProgramFP).list (fun r => (emitted r).2.1) := by
  have h : FP pathsDataBits (BitEncoding.ofLocal armsBits) (fun r => (emitted r).2.1) :=
    fp_emitted.comp (FP.ofLocalProgram ((SymPlGH.Complexity.Structured.projectFirst armsBits
        ledgerBits).comp
      (SymPlGH.Complexity.Structured.projectSecond countsBits bodyBits)))
  exact (h.comp (ReadsAs.list ((readsAs_nat.prod readsAs_nat).prod readsAs_bool))).congr fun r =>
      rfl

/-- The copies of a constant number of one edge. -/
theorem fp_copies (k : ℕ) : FP (NP.prod B_ordinaryEulerQueryProgramFP) NP.list
    (fun ef : (ℕ × ℕ) × Bool => List.replicate k ef.1) :=
  ((fp_const _ U_ordinaryEulerQueryProgramFP k).pair (fp_fst NP B_ordinaryEulerQueryProgramFP)).comp
      (PlanarHom.RuntimePolynomialEvaluationMachines.fp_replicate NP)

theorem fp_sortedEdges : FP pathsDataBits NP.list (fun r => (sorted period r).edges) := by
  have hg : FP (NP.prod B_ordinaryEulerQueryProgramFP) NP.list
      (fun ef : (ℕ × ℕ) × Bool => List.replicate (if ef.2 then period - 1 else 1) ef.1) :=
    (((fp_snd NP B_ordinaryEulerQueryProgramFP).pair ((fp_copies (period - 1)).pair (fp_copies 1))).comp
      (PlanarHom.ConditionalMachines.fp_select NP.list)).congr fun ef => by
        rcases ef with ⟨e, b⟩
        cases b <;> rfl
  exact (fp_emittedArms.comp ((PlanarHom.ListMapMachines.fp_map _ _ _ hg).comp
    (PlanarHom.ListFlattenMachines.fp_flatten NP))).congr fun r => rfl

end QueryRaw

/-! ### The leaf counts and the leaves in polynomial time -/

namespace QueryRaw

variable (period T₂ : ℕ)

/-- The context of the leaf counts: the vertex count, the pinned vertices, the old edges and the
edges of the sorted query. -/
def leafContext (r : PathsData) : ((ℕ × List ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ) :=
  ((((graphOf r).vertices, r.2.map Prod.fst), (graphOf r).edges), (sorted period r).edges)

/-- The leaf count at a vertex of the left shore, from the context. -/
def leafCountAt (c : ((ℕ × List ℕ) × List (ℕ × ℕ)) × List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  let ld := (c.2.filter fun e => decide (e.1 = v)).length
  let deg := (c.1.2.filter fun e => decide (e.1 = v)).length +
      (c.1.2.filter fun e => decide (e.2 = v)).length
  if v < c.1.1.1 then (if c.1.1.2.contains v then 0 else (deg / 2 + (T₂ - 1) * ld) % T₂)
  else ((T₂ - 1) * ld) % T₂

theorem leafCountAt_eq (r : PathsData) (v : ℕ) (hv : v < (sorted period r).leftVertices) :
    leafCountAt T₂ (leafContext period r) v = leafCountN period T₂ r v := by
  unfold leafCountAt leafContext leafCountN leftDegreeN degreeN
  simp only [hv, ite_true]

abbrev OrdinaryEulerQueryProgramFP.CB := ((N_ordinaryEulerQueryProgramFP.prod N_ordinaryEulerQueryProgramFP.list).prod NP.list).prod NP.list
open OrdinaryEulerQueryProgramFP

theorem fp_countEnds (sel : (ℕ × ℕ) → ℕ) (hsel : FP NP N_ordinaryEulerQueryProgramFP sel) {α : Type} {e : Bits α}
    {l : α → List (ℕ × ℕ)}
    {v : α → ℕ} (hl : FP e NP.list l) (hv : FP e N_ordinaryEulerQueryProgramFP v) :
    FP e N_ordinaryEulerQueryProgramFP (fun a => ((l a).filter fun x => decide (sel x = v a)).length) := by
  have hp : FP (N_ordinaryEulerQueryProgramFP.prod NP) B_ordinaryEulerQueryProgramFP (fun q : ℕ × (ℕ × ℕ) => decide (sel q.2 = q.1)) :=
    fp_eq ((fp_snd N_ordinaryEulerQueryProgramFP NP).comp hsel) (fp_fst N_ordinaryEulerQueryProgramFP NP)
  have hf := (hv.pair hl).comp (PlanarHom.ListContextFilterMachines.fp_filterWithContext N_ordinaryEulerQueryProgramFP NP _ hp)
  exact hf.comp (PlanarHom.Complexity.ListCodecMachines.fp_length NP)

theorem fp_leafCountAt : FP (CB.prod N_ordinaryEulerQueryProgramFP) N_ordinaryEulerQueryProgramFP (fun p => leafCountAt T₂ p.1 p.2) := by
  have hc := fp_fst CB N_ordinaryEulerQueryProgramFP
  have hv := fp_snd CB N_ordinaryEulerQueryProgramFP
  have hn := hc.comp ((fp_fst _ _).comp ((fp_fst _ _).comp (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP.list)))
  have hpf := hc.comp ((fp_fst _ _).comp ((fp_fst _ _).comp (fp_snd N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP.list)))
  have hge := hc.comp ((fp_fst _ _).comp (fp_snd _ _))
  have hse := hc.comp (fp_snd _ _)
  have hld := fp_countEnds Prod.fst (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP) hse hv
  have hd1 := fp_countEnds Prod.fst (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP) hge hv
  have hd2 := fp_countEnds Prod.snd (fp_snd N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP) hge hv
  have hT := fp_const (CB.prod N_ordinaryEulerQueryProgramFP) N_ordinaryEulerQueryProgramFP (T₂ - 1)
  have hfree := fp_mod (fp_add (fp_div (fp_add hd1 hd2) (fp_const _ N_ordinaryEulerQueryProgramFP 2)) (fp_mul hT hld))
      (fp_const _ N_ordinaryEulerQueryProgramFP T₂)
  have hother := fp_mod (fp_mul hT hld) (fp_const _ N_ordinaryEulerQueryProgramFP T₂)
  have hcont := (hpf.pair hv).comp PathsData.fp_natContains
  have hold := (hcont.pair ((fp_const _ N_ordinaryEulerQueryProgramFP 0).pair hfree)).comp
      (PlanarHom.ConditionalMachines.fp_select N_ordinaryEulerQueryProgramFP)
  have hall := ((fp_lt hv hn).pair (hold.pair hother)).comp
      (PlanarHom.ConditionalMachines.fp_select N_ordinaryEulerQueryProgramFP)
  refine hall.congr fun p => ?_
  unfold leafCountAt
  simp [Function.comp_def]

theorem fp_leafContext : FP pathsDataBits CB (leafContext period) := by
  have hn := fp_graphVertices.comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hpf := fp_pins.comp (PlanarHom.ListMapMachines.fp_map _ _ _ (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP))
  exact ((hn.pair hpf).pair fp_graphEdges).pair (fp_sortedEdges period)

theorem fp_leftCount : FP pathsDataBits U_ordinaryEulerQueryProgramFP (fun r => (sorted period r).leftVertices) :=
  (fp_emittedCounts.comp (fp_fst U_ordinaryEulerQueryProgramFP U_ordinaryEulerQueryProgramFP)).congr fun _ => rfl

theorem fp_rightCount : FP pathsDataBits U_ordinaryEulerQueryProgramFP (fun r => (sorted period r).rightVertices) :=
  (fp_emittedCounts.comp (fp_snd U_ordinaryEulerQueryProgramFP U_ordinaryEulerQueryProgramFP)).congr fun _ => rfl

/-- The leaves at one vertex: a filter of a range of the bound, read as copies of the vertex. -/
theorem fp_leavesAt : FP ((CB.prod N_ordinaryEulerQueryProgramFP.list).prod N_ordinaryEulerQueryProgramFP) N_ordinaryEulerQueryProgramFP.list
    (fun p => ((p.1.2.filter fun i => decide (i < leafCountAt T₂ p.1.1 p.2)).map fun _ =>
        p.2)) := by
  have hc := (fp_fst (CB.prod N_ordinaryEulerQueryProgramFP.list) N_ordinaryEulerQueryProgramFP).comp (fp_fst CB N_ordinaryEulerQueryProgramFP.list)
  have hrange := (fp_fst (CB.prod N_ordinaryEulerQueryProgramFP.list) N_ordinaryEulerQueryProgramFP).comp (fp_snd CB N_ordinaryEulerQueryProgramFP.list)
  have hv := fp_snd (CB.prod N_ordinaryEulerQueryProgramFP.list) N_ordinaryEulerQueryProgramFP
  have hk := (hc.pair hv).comp (fp_leafCountAt T₂)
  have hp : FP (N_ordinaryEulerQueryProgramFP.prod N_ordinaryEulerQueryProgramFP) B_ordinaryEulerQueryProgramFP (fun q : ℕ × ℕ => decide (q.2 < q.1)) := fp_lt (fp_snd N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP) (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP)
  have hfil := (hk.pair hrange).comp (PlanarHom.ListContextFilterMachines.fp_filterWithContext N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP _
      hp)
  have hmap := (hv.pair hfil).comp (PlanarHom.ListContextMachines.fp_mapWithContext N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP
      (fun q => q.1) (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP))
  exact hmap.congr fun p => rfl

theorem fp_leafList : FP pathsDataBits N_ordinaryEulerQueryProgramFP.list (leafList period T₂) := by
  have hM : FP pathsDataBits U_ordinaryEulerQueryProgramFP (fun r => leafBound T₂ r) :=
    ((fp_const _ U_ordinaryEulerQueryProgramFP T₂).pair (fp_graphEdges.comp
        (PlanarHom.ListUnaryLengthMachine.fp_length NP))).comp
      PlanarHom.UnaryPolynomialMachines.fp_add
  have hrangeM := hM.comp PlanarHom.UnaryRangeMachines.fp_range
  have hrangeL := ((fp_leftCount period).comp PlanarHom.UnaryRangeMachines.fp_range).comp
    (PlanarHom.ListReverseMachines.fp_reverse N_ordinaryEulerQueryProgramFP)
  have hctx := (fp_leafContext period).pair hrangeM
  have hm := (hctx.pair hrangeL).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext (CB.prod N_ordinaryEulerQueryProgramFP.list) N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP.list _ (fp_leavesAt T₂))
  refine (hm.comp (PlanarHom.ListFlattenMachines.fp_flatten N_ordinaryEulerQueryProgramFP)).congr fun r => ?_
  simp only [Function.comp_apply, List.reverse_reverse]
  unfold leafList
  rw [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro v hv
  have hv' := List.mem_range.mp hv
  rw [leafCountAt_eq period T₂ r v hv']
  exact copies_reverse _ _ v (leafCountN_le period T₂ r v)

/-! ### The graph code of the leafed query -/

/-- The graph code of the leafed query, as the pipeline prints it. -/
def codeOf (r : PathsData) : PlanarCounting.Statement.GraphCode :=
  ⟨(sorted period r).leftVertices + ((sorted period r).rightVertices +
      (leafList period T₂ r).length),
    ((sorted period r).edges ++ (leafList period T₂ r).zipIdx.map fun p =>
        (p.1, (sorted period r).rightVertices + p.2)).map
      fun e => (e.1, (sorted period r).leftVertices + e.2)⟩

theorem codeOf_eq (r : PathsData) : codeOf period T₂ r = Double.code (leafQuery period T₂ r) := by
  rw [leafQuery_eq]
  rfl

theorem fp_newEdges : FP pathsDataBits NP.list (fun r => (leafList period T₂ r).zipIdx.map fun p =>
    (p.1, (sorted period r).rightVertices + p.2)) := by
  have hrN := (fp_rightCount period).comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hstep : FP (N_ordinaryEulerQueryProgramFP.prod (N_ordinaryEulerQueryProgramFP.prod N_ordinaryEulerQueryProgramFP)) NP (fun q : ℕ × (ℕ × ℕ) => (q.2.1, q.1 + q.2.2)) :=
    ((fp_snd N_ordinaryEulerQueryProgramFP (N_ordinaryEulerQueryProgramFP.prod N_ordinaryEulerQueryProgramFP)).comp (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP)).pair
      (fp_add (fp_fst N_ordinaryEulerQueryProgramFP (N_ordinaryEulerQueryProgramFP.prod N_ordinaryEulerQueryProgramFP)) ((fp_snd N_ordinaryEulerQueryProgramFP (N_ordinaryEulerQueryProgramFP.prod N_ordinaryEulerQueryProgramFP)).comp (fp_snd N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP)))
  exact ((hrN.pair ((fp_leafList period T₂).comp (PlanarHom.ListIndexMachines.fp_zipIdx N_ordinaryEulerQueryProgramFP))).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext N_ordinaryEulerQueryProgramFP NP NP _ hstep)).congr fun r => rfl

theorem fp_codeEdges : FP pathsDataBits NP.list (fun r => (codeOf period T₂ r).edges) := by
  have hlN := (fp_leftCount period).comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hedges := ((fp_sortedEdges period).pair (fp_newEdges period T₂)).comp
    (PlanarHom.ListMutationMachines.fp_append NP)
  have hshift : FP (N_ordinaryEulerQueryProgramFP.prod NP) NP (fun q : ℕ × (ℕ × ℕ) => (q.2.1, q.1 + q.2.2)) :=
    ((fp_snd N_ordinaryEulerQueryProgramFP NP).comp (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP)).pair (fp_add (fp_fst N_ordinaryEulerQueryProgramFP NP) ((fp_snd N_ordinaryEulerQueryProgramFP NP).comp (fp_snd N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP)))
  have hm := (hlN.pair hedges).comp (PlanarHom.ListContextMachines.fp_mapWithContext N_ordinaryEulerQueryProgramFP NP NP _
      hshift)
  refine hm.congr fun r => ?_
  simp only [Function.comp_apply, id_eq, codeOf]

theorem fp_codeVertices : FP pathsDataBits U_ordinaryEulerQueryProgramFP (fun r => (codeOf period T₂ r).vertices) :=
  (((fp_leftCount period).pair (((fp_rightCount period).pair
    ((fp_leafList period T₂).comp (PlanarHom.ListUnaryLengthMachine.fp_length N_ordinaryEulerQueryProgramFP))).comp
      PlanarHom.UnaryPolynomialMachines.fp_add)).comp
          PlanarHom.UnaryPolynomialMachines.fp_add).congr fun _ => rfl

theorem fp_leafCode : FP pathsDataBits pinGraphBits
    (fun r => Double.code (leafQuery period T₂ r)) := by
  have hcode : FP pathsDataBits pinGraphBits (codeOf period T₂) :=
    ((fp_codeVertices period T₂).pair (fp_codeEdges period T₂)).transportOutput fun r => rfl
  exact hcode.congr fun r => codeOf_eq period T₂ r

/-- **The leafed query with its ports and pins in polynomial time**, from the plain data. -/
theorem fp_rawQueryRecord : FP pathsDataBits Double.outRecordInputBits (rawQueryRecord period T₂) :=
  ((fp_leafCode period T₂).pair ((PathsData.fp_visits.comp
    (PlanarHom.ListMapMachines.fp_map _ _ _ (fp_fst N_ordinaryEulerQueryProgramFP N_ordinaryEulerQueryProgramFP))).pair fp_pins)).congr fun _ => rfl

end QueryRaw

/-- **The leafed query of the sorted sheet with its ports and pins is computed in polynomial
time** from the bits of a pinned plane input. -/
theorem fp_queryRecord {q : ℕ} (period T₂ : ℕ) :
    FP (pinnedBits q) Double.outRecordInputBits
      (fun J : PinnedFaceInput q => rawQueryRecord period T₂ J.pathsData) :=
  fp_pathsData.comp (QueryRaw.fp_rawQueryRecord period T₂)

attribute [local irreducible] QueryRaw.emitted

namespace QueryRaw

/-- **The ledger of the face emitter in polynomial time**: the numbers of visits, of kept fan
columns and of conjugate fan arms. -/
theorem fp_emittedLedger : FP pathsDataBits (U_ordinaryEulerQueryProgramFP.prod (U_ordinaryEulerQueryProgramFP.prod U_ordinaryEulerQueryProgramFP)) (fun r => (emitted r).2.2) := by
  have h : FP pathsDataBits (BitEncoding.ofLocal ledgerBits) (fun r => (emitted r).2.2) :=
    fp_emitted.comp (FP.ofLocalProgram ((SymPlGH.Complexity.Structured.projectSecond armsBits
        ledgerBits).comp
      (SymPlGH.Complexity.Structured.projectSecond countsBits bodyBits)))
  exact h.comp (readsAs_unary.prod (readsAs_unary.prod readsAs_unary))

end QueryRaw

/-- **The ledger of the face emitter is computed in polynomial time** from the bits of a pinned
plane input. -/
theorem fp_queryLedger {q : ℕ} :
    FP (pinnedBits q) (U_ordinaryEulerQueryProgramFP.prod (U_ordinaryEulerQueryProgramFP.prod U_ordinaryEulerQueryProgramFP)) (fun J : PinnedFaceInput q =>
        (QueryRaw.emitted J.pathsData).2.2) :=
  fp_pathsData.comp QueryRaw.fp_emittedLedger

end SymPlGH.Paper.Witnesses
