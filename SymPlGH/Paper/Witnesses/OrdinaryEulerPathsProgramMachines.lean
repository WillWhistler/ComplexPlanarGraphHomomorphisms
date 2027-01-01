module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerPathsProgramRaw
public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerWords

/-!
# The list program of the paths in polynomial time

Each list function of `PathsData` is computed in polynomial time from the bits
of the plain data: the walk by the face-orbit machine, the first visits by a
filter of the indexed tails, the chords by a filter of the indices, and the new
rows, edges and face dart by maps with the data as context.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PlanarityRotationCode
open PlanarHom.RadialPotts.Numeric (fp_add fp_sub fp_mod fp_lt)

/-- Bit encodings of the machine interface. -/
local notation "Bits" => PlanarHom.Complexity.BitEncoding

abbrev OrdinaryEulerPathsProgramMachines.N := PlanarHom.Complexity.BitEncoding.nat
open OrdinaryEulerPathsProgramMachines
abbrev OrdinaryEulerPathsProgramMachines.B := PlanarHom.Complexity.BitEncoding.bool
abbrev OrdinaryEulerPathsProgramMachines.Dc := dartCode
abbrev OrdinaryEulerPathsProgramMachines.NP := PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat

/-- The bits of the plain data of a pinned plane input. -/
abbrev pathsDataBits : Bits PathsData :=
  PlanarityRowFaceCode.orbitInputCode.prod
    (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat).list

namespace PathsData

/-! ### Small machines -/

theorem fp_natContains : FP (N.list.prod N) B (fun p : List ℕ × ℕ => p.1.contains p.2) := by
  refine (((fp_snd N.list N).pair (fp_fst N.list N)).comp
    (ListPredicateMachines.fp_member N (fun p => decide (p.1 = p.2))
        NatListSumMachines.fp_equal)).congr
    fun p => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply]
  rw [List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨a, ha, h⟩; exact (of_decide_eq_true h) ▸ ha
  · intro h; exact ⟨_, h, decide_eq_true rfl⟩

theorem fp_and {α : Type} {e : Bits α} {f g : α → Bool} (hf : FP e B f) (hg : FP e B g) :
    FP e B (fun a => f a && g a) :=
  (hf.pair hg).comp (ArithmeticCircuitPrimitives.fp_bool_gate fun b => b.1 && b.2)

theorem fp_not {α : Type} {e : Bits α} {f : α → Bool} (hf : FP e B f) : FP e B (fun a => !f a) :=
  hf.comp (ArithmeticCircuitPrimitives.fp_bool_unary B not)

theorem fp_natEq {α : Type} {e : Bits α} {f g : α → ℕ} (hf : FP e N f) (hg : FP e N g) :
    FP e B (fun a => decide (f a = g a)) :=
  (hf.pair hg).comp NatListSumMachines.fp_equal

theorem fp_getD {α A : Type} {e : Bits α} (ea : Bits A) (d : A) {l : α → List A} {i : α → ℕ}
    (hl : FP e ea.list l) (hi : FP e N i) : FP e ea (fun a => (l a).getD (i a) d) :=
  ((hl.pair hi).comp (PfaffianList.fp_at ea d)).congr fun a => by
    simp [PfaffianList.lookup, List.getD_eq_getElem?_getD]

theorem fp_length' {α A : Type} {e : Bits α} (ea : Bits A) {l : α → List A}
    (hl : FP e ea.list l) : FP e N (fun a => (l a).length) :=
  hl.comp (ListCodecMachines.fp_length ea)

/-! ### The walk and the first visits -/

theorem fp_code : FP pathsDataBits MixedCode.encoding (fun x : PathsData => x.1.1.1) :=
  ((fp_fst _ _).comp (fp_fst _ _)).comp (fp_fst _ _)

theorem fp_rows : FP pathsDataBits Dc.list.list (fun x : PathsData => x.1.1.2) :=
  ((fp_fst _ _).comp (fp_fst _ _)).comp (fp_snd _ _)

theorem fp_walkList : FP pathsDataBits Dc.list walkList :=
  (fp_fst _ _).comp PlanarityRowFaceCode.fp_orbit

theorem fp_tails : FP pathsDataBits N.list tails :=
  (fp_code.pair fp_walkList).comp
    (ListContextMachines.fp_mapWithContext MixedCode.encoding Dc N (fun p => host p.1 p.2) fp_host)

theorem fp_pinnedList : FP pathsDataBits N.list pinnedList :=
  (fp_snd _ _).comp (ListMapMachines.fp_map NP N Prod.fst (fp_fst N N))

/-- The test of a first visit of a pin, in the context of the tails and the pins. -/
theorem fp_visitTest : FP ((N.list.prod N.list).prod NP) B
    (fun q : (List ℕ × List ℕ) × (ℕ × ℕ) => q.1.2.contains q.2.1 && !(q.1.1.take q.2.2).contains
        q.2.1) := by
  have hc := fp_fst (N.list.prod N.list) NP
  have hp := fp_snd (N.list.prod N.list) NP
  have hv := hp.comp (fp_fst N N)
  have ht := hp.comp (fp_snd N N)
  have h₁ := ((hc.comp (fp_snd _ _)).pair hv).comp fp_natContains
  have h₂ := (((hc.comp (fp_fst _ _)).pair ht).comp (ListPrefixMachines.fp_take N)).pair hv |>.comp
    fp_natContains
  exact fp_and h₁ (fp_not h₂)

theorem fp_visits : FP pathsDataBits NP.list visits :=
  ((fp_tails.pair fp_pinnedList).pair (fp_tails.comp (ListIndexMachines.fp_zipIdx N))).comp
    (ListContextFilterMachines.fp_filterWithContext (N.list.prod N.list) NP _ fp_visitTest)

/-! ### The marks and the chords -/

abbrev OrdinaryEulerPathsProgramMachines.ME := MixedCode.encoding
open OrdinaryEulerPathsProgramMachines

theorem fp_degree : FP (ME.prod N) N (fun p :
    MixedCode × ℕ => GraphDegreeMachines.degree p.1 p.2) := by
  have he : FP (ME.prod N) N.list (fun p :
      MixedCode × ℕ => GraphDegreeMachines.endpoints p.1.edges) :=
    (fp_fst _ _).comp (MixedCode.fp_edges.comp GraphDegreeMachines.fp_endpoints)
  exact fp_length' N (((fp_snd _ _).pair he).comp
    (ListContextFilterMachines.fp_filterWithContext N N (fun q => decide (q.2 = q.1))
      (fp_natEq (fp_snd N N) (fp_fst N N))))

theorem fp_oddDegree : FP (ME.prod N) B
    (fun p : MixedCode × ℕ => decide (GraphDegreeMachines.degree p.1 p.2 % 2 = 1)) :=
  fp_natEq (fp_mod fp_degree (fp_const _ N 2)) (fp_const _ N 1)

theorem map_snd_zipIdx {α : Type} (l : List α) : l.zipIdx.map Prod.snd = List.range l.length := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

/-- The test of a chord, in the context of the code and the first visits. -/
theorem fp_chordTest : FP ((ME.prod NP.list).prod N) B
    (fun q : (MixedCode × List (ℕ × ℕ)) × ℕ => decide (q.2 + 1 < q.1.2.length) &&
      decide ((((q.1.2.take (q.2 + 1)).filter fun p => decide
          (GraphDegreeMachines.degree q.1.1 p.1 % 2 = 1)).length
        % 2 = 1))) := by
  have hc := fp_fst (ME.prod NP.list) N
  have hj := fp_snd (ME.prod NP.list) N
  have hj1 : FP ((ME.prod NP.list).prod N) N (fun q : (MixedCode × List (ℕ × ℕ)) × ℕ => q.2 + 1) :=
    fp_add hj (fp_const _ N 1)
  have hvis := hc.comp (fp_snd ME NP.list)
  have hlt := fp_lt hj1 (fp_length' NP hvis)
  have htake := (hvis.pair hj1).comp (ListPrefixMachines.fp_take NP)
  have hodd : FP (ME.prod NP) B (fun q : MixedCode × (ℕ × ℕ) =>
      decide (GraphDegreeMachines.degree q.1 q.2.1 % 2 = 1)) :=
    ((fp_fst ME NP).pair ((fp_snd ME NP).comp (fp_fst N N))).comp fp_oddDegree
  have hf := ((hc.comp (fp_fst ME NP.list)).pair htake).comp
    (ListContextFilterMachines.fp_filterWithContext ME NP _ hodd)
  exact fp_and hlt (fp_natEq (fp_mod (fp_length' NP hf) (fp_const _ N 2)) (fp_const _ N 1))

theorem fp_chords : FP pathsDataBits N.list chords := by
  have hr : FP pathsDataBits N.list (fun x => List.range (visits x).length) :=
    ((fp_visits.comp (ListIndexMachines.fp_zipIdx NP)).comp
      (ListMapMachines.fp_map (NP.prod N) N Prod.snd (fp_snd NP N))).congr fun x => map_snd_zipIdx _
  exact (((fp_code.pair fp_visits).pair hr).comp
    (ListContextFilterMachines.fp_filterWithContext (ME.prod NP.list) N _ fp_chordTest)).congr
        fun x => rfl

/-! ### The new darts in the corners -/

abbrev OrdinaryEulerPathsProgramMachines.CB := N.prod N.list

/-- The edge number of a chord, from the old edge count and the chords. -/
def rawChordEdge (c : ℕ × List ℕ) (j : ℕ) : ℕ := c.1 + (c.2.filter fun i => decide (i < j)).length

/-- The new darts in the corner of the `j`-th pin, from the old edge count and the chords. -/
def rawPre (c : ℕ × List ℕ) (j : ℕ) : List (ℕ × Bool) :=
  (if 0 < j ∧ j - 1 ∈ c.2 then [(rawChordEdge c (j - 1), false)] else []) ++
    (if j ∈ c.2 then [(rawChordEdge c j, true)] else [])

theorem fp_rawChordEdge {α : Type} {e : Bits α} {c : α → ℕ × List ℕ} {j : α → ℕ} (hc : FP e CB c)
    (hj : FP e N j) : FP e N (fun a => rawChordEdge (c a) (j a)) :=
  fp_add (hc.comp (fp_fst N N.list)) (fp_length' N (((hj.pair (hc.comp (fp_snd N N.list))).comp
    (ListContextFilterMachines.fp_filterWithContext N N (fun q => decide (q.2 < q.1))
      (fp_lt (fp_snd N N) (fp_fst N N))))))

theorem fp_singleton {α : Type} {e : Bits α} {f : α → ℕ × Bool} (hf : FP e Dc f) :
    FP e Dc.list (fun a => [f a]) :=
  (hf.pair (fp_const _ Dc.list [])).comp (ListMutationMachines.fp_cons Dc)

theorem fp_rawPre : FP (CB.prod N) Dc.list (fun p : (ℕ × List ℕ) × ℕ => rawPre p.1 p.2) := by
  have hc := fp_fst CB N
  have hj := fp_snd CB N
  have hj₁ := fp_sub hj (fp_const _ N 1)
  have hmem : ∀ {g : (ℕ × List ℕ) × ℕ → ℕ}, FP (CB.prod N) N g →
      FP (CB.prod N) B (fun p => decide (g p ∈ p.1.2)) := fun hg =>
    (((hc.comp (fp_snd N N.list)).pair hg).comp fp_natContains).congr fun p => by
      simp
  have h₁ : FP (CB.prod N) B (fun p : (ℕ × List ℕ) × ℕ => decide (0 < p.2 ∧ p.2 - 1 ∈ p.1.2)) :=
    (fp_and (fp_lt (fp_const _ N 0) hj) (hmem hj₁)).congr fun p => by simp
  have hb : FP (CB.prod N) Dc.list (fun p : (ℕ × List ℕ) × ℕ =>
      if 0 < p.2 ∧ p.2 - 1 ∈ p.1.2 then [(rawChordEdge p.1 (p.2 - 1), false)] else []) :=
    h₁.ite (fp_singleton ((fp_rawChordEdge hc hj₁).pair (fp_const _ B false)))
        (fp_const _ Dc.list [])
  have hf : FP (CB.prod N) Dc.list (fun p : (ℕ × List ℕ) × ℕ =>
      if p.2 ∈ p.1.2 then [(rawChordEdge p.1 p.2, true)] else []) :=
    (hmem hj).ite (fp_singleton ((fp_rawChordEdge hc hj).pair (fp_const _ B true)))
        (fp_const _ Dc.list [])
  exact (hb.pair hf).comp (ListMutationMachines.fp_append Dc)

theorem preRow_eq_rawPre (x : PathsData) (j : ℕ) :
    preRow x j = rawPre (x.1.1.1.edges.length, chords x) j := rfl

/-! ### The new rows, edges and face dart -/

abbrev OrdinaryEulerPathsProgramMachines.CC := ((Dc.list.list.prod Dc.list).prod NP.list).prod CB

/-- The context of the new rows: the rows, the walk, the first visits, the old
edge count and the chords. -/
def rowContext (x : PathsData) :
    ((List (List (ℕ × Bool)) × List (ℕ × Bool)) × List (ℕ × ℕ)) × (ℕ × List ℕ) :=
  (((x.1.1.2, walkList x), visits x), (x.1.1.1.edges.length, chords x))

/-- The new row of a vertex, from the context. -/
def rawRow (c : ((List (List (ℕ × Bool)) × List (ℕ × Bool)) × List (ℕ × ℕ)) × (ℕ × List ℕ))
    (v : ℕ) :
    List (ℕ × Bool) :=
  if v ∈ c.1.2.map Prod.fst then
    rawPre c.2 ((c.1.2.map Prod.fst).idxOf v) ++
      ((c.1.1.1.getD v []).drop ((c.1.1.1.getD v []).idxOf
          (c.1.1.2.getD (c.1.2.getD ((c.1.2.map Prod.fst).idxOf v) (0, 0)).2 (0, false))) ++
        (c.1.1.1.getD v []).take ((c.1.1.1.getD v []).idxOf
          (c.1.1.2.getD (c.1.2.getD ((c.1.2.map Prod.fst).idxOf v) (0, 0)).2 (0, false))))
  else c.1.1.1.getD v []

theorem newRow_eq_rawRow (x : PathsData) (v : ℕ) : newRow x v = rawRow (rowContext x) v := rfl

theorem fp_rowContext : FP pathsDataBits CC rowContext :=
  ((fp_rows.pair fp_walkList).pair fp_visits).pair
    ((fp_length' _ (fp_code.comp MixedCode.fp_edges)).pair fp_chords)

theorem fp_rawRow : FP (CC.prod N) Dc.list (fun p => rawRow p.1 p.2) := by
  have hc := fp_fst CC N
  have hv := fp_snd CC N
  have hvis := (hc.comp (fp_fst _ CB)).comp (fp_snd _ NP.list)
  have hwalk := ((hc.comp (fp_fst _ CB)).comp (fp_fst _ NP.list)).comp (fp_snd _ Dc.list)
  have hrows := ((hc.comp (fp_fst _ CB)).comp (fp_fst _ NP.list)).comp (fp_fst _ Dc.list)
  have hcb := hc.comp (fp_snd _ CB)
  have hfst := hvis.comp (ListMapMachines.fp_map NP N Prod.fst (fp_fst N N))
  have hcond : FP (CC.prod N) B (fun p => decide (p.2 ∈ p.1.1.2.map Prod.fst)) :=
    ((hfst.pair hv).comp fp_natContains).congr fun p => by simp
  have hidx := (hv.pair hfst).comp (DynamicListIndexMachines.fp_index N NatListSumMachines.fp_equal)
  have ht := (fp_getD NP (0, 0) hvis hidx).comp (fp_snd N N)
  have hd := fp_getD Dc (0, false) hwalk ht
  have hr := fp_getD Dc.list [] hrows hv
  have hi := (hd.pair hr).comp (DynamicListIndexMachines.fp_index Dc fp_dartEqual)
  have hdrop := (hi.pair hr).comp (ListDropMachines.fp_drop Dc (0, false))
  have htake := (hr.pair hi).comp (ListPrefixMachines.fp_take Dc)
  have hpre := (hcb.pair hidx).comp fp_rawPre
  have hyes := (hpre.pair ((hdrop.pair htake).comp (ListMutationMachines.fp_append Dc))).comp
    (ListMutationMachines.fp_append Dc)
  exact (hcond.ite hyes hr).congr fun p => rfl

theorem fp_newRows : FP pathsDataBits Dc.list.list newRows := by
  have hrange : FP pathsDataBits N.list (fun x : PathsData => List.range x.1.1.1.vertices) :=
    ((fp_code.comp (MixedCode.fp_vertices.comp UnaryRangeMachines.fp_range)).comp
      (ListReverseMachines.fp_reverse N)).congr fun x => List.reverse_reverse _
  exact ((fp_rowContext.pair hrange).comp
    (ListContextMachines.fp_mapWithContext CC N Dc.list _ fp_rawRow)).congr fun x => rfl

theorem fp_newEdges : FP pathsDataBits NP.list newEdges := by
  have hproj : FP (N.prod (N.prod N)) NP (fun e : ℕ × (ℕ × ℕ) => (e.1, e.2.1)) :=
    (fp_fst N (N.prod N)).pair ((fp_snd N (N.prod N)).comp (fp_fst N N))
  have hold := (fp_code.comp MixedCode.fp_edges).comp (ListMapMachines.fp_map _ NP _ hproj)
  have hpair : FP (NP.list.prod N) NP (fun p : List (ℕ × ℕ) × ℕ =>
      ((p.1.getD p.2 (0, 0)).1, (p.1.getD (p.2 + 1) (0, 0)).1)) :=
    ((fp_getD NP (0, 0) (fp_fst _ _) (fp_snd _ _)).comp (fp_fst N N)).pair
      ((fp_getD NP (0, 0) (fp_fst _ _) (fp_add (fp_snd _ _) (fp_const _ N 1))).comp (fp_fst N N))
  have hnew := (fp_visits.pair fp_chords).comp
    (ListContextMachines.fp_mapWithContext NP.list N NP _ hpair)
  exact ((hold.pair hnew).comp (ListMutationMachines.fp_append NP)).congr fun x => rfl

theorem fp_newFace : FP pathsDataBits Dc newFace :=
  fp_getD Dc (0, false) fp_walkList
    ((fp_getD NP (0, 0) fp_visits (fp_sub (fp_length' NP fp_visits) (fp_const _ N 1))).comp
        (fp_snd N N))

/-- **The list record of the paths in polynomial time.** -/
theorem fp_pathRecord : FP pathsDataBits pinRecordBits pathRecord := by
  have hg : FP pathsDataBits (PlanarHom.Complexity.BitEncoding.unaryNat.prod NP.list)
      (fun x : PathsData => (x.1.1.1.vertices, newEdges x)) :=
    (fp_code.comp MixedCode.fp_vertices).pair fp_newEdges
  have hg' : FP pathsDataBits pinGraphBits
      (fun x : PathsData => (⟨x.1.1.1.vertices, newEdges x⟩ :
          PlanarCounting.Statement.GraphCode)) :=
    hg.transportOutput fun _ => rfl
  exact hg'.pair (fp_newRows.pair (fp_newFace.pair (fp_snd _ _)))

end PathsData

end SymPlGH.Paper.Witnesses
