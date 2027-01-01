module

public import SymPlGH.Paper.Witnesses.OrdinaryPinRaw
public import SymPlGH.Paper.Witnesses.PinClash

/-!
# Polynomial time on the input record

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. The augmented code of a record
(`fp_rawCode`), its factors (`fp_rawFactors`) and the consistency of its pins
(`fp_rawConsistent`) are computed in polynomial time from the multigraph code and the pins. Every
vertex is read in the context of the endpoint list and the pins, as for the rank-one test; the
loops and the factors are read from finite tables.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FiniteLabelLookupMachines (lookup fp_lookup lookup_mem)
open PlanarHom.RadialPotts.Numeric (fp_add fp_mul fp_mod fp_lt)
open scoped BigOperators

/-- The encoding of a record: the multigraph code and the pins. -/
abbrev recordBits := MixedCode.encoding.prod pinPairBits.list

/-- The encoding of a vertex query: the context and the vertex. -/
abbrev vertexBits := pinContextBits.prod BitEncoding.nat

/-! ### Generic pieces -/

theorem fp_fieldLookup {K : Type} [Field K] [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (table : List (ℕ × K)) :
    FP BitEncoding.nat (numberFieldEncoding basis) (fieldLookup table) := by
  induction table with
  | nil => exact fp_const _ _ 0
  | cons entry table ih =>
    have hp := ((fp_id BitEncoding.nat).pair
        (fp_const BitEncoding.nat BitEncoding.nat entry.1)).comp
      PlanarHom.NatListSumMachines.fp_equal
    exact (hp.ite (fp_const BitEncoding.nat _ entry.2) ih).congr fun n => by
      obtain ⟨i, x⟩ := entry
      simp [fieldLookup]

/-- The context of a record: its endpoint list and its pins. -/
theorem fp_recordContext : FP recordBits pinContextBits
    (fun s => (PlanarHom.GraphDegreeMachines.endpoints s.1.edges, s.2)) :=
  ((fp_fst MixedCode.encoding pinPairBits.list).comp
    (MixedCode.fp_edges.comp PlanarHom.GraphDegreeMachines.fp_endpoints)).pair
    (fp_snd MixedCode.encoding pinPairBits.list)

theorem fp_recordVertices : FP recordBits BitEncoding.nat (fun s => s.1.vertices) :=
  ((fp_fst MixedCode.encoding pinPairBits.list).comp MixedCode.fp_vertices).comp
    PlanarHom.UnaryNatConversionMachine.fp_conversion

theorem fp_recordRange : FP recordBits BitEncoding.nat.list (fun s => List.range s.1.vertices) :=
  ((((fp_fst MixedCode.encoding pinPairBits.list).comp MixedCode.fp_vertices).comp
    PlanarHom.UnaryRangeMachines.fp_range).comp
    (PlanarHom.ListReverseMachines.fp_reverse BitEncoding.nat)).congr fun s => by simp

/-- The degree of the queried vertex. -/
theorem fp_vertexDegree : FP vertexBits BitEncoding.nat
    (fun p => (p.1.1.filter fun x => decide (x = p.2)).length) :=
  fp_degreeAt.comp PlanarHom.UnaryNatConversionMachine.fp_conversion

/-- The queried vertex is pinned. -/
theorem fp_vertexPinned : FP vertexBits BitEncoding.bool
    (fun p => decide ((pinColours p.1.2 p.2).length = 0)) :=
  ((fp_coloursAt.comp (PlanarHom.Complexity.ListCodecMachines.fp_length BitEncoding.nat)).pair
    (fp_const vertexBits BitEncoding.nat 0)).comp PlanarHom.NatListSumMachines.fp_equal

/-- The first colour pinned at the queried vertex. -/
theorem fp_vertexColour : FP vertexBits BitEncoding.nat (fun p => (pinColours p.1.2 p.2).headD 0) :=
  fp_coloursAt.comp (PlanarHom.ListDecompositionMachines.fp_headD BitEncoding.nat 0)

/-! ### Vertex keys -/

section Keys

variable {q : ℕ} {K : Type} [Field K] {o : ℕ} {A : Matrix (Fin q) (Fin q) K} (S : PinSheet K q o A)

/-- The loop key from the pinned colours and the degree. -/
noncomputable def vLoopKey (cs : List ℕ) (d : ℕ) : ℕ :=
  (if cs.length = 0 then 0 else 1 + lookup (classTable S) (cs.headD 0)) * S.M + d % S.M

/-- The factor key from the pinned colours and the degree. -/
noncomputable def vFactorKey (cs : List ℕ) (d : ℕ) : ℕ :=
  (if cs.length = 0 then 0 else 1 + cs.headD 0) * S.M + d % S.M

theorem loopKey_eq (pins : List (ℕ × ℕ)) (i d : ℕ) :
    loopKey S (rawPin pins i) d = vLoopKey S (pinColours pins i) d := by
  unfold loopKey vLoopKey rawPin
  cases h : pinColours pins i with
  | nil => simp
  | cons c cs => simp

theorem factorKey_eq (pins : List (ℕ × ℕ)) (i d : ℕ) :
    factorKey S (rawPin pins i) d = vFactorKey S (pinColours pins i) d := by
  unfold factorKey vFactorKey rawPin
  cases h : pinColours pins i with
  | nil => simp
  | cons c cs => simp

theorem fp_vLoopKey : FP vertexBits BitEncoding.nat
    (fun p => vLoopKey S (pinColours p.1.2 p.2)
        (p.1.1.filter fun x => decide (x = p.2)).length) := by
  have hkind : FP vertexBits BitEncoding.nat (fun p =>
      if (pinColours p.1.2 p.2).length = 0 then 0
      else 1 + lookup (classTable S) ((pinColours p.1.2 p.2).headD 0)) :=
    fp_vertexPinned.ite (fp_const _ _ 0)
      (fp_add (fp_const _ _ 1) (fp_vertexColour.comp (fp_lookup _)))
  exact fp_add (fp_mul hkind (fp_const _ _ S.M)) (fp_mod fp_vertexDegree (fp_const _ _ S.M))

theorem fp_vFactorKey : FP vertexBits BitEncoding.nat
    (fun p => vFactorKey S (pinColours p.1.2 p.2)
      (p.1.1.filter fun x => decide (x = p.2)).length) := by
  have hkind : FP vertexBits BitEncoding.nat (fun p =>
      if (pinColours p.1.2 p.2).length = 0 then 0 else 1 + (pinColours p.1.2 p.2).headD 0) :=
    fp_vertexPinned.ite (fp_const _ _ 0) (fp_add (fp_const _ _ 1) fp_vertexColour)
  exact fp_add (fp_mul hkind (fp_const _ _ S.M)) (fp_mod fp_vertexDegree (fp_const _ _ S.M))

end Keys

/-! ### The odd pins -/

theorem fp_vertexOdd : FP vertexBits BitEncoding.bool (fun p =>
    !decide ((pinColours p.1.2 p.2).length = 0) &&
      decide ((p.1.1.filter fun x => decide (x = p.2)).length % 2 = 1)) := by
  have hodd : FP vertexBits BitEncoding.bool
      (fun p => decide ((p.1.1.filter fun x => decide (x = p.2)).length % 2 = 1)) :=
    (fp_mod fp_vertexDegree (fp_const _ _ 2)).pair (fp_const _ BitEncoding.nat 1) |>.comp
      PlanarHom.NatListSumMachines.fp_equal
  exact (fp_vertexPinned.ite (fp_const _ _ false) hodd).congr fun p => by
    by_cases h : (pinColours p.1.2 p.2).length = 0 <;> simp [h]

theorem rawOdd_eq (g : MixedCode) (pins : List (ℕ × ℕ)) :
    rawOdd g pins = (List.range g.vertices).filter fun i =>
      !decide ((pinColours pins i).length = 0) &&
        decide (((PlanarHom.GraphDegreeMachines.endpoints g.edges).filter
          fun x => decide (x = i)).length % 2 = 1) := by
  unfold rawOdd rawPin
  apply List.filter_congr
  intro i _
  unfold PlanarHom.GraphDegreeMachines.degree
  rcases Nat.mod_two_eq_zero_or_one ((PlanarHom.GraphDegreeMachines.endpoints g.edges).filter
    fun x => decide (x = i)).length with h | h <;>
    cases pinColours pins i <;> simp [h]

theorem fp_rawOdd : FP recordBits BitEncoding.nat.list (fun s => rawOdd s.1 s.2) := by
  have h := (fp_recordContext.pair fp_recordRange).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext pinContextBits BitEncoding.nat _
      fp_vertexOdd)
  exact h.congr fun s => (rawOdd_eq s.1 s.2).symm

/-! ### The augmented code -/

section Code

variable {q : ℕ} {K : Type} [Field K] {o : ℕ} {A : Matrix (Fin q) (Fin q) K} (S : PinSheet K q o A)

/-- The encoding of a loop query: the context, the number of vertices and the vertex. -/
abbrev loopBits := (pinContextBits.prod BitEncoding.nat).prod BitEncoding.nat

/-- The loops at a vertex of the augmented code, read from the context. -/
noncomputable def ctxLoops (p : (List ℕ × List (ℕ × ℕ)) × ℕ) (w : ℕ) : ℕ :=
  if w < p.2 then lookup (loopTable S)
    (vLoopKey S (pinColours p.1.2 w) (p.1.1.filter fun x => decide (x = w)).length)
  else S.leafLoops

theorem rawLoops_eq_ctx (g : MixedCode) (pins : List (ℕ × ℕ)) (w : ℕ) :
    rawLoops S g pins w =
      ctxLoops S ((PlanarHom.GraphDegreeMachines.endpoints g.edges, pins), g.vertices) w := by
  unfold rawLoops ctxLoops
  rw [loopKey_eq]
  rfl

theorem fp_ctxLoops : FP loopBits BitEncoding.nat (fun p => ctxLoops S p.1 p.2) := by
  have hv : FP loopBits vertexBits (fun p => (p.1.1, p.2)) :=
    ((fp_fst _ _).comp (fp_fst _ _)).pair (fp_snd _ _)
  have hlt : FP loopBits BitEncoding.bool (fun p => decide (p.2 < p.1.2)) :=
    fp_lt (fp_snd _ _) ((fp_fst _ _).comp (fp_snd _ _))
  exact (hlt.ite (hv.comp ((fp_vLoopKey S).comp (fp_lookup _)))
    (fp_const _ _ S.leafLoops)).congr fun p => by unfold ctxLoops; rfl

/-- `ℓ` copies of an edge, as a filtered range of the fixed length `N ≥ ℓ`. -/
theorem replicate_eq_filter {α : Type} (x : α) {ℓ N : ℕ} (h : ℓ ≤ N) :
    ((List.range N).filter fun i => decide (i < ℓ)).map (fun _ => x) = List.replicate ℓ x := by
  have hf : (List.range N).filter (fun i => decide (i < ℓ)) = List.range ℓ := by
    induction N with
    | zero => simp at h; subst h; rfl
    | succ N ih =>
      rw [List.range_succ, List.filter_append]
      by_cases hN : ℓ ≤ N
      · rw [ih hN]; simp; omega
      · have : ℓ = N + 1 := by omega
        subst this
        rw [List.filter_eq_self.mpr (fun a ha => by
          have := List.mem_range.mp ha
          simp only [decide_eq_true_eq]
          omega)]
        simp [List.range_succ]
  rw [hf, List.map_const', List.length_range]

theorem loopsTo_le {M τ d : ℕ} (hM : 0 < M) : loopsTo M τ d ≤ M := by
  unfold loopsTo
  have := Nat.mod_lt (τ + M - d % M) hM
  omega

theorem ctxLoops_le (p : (List ℕ × List (ℕ × ℕ)) × ℕ) (w : ℕ) : ctxLoops S p w ≤ S.M := by
  unfold ctxLoops
  split_ifs
  · rcases lookup_mem (loopTable S) (vLoopKey S (pinColours p.1.2 w)
        (p.1.1.filter fun x => decide (x = w)).length) with h | h
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨key, -, hk⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at hk
      rw [← hk.2]
      unfold loopVal
      split_ifs
      · exact loopsTo_le S.M_pos
      · exact loopsTo_le S.M_pos
      · exact Nat.zero_le _
  · exact loopsTo_le S.M_pos

/-- The loop edges at a vertex `w`. -/
noncomputable def ctxLoopEdges (p : (List ℕ × List (ℕ × ℕ)) × ℕ) (w : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  ((List.range S.M).filter fun i => decide (i < ctxLoops S p w)).map fun _ => (w, w, 0)

theorem ctxLoopEdges_eq (p : (List ℕ × List (ℕ × ℕ)) × ℕ) (w : ℕ) :
    ctxLoopEdges S p w = List.replicate (ctxLoops S p w) (w, w, 0) :=
  replicate_eq_filter _ (ctxLoops_le S p w)

/-- The bits of an edge occurrence: its two ends and its label. -/
abbrev edgeBits := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)

theorem fp_ctxLoopEdges : FP loopBits edgeBits.list (fun p => ctxLoopEdges S p.1 p.2) := by
  have hfil : FP loopBits BitEncoding.nat.list
      (fun p => (List.range S.M).filter fun i => decide (i < ctxLoops S p.1 p.2)) := by
    have h := ((fp_ctxLoops S).pair (fp_const loopBits BitEncoding.nat.list (List.range S.M))).comp
      (PlanarHom.ListContextFilterMachines.fp_filterWithContext BitEncoding.nat BitEncoding.nat
        (fun r : ℕ × ℕ => decide (r.2 < r.1)) (fp_lt (fp_snd _ _) (fp_fst _ _)))
    exact h
  have hmap := ((fp_snd _ _).pair hfil).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext BitEncoding.nat BitEncoding.nat edgeBits
      (fun r : ℕ × ℕ => (r.1, r.1, 0))
      ((fp_fst _ _).pair ((fp_fst _ _).pair (fp_const _ BitEncoding.nat 0))))
  exact hmap.congr fun p => rfl

/-- The loop edges of the augmented code. -/
noncomputable def rawLoopEdges (g : MixedCode) (pins : List (ℕ × ℕ)) : List (ℕ × (ℕ × ℕ)) :=
  ((List.range (g.vertices + (rawOdd g pins).length)).flatMap fun w =>
    List.replicate (rawLoops S g pins w) w).map (fun r => (r, r, 0))

theorem rawLoopEdges_eq (g : MixedCode) (pins : List (ℕ × ℕ)) :
    rawLoopEdges S g pins =
      ((List.range (g.vertices + (rawOdd g pins).length)).map fun w =>
        ctxLoopEdges S ((PlanarHom.GraphDegreeMachines.endpoints g.edges, pins), g.vertices)
            w).flatten := by
  unfold rawLoopEdges
  rw [List.map_flatMap]
  show List.flatten (List.map _ _) = _
  congr 1
  refine List.map_congr_left fun w _ => ?_
  rw [ctxLoopEdges_eq, List.map_replicate, rawLoops_eq_ctx]

theorem fp_recordCountUnary : FP recordBits BitEncoding.unaryNat
    (fun s => s.1.vertices + (rawOdd s.1 s.2).length) :=
  (((fp_fst MixedCode.encoding pinPairBits.list).comp MixedCode.fp_vertices).pair
    (fp_rawOdd.comp (PlanarHom.ListUnaryLengthMachine.fp_length _))).comp
    PlanarHom.UnaryPolynomialMachines.fp_add

theorem fp_rawLoopEdges : FP recordBits edgeBits.list (fun s => rawLoopEdges S s.1 s.2) := by
  have hctx : FP recordBits (pinContextBits.prod BitEncoding.nat)
      (fun s => ((PlanarHom.GraphDegreeMachines.endpoints s.1.edges, s.2), s.1.vertices)) :=
    fp_recordContext.pair fp_recordVertices
  have hrange : FP recordBits BitEncoding.nat.list
      (fun s => List.range (s.1.vertices + (rawOdd s.1 s.2).length)) := by
    have h := fp_recordCountUnary.comp PlanarHom.UnaryRangeMachines.fp_range
    exact (h.comp (PlanarHom.ListReverseMachines.fp_reverse BitEncoding.nat)).congr
      fun s => by simp
  have hm := (hctx.pair hrange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext (pinContextBits.prod BitEncoding.nat)
      BitEncoding.nat edgeBits.list (fun p => ctxLoopEdges S p.1 p.2) (fp_ctxLoopEdges S))
  exact (hm.comp (PlanarHom.ListFlattenMachines.fp_flatten edgeBits)).congr
    fun s => (rawLoopEdges_eq S s.1 s.2).symm

/-- The leaf edges of the augmented code. -/
theorem fp_rawLeafEdges : FP recordBits edgeBits.list
    (fun s => (rawOdd s.1 s.2).zipIdx.map (fun p => (p.1, s.1.vertices + p.2, 0))) := by
  have hz := fp_rawOdd.comp (PlanarHom.ListIndexMachines.fp_zipIdx BitEncoding.nat)
  have hm := (fp_recordVertices.pair hz).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext BitEncoding.nat
      (BitEncoding.nat.prod BitEncoding.nat) edgeBits
      (fun r : ℕ × (ℕ × ℕ) => (r.2.1, r.1 + r.2.2, 0))
      (((fp_snd _ _).comp (fp_fst _ _)).pair
        ((fp_add (fp_fst _ _) ((fp_snd _ _).comp (fp_snd _ _))).pair
            (fp_const _ BitEncoding.nat 0))))
  exact hm.congr fun s => rfl

/-- **The augmented code of a record is computed in polynomial time.** -/
theorem fp_rawCode : FP recordBits MixedCode.encoding (fun s => rawCode S s.1 s.2) := by
  have hv : FP recordBits BitEncoding.unaryNat (fun s => s.1.vertices + (rawOdd s.1 s.2).length) :=
    fp_recordCountUnary
  have he : FP recordBits MixedCode.edgeEncoding (fun s =>
      s.1.edges ++ (rawOdd s.1 s.2).zipIdx.map (fun p => (p.1, s.1.vertices + p.2, 0)) ++
        rawLoopEdges S s.1 s.2) := by
    have h1 := (((fp_fst MixedCode.encoding pinPairBits.list).comp MixedCode.fp_edges).pair
      fp_rawLeafEdges).comp (PlanarHom.ListMutationMachines.fp_append edgeBits)
    exact (h1.pair (fp_rawLoopEdges S)).comp (PlanarHom.ListMutationMachines.fp_append edgeBits)
  have hu : FP recordBits (BitEncoding.nat.prod BitEncoding.nat).list
      (fun _ => ([] : List (ℕ × ℕ))) :=
    fp_const _ _ []
  exact (hv.pair (he.pair hu)).transportOutput fun s => rfl

end Code

/-! ### The factors and the consistency of the pins -/

section Factors

variable {q : ℕ} {K : Type} [Field K] [Algebra ℚ K] {dimension : ℕ}
  (basis : Module.Basis (Fin dimension) ℚ K) {o : ℕ} {A : Matrix (Fin q) (Fin q) K}
  (S : PinSheet K q o A)

theorem rawFactors_eq (g : MixedCode) (pins : List (ℕ × ℕ)) :
    rawFactors S g pins = ((List.range g.vertices).map fun i =>
      fieldLookup (factorTable S) (vFactorKey S (pinColours pins i)
        ((PlanarHom.GraphDegreeMachines.endpoints g.edges).filter fun x => decide
            (x = i)).length)).prod := by
  unfold rawFactors
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [factorKey_eq]
  rfl

/-- **The factors of a record are computed in polynomial time.** -/
theorem fp_rawFactors : FP recordBits (numberFieldEncoding basis)
    (fun s => rawFactors S s.1 s.2) := by
  have hm := (fp_recordContext.pair fp_recordRange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext pinContextBits BitEncoding.nat
      (numberFieldEncoding basis)
      (fun p => fieldLookup (factorTable S) (vFactorKey S (pinColours p.1.2 p.2)
        (p.1.1.filter fun x => decide (x = p.2)).length))
      ((fp_vFactorKey S).comp (fp_fieldLookup basis (factorTable S))))
  exact (hm.comp (PlanarHom.MaterializedFieldListMachines.fp_product basis)).congr
    fun s => (rawFactors_eq S s.1 s.2).symm

end Factors

theorem pinsClash_eq (pins : List (ℕ × ℕ)) : pinsClash pins = !rawConsistent pins := by
  have hc : ∀ p p' : ℕ × ℕ, pinClash (p, p') = !(!decide (p.1 = p'.1) || decide (p.2 = p'.2)) := by
    intro p p'
    by_cases h : p.1 = p'.1 <;> simp [pinClash, h]
  unfold pinsClash rawConsistent
  simp only [hc]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true, List.all_eq_true, not_forall]

end SymPlGH.Paper.Witnesses
