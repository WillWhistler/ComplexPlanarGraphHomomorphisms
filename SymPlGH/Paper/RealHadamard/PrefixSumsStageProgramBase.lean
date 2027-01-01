module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageValue
public import SymPlGH.Paper.RealHadamard.PrefixSumsIndexOrders
public import SymPlGH.Problem.Binary.BinaryMixedHolantResponseSize
public import SymPlGH.Paper.Witnesses.OrdinaryEulerQueryProgramCodes

/-!
# Machines for the word and label stages

Polynomial-time pieces shared by the programs of the word and label stages of the Real Hadamard
transfer (for Lemma 49.4, the word and label stages): finite and periodic tables, the data of a plane
two-sorted input read from its input word (vertex counts, degrees of the flat graph, flat edges,
reading orders, greedy run), products over the flat vertices and over the edges, and the zero
case, decided by a periodic table of the degrees (`zeroCase_iff`, `fp_zeroCase`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses SymPlGH.Paper.Example
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Complexity.Structured
open SymPlGH.GHStatement (tieSheetDegreeList tieSheetDegreeList_eq_ofFn fp_tieSheetDegreeList)
open scoped BigOperators

local notation "Bits" => PlanarHom.Complexity.BitEncoding

/-- The input word of a stage program: a plane two-sorted input and a node. -/
abbrev stageBits : Bits (PlaneInput × List Bool) :=
  BitEncoding.ofLocal (SymPlGH.prodBitEncoding publicInputBits pathBits)

/-- The input word of a plane two-sorted input. -/
abbrev planeBits : Bits PlaneInput := BitEncoding.ofLocal publicInputBits

/-! ### Tables -/

/-- A function of a natural number below `M`, extended by a default value. -/
theorem fp_natTable {β : Type} (eb : Bits β) (f : ℕ → β) (d : β) : ∀ M : ℕ,
    FP BitEncoding.nat eb (fun r => if r < M then f r else d)
  | 0 => (fp_const _ _ d).congr fun r => by simp
  | M + 1 => by
    have hb := ((fp_id BitEncoding.nat).pair (fp_const BitEncoding.nat BitEncoding.nat M)).comp
      PlanarHom.NatListSumMachines.fp_equal
    refine (hb.ite (fp_const _ _ (f M)) (fp_natTable eb f d M)).congr fun r => ?_
    by_cases h : r = M
    · subst h
      simp
    · have hlt : r < M + 1 ↔ r < M := by omega
      simp [h, hlt]

/-- A function of a number below `M` and a unary degree, periodic in the degree. -/
theorem fp_periodicTable2 {β : Type} (eb : Bits β) (f : ℕ → ℕ → β) (M P : ℕ) (hP : 0 < P)
    (hper : ∀ c d, f c d = f c (d % P)) :
    FP (BitEncoding.nat.prod BitEncoding.unaryNat) eb
      (fun p => if p.1 < M then f p.1 p.2 else f 0 0) := by
  have hd : FP (BitEncoding.nat.prod BitEncoding.unaryNat) BitEncoding.nat (fun p => p.2) :=
    (fp_snd _ _).comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hr : FP (BitEncoding.nat.prod BitEncoding.unaryNat) BitEncoding.nat
      (fun p => p.1 * P + p.2 % P) :=
    PlanarHom.RadialPotts.Numeric.fp_add
      (PlanarHom.RadialPotts.Numeric.fp_mul (fp_fst _ _) (fp_const _ _ P))
      (PlanarHom.RadialPotts.Numeric.fp_mod hd (fp_const _ _ P))
  refine (hr.comp (fp_natTable eb (fun r => f (r / P) (r % P)) (f 0 0) (M * P))).congr fun p => ?_
  have hm : p.2 % P < P := Nat.mod_lt _ hP
  have hdiv : (p.1 * P + p.2 % P) / P = p.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hm, zero_add]
  have hmod : (p.1 * P + p.2 % P) % P = p.2 % P := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hlt : p.1 * P + p.2 % P < M * P ↔ p.1 < M := by
    constructor
    · intro h
      by_contra hc
      have : M * P ≤ p.1 * P := Nat.mul_le_mul_right _ (not_lt.mp hc)
      omega
    · intro h
      have : (p.1 + 1) * P ≤ M * P := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, one_mul] at this
      omega
  simp only [Function.comp_apply]
  by_cases h : p.1 < M
  · rw [ite_eq_left (hlt.mpr h), ite_eq_left h, hdiv, hmod, ← hper]
  · rw [ite_eq_right (mt hlt.mp h), ite_eq_right h]

/-- A periodic function of a unary degree. -/
theorem fp_periodicTable {β : Type} (eb : Bits β) (f : ℕ → β) (P : ℕ) (hP : 0 < P)
    (hper : ∀ d, f d = f (d % P)) : FP BitEncoding.unaryNat eb f := by
  have h := ((fp_const BitEncoding.unaryNat BitEncoding.nat 0).pair (fp_id _)).comp
    (fp_periodicTable2 eb (fun _ d => f d) 1 P hP fun _ d => hper d)
  exact h.congr fun d => by simp

/-- The conjunction of two computed bits. -/
theorem fp_band {α : Type} {ea : Bits α} {f g : α → Bool} (hf : FP ea BitEncoding.bool f)
    (hg : FP ea BitEncoding.bool g) : FP ea BitEncoding.bool (fun a => f a && g a) :=
  (hf.pair hg).comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => b.1 && b.2)

/-- A choice by a computed bit. -/
theorem fp_iteBool {α β : Type} {ea : Bits α} {eb : Bits β} {b : α → Bool} {f g : α → β}
    (hb : FP ea BitEncoding.bool b) (hf : FP ea eb f) (hg : FP ea eb g) :
    FP ea eb (fun a => if b a = true then f a else g a) :=
  FP.ite (hb.congr fun a => by simp) hf hg

/-- A value of either shore, periodic in a unary degree: the left value when the index is below
the computed bound. -/
theorem fp_sideTable {α β : Type} {ea : Bits α} (eb : Bits β) {n d i : α → ℕ}
    (hn : FP ea BitEncoding.nat n) (hd : FP ea BitEncoding.unaryNat d) (hi : FP ea BitEncoding.nat
        i)
    (fL fR : ℕ → β) (P : ℕ) (hP : 0 < P) (hL : ∀ d, fL d = fL (d % P)) (hR : ∀ d, fR d = fR (d %
        P)) :
    FP ea eb (fun a => if i a < n a then fL (d a) else fR (d a)) :=
  FP.ite (PlanarHom.RadialPotts.Numeric.fp_lt hi hn) (hd.comp (fp_periodicTable eb fL P hP hL))
    (hd.comp (fp_periodicTable eb fR P hP hR))

/-! ### The input word -/

theorem fp_stagePlane : FP stageBits planeBits (fun z : PlaneInput × List Bool => z.1) :=
  (FP.ofLocalProgram (projectFirst publicInputBits pathBits)).congr fun _ => rfl

theorem fp_stageNodeLocal :
    FP stageBits (BitEncoding.ofLocal pathBits) (fun z : PlaneInput × List Bool => z.2) :=
  (FP.ofLocalProgram (projectSecond publicInputBits pathBits)).congr fun _ => rfl

theorem fp_stageNode : FP stageBits BitEncoding.bool.list (fun z : PlaneInput × List Bool => z.2) :=
  fp_stageNodeLocal.comp fp_boolWord

theorem fp_orderW : FP planeBits BitEncoding.nat.list orderW :=
  (FP.ofLocalProgram orderWProgram).comp readsAs_nat.list

theorem fp_orderC : FP planeBits BitEncoding.nat.list orderC :=
  (FP.ofLocalProgram orderCProgram).comp readsAs_nat.list

theorem fp_degreeRows : FP planeBits (BitEncoding.unaryNat.list.prod BitEncoding.unaryNat.list)
    (fun g : PlaneInput => (List.ofFn g.val.leftDegree, List.ofFn g.val.rightDegree)) :=
  ((FP.ofLocalProgram OneClassIsingGrid.unaryDegreeRowsProgram).comp
    (readsAs_unary.list.prod readsAs_unary.list)).congr fun g => by
      simp only [Function.comp_apply, id_eq, OneClassIsingGrid.unaryDegreeRowsProgram_run]

theorem fp_leftCount : FP planeBits BitEncoding.nat (fun g : PlaneInput => g.val.leftVertices) :=
  ((fp_degreeRows.comp (fp_fst _ _)).comp (ListCodecMachines.fp_length _)).congr fun g => by
    simp

theorem fp_rightCount : FP planeBits BitEncoding.nat (fun g : PlaneInput => g.val.rightVertices) :=
  ((fp_degreeRows.comp (fp_snd _ _)).comp (ListCodecMachines.fp_length _)).congr fun g => by
    simp

theorem fp_vertexCount : FP planeBits BitEncoding.nat
    (fun g : PlaneInput => g.val.leftVertices + g.val.rightVertices) :=
  PlanarHom.RadialPotts.Numeric.fp_add fp_leftCount fp_rightCount

theorem tieSheetDegreeList_flatPlane (g : PlaneInput) :
    tieSheetDegreeList (flatPlane g) = List.ofFn (fun v : Fin (g.val.leftVertices +
        g.val.rightVertices) =>
      sideDegree g (flatVertexEquiv g v)) := by
  rw [tieSheetDegreeList_eq_ofFn]
  refine List.ext_getElem (by simp; rfl) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn]
  rw [sideDegree, degree_flat]
  rfl

/-- The degrees of the flat vertices, in unary. -/
theorem fp_flatDegrees : FP planeBits BitEncoding.unaryNat.list
    (fun g : PlaneInput => List.ofFn (fun v : Fin (g.val.leftVertices + g.val.rightVertices) =>
      sideDegree g (flatVertexEquiv g v))) :=
  (fp_flatPlane.comp fp_tieSheetDegreeList).congr fun g => tieSheetDegreeList_flatPlane g

/-- The flat graph as its vertex count and edge list. -/
theorem fp_flatNumeric : FP planeBits (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      SymPlGH.unaryNatBitEncoding (SymPlGH.listBitEncoding (SymPlGH.prodBitEncoding
        SymPlGH.natBitEncoding SymPlGH.natBitEncoding))))
    (fun g : PlaneInput => ((flatCode g.val).vertices, (flatCode g.val).edges)) :=
  FP.ofLocalProgram (graphNumericProgram.comp flatPlaneProgram)

/-- The edges of the flat graph. -/
theorem fp_flatEdges : FP planeBits (BitEncoding.nat.prod BitEncoding.nat).list
    (fun g : PlaneInput => (flatCode g.val).edges) :=
  ((fp_flatNumeric.comp (FP.ofLocalProgram (projectSecond _ _))).comp
    (readsAs_nat.prod readsAs_nat).list).congr fun _ => rfl

/-- The greedy run of the flat graph, as a framed list of step codes. -/
theorem fp_flatGreedy : FP planeBits (BitEncoding.ofLocal (SymPlGH.listBitEncoding
    stepCodeEncoding))
    (fun g : PlaneInput => greedyRun (flatCode g.val).vertices (flatCode g.val).edges) :=
  FP.ofLocalProgram (greedyRunProgram.comp (graphNumericProgram.comp flatPlaneProgram))

/-! ### Lists and products over the flat vertices and the edges -/

section Lists

variable {α C β : Type} {ea : Bits α} {ec : Bits C} (G : α → PlaneInput) (hG : FP ea planeBits G)
  (c : α → C) (hc : FP ea ec c)

include hG hc in
/-- A list over the flat vertices of a value of the context, the degree and the index. -/
theorem fp_vertexList (eb : Bits β) (φ : C → ℕ → ℕ → β)
    (hφ : FP (ec.prod (BitEncoding.unaryNat.prod BitEncoding.nat)) eb (fun p => φ p.1 p.2.1 p.2.2))
        :
    FP ea eb.list (fun a => List.ofFn fun v : Fin ((G a).val.leftVertices + (G
        a).val.rightVertices) =>
      φ (c a) (sideDegree (G a) (flatVertexEquiv (G a) v)) v.val) := by
  have hdeg := (hG.comp fp_flatDegrees).comp (PlanarHom.ListIndexMachines.fp_zipIdx _)
  refine ((hc.pair hdeg).comp (PlanarHom.ListContextMachines.fp_mapWithContext ec _ eb _ hφ)).congr
    fun a => ?_
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipIdx]

include hG hc in
/-- A product over the flat vertices of a value of the context, the degree and the index. -/
theorem fp_vertexProd {K : Type} [Field K] [Algebra ℚ K] {dim : ℕ}
    (basis : Module.Basis (Fin dim) ℚ K) (φ : C → ℕ → ℕ → K)
    (hφ : FP (ec.prod (BitEncoding.unaryNat.prod BitEncoding.nat)) (numberFieldEncoding basis)
      (fun p => φ p.1 p.2.1 p.2.2)) :
    FP ea (numberFieldEncoding basis) (fun a =>
      ∏ v : Fin ((G a).val.leftVertices + (G a).val.rightVertices),
        φ (c a) (sideDegree (G a) (flatVertexEquiv (G a) v)) v.val) :=
  ((fp_vertexList G hG c hc _ φ hφ).comp
    (PlanarHom.MaterializedFieldListMachines.fp_product basis)).congr fun a => by
      simp [List.prod_ofFn]

include hG hc in
/-- A product over the edges of a value of the context and the two flat ends. -/
theorem fp_edgeProd {K : Type} [Field K] [Algebra ℚ K] {dim : ℕ}
    (basis : Module.Basis (Fin dim) ℚ K) (ψ : C → ℕ → ℕ → K)
    (hψ : FP (ec.prod (BitEncoding.nat.prod BitEncoding.nat)) (numberFieldEncoding basis)
      (fun p => ψ p.1 p.2.1 p.2.2)) :
    FP ea (numberFieldEncoding basis) (fun a =>
      ∏ ε : Fin (G a).val.edges.length,
        ψ (c a) (edgeLeft (G a) ε).val ((G a).val.leftVertices + (edgeRight (G a) ε).val)) := by
  have hE := hG.comp fp_flatEdges
  refine (((hc.pair hE).comp (PlanarHom.ListContextMachines.fp_mapWithContext ec _ _ _ hψ)).comp
    (PlanarHom.MaterializedFieldListMachines.fp_product basis)).congr fun a => ?_
  simp only [Function.comp_apply, List.map_map]
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [edgeLeft, edgeRight]

end Lists

/-- A product over the vertices of both shores is a product over the flat vertices. -/
theorem prod_sides_flat {M : Type} [CommMonoid M] (g : PlaneInput)
    (f : Fin g.val.leftVertices ⊕ Fin g.val.rightVertices → M) :
    ∏ v, f v = ∏ w : Fin (g.val.leftVertices + g.val.rightVertices), f (flatVertexEquiv g w) :=
  (Fintype.prod_equiv (flatVertexEquiv g) _ _ fun _ => rfl).symm

theorem flatVertexEquiv_val (g : PlaneInput) (w : Fin (g.val.leftVertices + g.val.rightVertices)) :
    flatVertexEquiv g w = if h : w.val < g.val.leftVertices then .inl ⟨w.val, h⟩
      else .inr ⟨w.val - g.val.leftVertices, by omega⟩ := by
  induction w using Fin.addCases with
  | left a => simp [flatVertexEquiv, a.2]
  | right b =>
    have : ¬ (Fin.natAdd g.val.leftVertices b).val < g.val.leftVertices := by simp
    simp only [flatVertexEquiv, finSumFinEquiv_symm_apply_natAdd, this, dite_false]
    congr 1
    ext
    simp

/-! ### The zero case -/

section Zero

variable {F : ExactFieldPresentation} {l' r' q : ℕ} (D : TwinPhaseCompletionData F l' r' q q)

theorem zeroMoment_mod_left (c : Fin q) (d : ℕ) :
    zeroMoment D.leftClass D.leftPhase c d = zeroMoment D.leftClass D.leftPhase c (d % D.period) :=
        by
  unfold zeroMoment
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [← Nat.mod_add_div d D.period, pow_add, pow_mul, D.leftPhase_pow, one_pow, mul_one]

theorem zeroMoment_mod_right (c : Fin q) (d : ℕ) :
    zeroMoment D.rightClass D.rightPhase c d =
      zeroMoment D.rightClass D.rightPhase c (d % D.period) := by
  unfold zeroMoment
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [← Nat.mod_add_div d D.period, pow_add, pow_mul, D.rightPhase_pow, one_pow,
      mul_one]

open Classical in
/-- The zero test of a degree on one shore (`true` on the left): every zero-word moment of the
shore vanishes at the degree. -/
def zeroTest (left : Bool) (d : ℕ) : Bool :=
  if left then decide (∀ c, zeroMoment D.leftClass D.leftPhase c d = 0)
  else decide (∀ c, zeroMoment D.rightClass D.rightPhase c d = 0)

open Classical in
theorem zeroTest_mod (left : Bool) (d : ℕ) : zeroTest D left d = zeroTest D left (d % D.period) :=
    by
  cases left
  · show decide (∀ c, zeroMoment D.rightClass D.rightPhase c d = 0) =
      decide (∀ c, zeroMoment D.rightClass D.rightPhase c (d % D.period) = 0)
    simp_rw [← zeroMoment_mod_right D]
  · show decide (∀ c, zeroMoment D.leftClass D.leftPhase c d = 0) =
      decide (∀ c, zeroMoment D.leftClass D.leftPhase c (d % D.period) = 0)
    simp_rw [← zeroMoment_mod_left D]

/-- **The zero case, computably**: some flat vertex fails the zero test of its shore at its
degree. -/
theorem zeroCase_iff (g : PlaneInput) :
    ZeroCase g D ↔ (List.ofFn fun w : Fin (g.val.leftVertices + g.val.rightVertices) =>
      zeroTest D (decide (w.val < g.val.leftVertices)) (sideDegree g (flatVertexEquiv g w))).any id
        = true := by
  rw [List.any_eq_true]
  simp only [List.mem_ofFn, id_eq]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨_, ⟨(flatVertexEquiv g).symm v, rfl⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    cases v with
    | inl a =>
      have : ((flatVertexEquiv g).symm (.inl a)).val < g.val.leftVertices := by simp
      simp only [this, decide_true, zeroTest, ite_true, decide_eq_true_eq]
      exact hv
    | inr b =>
      have : ¬ ((flatVertexEquiv g).symm (.inr b)).val < g.val.leftVertices := by simp
      simp only [this, decide_false, zeroTest, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      exact hv
  · rintro ⟨_, ⟨w, rfl⟩, hw⟩
    refine ⟨flatVertexEquiv g w, fun c => ?_⟩
    induction w using Fin.addCases with
    | left a =>
      have : (Fin.castAdd g.val.rightVertices a).val < g.val.leftVertices := by simp
      simp only [this, decide_true, zeroTest, ite_true, decide_eq_true_eq] at hw
      have he : flatVertexEquiv g (Fin.castAdd g.val.rightVertices a) = .inl a := by simp
      rw [he] at hw ⊢
      exact hw c
    | right b =>
      have : ¬ (Fin.natAdd g.val.leftVertices b).val < g.val.leftVertices := by simp
      simp only [this, decide_false, zeroTest, Bool.false_eq_true, ite_false,
        decide_eq_true_eq] at hw
      have he : flatVertexEquiv g (Fin.natAdd g.val.leftVertices b) = .inr b := by simp
      rw [he] at hw ⊢
      exact hw c

/-- **The zero case is decided in polynomial time.** -/
theorem fp_zeroCase : FP planeBits BitEncoding.bool (fun g => decide (ZeroCase g D)) := by
  have hφ : FP (BitEncoding.nat.prod (BitEncoding.unaryNat.prod BitEncoding.nat)) BitEncoding.bool
      (fun p => zeroTest D (decide (p.2.2 < p.1)) p.2.1) := by
    have hlt := PlanarHom.RadialPotts.Numeric.fp_lt ((fp_snd _ _).comp (fp_snd _ _))
      (fp_fst BitEncoding.nat (BitEncoding.unaryNat.prod BitEncoding.nat))
    have hd := (fp_snd BitEncoding.nat (BitEncoding.unaryNat.prod BitEncoding.nat)).comp
      (fp_fst BitEncoding.unaryNat BitEncoding.nat)
    refine (FP.ite hlt (hd.comp (fp_periodicTable _ (zeroTest D true) D.period D.period_pos
      (zeroTest_mod D true))) (hd.comp (fp_periodicTable _ (zeroTest D false) D.period D.period_pos
      (zeroTest_mod D false)))).congr fun p => ?_
    by_cases h : p.2.2 < p.1 <;> simp [h]
  refine ((fp_vertexList id (fp_id _) _ fp_leftCount _ (fun n d v => zeroTest D (decide (v < n)) d)
      hφ).comp
    (PlanarHom.ListPredicateMachines.fp_any _ id (fp_id _))).congr fun g => ?_
  simp only [Function.comp_apply, id_eq]
  by_cases h : ZeroCase g D
  · rw [decide_eq_true h]
    exact (zeroCase_iff D g).mp h
  · rw [decide_eq_false h]
    exact Bool.eq_false_iff.mpr fun h' => h ((zeroCase_iff D g).mpr h')

end Zero

end SymPlGH.Paper.RealHadamard
