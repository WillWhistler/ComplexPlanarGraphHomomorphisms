module

public import SymPlGH.Paper.Witnesses.PinnedIsingLabels
public import SymPlGH.Paper.Witnesses.PinnedIsingStar
public import SymPlGH.Problem.Ising.IsingSpinSiteProgram

/-!
# Labelled planar Ising sums with sign insertions

Theorem 5.1. The input is a planar graph code, one label `l < k` per
edge occurrence and one site bit per vertex. Its value is the Ising sum with
the weight `w l` on every edge of label `l` and the sign `(-1)^{σ_v}` at every
site (`labelSiteIsingValue`). It is computed in polynomial time for fixed
weights in a fixed exact number field (`fp_labelSiteIsingValue`).

The Boolean incidence solver finds an edge set `T` with mod-two boundary the
set of sites, or reports that there is none, and then the sum is zero. Given
`T`, the sign insertions become the sign of the weight on the edges of `T`
(`tableIsingSum_flip`). The edges of `T` receive the labels `l + k` of weight
`-w l`, and the labelled machine with `2k` weights evaluates the result.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open PairProjectionMachines

/-! ### Sign insertions as signs of edge weights -/

section Flip

variable {K : Type} [Field K] {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [DecidableEq E]

/-- The Ising edge table of weight `weight e`: `1` on agreeing spins and
`weight e` on disagreeing ones. -/
def weightTable (weight : E → K) (e : E) (d : Fin 2) : K :=
  if d = 0 then 1 else weight e

theorem fin_two_add_eq_zero_iff (a b : Fin 2) : a + b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

/-- With Ising tables, the tabled sum is the library's sum with spin
insertions at the sites. -/
theorem tableIsingSum_weightTable (G : MultiGraph V E) (weight : E → K) (sites : V → Bool) :
    tableIsingSum G (weightTable weight) sites = siteInsertedIsingSum G weight sites := by
  unfold tableIsingSum siteInsertedIsingSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    change _ = (if σ v = 0 then (1 : K) else -1) ^ (if sites v then 1 else 0)
    rcases Fin.exists_fin_two.mp ⟨σ v, rfl⟩ with h | h <;> rw [h] <;>
      cases sites v <;> simp [siteSign]
  · refine Finset.prod_congr rfl fun e _ => ?_
    simp only [weightTable, fin_two_add_eq_zero_iff]

/-- If the edge set `T` has the sites as its mod-two boundary, the sign
insertions are the signs of the weights on `T`. -/
theorem tableIsingSum_flip (G : MultiGraph V E) (weight : E → K) (sites : V → Bool)
    (T : Finset E) (hT : SiteBoundary G sites T) :
    tableIsingSum G (weightTable weight) sites =
      ∑ σ : V → Fin 2, ∏ e,
        if σ (G.src e) = σ (G.dst e) then 1 else if e ∈ T then -weight e else weight e := by
  unfold tableIsingSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  let spin : V → K := fun v => if σ v = 0 then 1 else -1
  have hsign : (∏ v, (siteSign (sites v) (σ v) : K)) =
      ∏ e ∈ T, spin (G.src e) * spin (G.dst e) := by
    rw [prod_spin_endpoints_any G.src G.dst T spin]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hv := hT v
    unfold siteIncidenceDegree at hv
    rcases Fin.exists_fin_two.mp ⟨σ v, rfl⟩ with h | h
    · simp [spin, siteSign, h]
    · simp only [spin, siteSign, h]
      cases hs : sites v
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, add_zero] at hv
        simp [hv.neg_one_pow]
      · simp only [hs, ↓reduceIte] at hv
        have hodd : Odd (∑ e ∈ T, ((if G.src e = v then 1 else 0) +
            (if G.dst e = v then 1 else 0))) :=
          Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hv)
        simp [hodd.neg_one_pow]
  rw [hsign]
  have hT' : (∏ e ∈ T, spin (G.src e) * spin (G.dst e)) =
      ∏ e, if e ∈ T then spin (G.src e) * spin (G.dst e) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hT', ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rcases Fin.exists_fin_two.mp ⟨σ (G.src e), rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨σ (G.dst e), rfl⟩ with hb | hb <;>
    by_cases he : e ∈ T <;> simp [spin, weightTable, ha, hb, he]

end Flip

/-! ### The encoded input -/

/-- The promise on a graph code with labels and sites: a planar code, one
label below `k` per edge occurrence and one site bit per vertex. -/
def LabelSiteCode (k : ℕ) (p : PlanarHom.Complexity.GraphCode × (List ℕ × List Bool)) :
    Prop :=
  p.1.PlanarValid ∧ p.2.1.length = p.1.edges.length ∧ (∀ l ∈ p.2.1, l < k) ∧
    p.2.2.length = p.1.vertices

/-- A planar graph code with `k` edge labels and a site bit at every vertex. -/
abbrev LabelSiteInput (k : ℕ) :=
  {p : PlanarHom.Complexity.GraphCode × (List ℕ × List Bool) // LabelSiteCode k p}

/-- The encoding of the raw input: graph code, label list and site list. -/
abbrev labelSiteRaw :=
  PlanarHom.Complexity.GraphCode.encoding.prod (BitEncoding.nat.list.prod BitEncoding.bool.list)

/-- The input word: graph code, label list and site list. -/
abbrev labelSiteEncoding (k : ℕ) : PlanarHom.Complexity.BitEncoding (LabelSiteInput k) :=
  labelSiteRaw.restrict (LabelSiteCode k)

namespace LabelSiteInput

variable {k : ℕ}

/-- The public plane graph of the input. -/
def publicGraph (x : LabelSiteInput k) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid x.val.1 x.property.1

/-- The multigraph of the input. -/
def graph (x : LabelSiteInput k) :
    MultiGraph (Fin x.val.1.vertices) (Fin x.val.1.edges.length) :=
  x.publicGraph.val.toGraph (Classical.choose x.publicGraph.property)

theorem label_lt (x : LabelSiteInput k) (e : Fin x.val.1.edges.length) :
    x.val.2.1[e.val]?.getD 0 < k := by
  have hlen : e.val < x.val.2.1.length := by
    rw [x.property.2.1]
    exact e.isLt
  rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  exact x.property.2.2.1 _ (List.getElem_mem hlen)

/-- The label of an edge occurrence. -/
def label (x : LabelSiteInput k) (e : Fin x.val.1.edges.length) : Fin k :=
  ⟨x.val.2.1[e.val]?.getD 0, x.label_lt e⟩

/-- The site bit of a vertex. -/
def sites (x : LabelSiteInput k) (v : Fin x.val.1.vertices) : Bool :=
  x.val.2.2[v.val]?.getD false

theorem sites_ofFn (x : LabelSiteInput k) : List.ofFn x.sites = x.val.2.2 := by
  apply List.ext_getElem
  · simp [x.property.2.2.2]
  · intro i h1 h2
    simp [sites, List.getElem_ofFn, List.getElem?_eq_getElem h2]

end LabelSiteInput

/-- **The labelled Ising sum with sign insertions** of an input: weight
`w l` on the edges of label `l` and the sign `(-1)^{σ_v}` at every site. -/
def labelSiteIsingValue {K : Type} [Field K] {k : ℕ} (w : Fin k → K) (x : LabelSiteInput k) :
    K :=
  tableIsingSum x.graph (weightTable fun e => w (x.label e)) x.sites

/-! ### The doubled labels -/

/-- The code with label `l + k` on the edges of the mask and `l` elsewhere. -/
def labelMaskCode (k : ℕ) (g : PlanarHom.Complexity.GraphCode) (labels : List ℕ)
    (mask : List Bool) : MixedCode where
  vertices := g.vertices
  edges := g.edges.zipIdx.map fun item =>
    (item.1.1, (item.1.2, labels[item.2]?.getD 0 + if mask[item.2]?.getD false then k else 0))
  unaries := []

/-- The weights of the doubled labels: `w l` at `l < k` and `-w l` at `l + k`. -/
def signedWeights {K : Type} [Field K] {k : ℕ} (w : Fin k → K) (l : Fin (k + k)) : K :=
  if h : l.val < k then w ⟨l.val, h⟩ else -w ⟨l.val - k, by omega⟩

theorem signedWeights_label {K : Type} [Field K] {k : ℕ} (w : Fin k → K) (lab : ℕ)
    (hlab : lab < k) (b : Bool) (h : lab + (if b then k else 0) < k + k) :
    signedWeights w ⟨lab + (if b then k else 0), h⟩ = if b then -w ⟨lab, hlab⟩ else w
        ⟨lab, hlab⟩ := by
  cases b
  · simp [signedWeights, hlab]
  · have hn : ¬lab + k < k := by omega
    simp [signedWeights, hn]

theorem zipIdx_map_eq_ofFn {α β : Type} (l : List α) (f : α × ℕ → β) :
    l.zipIdx.map f = List.ofFn fun i : Fin l.length => f (l[i], i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipIdx]

namespace LabelSiteInput

variable {k : ℕ}

theorem edge_lt (x : LabelSiteInput k) (e : Fin x.val.1.edges.length) :
    (x.val.1.edges[e.val]).1 < x.val.1.vertices ∧ (x.val.1.edges[e.val]).2 < x.val.1.vertices :=
  Classical.choose x.publicGraph.property e

theorem maskCode_valid (x : LabelSiteInput k) (mask : List Bool) :
    (labelMaskCode k x.val.1 x.val.2.1 mask).Valid (k + k) 0 := by
  constructor
  · intro item hitem
    change item ∈ x.val.1.edges.zipIdx.map _ at hitem
    rw [zipIdx_map_eq_ofFn, List.mem_ofFn] at hitem
    obtain ⟨e, rfl⟩ := hitem
    refine ⟨(x.edge_lt e).1, (x.edge_lt e).2, ?_⟩
    have := x.label_lt e
    dsimp only
    split <;> omega
  · intro u hu
    cases hu

theorem maskCode_underlying (x : LabelSiteInput k) (mask : List Bool) :
    (labelMaskCode k x.val.1 x.val.2.1 mask).underlying = x.val.1 := by
  change (⟨x.val.1.vertices, (x.val.1.edges.zipIdx.map _).map _⟩ :
    PlanarHom.Complexity.GraphCode) = x.val.1
  rw [zipIdx_map_eq_ofFn, List.map_ofFn]
  simp only [Function.comp_def, Prod.mk.eta, Fin.getElem_fin, List.ofFn_getElem]

theorem maskCode_planarValid (x : LabelSiteInput k) (mask : List Bool) :
    (labelMaskCode k x.val.1 x.val.2.1 mask).PlanarValid (k + k) 0 :=
  ⟨x.maskCode_valid mask, by rw [x.maskCode_underlying]; exact x.property.1⟩

/-- The doubled-label code evaluates to the sum with signed weights on the
masked edges. -/
theorem maskCode_value {K : Type} [Field K] (w : Fin k → K) (x : LabelSiteInput k)
    (mask : List Bool) :
    labelIsingValue (signedWeights w) (labelMaskCode k x.val.1 x.val.2.1 mask)
        (x.maskCode_valid mask) =
      ∑ σ : Fin x.val.1.vertices → Fin 2, ∏ e : Fin x.val.1.edges.length,
        if σ (x.graph.src e) = σ (x.graph.dst e) then 1
        else if mask[e.val]?.getD false then -w (x.label e) else w (x.label e) := by
  unfold labelIsingValue MixedCode.evaluate
  simp only [labelMaskCode, List.map_nil, List.prod_nil, mul_one, Finset.prod_const_one,
    one_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [zipIdx_map_eq_ofFn, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hlab := x.label_lt e
  have hv : (x.val.1.edges[e]).1 < x.val.1.vertices ∧
      (x.val.1.edges[e]).2 < x.val.1.vertices ∧
      x.val.2.1[e.val]?.getD 0 + (if mask[e.val]?.getD false then k else 0) < k + k := by
    refine ⟨(x.edge_lt e).1, (x.edge_lt e).2, ?_⟩
    split <;> omega
  simp only [Function.comp_apply, MixedCode.binaryValue]
  simp only [hv, and_self, ↓reduceDIte]
  simp only [labelIsingMatrix]
  rw [signedWeights_label w _ hlab]
  rfl

end LabelSiteInput

/-! ### The compiler and the machine -/

private abbrev edgeCode :=
  BitEncoding.nat.prod BitEncoding.nat

private abbrev labelledEdgeCode :=
  BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)

abbrev maskContext :=
  BitEncoding.nat.list.prod BitEncoding.bool.list

private theorem fp_labelMaskRow (k : ℕ) :
    FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) labelledEdgeCode
      (fun p => (p.2.1.1, (p.2.1.2,
        p.1.1[p.2.2]?.getD 0 + if p.1.2[p.2.2]?.getD false then k else 0))) := by
  have hctx : FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) maskContext Prod.fst :=
    fp_fst _ _
  have hitem : FP (maskContext.prod (edgeCode.prod BitEncoding.nat))
      (edgeCode.prod BitEncoding.nat) Prod.snd := fp_snd _ _
  have hlabels : FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) BitEncoding.nat.list
      (fun p => p.1.1) := hctx.comp (fp_fst _ _)
  have hmask : FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) BitEncoding.bool.list
      (fun p => p.1.2) := hctx.comp (fp_snd _ _)
  have hends : FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) edgeCode
      (fun p => p.2.1) := hitem.comp (fp_fst _ _)
  have hidx : FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) BitEncoding.nat
      (fun p => p.2.2) := hitem.comp (fp_snd _ _)
  have hlab : FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) BitEncoding.nat
      (fun p => p.1.1[p.2.2]?.getD 0) :=
    (hlabels.pair hidx).comp (PlanarHom.PfaffianList.fp_at BitEncoding.nat 0)
  have hbit : FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) BitEncoding.bool
      (fun p => p.1.2[p.2.2]?.getD false) :=
    (hmask.pair hidx).comp (PlanarHom.PfaffianList.fp_at BitEncoding.bool false)
  have hoff : FP (maskContext.prod (edgeCode.prod BitEncoding.nat)) BitEncoding.nat
      (fun p => if p.1.2[p.2.2]?.getD false then k else 0) :=
    hbit.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.nat
      (fun b => if b then k else 0))
  have hsum := (hlab.pair hoff).comp PlanarHom.BinaryArithmetic.fp_addition
  have hsrc := hends.comp (fp_fst BitEncoding.nat BitEncoding.nat)
  have hdst := hends.comp (fp_snd BitEncoding.nat BitEncoding.nat)
  exact (hsrc.pair (hdst.pair hsum)).congr fun _ => rfl

/-- The doubled-label compiler is a polynomial-time machine. -/
theorem fp_labelMaskCode (k : ℕ) :
    FP (PlanarHom.Complexity.GraphCode.encoding.prod maskContext) MixedCode.encoding
      (fun p => labelMaskCode k p.1 p.2.1 p.2.2) := by
  have hg : FP (PlanarHom.Complexity.GraphCode.encoding.prod maskContext)
      PlanarHom.Complexity.GraphCode.encoding Prod.fst := fp_fst _ _
  have hctx : FP (PlanarHom.Complexity.GraphCode.encoding.prod maskContext) maskContext
      Prod.snd := fp_snd _ _
  have hv : FP (PlanarHom.Complexity.GraphCode.encoding.prod maskContext) BitEncoding.unaryNat
      (fun p => p.1.vertices) := hg.comp PlanarHom.Complexity.GraphCode.fp_vertices
  have he : FP (PlanarHom.Complexity.GraphCode.encoding.prod maskContext) edgeCode.list
      (fun p => p.1.edges) := hg.comp PlanarHom.Complexity.GraphCode.fp_edges
  have hi : FP (PlanarHom.Complexity.GraphCode.encoding.prod maskContext)
      (edgeCode.prod BitEncoding.nat).list (fun p => p.1.edges.zipIdx) :=
    he.comp (PlanarHom.ListIndexMachines.fp_zipIdx edgeCode)
  have hrows := (hctx.pair hi).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext maskContext
      (edgeCode.prod BitEncoding.nat) labelledEdgeCode _ (fp_labelMaskRow k))
  exact (hv.pair (hrows.pair
    (fp_const (PlanarHom.Complexity.GraphCode.encoding.prod maskContext)
      MixedCode.unaryEncoding []))).transportOutput (fun _ => rfl)

private abbrev localBoolList :=
  SymPlGH.listBitEncoding SymPlGH.boolBitEncoding

private abbrev localSolverOption :=
  SymPlGH.optionBitEncoding localBoolList

/-- The solver's mask, read from the input. -/
private theorem fp_siteMask :
    FP labelSiteRaw BitEncoding.bool.list
      (fun p => (graphSpinSitesSolver (p.1, p.2.2)).getD []) ∧
    FP labelSiteRaw BitEncoding.bool
      (fun p => decide ((graphSpinSitesSolver (p.1, p.2.2)).isSome = true)) := by
  let solverCode := BitEncoding.ofLocal localSolverOption
  let localListCode := BitEncoding.ofLocal localBoolList
  have hin : FP labelSiteRaw
      (PlanarHom.Complexity.GraphCode.encoding.prod BitEncoding.bool.list)
      (fun p => (p.1, p.2.2)) :=
    (fp_fst _ _).pair ((fp_snd _ _).comp (fp_snd _ _))
  have hsolver : FP labelSiteRaw solverCode (fun p => graphSpinSitesSolver (p.1, p.2.2)) :=
    hin.comp fp_graphSpinSitesSolver
  have hsome : FP labelSiteRaw BitEncoding.bool
      (fun p => (graphSpinSitesSolver (p.1, p.2.2)).isSome) := by
    have hlocal : FP solverCode BitEncoding.bool Option.isSome :=
      (FP.ofLocalProgram (SymPlGH.Complexity.Structured.optionIsSome localBoolList)).transportOutput
        (fun _ => rfl)
    exact hsolver.comp hlocal
  have hdefault : FP labelSiteRaw localListCode
      (fun p => (graphSpinSitesSolver (p.1, p.2.2)).getD []) := by
    have hlocal : FP solverCode localListCode
        (fun option : Option (List Bool) => option.getD []) :=
      FP.ofLocalProgram (SymPlGH.Complexity.Structured.optionGetD localBoolList [])
    exact hsolver.comp hlocal
  have hrecode : FP localListCode BitEncoding.bool.list (id : List Bool → List Bool) := by
    have h := PlanarHom.SourceListRecode.fp_recode BitEncoding.bool
    exact h.transportInput
      (ea := localListCode) id (fun xs => by
        change (SymPlGH.listBitEncoding
            BitEncoding.bool.toFinEncoding).encode xs =
          (SymPlGH.listBitEncoding
            SymPlGH.boolBitEncoding).encode xs
        simpa only [List.map_id] using
          (SymPlGH.listBitEncoding_encode_map_of_encode_eq
          BitEncoding.bool.toFinEncoding SymPlGH.boolBitEncoding id
          (by intro value; rfl) xs).symm)
  refine ⟨by simpa only [Function.comp_def, id_eq] using hdefault.comp hrecode, ?_⟩
  apply hsome.congr
  intro p
  cases graphSpinSitesSolver (p.1, p.2.2) <;> rfl

/-- The value of the machine on an input whose solver returns a mask. -/
theorem labelSiteIsingValue_of_some {K : Type} [Field K] {k : ℕ} (w : Fin k → K)
    (x : LabelSiteInput k) (mask : List Bool)
    (h : graphSpinSitesSolver (x.val.1, x.val.2.2) = some mask) :
    labelSiteIsingValue w x =
      labelIsingValue (signedWeights w) (labelMaskCode k x.val.1 x.val.2.1 mask)
        (x.maskCode_valid mask) := by
  classical
  have hsol := graphSpinSitesSolver_sound x.val.1 x.val.2.2 mask h
  have hlen : mask.length = x.val.1.edges.length := hsol.1
  let bits : Fin x.publicGraph.val.edges.length → Bool := fun e => mask[e.val]?.getD false
  have hbits : List.ofFn bits = mask := by
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      exact hlen.symm
    · intro i h1 h2
      simp [bits, List.getElem_ofFn, List.getElem?_eq_getElem h2]
  have hT := (numericIncidenceSolution_iff_siteBoundary x.publicGraph x.sites bits).1 (by
    rw [hbits]
    change SymPlGH.Algorithm.Pfaffian.NumericIncidenceSolution
        (List.ofFn x.sites) x.val.1.edges mask
    rw [x.sites_ofFn]
    exact hsol)
  rw [LabelSiteInput.maskCode_value]
  unfold labelSiteIsingValue
  rw [tableIsingSum_flip x.graph _ x.sites _ hT]
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun e _ => ?_
  simp [bits]

/-- With no edge set of the right boundary the sum is zero. -/
theorem labelSiteIsingValue_of_none {K : Type} [Field K] [CharZero K] {k : ℕ} (w : Fin k → K)
    (x : LabelSiteInput k) (h : graphSpinSitesSolver (x.val.1, x.val.2.2) = none) :
    labelSiteIsingValue w x = 0 := by
  classical
  have hnone : graphSpinSitesSolver
      (x.publicGraph.val.toPlanarHomCode, List.ofFn x.sites) = none := by
    rw [x.sites_ofFn]
    exact h
  unfold labelSiteIsingValue
  rw [tableIsingSum_weightTable]
  exact siteInsertedIsingSum_zero_of_no_boundary x.graph _ x.sites
    (graphSpinSitesSolver_none_no_boundary x.publicGraph x.sites hnone)

/-- A total polynomial-time machine on the raw input words that returns the
labelled Ising sum with sign insertions on every promised input. -/
theorem exists_fp_labelSiteRaw (field : ExactFieldPresentation) {k : ℕ}
    (w : Fin k → field.K) :
    ∃ F : PlanarHom.Complexity.GraphCode × (List ℕ × List Bool) → field.K,
      FP labelSiteRaw (numberFieldEncoding field.planarHomBasis) F ∧
        ∀ x : LabelSiteInput k, F x.val = labelSiteIsingValue w x := by
  have : CharZero field.K := Algebra.charZero_of_charZero ℚ field.K
  obtain ⟨F, hF, hc⟩ := exists_fp_labelIsing field (k + k) (k + k) (signedWeights w)
    (fun j hj => absurd j.isLt (not_lt.mpr hj))
  obtain ⟨hmask, htest⟩ := fp_siteMask
  have hcode : FP labelSiteRaw MixedCode.encoding
      (fun p => labelMaskCode k p.1 p.2.1 ((graphSpinSitesSolver (p.1, p.2.2)).getD [])) :=
    ((fp_fst _ _).pair (((fp_snd _ _).comp (fp_fst _ _)).pair hmask)).comp (fp_labelMaskCode k)
  have hvalue := hcode.comp hF
  have hzero : FP labelSiteRaw (numberFieldEncoding field.planarHomBasis)
      (fun _ => (0 : field.K)) := fp_const _ _ 0
  refine ⟨_, htest.ite hvalue hzero, fun x => ?_⟩
  dsimp only [Function.comp_apply]
  cases h : graphSpinSitesSolver (x.val.1, x.val.2.2) with
  | none =>
    rw [labelSiteIsingValue_of_none w x h]
    simp
  | some mask =>
    rw [labelSiteIsingValue_of_some w x mask h, ← hc _ (x.maskCode_planarValid mask)]
    simp

/-- **Labelled planar Ising sums with sign insertions are in FP** (Theorem 5.1): for a fixed exact number field
and fixed weights `w : Fin k → K`, the Ising sum of a planar graph code with weight `w l` on the
edges of label `l` and sign insertions at the requested sites is computed in
polynomial time. -/
theorem fp_labelSiteIsingValue (field : ExactFieldPresentation) {k : ℕ}
    (w : Fin k → field.K) :
    FP (labelSiteEncoding k) (numberFieldEncoding field.planarHomBasis)
      (labelSiteIsingValue w) := by
  obtain ⟨F, hF, hc⟩ := exists_fp_labelSiteRaw field w
  exact (hF.transportInput (ea := labelSiteEncoding k) Subtype.val (fun _ => rfl)).congr hc

end SymPlGH.Paper.Witnesses
