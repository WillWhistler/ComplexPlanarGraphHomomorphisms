module

public import SymPlGH.Paper.RealHadamard.PrefixSumsIsingMachines

/-!
# Ising prefix sums along the dual-tree schedule: the program

For Lemma 49.4, the stage of the spins: read the spins one axis at a time in the
dual-tree order of Theorem 48.2 (`globalOrder`, the order of
`colourPrefixProgramOfPinned`). For a word `u` of spins, the product over the
axes of the pinned Ising sums, with sign insertions at the free sites by the
shore and the original degree of every vertex and the spins read by `u` at the
pinned vertices, is computed by a structured program on the plane input, the
shores and `u` (`isingPrefixProgram`, `isingPrefixProgram_run`).

Each axis is the product over the components of their factors at the stages
of their pins (`axisValue_eq`): the known weights of the deleted edges times
the gadget evaluation of the stage graph, which has every pinned vertex on one
face. An axis that `u` reads completely pins every vertex, and an axis that `u`
does not reach pins none; both are the same computation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Paper.Witnesses
open scoped BigOperators

abbrev N_prefixSumsIsingProgram := PlanarHom.Complexity.BitEncoding.nat
abbrev PrefixSumsIsingProgram.Bo := PlanarHom.Complexity.BitEncoding.bool
open PrefixSumsIsingProgram
private abbrev U := PlanarHom.Complexity.BitEncoding.unaryNat
private abbrev NN := N_prefixSumsIsingProgram.prod N_prefixSumsIsingProgram

/-- The encoding of the input: a plane input, its shores and a spin word. -/
abbrev isingInputEncoding : SymPlGH.BitEncoding ((PlaneGraphInput × List Bool) × List Bool) :=
  SymPlGH.prodBitEncoding (SymPlGH.prodBitEncoding graphBits
    (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding)) pathBits

abbrev PrefixSumsIsingProgram.IB := PlanarHom.Complexity.BitEncoding.ofLocal isingInputEncoding

/-- The site of a vertex for axis `ν`: the rule of its shore at its degree. -/
def isingSite {e : ℕ} (siteL siteR : ℕ → Fin e → Bool) (ν : Fin e) (G : PlaneGraphInput)
    (shores : List Bool) (v : ℕ) : Bool :=
  (if shores.getD v true then siteL else siteR)
    (PlanarHom.GraphDegreeMachines.degree G.val.toPlanarHomMixedCode v) ν

/-- **The Ising prefix value**: the product over the axes of the pinned Ising
sums of a plane input with shores, the spins of the word `u` read one axis at
a time in the dual-tree order. -/
def isingPrefixValue (L : ExactFieldPresentation) {e : ℕ} (κ : Fin e → L.K)
    (siteL siteR : ℕ → Fin e → Bool) (z : (PlaneGraphInput × List Bool) × List Bool) : L.K :=
  ∏ ν : Fin e, pinnedSiteIsingSum (z.1.1.val.toGraph (Classical.choose z.1.1.property)) (κ ν)
    (fun v => (if z.1.2.getD v.val true then siteL else siteR)
      ((z.1.1.val.toGraph (Classical.choose z.1.1.property)).degree v) ν)
    (fun v => isingPin ((globalOrderProgram schedulePrograms).run z.1.1) z.1.1.val.vertices z.2 v ν)

/-! ### Reading the input -/

theorem fp_boolWord : FP (PlanarHom.Complexity.BitEncoding.ofLocal
    (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding)) Bo.list id :=
  FP.transportInput (ea := PlanarHom.Complexity.BitEncoding.ofLocal
      (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding))
    (eb := PlanarHom.Complexity.BitEncoding.ofLocal
      (SymPlGH.listBitEncoding PlanarHom.Complexity.BitEncoding.bool.toFinEncoding)) id (fun a => by
      change (SymPlGH.listBitEncoding PlanarHom.Complexity.BitEncoding.bool.toFinEncoding).encode a
          =
        (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding).encode a
      simpa using SymPlGH.listBitEncoding_encode_map_of_encode_eq SymPlGH.boolBitEncoding
        PlanarHom.Complexity.BitEncoding.bool.toFinEncoding id (fun _ => rfl) a)
    (PlanarHom.SourceListRecode.fp_recode PlanarHom.Complexity.BitEncoding.bool)

theorem fp_inGraph : FP IB publicInputBits (fun z => z.1.1) :=
  ((FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst
      (SymPlGH.prodBitEncoding graphBits (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding))
          pathBits)).comp
    (FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst graphBits
      (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding)))).congr fun _ => rfl

theorem fp_inShores : FP IB Bo.list (fun z => z.1.2) :=
  (((FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst
      (SymPlGH.prodBitEncoding graphBits (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding))
          pathBits)).comp
    (FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectSecond graphBits
      (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding)))).comp fp_boolWord).congr fun _ => rfl

theorem fp_inWord : FP IB Bo.list (fun z => z.2) :=
  ((FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectSecond
      (SymPlGH.prodBitEncoding graphBits (SymPlGH.listBitEncoding SymPlGH.boolBitEncoding))
          pathBits)).comp
    fp_boolWord).congr fun _ => rfl

/-! ### The pins and the sites of an axis -/

theorem fp_axisPins (ν : ℕ) : FP IB pinsBits
    (fun z => axisPins (globalOrder (componentRecords z.1.1))
    z.1.1.val.vertices z.2 ν) := by
  have hmix := fp_inGraph.comp fp_inputMixedCode
  have hnU : FP IB U (fun z => z.1.1.val.vertices) :=
    (hmix.comp MixedCode.fp_vertices).congr fun _ => rfl
  have hn : FP IB N_prefixSumsIsingProgram (fun z => z.1.1.val.vertices) :=
    hnU.comp PlanarHom.UnaryNatConversionMachine.fp_conversion
  have hO := fp_inGraph.comp (fp_globalOrder schedulePrograms)
  have hlen := fp_inWord.comp (PlanarHom.Complexity.ListCodecMachines.fp_length Bo)
  have hνn : FP IB N_prefixSumsIsingProgram (fun z => ν * z.1.1.val.vertices) :=
    PlanarHom.RadialPotts.Numeric.fp_mul (fp_const _ N_prefixSumsIsingProgram ν) hn
  have hrange := hnU.comp PlanarHom.UnaryArithmeticMachines.fp_range
  have hpred : FP ((N_prefixSumsIsingProgram.prod N_prefixSumsIsingProgram).prod N_prefixSumsIsingProgram) Bo (fun w => decide (w.1.1 + w.2 < w.1.2)) :=
    PlanarHom.RadialPotts.Numeric.fp_lt
      (PlanarHom.RadialPotts.Numeric.fp_add ((fp_fst _ _).comp (fp_fst N_prefixSumsIsingProgram N_prefixSumsIsingProgram)) (fp_snd _ _))
      ((fp_fst _ _).comp (fp_snd N_prefixSumsIsingProgram N_prefixSumsIsingProgram))
  have hf := ((hνn.pair hlen).pair hrange).comp
    (PlanarHom.ListContextFilterMachines.fp_filterWithContext (N_prefixSumsIsingProgram.prod N_prefixSumsIsingProgram) N_prefixSumsIsingProgram _ hpred)
  let C := N_prefixSumsIsingProgram.list.prod (Bo.list.prod N_prefixSumsIsingProgram)
  have hctx : FP IB C (fun z => (globalOrder (componentRecords z.1.1),
      (z.2, ν * z.1.1.val.vertices))) :=
    hO.pair (fp_inWord.pair hνn)
  have hget : FP (C.prod N_prefixSumsIsingProgram) N_prefixSumsIsingProgram (fun w => w.1.1.getD w.2 0) :=
    (((fp_fst C N_prefixSumsIsingProgram).comp (fp_fst _ _)).pair (fp_snd C N_prefixSumsIsingProgram)).comp
      (PlanarHom.FisherCodeMachines.fp_getD N_prefixSumsIsingProgram 0)
  have hbit : FP (C.prod N_prefixSumsIsingProgram) Bo (fun w => w.1.2.1.getD (w.1.2.2 + w.2) false) :=
    ((((fp_fst C N_prefixSumsIsingProgram).comp (fp_snd _ _)).comp (fp_fst _ _)).pair
      (PlanarHom.RadialPotts.Numeric.fp_add (((fp_fst C N_prefixSumsIsingProgram).comp (fp_snd _ _)).comp (fp_snd _ _))
        (fp_snd C N_prefixSumsIsingProgram))).comp (PlanarHom.FisherCodeMachines.fp_getD Bo false)
  have helem : FP (C.prod N_prefixSumsIsingProgram) NN
      (fun w => (w.1.1.getD w.2 0, if w.1.2.1.getD (w.1.2.2 + w.2) false then 1 else 0)) :=
    hget.pair (FP.ite hbit (fp_const _ N_prefixSumsIsingProgram 1) (fp_const _ N_prefixSumsIsingProgram 0))
  exact ((hctx.pair hf).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext C N_prefixSumsIsingProgram NN _ helem)).congr fun z => rfl

/-- Shores and endpoints, the context of the sites. -/
abbrev SiteCtx := Bo.list.prod N_prefixSumsIsingProgram.list

theorem fp_isingSiteCtx {e : ℕ} (siteL siteR : ℕ → Fin e → Bool) (ν : Fin e) (Np : ℕ) (hN : 0 < Np)
    (hL : ∀ d, siteL d = siteL (d % Np)) (hR : ∀ d, siteR d = siteR (d % Np)) :
    FP (SiteCtx.prod N_prefixSumsIsingProgram) Bo (fun w => (if w.1.1.getD w.2 true then siteL else siteR)
      ((w.1.2.filter fun x => decide (x = w.2)).length) ν) := by
  have hdeg : FP (SiteCtx.prod N_prefixSumsIsingProgram) U (fun w => (w.1.2.filter fun x => decide (x = w.2)).length) :=
    (((fp_fst SiteCtx N_prefixSumsIsingProgram).comp (fp_snd _ _)).pair (fp_snd SiteCtx N_prefixSumsIsingProgram)).comp
      PlanarHom.GraphDegreeMachines.fp_count
  have hl := hdeg.comp (fp_periodic (fun d => siteL d ν) Np hN fun d => by rw [hL d])
  have hr := hdeg.comp (fp_periodic (fun d => siteR d ν) Np hN fun d => by rw [hR d])
  have hside : FP (SiteCtx.prod N_prefixSumsIsingProgram) Bo (fun w => w.1.1.getD w.2 true) :=
    (((fp_fst SiteCtx N_prefixSumsIsingProgram).comp (fp_fst _ _)).pair (fp_snd SiteCtx N_prefixSumsIsingProgram)).comp
      (PlanarHom.FisherCodeMachines.fp_getD Bo true)
  have hside' : FP (SiteCtx.prod N_prefixSumsIsingProgram) Bo (fun w => decide (w.1.1.getD w.2 true = true)) :=
    hside.congr fun w => by simp
  refine (FP.ite hside' hl hr).congr fun w => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-! ### One axis -/

section Axis

variable (L : ExactFieldPresentation) {e : ℕ} (κ : Fin e → L.K) (siteL siteR : ℕ → Fin e → Bool)
  (Np : ℕ) (hN : 0 < Np) (hL : ∀ d, siteL d = siteL (d % Np)) (hR : ∀ d, siteR d = siteR (d % Np))

/-- Field values in the fixed basis. -/
local notation "KB" => numberFieldEncoding L.planarHomBasis

include hN hL hR in
theorem fp_axisValue (ν : Fin e) (eval : (MixedCode × List (ℕ × ℕ)) × List (ℕ × ℕ) → L.K)
    (heval : FP rawShore KB eval) :
    FP IB KB (fun z => axisValue (κ ν) eval (isingSite siteL siteR ν z.1.1 z.1.2) z.1.1
      (axisPins (globalOrder (componentRecords z.1.1)) z.1.1.val.vertices z.2 ν)) := by
  have hmix := fp_inGraph.comp fp_inputMixedCode
  have hP := fp_axisPins ν.val
  have hctx3 : FP IB SiteCtx (fun z => (z.1.2,
      PlanarHom.GraphDegreeMachines.endpoints z.1.1.val.toPlanarHomMixedCode.edges)) :=
    fp_inShores.pair (hmix.comp (MixedCode.fp_edges.comp
        PlanarHom.GraphDegreeMachines.fp_endpoints))
  have hrecs := fp_inGraph.comp component_split.polytime
  let C4 := pinsBits.prod SiteCtx
  have hsiteElem : FP (SiteCtx.prod N_prefixSumsIsingProgram) NN (fun w => (w.2,
      if (if w.1.1.getD w.2 true then siteL else siteR)
        ((w.1.2.filter fun x => decide (x = w.2)).length) ν then 1 else 0)) :=
    (fp_snd SiteCtx N_prefixSumsIsingProgram).pair (FP.ite (fp_isingSiteCtx siteL siteR ν Np hN hL hR)
      (fp_const _ N_prefixSumsIsingProgram 1) (fp_const _ N_prefixSumsIsingProgram 0))
  have hsp : FP (C4.prod componentRecordBits) pinsBits (fun w => w.2.1.map fun v => (v,
      if (if w.1.2.1.getD v true then siteL else siteR)
        ((w.1.2.2.filter fun x => decide (x = v)).length) ν then 1 else 0)) :=
    (((fp_fst C4 componentRecordBits).comp (fp_snd _ _)).pair
      ((fp_snd C4 componentRecordBits).comp (fp_fst _ _))).comp
      (PlanarHom.ListContextMachines.fp_mapWithContext SiteCtx N_prefixSumsIsingProgram NN _ hsiteElem)
  have hloc : FP (C4.prod componentRecordBits) pinsBits (fun w => localPins w.2.1 w.1.1) :=
    (((fp_snd C4 componentRecordBits).comp (fp_fst _ _)).pair
      ((fp_fst C4 componentRecordBits).comp (fp_fst _ _))).comp fp_localPins
  have hitem : FP (C4.prod componentRecordBits) compItemBits
      (fun w => (w.2.2, (localPins w.2.1 w.1.1,
      w.2.1.map fun v => (v, if (if w.1.2.1.getD v true then siteL else siteR)
        ((w.1.2.2.filter fun x => decide (x = v)).length) ν then 1 else 0)))) :=
    ((fp_snd C4 componentRecordBits).comp (fp_snd _ _)).pair (hloc.pair hsp)
  have hitems := ((hP.pair hctx3).pair hrecs).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext C4 componentRecordBits compItemBits _ hitem)
  have hvals := hitems.comp (PlanarHom.ListMapMachines.fp_map compItemBits KB _
    (fp_componentValue L schedulePrograms (κ ν) eval heval))
  have hprod := ((fp_const IB KB 1).pair hvals).comp
    (PlanarHom.MaterializedFieldListMachines.fp_fold_product _)
  refine hprod.congr fun z => ?_
  simp only [Function.comp_apply, one_mul, List.map_map]
  rfl

end Axis

/-! ### The program -/

/-- **The Ising prefix value in polynomial time.** -/
theorem fp_isingPrefixValue (L : ExactFieldPresentation) {e : ℕ} (κ : Fin e → L.K)
    (siteL siteR : ℕ → Fin e → Bool) (Np : ℕ) (hN : 0 < Np) (hL : ∀ d, siteL d = siteL (d % Np))
    (hR : ∀ d, siteR d = siteR (d % Np)) :
    FP IB (numberFieldEncoding L.planarHomBasis) (isingPrefixValue L κ siteL siteR) := by
  have hbit : ∀ ν : Fin e, ∃ F : (PlaneGraphInput × List Bool) × List Bool → L.K,
      FP IB (numberFieldEncoding L.planarHomBasis) F ∧ ∀ z, F z =
        pinnedSiteIsingSum (z.1.1.val.toGraph (Classical.choose z.1.1.property)) (κ ν)
          (fun v => (if z.1.2.getD v.val true then siteL else siteR)
            ((z.1.1.val.toGraph (Classical.choose z.1.1.property)).degree v) ν)
          (fun v => isingPin ((globalOrderProgram schedulePrograms).run z.1.1) z.1.1.val.vertices
              z.2 v ν) := by
    intro ν
    obtain ⟨Fs, hFs, hcs⟩ := exists_fp_labelSiteRaw L (![κ ν, 0, 2, -1 / 2] : Fin 4 → L.K)
    refine ⟨_, fp_axisValue L κ siteL siteR Np hN hL hR ν (faceEval L Fs) (fp_faceEval L Fs hFs),
      fun z => ?_⟩
    rw [axisValue_eq (κ ν) (faceEval L Fs) (stageEvaluator_faceEval L (κ ν) Fs hcs)]
    congr 1
    funext v
    unfold isingSite
    rw [publicDegree_eq_mixedDegree]
  choose F hF hc using hbit
  refine (fp_finsetProd L.planarHomBasis IB Finset.univ (fun z ν => F ν z)
    (fun ν _ => hF ν)).congr fun z => ?_
  unfold isingPrefixValue
  exact Finset.prod_congr rfl fun ν _ => hc ν z

/-- **Ising prefix sums along the dual-tree schedule** as a structured
program (for Lemma 49.4, the stage of the spins): on a plane input, its shores and a
spin word, the product over the axes of the pinned Ising sums. -/
def isingPrefixProgram (L : ExactFieldPresentation) {e : ℕ} (κ : Fin e → L.K)
    (siteL siteR : ℕ → Fin e → Bool) (N : ℕ) (hN : 0 < N) (hL : ∀ d, siteL d = siteL (d % N))
    (hR : ∀ d, siteR d = siteR (d % N)) :
    SymPlGH.Complexity.Structured.Program ((PlaneGraphInput × List Bool) × List Bool) L.K
      isingInputEncoding (SymPlGH.Bridge.valueBitEncoding L.toValueCodecPresentation) :=
  SymPlGH.Complexity.Structured.Program.ofPolytime _ _ (isingPrefixValue L κ siteL siteR)
    ((fp_isingPrefixValue L κ siteL siteR N hN hL hR).comp
      ((FP.ofLocalProgram_toFin (ghFieldAnswerToPublic L)).congr fun _ => rfl))

/-- **The run of the Ising prefix program** (for Lemma 49.4, the stage of the spins, with Theorem 48.2): for every
spin word `u`, it is the product over the axes `ν` of the pinned Ising sums of the plane input with coupling `κ ν`,
a sign at every free vertex whose shore rule gives a site at its degree, and at a vertex
read by `u` the spin of axis `ν` that `u` gives it in the dual-tree order. -/
theorem isingPrefixProgram_run (L : ExactFieldPresentation) {e : ℕ} (κ : Fin e → L.K)
    (siteL siteR : ℕ → Fin e → Bool) (N : ℕ) (hN : 0 < N) (hL : ∀ d, siteL d = siteL (d % N))
    (hR : ∀ d, siteR d = siteR (d % N)) (G : PlaneGraphInput) (shores u : List Bool) :
    (isingPrefixProgram L κ siteL siteR N hN hL hR).run ((G, shores), u) =
      ∏ ν : Fin e, pinnedSiteIsingSum (G.val.toGraph (Classical.choose G.property)) (κ ν)
        (fun v => (if shores.getD v.val true then siteL else siteR)
          ((G.val.toGraph (Classical.choose G.property)).degree v) ν)
        (fun v => isingPin ((globalOrderProgram schedulePrograms).run G) G.val.vertices u v ν) :=
  rfl

end SymPlGH.Paper.RealHadamard
