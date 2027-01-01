module

public import SymPlGH.Paper.Section14MovingNamesRun
public import SymPlGH.Paper.Section14TableLifts
public import SymPlGH.Paper.Section14FamilyExpansionRays
public import SymPlGH.Paper.Section14Table
public import SymPlGH.Paper.Section14RecordScaleKit
public import SymPlGH.Paper.Section14RecordAssemblyPartsLedgerEvery
public import SymPlGH.Evaluation.Summation.BlockLedger
public import SymPlGH.Paper.Section14ClosedDiagramEveryField
public import SymPlGH.Even.Direct.Route.RouteDomainProgram

/-!
# Lemmas 14.34, 14.35, 14.37 and 14.38 at one table of the expansion `D⁺`

The expansion `D⁺` of the closed record `r` of an outcome of the run of Lemma 14.23 is the pair
`(runWs X Cp r, runText X Cp r)` (`Record.plus`), the diagram of Lemmas 14.39, 14.40 and 14.43. Its table `F` is the
table of its record on the positions of the variables of its text at the lifts (`plusLiftedTable`): a block of
numbers at a leaf, the number that the wire carries at the start of a run. The table of the data of the expansion
(`PlusData.F`), which reads the number at a start on the typed letter at the lift `1`, is `F` at the tuple with the
number at every start moved by a fixed permutation (`plusF_eq_liftedTable`).

* `Section14Concrete.plusTable_14_34`: **Lemma 14.34** at `F`;
* `plusTable_14_35`: **Lemma 14.35** at `F`;
* `Section14Concrete.plusTable_14_37`: **Lemma 14.37** at `F`;
* `Section14Concrete.plusTable_14_38`: **Lemma 14.38** at `F`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.UnitEquation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype
  PlanarCounting.Statement.ExactFieldPresentation.numberField

/-! ## The scale from an entry program on a ledger -/

section Scale

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

set_option maxHeartbeats 1000000 in
/-- **The scale program of an entry program** (Lemma 14.38, second half): on a faithful ledger of `S`-units that
contains the number of colours and the fixed scalars of the kit, read in the field of the table, from an entry program
on the ledger a polynomial-time program returns `n^q c₊ F₀ S` at every instance with a closed record, every tuple at
which the entry is `F₀ ≠ 0` and every nonzero `S` with `Z(D) = c₊ · S F₀`. -/
theorem Section14Pieces.scaleProgram_of_entry (S : Section14Pieces D)
    (cL : ℕ → S.plusData.L.K) (hc_l : ∀ c < S.scalars, S.plusData.ι (cL c) = S.K.const c)
    (vL : Input D → S.plusData.L.K) (hvL : ∀ x, S.plusData.ι (vL x) = value D x)
    (hvsize : PolynomialOutputSize (InputBits D) (SymPlGH.Evaluation.Odd.fieldBits S.plusData.L) vL)
    {N : ℕ} {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] {k : ℕ}
    {units : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers S.plusData.L.K))}
    (hunits : units.Finite) (emb : ScalarLedger Γ k →* units.unit S.plusData.L.K) (hinj : Function.Injective emb)
    (hcoverc : ∀ c < S.scalars, ∃ g, ((emb g).val : S.plusData.L.K) = cL c)
    (hcovern : ∃ g, ((emb g).val : S.plusData.L.K) = (n : S.plusData.L.K))
    (entry : Program (RecordEntryQuery (Input D) N) (Option (ScalarLedger Γ k)) (recordEntryQueryBits (InputBits D))
      (optionBitEncoding (scalarLedgerBits Γ k))) :
    ∃ program : Program (RecordEntryQuery (Input D) N × S.plusData.L.K) S.plusData.L.K
        (prodBitEncoding (recordEntryQueryBits (InputBits D)) (SymPlGH.Evaluation.Odd.fieldBits S.plusData.L))
        (SymPlGH.Evaluation.Odd.fieldBits S.plusData.L),
      ∀ x r root, (S.run x).outcome = some (r, root) →
        ∀ (l : List (Fin N)) (s : S.plusData.L.K) (F0 tot : ℂ), F0 ≠ 0 →
          S.plusData.ι (probeCoordinateValue ((units.unit S.plusData.L.K).subtype.comp emb) (entry.run (x, l))) = F0 →
          r.closedValue S.K root = r.cplus S.K S.scalars * tot →
          S.plusData.ι s * F0 = tot →
          s ≠ 0 →
          S.plusData.ι (program.run ((x, l), s)) =
            (n : ℂ) ^ r.q * r.cplus S.K S.scalars * F0 * S.plusData.ι s := by
  classical
  have hιn : S.plusData.ι (n : S.plusData.L.K) = (n : ℂ) := map_natCast _ n
  let val : ScalarLedger Γ k →* S.plusData.L.Kˣ := (units.unit S.plusData.L.K).subtype.comp emb
  let gc : ℕ → ScalarLedger Γ k := fun c =>
    if hc : c < S.scalars then Classical.choose (hcoverc c hc) else 1
  have hgc : ∀ c, c < S.scalars → ((val (gc c) : S.plusData.L.Kˣ) : S.plusData.L.K) = cL c := by
    intro c hc
    simp only [gc, hc, ↓reduceDIte]
    exact Classical.choose_spec (hcoverc c hc)
  obtain ⟨gn, hgn⟩ := hcovern
  have hgn' : ((val gn : S.plusData.L.Kˣ) : S.plusData.L.K) = n := hgn
  obtain ⟨-, -, h3, -, -, ⟨pe, hpe⟩⟩ := S.run_spec
  let FB := SymPlGH.Evaluation.Odd.fieldBits S.plusData.L
  let RQ : BitEncoding (RecordEntryQuery (Input D) N) := recordEntryQueryBits (InputBits D)
  let IB := prodBitEncoding RQ FB
  let LB := scalarLedgerBits Γ k
  let NL := listBitEncoding natBitEncoding
  let NE := prodBitEncoding natBitEncoding NL
  let qry : Program (RecordEntryQuery (Input D) N × S.plusData.L.K) (RecordEntryQuery (Input D) N) IB RQ :=
    projectFirst RQ FB
  let xP : Program (RecordEntryQuery (Input D) N × S.plusData.L.K) (Input D) IB (InputBits D) :=
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding N))).comp qry
  let sP : Program (RecordEntryQuery (Input D) N × S.plusData.L.K) S.plusData.L.K IB FB := projectSecond RQ FB
  let qeP : Program (RecordEntryQuery (Input D) N × S.plusData.L.K) (ℕ × List ℕ) IB NE :=
    (optionGetD NE (0, [])).comp (pe.comp xP)
  let qP := (projectFirst natBitEncoding NL).comp qeP
  let eP := (projectSecond natBitEncoding NL).comp qeP
  let ecP : ℕ → Program (RecordEntryQuery (Input D) N × S.plusData.L.K) ℕ IB natBitEncoding :=
    fun c => (selectFramedListGetD natBitEncoding 0).comp ((constant IB natBitEncoding c).fanout eP)
  let entProgram : Program (RecordEntryQuery (Input D) N × S.plusData.L.K) (ScalarLedger Γ k) IB LB :=
    (optionGetD LB 1).comp (entry.comp qry)
  let ledP : Program (RecordEntryQuery (Input D) N × S.plusData.L.K) (ScalarLedger Γ k) IB LB :=
    fixedLedgerProduct IB ((fixedLedgerNaturalPowerProgram gn).comp qP :: entProgram ::
      (List.range S.scalars).map fun c => (fixedLedgerNaturalPowerProgram (gc c)).comp (ecP c))
  let PP := S.plusData.L.toMatrixValuePresentation 0
  have : NumberField PP.K := S.plusData.numberField
  let valP : ScalarLedger Γ k →* PP.Kˣ := val
  let flP : Program (RecordEntryQuery (Input D) N × S.plusData.L.K)
      (SymPlGH.Statement.FieldLedgerValue PP k) IB (PP.fieldLedgerValueBits k) :=
    (probeLedgerAsFieldProgram PP valP).comp ((optionSome LB).comp ledP)
  let g : Fin k → units.unit S.plusData.L.K := fun j => emb (ledgerUnitGenerator j)
  have hfl : ∀ i, SymPlGH.Statement.FieldLedgerValue.denote PP (fun j => (g j).val) (flP.run i) =
      ((val (ledP.run i) : S.plusData.L.Kˣ) : S.plusData.L.K) := by
    intro i
    exact probeLedgerAsFieldProgram_exact PP valP (some (ledP.run i))
  let Valid : RecordEntryQuery (Input D) N × S.plusData.L.K → Prop := fun i =>
    ((val (ledP.run i) : S.plusData.L.Kˣ) : S.plusData.L.K) * i.2 = vL i.1.1 ∧ i.2 ≠ 0
  let target : RecordEntryQuery (Input D) N × S.plusData.L.K → S.plusData.L.K := fun i =>
    if Valid i then ((val (ledP.run i) : S.plusData.L.Kˣ) : S.plusData.L.K) else 0
  have hquot : PolynomialOutputSize IB FB (fun i : RecordEntryQuery (Input D) N × S.plusData.L.K =>
      vL i.1.1 * (i.2)⁻¹) :=
    PP.multiplicationProgram.outputSize.comp
      (PolynomialOutputSize.fanout (hvsize.comp xP.outputSize) (PP.inverseProgram.comp sP).outputSize)
  have paid : PolynomialOutputSize IB PP.bitEncoding target := by
    obtain ⟨C, p, hb⟩ := hquot
    refine ⟨C + FB.size 0, p, fun i => ?_⟩
    have hpow : 1 ≤ (IB.size i + 1) ^ p := Nat.one_le_pow _ _ (Nat.succ_pos _)
    by_cases hv : Valid i
    · have ht : target i = vL i.1.1 * (i.2)⁻¹ := by
        simp only [target, hv, ↓reduceIte]
        rw [← hv.1, mul_assoc, mul_inv_cancel₀ hv.2, mul_one]
      change FB.size (target i) ≤ _
      rw [ht]
      calc FB.size (vL i.1.1 * (i.2)⁻¹) ≤ C * (IB.size i + 1) ^ p := hb i
        _ ≤ (C + FB.size 0) * (IB.size i + 1) ^ p := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · have ht : target i = 0 := by simp only [target, hv, ↓reduceIte]
      change FB.size (target i) ≤ _
      rw [ht]
      calc FB.size 0 ≤ FB.size 0 * (IB.size i + 1) ^ p := Nat.le_mul_of_pos_right _ hpow
        _ ≤ (C + FB.size 0) * (IB.size i + 1) ^ p := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  obtain ⟨read, hread⟩ := PP.exists_ledgerOutputProgram_of_outputSize IB target paid units hunits g
    (ledgerFieldGenerators_independent PP units emb hinj)
  let out := PP.multiplicationProgram.comp ((read.comp ((Program.identity IB).fanout flP)).fanout sP)
  refine ⟨out, fun x r root hout l s F0 tot hF0 hent hcl hsum hs => ?_⟩
  let i : RecordEntryQuery (Input D) N × S.plusData.L.K := ((x, l), s)
  obtain ⟨-, -, -, hval, -, -, -, -, hlt⟩ := h3 x r root hout
  have hpe' : pe.run x = some (r.q, (List.range S.scalars).map r.scalarExponents) := by rw [hpe x, hout]; rfl
  have hq : qP.run i = r.q := by simp [qP, qeP, xP, qry, i, hpe']
  have he : ∀ c, c < S.scalars → (ecP c).run i = r.scalarExponents c := by
    intro c hc
    simp [ecP, eP, qeP, xP, qry, i, hpe', selectFramedListGetD_run, hc]
  obtain ⟨u, hu, hιu⟩ : ∃ u, entry.run (x, l) = some u ∧
      S.plusData.ι ((val u : S.plusData.L.Kˣ) : S.plusData.L.K) = F0 := by
    cases hrun : entry.run (x, l) with
    | none =>
        rw [hrun] at hent
        exact absurd (hent.symm.trans (map_zero S.plusData.ι)) hF0
    | some u =>
        rw [hrun] at hent
        exact ⟨u, rfl, hent⟩
  have hentP : entProgram.run i = u := by simp [entProgram, qry, i, hu]
  let φ : ScalarLedger Γ k →* ℂ := S.plusData.ι.toMonoidHom.comp ((Units.coeHom S.plusData.L.K).comp val)
  have hφ : ∀ v, φ v = S.plusData.ι ((val v : S.plusData.L.Kˣ) : S.plusData.L.K) := fun _ => rfl
  have hledrun : ledP.run i = gn ^ r.q * (u * ((List.range S.scalars).map fun c =>
      gc c ^ r.scalarExponents c).prod) := by
    simp only [ledP, fixedLedgerProduct_run, List.map_cons, List.map_map, List.prod_cons, Program.comp_run,
      fixedLedgerNaturalPowerProgram_run]
    rw [hq, hentP]
    congr 2
    refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
    simp only [Function.comp_apply, Program.comp_run, fixedLedgerNaturalPowerProgram_run]
    rw [he c (List.mem_range.mp hc)]
  have hcplus : r.cplus S.K S.scalars =
      ((List.range S.scalars).map fun c => S.K.const c ^ r.scalarExponents c).prod := by
    unfold Record.cplus
    exact finsetProd_range_eq_listProd _ _
  have hιled : S.plusData.ι ((val (ledP.run i) : S.plusData.L.Kˣ) : S.plusData.L.K) =
      (n : ℂ) ^ r.q * (F0 * r.cplus S.K S.scalars) := by
    rw [← hφ, hledrun, map_mul, map_pow, map_mul, map_list_prod, List.map_map, hφ, hφ, hgn', hιn, hιu, hcplus]
    congr 2
    refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
    simp only [Function.comp_apply, map_pow, hφ]
    rw [Units.val_pow_eq_pow_val, map_pow, hgc c (List.mem_range.mp hc), hc_l c (List.mem_range.mp hc)]
  have hvalid : Valid i := by
    refine ⟨?_, hs⟩
    apply S.plusData.ι.injective
    rw [map_mul, hιled, hvL, hval, hcl, ← hsum]
    change (n : ℂ) ^ r.q * (_ * r.cplus S.K S.scalars) * S.plusData.ι s =
      (n : ℂ) ^ r.q * (r.cplus S.K S.scalars * (S.plusData.ι s * _))
    ring
  have htarget : target i = ((val (ledP.run i) : S.plusData.L.Kˣ) : S.plusData.L.K) := by
    simp only [target, hvalid, ↓reduceIte]
  have hout' : out.run i = target i * s := by
    change PP.multiplicationProgram.run (read.run (i, flP.run i), (show PP.K from s)) = _
    rw [SymPlGH.Statement.Presentation.multiplicationProgram_run, hread i (flP.run i) ((hfl i).trans htarget.symm)]
    rfl
  change S.plusData.ι (out.run i) = _
  rw [hout', htarget, map_mul, hιled]
  ring

end Scale

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The data of the expansion. -/
local notation "𝐐" => plusDataAt X (routeTyping X) (concExtra X)
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

attribute [local instance] Classical.propDecidable

/-- **Lemma 14.34 (Table) at the table of the expansion `D⁺`** of the run of Lemma 14.23. -/
theorem Section14Concrete.plusTable_14_34 (S : Section14Concrete X Cp) :
    ∃ a b : ℕ,
      (∀ x, (S.pieces.run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        r.IsClosed root ∧ value D x = (q : ℂ) ^ r.q * r.closedValue (recordKit X Cp.tagPeriod) root ∧
        ∃ (E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []) (ps : List ℕ)
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) =
            (𝐐).runs (runText X Cp r) + (𝐐).leaves (runText X Cp r) * (𝐓𝐃).slotWidth ∧
          (𝐐).runs (runText X Cp r) + (𝐐).leaves (runText X Cp r) * (𝐓𝐃).slotWidth ≤ a * (gsize D x + 1) ^ b ∧
          r.cplus (recordKit X Cp.tagPeriod) S.pieces.scalars =
            ∏ c ∈ Finset.range S.pieces.scalars, (recordKit X Cp.tagPeriod).const c ^ r.scalarExponents c ∧
          r.cplus (recordKit X Cp.tagPeriod) S.pieces.scalars ≠ 0 ∧
          (𝐐).plusValue E =
            r.closedValue (recordKit X Cp.tagPeriod) root / r.cplus (recordKit X Cp.tagPeriod) S.pieces.scalars ∧
          r.closedValue (recordKit X Cp.tagPeriod) root =
            r.cplus (recordKit X Cp.tagPeriod) S.pieces.scalars *
              (𝐐).ι (∑ s, plusLiftedTable (runWs X Cp r) hE s) ∧
          (∀ t, (𝐐).F (runWs X Cp r) (runText X Cp r) hE t =
            (𝐐).ι (plusLiftedTable (runWs X Cp r) hE (plusToLifts (runWs X Cp r) hE t))) ∧
          Function.Bijective (plusToLifts (runWs X Cp r) hE (c := runText X Cp r)) ∧
          ∀ s, plusLiftedTable (runWs X Cp r) hE s ≠ 0 → ∀ j : Fin ps.length,
            ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j) =
                .perm → Function.Bijective (SymPlGH.Evaluation.Summation.blocksOf _ s j)) ∧
            ∀ y, (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j) =
                .reader y → ∀ i, ∃ u : Fin ((𝐓𝐃).slots ((𝐓𝐃).letterSort y)),
                  SymPlGH.Evaluation.Summation.blocksOf _ s j i = (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort y, u⟩) ∧
      ∀ (E' : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] [])
        (ℓ : Expr.Labels (𝐓𝐃).Perms (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a) E'),
        Expr.top E' ℓ ≠ (1 : (𝐓𝐃).Perms) → plusRecord X (routeTyping X) (concExtra X) E' ℓ = 0 := by
  obtain ⟨a, b, hab⟩ := S.tableAt
  obtain ⟨-, h2, h3, -⟩ := S.pieces.run_spec
  refine ⟨a, b, h2, fun x r root hx => ?_, fun E' ℓ h =>
    plusDataAt_recOf_root X (routeTyping X) (concExtra X) E' ℓ h⟩
  obtain ⟨-, hcl, -, hval, -⟩ := h3 x r root hx
  obtain ⟨E, ps, hE, hw, hb, hc, hc0, hpv, hsum, -, -⟩ := hab x r root hx
  have hE' : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps) := hE
  refine ⟨hcl, hval, E, ps, hE', ?_, hb, hc, hc0, hpv, ?_, fun t => plusF_eq_liftedTable _ hE' t,
    plusToLifts_bijective _ hE', fun s hs j => ?_⟩
  · exact (Finset.sum_congr rfl fun j _ => (plusWidth_eq _ hE' j).symm).trans hw
  · exact hsum.trans (congrArg _ (sum_plusF _ hE'))
  · rcases Option.eq_none_or_eq_some (plusLab (runWs X Cp r) hE' s) with h | ⟨cz, h⟩
    · exact absurd (plusLiftedTable_of_lab_none _ hE' h) hs
    · have hj := (plusLab_eq_some_iff _ hE' s cz).mp h j
      refine ⟨fun hk => ?_, fun y hk i => ?_⟩
      · have hσ := ((𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt 1 E _).trans hk
        obtain ⟨g, -, hg⟩ := (plusAtom_perm hσ (cz j) _).mp hj
        have hbij := slotBlock_bijective (𝐓𝐃) g
        refine ⟨fun i i' hii => ?_, fun v => ?_⟩
        · exact Fin.cast_injective _ (hbij.1 (((hg i).symm.trans hii).trans (hg i')))
        · obtain ⟨w, hw'⟩ := hbij.2 v
          have hlen : ∀ σ : LabShape (𝐓𝐃).letters, σ = .perm → (𝐓𝐃).slotWidth =
              (RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X))).legWidth σ := by
            rintro _ rfl
            exact (𝐓𝐃).length_slotWord.symm
          refine ⟨Fin.cast (hlen _ hσ) w, ?_⟩
          exact (hg _).trans ((congrArg _ (Fin.ext rfl)).trans hw')
      · have hσ := ((𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt 1 E _).trans hk
        obtain ⟨h', hg⟩ := (plusAtom_reader hσ (cz j) _).mp hj
        exact ⟨_, hg i⟩

/-- **The clauses of Lemma 14.34 at the table of the expansion `D⁺` of a closed record** `r` with the content `root`,
at `m` fixed scalars, the size `g` and the bound `a (g + 1)^b`: the text of the expansion closes, to `E`; the positions
at the lifts are one for each run and one for each leaf and each number of the family, at most `a (g + 1)^b`; `c₊` is
the product of the fixed scalars taken out, and `c₊ ≠ 0`; `Z(D⁺) = Z(D)/c₊` and `Z(D) = c₊ ∑_s F(s)`; the table of the
data of the expansion is `F` at the tuple with the numbers at the starts moved, a bijection of the tuples; and at a
nonzero entry the numbers at every leaf are the values of a bijection, and the number at the start of every run is
the number of a slot of the sort of its letter. -/
def PlusTableAt (Cp : FramedCyclicPresentation D period') (m : ℕ) (r : Record) (root g a b : ℕ) : Prop :=
  ∃ (E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []) (ps : List ℕ)
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)),
    (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) =
      (𝐐).runs (runText X Cp r) + (𝐐).leaves (runText X Cp r) * (𝐓𝐃).slotWidth ∧
    (𝐐).runs (runText X Cp r) + (𝐐).leaves (runText X Cp r) * (𝐓𝐃).slotWidth ≤ a * (g + 1) ^ b ∧
    r.cplus (recordKit X Cp.tagPeriod) m =
      ∏ c ∈ Finset.range m, (recordKit X Cp.tagPeriod).const c ^ r.scalarExponents c ∧
    r.cplus (recordKit X Cp.tagPeriod) m ≠ 0 ∧
    (𝐐).plusValue E = r.closedValue (recordKit X Cp.tagPeriod) root / r.cplus (recordKit X Cp.tagPeriod) m ∧
    r.closedValue (recordKit X Cp.tagPeriod) root =
      r.cplus (recordKit X Cp.tagPeriod) m * (𝐐).ι (∑ s, plusLiftedTable (runWs X Cp r) hE s) ∧
    (∀ t, (𝐐).F (runWs X Cp r) (runText X Cp r) hE t =
      (𝐐).ι (plusLiftedTable (runWs X Cp r) hE (plusToLifts (runWs X Cp r) hE t))) ∧
    Function.Bijective (plusToLifts (runWs X Cp r) hE (c := runText X Cp r)) ∧
    ∀ s, plusLiftedTable (runWs X Cp r) hE s ≠ 0 → ∀ j : Fin ps.length,
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j) =
          .perm → Function.Bijective (SymPlGH.Evaluation.Summation.blocksOf _ s j)) ∧
      ∀ y, (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j) =
          .reader y → ∀ i, ∃ u : Fin ((𝐓𝐃).slots ((𝐓𝐃).letterSort y)),
            SymPlGH.Evaluation.Summation.blocksOf _ s j i = (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort y, u⟩

/-- **The clauses of Lemma 14.34 hold at the table of the expansion of every outcome of the run.** -/
theorem Section14Concrete.plusTableAt (S : Section14Concrete X Cp) :
    ∃ a b : ℕ, ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      PlusTableAt X Cp S.pieces.scalars r root (gsize D x) a b := by
  obtain ⟨a, b, -, h, -⟩ := S.plusTable_14_34 X
  exact ⟨a, b, fun x r root hx => (h x r root hx).2.2⟩

/-- **Lemma 14.35 (Family) at the table of the expansion `D⁺`**. -/
theorem plusTable_14_35 (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType) :
    ∃ family : ClosedRecordFamily ((routeLetters X).K.toMatrixValuePresentation (𝐓𝐃).slotWidth),
      (∀ n, (projectiveRay ((routeLetters X).K.toMatrixValuePresentation (𝐓𝐃).slotWidth).K ''
        family.functions n).Finite) ∧
      ∀ (r : Record) (E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []) (ps : List ℕ)
        (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
          some (⟨[], [], E⟩, ps)),
        plusLiftedTable (runWs X Cp r) hE = 0 ∨ plusLiftedTable (runWs X Cp r) hE ∈ family.scaled.functions
          (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
            (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) := by
  obtain ⟨fam, hfin, hmem⟩ := lemma14_35_expansion_route_core X Cp₀ finite
  exact ⟨fam, hfin, fun r E ps hE => hmem _ _ E ps hE⟩

/-! ## The kinds at the lifts and the entry on a ledger -/

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X))

open SymPlGH.Evaluation.Odd.Record.EvenProg in
/-- **The kinds of the variables of the text at the lifts are computed in polynomial time**: one program on the
inputs prints, at every input whose run ends at a closed record, the kind indices at the lifts of the variables of the
text of its expansion, from the offsets of the variables. -/
theorem Section14Concrete.exists_liftKindsP (S : Section14Concrete X Cp) :
    ∃ kp : Program (Input D) (List (Fin ((𝐓𝐃).letters + 1))) (InputBits D)
        (listBitEncoding (finBitEncoding ((𝐓𝐃).letters + 1))),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          kp.run x = List.ofFn fun j : Fin ps.length =>
            ((𝐓𝐋𝐔).liftKindAt 1 E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex := by
  obtain ⟨exprDecoP, hed⟩ := S.exists_exprDecoP_plusP0R
  obtain ⟨outP, houtP⟩ := S.pieces.runOutcomeProgram
  let blank : Record := ⟨⟨0, [], [], [], [], []⟩, [], [], [], [], [], [], 0⟩
  let recP := (projectFirst recordData natBitEncoding).comp
    ((optionGetD (prodBitEncoding recordData natBitEncoding) (blank, 0)).comp outP)
  let wsP := (plusWsRP (concreteCat X) (datumWlP X)).comp recP
  let tokP := (EvenProg.tokensP (R := plusRD X (routeTyping X) (concExtra X))).comp
    ((projectFirst compressBits decoProgramBits).comp exprDecoP)
  let f : Option (Fin (plusRD X (routeTyping X) (concExtra X)).letters) × Equiv.Perm (ClassVariant D DL DR C) →
      Fin ((𝐓𝐃).letters + 1) := fun o => (offsetKind (𝐓𝐋𝐔) 1 o).kindIndex
  refine ⟨(mapFramedList (ofFiniteDomain (offsetBits _ _) (finBitEncoding _) f)).comp
    ((liftOffsetsProgram (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (datumLetterOfP X)
      (datumLetterOfP_run X)).comp (tokP.fanout wsP)), fun x r root hout E ps hE => ?_⟩
  have hr : recP.run x = r := by
    simp [recP, Program.comp_run, optionGetD_run, houtP, hout, projectFirst_run]
  have hws : wsP.run x = runWs X Cp r := by
    simp only [wsP, Program.comp_run, hr]
    exact plusWsRP_run (concreteCat X) (routeBlocks X).wl (datumWlP X) r
      (Section14Concrete.flatLetterP_run (X := X)) (S.flat_eq r.program)
  have htok : tokP.run x = (runText X Cp r).tokens := by
    rw [Program.comp_run, EvenProg.tokensP_run]
    show ((projectFirst compressBits decoProgramBits).run (exprDecoP.run x)).tokens = _
    rw [hed x r root hout, projectFirst_run]
    rfl
  have hoff := liftOffsetsProgram_run (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) (datumLetterOfP X)
    (datumLetterOfP_run X) (runText X Cp r) (runWs X Cp r)
  rw [Program.comp_run, Program.comp_run, Program.fanout_run, htok, hws, mapFramedList_run]
  refine (congrArg (List.map f) hoff).trans ?_
  rw [← ofFn_getD_map _ (none, 1) f (plusOffsets_length (runWs X Cp r) hE)]
  congr 1
  funext j
  rw [plusLiftKindAt_offset (runWs X Cp r) hE j]

/-- **The entry of the table of the expansion on every ledger covering finitely many nonzero factors** (Lemma 14.37):
the tuple of numbers at the positions at the lifts is split into the blocks of the kinds at the lifts, every block
looked up as a label, and the entry on the labels read at them. -/
theorem Section14Concrete.plusTable_entry (S : Section14Concrete X Cp) (hL : S.pieces.PrivateTableLedger) :
    ∃ Fs : Set (routeLetters X).K.K, Fs.Finite ∧ (0 : (routeLetters X).K.K) ∉ Fs ∧
      ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
        (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ),
        (∀ c ∈ Fs, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c) →
        ∃ entry : Program (RecordEntryQuery (Input D) (𝐓𝐃).slotWidth) (Option (ScalarLedger Γ k))
            (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits Γ k)),
          ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
            ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
              (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
                some (⟨[], [], E⟩, ps)) (s),
              probeCoordinateValue val (entry.run (x, List.ofFn s)) = plusLiftedTable (runWs X Cp r) hE s := by
  obtain ⟨exprPubP, Xe, wsEval, cEval, φL, hpub, halt, Fs, hFs, h0, hled⟩ := hL
  obtain ⟨kp, hkp⟩ := S.exists_liftKindsP
  refine ⟨Fs, hFs, h0, fun Γ _ _ k val hcov => ?_⟩
  obtain ⟨G⟩ := hled Γ k val hcov
  refine ⟨blockGuardedProgram (InputBits D) (𝐂𝐋).kindWidth ((𝐂𝐋).kindBlocks (textLabelCode (𝐓𝐃))) kp
    (privateEntryL G φL) none ⟨0, textLabelCount_pos _⟩, fun x r root hout E ps hE s => ?_⟩
  exact blockGuardedProgram_ofFn (InputBits D) (𝐂𝐋).kindWidth ((𝐂𝐋).kindBlocks (textLabelCode (𝐓𝐃)))
    (fun j : Fin ps.length => ((𝐓𝐋𝐔).liftKindAt 1 E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex)
    (none : Option (ScalarLedger Γ k)) (fun o => probeCoordinateValue val o) (by simp [probeCoordinateValue])
    (fun κ => (𝐂𝐋).atomBlock_injective (textLabelCode (𝐓𝐃)) (Expr.kindShape κ)) kp x (hkp x r root hout hE)
    (privateEntryL G φL)
    (marginal (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE)
      (Expr.tupleRecord (textLabelCode (𝐓𝐃)) (plusRecord X (routeTyping X) (concExtra X) E)))
    (fun z => privateEntryL_value G φL (runWs X Cp r) (runText X Cp r) x hE (halt x r root hout hE) z)
    ⟨0, textLabelCount_pos _⟩ s

/-- **Lemma 14.37 (Entries) at the table of the expansion `D⁺`**. -/
theorem Section14Concrete.plusTable_14_37 (S : Section14Concrete X Cp) (hL : S.pieces.PrivateTableLedger) :
    ∃ (Γ : Type) (_ : CommGroup Γ) (_ : Fintype (CommGroup.torsion Γ)) (k : ℕ)
      (units : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (routeLetters X).K.K)))
      (emb : ScalarLedger Γ k →* units.unit (routeLetters X).K.K),
      units.Finite ∧ Function.Injective emb ∧
      ∃ entry : Program (RecordEntryQuery (Input D) (𝐓𝐃).slotWidth) (Option (ScalarLedger Γ k))
          (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits Γ k)),
        ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
          ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
            (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
              some (⟨[], [], E⟩, ps)) (s),
            probeCoordinateValue ((units.unit (routeLetters X).K.K).subtype.comp emb)
              (entry.run (x, List.ofFn s)) = plusLiftedTable (runWs X Cp r) hE s := by
  obtain ⟨Fs, hFs, h0, hent⟩ := S.plusTable_entry X hL
  obtain ⟨units, hunits, Γ, _, _, k, emb, hinj, hcover⟩ := exists_sUnitLedger_of_finite (routeLetters X).K.K Fs hFs h0
  obtain ⟨entry, he⟩ := hent Γ k ((units.unit (routeLetters X).K.K).subtype.comp emb) fun c hc => hcover c hc
  exact ⟨Γ, inferInstance, inferInstance, k, units, emb, hunits, hinj, entry, he⟩

/-- **Lemma 14.38 (Scale) at the table of the expansion `D⁺`**. -/
theorem Section14Concrete.plusTable_14_38 (S : Section14Concrete X Cp) (hL : S.pieces.PrivateTableLedger) :
    (∃ program : Program (Input D) (Option (ℕ × List ℕ)) (InputBits D)
        (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))),
      ∀ x, program.run x =
        (S.pieces.run x).outcome.map fun o => (o.1.q, (List.range S.pieces.scalars).map o.1.scalarExponents)) ∧
    ∃ program : Program (RecordEntryQuery (Input D) (𝐓𝐃).slotWidth × (routeLetters X).K.K) (routeLetters X).K.K
        (prodBitEncoding (recordEntryQueryBits (InputBits D)) (SymPlGH.Evaluation.Odd.fieldBits (routeLetters X).K))
        (SymPlGH.Evaluation.Odd.fieldBits (routeLetters X).K),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)) (z₀) (s : (routeLetters X).K.K),
          plusLiftedTable (runWs X Cp r) hE z₀ ≠ 0 →
          s * plusLiftedTable (runWs X Cp r) hE z₀ = ∑ z, plusLiftedTable (runWs X Cp r) hE z →
          s ≠ 0 →
          (𝐐).ι (program.run ((x, List.ofFn z₀), s)) =
            (q : ℂ) ^ r.q * r.cplus (recordKit X Cp.tagPeriod) S.pieces.scalars *
              (𝐐).ι (plusLiftedTable (runWs X Cp r) hE z₀) * (𝐐).ι s := by
  classical
  have hF := S.scaleFacts X hL
  obtain ⟨hT, hn, ⟨cL, hc_l⟩, ⟨vL, hvL, hvsize⟩⟩ := hF
  obtain ⟨dimE, wk, hlaws, -⟩ := hT.value
  have hconst : ∀ c < S.pieces.scalars, S.pieces.K.const c ≠ 0 := hlaws.const
  obtain ⟨Fs, hFs, h0, hent⟩ := S.plusTable_entry X hL
  have hιn : (𝐐).ι (q : (routeLetters X).K.K) = (q : ℂ) := map_natCast _ q
  let Fs' : Set (routeLetters X).K.K := Fs ∪ (cL '' {c | c < S.pieces.scalars}) ∪ {(q : (routeLetters X).K.K)}
  have hFs' : Fs'.Finite := (hFs.union ((Set.finite_lt_nat _).image _)).union (Set.finite_singleton _)
  have h0' : (0 : (routeLetters X).K.K) ∉ Fs' := by
    rintro ((h | ⟨c, hc, hc0⟩) | h)
    · exact h0 h
    · apply hconst c hc
      rw [← hc_l c hc, hc0]
      exact map_zero (𝐐).ι
    · have : (𝐐).ι (q : (routeLetters X).K.K) = 0 := by
        rw [← Set.mem_singleton_iff.mp h]
        exact map_zero (𝐐).ι
      rw [hιn] at this
      exact (Nat.cast_ne_zero.mpr hn.ne') this
  obtain ⟨units, hunits, Γ, _, _, k, emb, hinj, hcover⟩ :=
    exists_sUnitLedger_of_finite (routeLetters X).K.K Fs' hFs' h0'
  obtain ⟨entry, he⟩ := hent Γ k ((units.unit (routeLetters X).K.K).subtype.comp emb)
    fun c hc => hcover c (Or.inl (Or.inl hc))
  obtain ⟨prog, hprog⟩ := S.pieces.scaleProgram_of_entry cL hc_l vL hvL hvsize hunits emb hinj
    (fun c hc => hcover (cL c) (Or.inl (Or.inr ⟨c, hc, rfl⟩))) (hcover _ (Or.inr rfl)) entry
  obtain ⟨-, -, -, -, -, hexp⟩ := S.pieces.run_spec
  obtain ⟨a, b, -, h34, -⟩ := S.plusTable_14_34 X
  refine ⟨hexp, prog, fun x r root hout E ps hE z₀ s hz hs hs0 => ?_⟩
  obtain ⟨-, -, E', ps', hE', -, -, -, -, -, hsum, -⟩ := h34 x r root hout
  obtain ⟨rfl, rfl⟩ : E' = E ∧ ps' = ps := by
    have := hE'.symm.trans hE
    simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
    exact this
  refine hprog x r root hout (List.ofFn z₀) s _ _ ((map_ne_zero (𝐐).ι).mpr hz)
    (congrArg (𝐐).ι (he x r root hout hE z₀)) hsum ?_ hs0
  exact (map_mul (𝐐).ι s _).symm.trans (congrArg (𝐐).ι hs)

end Route

/-! ## The four lemmas at every even datum of finite raw type -/

section Printed

open SymPlGH.Decision.ReplicaDatum

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
  (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
  (hraw : Cy.HasFiniteRawType)
  (E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1))

/-- **Lemma 14.34 (Table)** (`lemm:14.Table`) at every even datum of finite raw type, along the run of Lemma 14.23
(the run at the replica of order one at roots, read on the instances `x` of the datum), for every entrance and wire
system of the replica: the run ends without a closed record only when `Z_W(G,w) = 0`; at a closed record `r`,
`Z_W(G,w) = n^q Z(D)` and the clauses `PlusTableAt` hold at the table `F` of the expansion `D⁺` of `r`; and the
labelled diagram vanishes where the list of the root is not the identity. -/
theorem lemma_14_34_plus_full :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      ∃ a b : ℕ,
        (∀ x : Input D, (S.pieces.run (lift x)).outcome = none → value D x = 0) ∧
        (∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
          r.IsClosed root ∧
          value D x = (q : ℂ) ^ r.q * r.closedValue (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) root ∧
          PlusTableAt E.X (Cy.replicaAtRoots 1) S.pieces.scalars r root (gsize D x) a b) ∧
        ∀ (E' : Expr (plusRD E.X (routeTyping E.X) (concExtra E.X)).signature [] [])
          (ℓ : Expr.Labels (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).Perms
            (fun a => (plusRD E.X (routeTyping E.X) (concExtra E.X)).readerCount a) E'),
          Expr.top E' ℓ ≠ (1 : (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).Perms) →
            plusRecord E.X (routeTyping E.X) (concExtra E.X) E' ℓ = 0 := by
  let _ := E.nonempty
  intro W
  obtain ⟨a, b, h0, h1, h2⟩ := Section14Concrete.plusTable_14_34 E.X (partsEvery (Cy.replicaAtRoots 1)
    (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
    (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
    (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
  have hn : (((q ^ 1 : ℕ)) : ℂ) = (q : ℂ) := by rw [pow_one]
  refine ⟨a, b, fun x h => ?_, fun x r root h => ?_, h2⟩
  · rw [← value_replicaOneConnected Cy x]
    exact h0 _ h
  · obtain ⟨hcl, hval, hT⟩ := h1 _ r root h
    refine ⟨hcl, ?_, hT⟩
    rw [← value_replicaOneConnected Cy x, hval, hn]

/-- **Lemma 14.34 (Table).** The printed statement: `SymPlGH.Paper.Section14Record.lemma_14_34_plus_full`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB.lemma_14_34_printed := SymPlGH.Paper.Section14Record.lemma_14_34_plus_full

include hraw in
/-- **Lemma 14.35 (Family)** (`lemm:14.Family`) at every even datum of finite raw type, for every entrance of the
replica of order one at roots: one closed family of tables of finite type on the numbers of the family such that the
table `F` of the expansion `D⁺` of every record whose text closes, so of every outcome of the run, is zero or a
nonzero multiple of a member. -/
theorem lemma_14_35_plus_full :
    letI := E.nonempty
    ∃ family : ClosedRecordFamily ((routeLetters E.X).K.toMatrixValuePresentation
        (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth),
      (∀ n, (projectiveRay ((routeLetters E.X).K.toMatrixValuePresentation
        (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth).K '' family.functions n).Finite) ∧
      ∀ (r : Record) (E' : Expr (plusRD E.X (routeTyping E.X) (concExtra E.X)).signature [] []) (ps : List ℕ)
        (hE : CExpr.expandVars (plusX E.X (routeTyping E.X) (concExtra E.X)) (runWs E.X (Cy.replicaAtRoots 1) r)
          (runText E.X (Cy.replicaAtRoots 1) r) = some (⟨[], [], E'⟩, ps)),
        plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE = 0 ∨
          plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE ∈ family.scaled.functions
            (∑ j, (routeLiftedU (plusTD E.X (routeTyping E.X) (concExtra E.X)) (rangeSection (routeLetters E.X).K)
              (starRingEnd (routeLetters E.X).K.K) (routePerm E.X)
              (plusCore E.X (routeTyping E.X) (concExtra E.X))).textWidth
              (plusTD_laws E.X (routeTyping E.X) (concExtra E.X)) (le_refl _) E'
              (CExpr.selectOf (plusX E.X (routeTyping E.X) (concExtra E.X)) (runWs E.X (Cy.replicaAtRoots 1) r) hE)
              j) := by
  let _ := E.nonempty
  exact plusTable_14_35 E.X (Cy.replicaAtRoots 1).atTagPeriod
    ((Cy.replicaAtRoots 1).hasFiniteRawType_atTagPeriod
      (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw))

/-- **Lemma 14.35 (Family).** The printed statement: `lemma_14_35_plus_full`. -/
alias lemma14_35_expansion_route := lemma_14_35_plus_full

/-- **Lemma 14.37 (Entries)** (`lemm:14.Entries`) at every even datum of finite raw type, along the run of Lemma
14.23, for every entrance and wire system of the replica of order one at roots: a polynomial-time program returns, for
every instance `x` whose run ends at a closed record and every tuple `s` of numbers at the positions, "zero" (`none`)
or the exponents of `F(s)` over the generators of a faithful ledger of `S`-units of the field of the table, a fixed
finite set of scalars, `F` the table of the expansion `D⁺` of the record. -/
theorem lemma_14_37_plus_full :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      ∃ (Γ : Type) (_ : CommGroup Γ) (_ : Fintype (CommGroup.torsion Γ)) (k : ℕ)
        (units : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (routeLetters E.X).K.K)))
        (emb : ScalarLedger Γ k →* units.unit (routeLetters E.X).K.K),
        units.Finite ∧ Function.Injective emb ∧
        ∃ entry : Program (RecordEntryQuery (Input D) (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth)
            (Option (ScalarLedger Γ k)) (recordEntryQueryBits (InputBits D))
            (optionBitEncoding (scalarLedgerBits Γ k)),
          ∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
            ∀ {E' : Expr (plusRD E.X (routeTyping E.X) (concExtra E.X)).signature [] []} {ps : List ℕ}
              (hE : CExpr.expandVars (plusX E.X (routeTyping E.X) (concExtra E.X))
                (runWs E.X (Cy.replicaAtRoots 1) r) (runText E.X (Cy.replicaAtRoots 1) r) =
                  some (⟨[], [], E'⟩, ps)) (s),
              probeCoordinateValue ((units.unit (routeLetters E.X).K.K).subtype.comp emb)
                (entry.run (x, List.ofFn s)) = plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE s := by
  let _ := E.nonempty
  intro W
  obtain ⟨H, hL⟩ := partsLedgerEvery (Cy.replicaAtRoots 1)
    (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
    (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
    (Cy.replicaAtRoots_conjugationRoots 1) E W
  obtain ⟨Γ, i1, i2, k, units, emb, hu, hinj, entry, he⟩ := Section14Concrete.plusTable_14_37 E.X H.concrete hL
  let liftP := D.replicaOneConnectedProgram (Cy.rootCoefficients 1)
  exact ⟨Γ, i1, i2, k, units, emb, hu, hinj,
    entry.comp (liftP.mapFirst (listBitEncoding (finBitEncoding _))),
    fun x r root hout E' ps hE s => he _ r root hout hE s⟩

/-- **Lemma 14.37 (Entries).** The printed statement: `SymPlGH.Paper.Section14Record.lemma_14_37_plus_full`. -/
alias _root_.SymPlGH.Paper.PrintedFirstB.lemma_14_37_printed := SymPlGH.Paper.Section14Record.lemma_14_37_plus_full

/-- **Lemma 14.38 (Scale)** (`lemm:14.Scale`) at every even datum of finite raw type, along the run of Lemma 14.23,
for every entrance and wire system of the replica of order one at roots: the exponents `q` and those of `c₊` over the
fixed scalars of the kit are computed in polynomial time; and a polynomial-time program returns, for every instance
whose run ends at a closed record, every tuple `z₀` with `F(z₀) ≠ 0` and every nonzero `S` of the field of the table
with `S · F(z₀) = ∑_z F(z)`, the scalar `n^q c₊ F(z₀) S`, written out in that field, `F` the table of the expansion
`D⁺` of the record. -/
theorem lemma_14_38_plus_full :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      (∃ program : Program (Input D) (Option (ℕ × List ℕ)) (InputBits D)
          (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))),
        ∀ x, program.run x = (S.pieces.run (lift x)).outcome.map fun o =>
          (o.1.q, (List.range S.pieces.scalars).map o.1.scalarExponents)) ∧
      ∃ program : Program
          (RecordEntryQuery (Input D) (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth ×
            (routeLetters E.X).K.K) (routeLetters E.X).K.K
          (prodBitEncoding (recordEntryQueryBits (InputBits D))
            (SymPlGH.Evaluation.Odd.fieldBits (routeLetters E.X).K))
          (SymPlGH.Evaluation.Odd.fieldBits (routeLetters E.X).K),
        ∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
          ∀ {E' : Expr (plusRD E.X (routeTyping E.X) (concExtra E.X)).signature [] []} {ps : List ℕ}
            (hE : CExpr.expandVars (plusX E.X (routeTyping E.X) (concExtra E.X))
              (runWs E.X (Cy.replicaAtRoots 1) r) (runText E.X (Cy.replicaAtRoots 1) r) =
                some (⟨[], [], E'⟩, ps)) (z₀) (s : (routeLetters E.X).K.K),
            plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE z₀ ≠ 0 →
            s * plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE z₀ =
              ∑ z, plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE z →
            s ≠ 0 →
            (plusDataAt E.X (routeTyping E.X) (concExtra E.X)).ι (program.run ((x, List.ofFn z₀), s)) =
              (q : ℂ) ^ r.q * r.cplus (recordKit E.X (Cy.replicaAtRoots 1).tagPeriod) S.pieces.scalars *
                (plusDataAt E.X (routeTyping E.X) (concExtra E.X)).ι
                  (plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE z₀) *
                (plusDataAt E.X (routeTyping E.X) (concExtra E.X)).ι s := by
  let _ := E.nonempty
  intro W
  obtain ⟨H, hL⟩ := partsLedgerEvery (Cy.replicaAtRoots 1)
    (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
    (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
    (Cy.replicaAtRoots_conjugationRoots 1) E W
  obtain ⟨⟨pe, hpe⟩, prog, hprog⟩ := Section14Concrete.plusTable_14_38 E.X H.concrete hL
  let liftP := D.replicaOneConnectedProgram (Cy.rootCoefficients 1)
  have hn : (((q ^ 1 : ℕ)) : ℂ) = (q : ℂ) := by rw [pow_one]
  refine ⟨⟨pe.comp liftP, fun x => hpe _⟩,
    prog.comp ((liftP.mapFirst (listBitEncoding (finBitEncoding _))).mapFirst
      (SymPlGH.Evaluation.Odd.fieldBits (routeLetters E.X).K)),
    fun x r root hout E' ps hE z₀ s hz hs hs0 => ?_⟩
  have h := hprog _ r root hout hE z₀ s hz hs hs0
  rw [hn] at h
  exact h

/-- **Lemma 14.38 (Scale).** The printed statement: `lemma_14_38_plus_full`. -/
alias lemma14_24_everyField := lemma_14_38_plus_full

end Printed

end SymPlGH.Paper.Section14Record
