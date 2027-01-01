module

public import SymPlGH.Paper.Section14RecordAssemblyFinalTable
public import SymPlGH.Paper.Section14RecordPlusEntryPrivateLedger
public import SymPlGH.Even.Direct.RecordBankLedgers
public import SymPlGH.Statement.FieldLedgerOutputLength
public import SymPlGH.Statement.ScalarLedgerPrograms
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Problem.ProbeCompressedRead
public import SymPlGH.Problem.PaperBOAlgorithm
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# Lemma 14.38 (Scale) at the table of the data of an expansion

In the setting of Lemma 14.23, with the table `F = PlusData.F` and the scalar `c₊` of Lemma 14.34 at the expansion
`D⁺` of the closed record:
* the scalar `n^q c₊` is computed in polynomial time as the exponents of a product over the fixed finite list of
  scalars `n, a₁, …, a_m` of the kit;
* from a tuple `z₀` of the support of `F` and the scalar `S = ∑_z F(z)/F(z₀)`, if it is not zero, the scalar
  `n^q c₊ F(z₀) S` is computed in polynomial time, written out in the number field of the table.

The exponents of `n^q c₊ F(z₀)` are those of `q` and of `c₊` (Lemma 14.23) and those of `F(z₀)` (Lemma 14.37), over
one ledger of `S`-units that contains the fixed scalars; the product `c₀ = n^q c₊ F(z₀)` is `Z_W(G,w)/S`, of
polynomially many bits, so it is written out from its ledger (`exists_ledgerOutputProgram_of_outputSize`), and `c₀ S`
is returned.

`Section14Pieces.scaleProgram` proves the second half at the pieces of Lemma 14.23 with the facts of the table, the
fixed scalars of the kit read in the field of the table and the value read there with polynomially many bits
(`ScaleFacts`); `lemma14_24_of_scaleFacts` gives Lemma 14.38 from them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.UnitEquation SymPlGH.Evaluation.Odd.Record

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- **Lemma 14.38 (Scale) at the table of the data of an expansion** (`PlusData.F`), in the setting of Lemma 14.23
and of Lemma 14.34 at the expansion `D⁺` (an even datum of
finite raw type, the kit of the wire system at `W`, the run of the moves, which ends without a closed record only when
the value is `0`): the exponents `q` and those of `c₊` over the first `m` fixed scalars of the kit are computed in
polynomial time; and there is a polynomial-time program that, for every instance with a closed record, every tuple
`z₀` with `F(z₀) ≠ 0` and every nonzero `S` of the field of the table with `S · F(z₀) = ∑_z F(z)`, returns
`n^q c₊ F(z₀) S`, written out in that field. -/
def Lemma14_24 : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
    ∃ (K : RecordKit) (m : ℕ) (run : Input D → RecordRun) (Q : PlusData) (Cat : PlusCatalogue Q) (a b : ℕ),
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        r.IsClosed root ∧ value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      (∃ program : Program (Input D) (Option (ℕ × List ℕ)) (InputBits D)
          (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))),
        ∀ x, program.run x = (run x).outcome.map fun o => (o.1.q, (List.range m).map o.1.scalarExponents)) ∧
      ∃ program : Program (RecordEntryQuery (Input D) Q.numbers × Q.L.K) Q.L.K
          (prodBitEncoding (recordEntryQueryBits (InputBits D)) (SymPlGH.Evaluation.Odd.fieldBits Q.L))
          (SymPlGH.Evaluation.Odd.fieldBits Q.L),
        ∀ x r root, (run x).outcome = some (r, root) →
          ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr Q.R.signature [] []) (ps : List ℕ)
            (h : CExpr.expandVars Q.X (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 = some (⟨[], [], E⟩, ps)),
            (∑ j : Fin ps.length, Q.width (Record.plus Q Cat K r).2 j) =
              Q.runs (Record.plus Q Cat K r).2 + Q.leaves (Record.plus Q Cat K r).2 * Q.numbers ∧
            Q.runs (Record.plus Q Cat K r).2 + Q.leaves (Record.plus Q Cat K r).2 * Q.numbers ≤
              a * (gsize D x + 1) ^ b ∧
            r.cplus K m ≠ 0 ∧
            r.closedValue K root = r.cplus K m * ∑ z, Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z ∧
            ∀ (z₀ : Fin (∑ j : Fin ps.length, Q.width (Record.plus Q Cat K r).2 j) → Fin Q.numbers) (s : Q.L.K),
              Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z₀ ≠ 0 →
              Q.ι s * Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z₀ =
                ∑ z, Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z →
              s ≠ 0 →
              Q.ι (program.run ((x, List.ofFn z₀), s)) =
                (n : ℂ) ^ r.q * r.cplus K m * Q.F (Record.plus Q Cat K r).1 (Record.plus Q Cat K r).2 h z₀ * Q.ι s

section Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **What the scale asks of the pieces of Lemma 14.23**: the facts of the table with its entry through a private
expression (`PrivateTableFacts`), at least one colour, the fixed scalars of the kit read in the field of the table, and
the value `Z_W(G,w)` read in that field with polynomially many bits. -/
structure ScaleFacts (S : Section14Pieces D) : Prop where
  table : PrivateTableFacts S
  colours : 0 < n
  consts : ∃ cL : ℕ → S.plusData.L.K, ∀ c < S.scalars, S.plusData.ι (cL c) = S.K.const c
  value : ∃ vL : Input D → S.plusData.L.K, (∀ x, S.plusData.ι (vL x) = value D x) ∧
    PolynomialOutputSize (InputBits D) (SymPlGH.Evaluation.Odd.fieldBits S.plusData.L) vL

theorem finsetProd_range_eq_listProd {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∏ c ∈ Finset.range m, f c = ((List.range m).map f).prod := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append, ih]; simp

set_option maxHeartbeats 1000000 in
/-- **Lemma 14.38, second half, at the pieces of Lemma 14.23**: a polynomial-time program that, for every instance
with a closed record, every tuple `z₀` of the support of the table and every nonzero `S` with `S · F(z₀) = ∑_z F(z)`,
returns `n^q c₊ F(z₀) S`. -/
theorem Section14Pieces.scaleProgram (S : Section14Pieces D) (hS : ScaleFacts S) :
    ∃ program : Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K) S.plusData.L.K
        (prodBitEncoding (recordEntryQueryBits (InputBits D)) (SymPlGH.Evaluation.Odd.fieldBits S.plusData.L))
        (SymPlGH.Evaluation.Odd.fieldBits S.plusData.L),
      ∀ x r root, (S.run x).outcome = some (r, root) →
        ∀ {E : SymPlGH.Evaluation.Odd.Record.Expr S.plusData.R.signature [] []} {ps : List ℕ}
          (h : CExpr.expandVars S.plusData.X (Record.plus S.plusData S.cat S.K r).1
            (Record.plus S.plusData S.cat S.K r).2 = some (⟨[], [], E⟩, ps))
          (z₀ : Fin (∑ j : Fin ps.length, S.plusData.width (Record.plus S.plusData S.cat S.K r).2 j) →
            Fin S.plusData.numbers) (s : S.plusData.L.K),
          S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 h z₀ ≠ 0 →
          r.closedValue S.K root = r.cplus S.K S.scalars *
            ∑ z, S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 h z →
          S.plusData.ι s * S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 h z₀ =
            ∑ z, S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 h z →
          s ≠ 0 →
          S.plusData.ι (program.run ((x, List.ofFn z₀), s)) =
            (n : ℂ) ^ r.q * r.cplus S.K S.scalars *
              S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 h z₀ *
                S.plusData.ι s := by
  classical
  obtain ⟨hT, hn, ⟨cL, hc_l⟩, ⟨vL, hvL, hvsize⟩⟩ := hS
  obtain ⟨exprPubP, Xe, wsEval, cEval, φL, hpub, halt, Fs, hFs, h0, hled⟩ := hT.ledger
  obtain ⟨dimE, wk, hlaws, -⟩ := hT.value
  have hconst : ∀ c < S.scalars, S.K.const c ≠ 0 := hlaws.const
  have hιn : S.plusData.ι (n : S.plusData.L.K) = (n : ℂ) := map_natCast _ n
  let Fs' : Set S.plusData.L.K := Fs ∪ (cL '' {c | c < S.scalars}) ∪ {(n : S.plusData.L.K)}
  have hFs' : Fs'.Finite := (hFs.union ((Set.finite_lt_nat _).image _)).union (Set.finite_singleton _)
  have h0' : (0 : S.plusData.L.K) ∉ Fs' := by
    rintro ((h | ⟨c, hc, hc0⟩) | h)
    · exact h0 h
    · apply hconst c hc
      rw [← hc_l c hc, hc0, map_zero]
    · have : S.plusData.ι (n : S.plusData.L.K) = 0 := by rw [← Set.mem_singleton_iff.mp h, map_zero]
      rw [hιn] at this
      exact (Nat.cast_ne_zero.mpr hn.ne') this
  obtain ⟨units, hunits, Γ, _, _, k, emb, hinj, hcover⟩ := exists_sUnitLedger_of_finite S.plusData.L.K Fs' hFs' h0'
  let val : ScalarLedger Γ k →* S.plusData.L.Kˣ := (units.unit S.plusData.L.K).subtype.comp emb
  obtain ⟨G⟩ := hled Γ k val fun c hc => hcover c (Or.inl (Or.inl hc))
  let entry := privateEntry G φL exprPubP ⟨0, hT.labels_pos⟩
  have entry_value : ∀ x r root, (S.run x).outcome = some (r, root) →
      ∀ {E : SymPlGH.Evaluation.Odd.Record.Expr S.plusData.R.signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars S.plusData.X (Record.plus S.plusData S.cat S.K r).1
          (Record.plus S.plusData S.cat S.K r).2 = some (⟨[], [], E⟩, ps))
        (z : Fin (∑ j : Fin ps.length, S.plusData.width (Record.plus S.plusData S.cat S.K r).2 j) →
          Fin S.plusData.numbers),
        S.plusData.ι (probeCoordinateValue val (entry.run (x, List.ofFn z))) =
          S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 hE z := by
    intro x r root hout E ps hE z
    have key : ∀ (c : CExpr S.plusData.R.signature) (hcs : exprPubP.run x = c)
        (hE : CExpr.expandVars S.plusData.X (Record.plus S.plusData S.cat S.K r).1 c = some (⟨[], [], E⟩, ps))
        (halt : PrivateAlternatives (wsOf := wsEval) (cOf := cEval) Xe (Record.plus S.plusData S.cat S.K r).1 c x
          φL hE)
        (z : Fin (∑ j : Fin ps.length, S.plusData.width c j) → Fin S.plusData.numbers),
        S.plusData.ι (probeCoordinateValue val (entry.run (x, List.ofFn z))) =
          S.plusData.F (Record.plus S.plusData S.cat S.K r).1 c hE z := by
      intro c hcs hE halt z
      subst hcs
      exact privateEntry_value G φL exprPubP ⟨0, hT.labels_pos⟩ (Record.plus S.plusData S.cat S.K r).1 x hE halt z
    exact key _ (hpub x r root hout) hE (halt x r root hout hE) z
  -- the ledgers of the fixed scalars
  have hmemc : ∀ c, c < S.scalars → cL c ∈ Fs' := fun c hc => Or.inl (Or.inr ⟨c, hc, rfl⟩)
  let gc : ℕ → ScalarLedger Γ k := fun c =>
    if hc : c < S.scalars then Classical.choose (hcover (cL c) (hmemc c hc)) else 1
  have hgc : ∀ c, c < S.scalars → ((val (gc c) : S.plusData.L.Kˣ) : S.plusData.L.K) = cL c := by
    intro c hc
    simp only [gc, hc, ↓reduceDIte]
    exact Classical.choose_spec (hcover (cL c) (hmemc c hc))
  obtain ⟨gn, hgn⟩ := hcover (n : S.plusData.L.K) (Or.inr rfl)
  have hgn' : ((val gn : S.plusData.L.Kˣ) : S.plusData.L.K) = n := hgn
  obtain ⟨-, -, h3, -, -, ⟨pe, hpe⟩⟩ := S.run_spec
  -- the programs
  let FB := SymPlGH.Evaluation.Odd.fieldBits S.plusData.L
  let RQ : BitEncoding (RecordEntryQuery (Input D) S.plusData.numbers) := recordEntryQueryBits (InputBits D)
  let IB := prodBitEncoding RQ FB
  let LB := scalarLedgerBits Γ k
  let NL := listBitEncoding natBitEncoding
  let NE := prodBitEncoding natBitEncoding NL
  let qry : Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K)
      (RecordEntryQuery (Input D) S.plusData.numbers) IB RQ := projectFirst RQ FB
  let xP : Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K) (Input D) IB (InputBits D) :=
    (projectFirst (InputBits D) (listBitEncoding (finBitEncoding S.plusData.numbers))).comp qry
  let sP : Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K) S.plusData.L.K IB FB :=
    projectSecond RQ FB
  let qeP : Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K) (ℕ × List ℕ) IB NE :=
    (optionGetD NE (0, [])).comp (pe.comp xP)
  let qP := (projectFirst natBitEncoding NL).comp qeP
  let eP := (projectSecond natBitEncoding NL).comp qeP
  let ecP : ℕ → Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K) ℕ IB natBitEncoding :=
    fun c => (selectFramedListGetD natBitEncoding 0).comp ((constant IB natBitEncoding c).fanout eP)
  let entProgram : Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K) (ScalarLedger Γ k) IB LB :=
    (optionGetD LB 1).comp (entry.comp qry)
  let ledP : Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K) (ScalarLedger Γ k) IB LB :=
    fixedLedgerProduct IB ((fixedLedgerNaturalPowerProgram gn).comp qP :: entProgram ::
      (List.range S.scalars).map fun c => (fixedLedgerNaturalPowerProgram (gc c)).comp (ecP c))
  let PP := S.plusData.L.toMatrixValuePresentation 0
  have : NumberField PP.K := S.plusData.numberField
  let valP : ScalarLedger Γ k →* PP.Kˣ := val
  let flP : Program (RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K)
      (SymPlGH.Statement.FieldLedgerValue PP k) IB (PP.fieldLedgerValueBits k) :=
    (probeLedgerAsFieldProgram PP valP).comp ((optionSome LB).comp ledP)
  let g : Fin k → units.unit S.plusData.L.K := fun j => emb (ledgerUnitGenerator j)
  have hfl : ∀ i, SymPlGH.Statement.FieldLedgerValue.denote PP (fun j => (g j).val) (flP.run i) =
      ((val (ledP.run i) : S.plusData.L.Kˣ) : S.plusData.L.K) := by
    intro i
    exact probeLedgerAsFieldProgram_exact PP valP (some (ledP.run i))
  -- the target: `c₀` where `c₀ S` is the value read in the field
  let Valid : RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K → Prop := fun i =>
    ((val (ledP.run i) : S.plusData.L.Kˣ) : S.plusData.L.K) * i.2 = vL i.1.1 ∧ i.2 ≠ 0
  let target : RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K → S.plusData.L.K := fun i =>
    if Valid i then ((val (ledP.run i) : S.plusData.L.Kˣ) : S.plusData.L.K) else 0
  have hquot : PolynomialOutputSize IB FB (fun i : RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K =>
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
  refine ⟨out, fun x r root hout E ps h z₀ s hF0 hcl hsum hs => ?_⟩
  let i : RecordEntryQuery (Input D) S.plusData.numbers × S.plusData.L.K := ((x, List.ofFn z₀), s)
  obtain ⟨-, -, -, hval, -, -, -, -, hlt⟩ := h3 x r root hout
  -- the value of the ledger at `i`
  have hpe' : pe.run x = some (r.q, (List.range S.scalars).map r.scalarExponents) := by rw [hpe x, hout]; rfl
  have hq : qP.run i = r.q := by simp [qP, qeP, xP, qry, i, hpe']
  have he : ∀ c, c < S.scalars → (ecP c).run i = r.scalarExponents c := by
    intro c hc
    simp [ecP, eP, qeP, xP, qry, i, hpe', selectFramedListGetD_run, hc]
  have hent : S.plusData.ι (probeCoordinateValue val (entry.run (x, List.ofFn z₀))) =
      S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 h z₀ :=
    entry_value x r root hout h z₀
  obtain ⟨u, hu, hιu⟩ : ∃ u, entry.run (x, List.ofFn z₀) = some u ∧
      S.plusData.ι ((val u : S.plusData.L.Kˣ) : S.plusData.L.K) =
        S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 h z₀ := by
    cases hrun : entry.run (x, List.ofFn z₀) with
    | none =>
        rw [hrun] at hent
        exact absurd (by simpa [probeCoordinateValue] using hent.symm) hF0
    | some u =>
        rw [hrun] at hent
        exact ⟨u, rfl, by simpa [probeCoordinateValue] using hent⟩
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
      (n : ℂ) ^ r.q * (S.plusData.F (Record.plus S.plusData S.cat S.K r).1 (Record.plus S.plusData S.cat S.K r).2 h z₀ *
        r.cplus S.K S.scalars) := by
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

end Pieces

/-- **Lemma 14.38 from the pieces of Lemma 14.23 with the facts of the scale** at every even datum. -/
theorem lemma14_24_of_scaleFacts
    (pieces : ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P}
      {D : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation D period),
      FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType →
      D.ConjugationRoots → ∃ S : Section14Pieces D, ScaleFacts S) :
    Lemma14_24 := by
  intro n P R D period C even raw roots
  obtain ⟨S, hS⟩ := pieces C even raw roots
  obtain ⟨-, h2, h3, -, -, hexp⟩ := S.run_spec
  obtain ⟨W, hW1, hW⟩ := hS.table.wlBound
  obtain ⟨prog, hprog⟩ := S.scaleProgram hS
  refine ⟨S.K, S.scalars, S.run, S.plusData, S.cat,
    2880 * (S.plusData.arity + S.plusData.numbers + 1) + 51200 * W * (S.K.arity + 20), 5, h2,
    fun x r root h => ?_, hexp, prog, fun x r root hout => ?_⟩
  · obtain ⟨-, hcl, -, hv, -⟩ := h3 x r root h
    exact ⟨hcl, hv⟩
  · obtain ⟨E, ps, hE, t1, t2, t3, t4⟩ :=
      S.table_clause hS.table.value hS.table.oldWords hW1 hW hS.table.decoders hout
    exact ⟨E, ps, hE, t1, t2, t3, t4, fun z₀ s hF hsum hs => hprog x r root hout hE z₀ s hF t4 hsum hs⟩

end SymPlGH.Paper.Section14Record
