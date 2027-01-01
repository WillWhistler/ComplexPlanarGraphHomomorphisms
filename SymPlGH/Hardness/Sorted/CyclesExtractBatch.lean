module

public import SymPlGH.Hardness.Sorted.CyclesExtractNumericFP
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Problem.Four.FourPortZeroPinRawRecovery
public import PlanarHom.SourceListRecode
public import PlanarHom.SourceUnaryRecode
public import PlanarHom.LocalProgramBridge
public import PlanarHom.ColoringEmitterCodecs
public import PlanarHom.UnaryPolynomialMachines

/-!
# The batch of query words of a source word

See Lemma 27.12. From a source word (a numeric CSP and its
numbered incidence code) the writer prints, for every chain length
`1, …, m·#ports + 1`, the numeric query word (`queriesN`). The constraint
rows of the incidence code are labelled by the labels of their
constraints (`labelRowsN`); the edge count is read as the number of
variable ports. The batch is computed in polynomial time
(`fp_queriesN`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.RadialPotts.Numeric
open SymPlGH.Statement SymPlGH.Problem.CSP SymPlGH.Complexity.Structured

/-- A source word: a numeric CSP and its numbered incidence code. -/
abbrev SourceWord := RawInstance × RawCode

/-- The bit code of source words. -/
abbrev sourceE : PBE SourceWord :=
  PlanarHom.Complexity.BitEncoding.ofLocal
    (SymPlGH.prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding)

/-- Label each constraint row by the label of its constraint; rows without
ports keep the label zero. -/
def labelRowsN (R : List NumericRow) (labs : List ℕ) : List NumericRow :=
  (List.range R.length).map fun k =>
    (if (R.getD k (0, [])).2.isEmpty then 0 else labs.getD k 0, (R.getD k (0, [])).2)

/-- The variable rows. -/
def srcL (a : SourceWord) : List NumericRow := a.2.left.map Row.toNumeric

/-- The constraint rows. -/
def srcR (a : SourceWord) : List NumericRow := a.2.right.map Row.toNumeric

/-- The constraint labels. -/
def srcLabs (a : SourceWord) : List ℕ := a.1.constraints.map (·.label)

/-- The number of variable ports. -/
def srcE (a : SourceWord) : ℕ := ((srcL a).map Prod.snd).flatten.length

/-- The number of samples. -/
def sampleCount (m : ℕ) (a : SourceWord) : ℕ := m * a.1.scopeEntryCount + 1

/-- **The batch of query words.** -/
def queriesN (B m : ℕ) (a : SourceWord) : List NumericCode :=
  (List.range (sampleCount m a)).map fun j =>
    numericQuery B (j + 1) (labelRowsN (srcR a) (srcLabs a)) (srcE a) (srcL a)

/-! ### Polynomial time -/

abbrev CyclesExtractBatch.NR := numericRowBitEncoding
open CyclesExtractBatch
abbrev CyclesExtractBatch.NC := numericCodeBitEncoding
private abbrev LRl := SymPlGH.listBitEncoding numericRowBitEncoding

/-- Reading a row from its local encoding is polynomial-time computable. -/
theorem fp_rowOfLocal : FP (PlanarHom.Complexity.BitEncoding.ofLocal NR) rowE (fun r : NumericRow => r) := by
  have label : FP (PlanarHom.Complexity.BitEncoding.ofLocal NR) bNat Prod.fst :=
    (FP.ofLocalProgram (projectFirst natBitEncoding (SymPlGH.listBitEncoding natBitEncoding))).transportOutput
      (fun _ => rfl)
  have ports : FP (PlanarHom.Complexity.BitEncoding.ofLocal NR) bNat.list Prod.snd :=
    ((FP.ofLocalProgram (projectSecond natBitEncoding (SymPlGH.listBitEncoding natBitEncoding))).comp
      (PlanarHom.SourceListRecode.fp_recode bNat)).congr (fun _ => rfl)
  exact (label.pair ports).congr fun r => rfl

/-- Reading the numeric code of a source word is polynomial-time computable. -/
theorem fp_numericOf : FP sourceE (PlanarHom.Complexity.BitEncoding.ofLocal NC)
    (fun a : SourceWord => a.2.toNumeric) :=
  FP.ofLocalProgram (SymPlGH.Bridge.Gaussian.rawCodeToNumericProgram.comp
    (projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding))

/-- Reading either side's rows of a source word is polynomial-time computable. -/
theorem fp_rowsLocal (side : Bool) : FP sourceE rowE.list
    (fun a : SourceWord => if side then (a.2.toNumeric).2.2 else (a.2.toNumeric).2.1) := by
  have hloc : FP sourceE (PlanarHom.Complexity.BitEncoding.ofLocal LRl)
      (fun a : SourceWord => if side then (a.2.toNumeric).2.2 else (a.2.toNumeric).2.1) := by
    cases side
    · exact (fp_numericOf.comp (FP.ofLocalProgram ((projectFirst LRl LRl).comp
        (projectSecond natBitEncoding (SymPlGH.prodBitEncoding LRl LRl))))).congr fun _ => rfl
    · exact (fp_numericOf.comp (FP.ofLocalProgram ((projectSecond LRl LRl).comp
        (projectSecond natBitEncoding (SymPlGH.prodBitEncoding LRl LRl))))).congr fun _ => rfl
  have h := (hloc.comp (PlanarHom.SourceListRecode.fp_recode
    (PlanarHom.Complexity.BitEncoding.ofLocal NR))).comp
    (ListMapMachines.fp_map _ rowE _ fp_rowOfLocal)
  exact h.congr fun a => List.map_id _

/-- Reading the left rows of a source word is polynomial-time computable. -/
theorem fp_srcL : FP sourceE rowE.list srcL :=
  (fp_rowsLocal false).congr fun _ => rfl

/-- Reading the right rows of a source word is polynomial-time computable. -/
theorem fp_srcR : FP sourceE rowE.list srcR :=
  (fp_rowsLocal true).congr fun _ => rfl

/-- Reading the row labels of a source word is polynomial-time computable. -/
theorem fp_srcLabs : FP sourceE bNat.list srcLabs := by
  let CE := RawConstraint.bitEncoding
  have hcons : FP sourceE (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.listBitEncoding CE))
      (fun a : SourceWord => a.1.constraints) :=
    FP.ofLocalProgram (RawInstance.constraintsFrameProgram.comp
      (projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding))
  have hlab : FP (PlanarHom.Complexity.BitEncoding.ofLocal CE) bNat (fun c : RawConstraint => c.label) :=
    (FP.ofLocalProgram RawConstraint.labelProgram).transportOutput (fun _ => rfl)
  exact ((hcons.comp (PlanarHom.SourceListRecode.fp_recode
    (PlanarHom.Complexity.BitEncoding.ofLocal CE))).comp
    (ListMapMachines.fp_map _ bNat _ hlab)).congr fun a => rfl

/-- Reading the edge count of a source word is polynomial-time computable in unary. -/
theorem fp_srcE : FP sourceE bUnary srcE := by
  have h := ((fp_srcL.comp (ListMapMachines.fp_map rowE bNat.list Prod.snd (fp_snd _ _))).comp
    (ListFlattenMachines.fp_flatten bNat)).comp (ListUnaryLengthMachine.fp_length bNat)
  exact h.congr fun a => rfl

/-- The sample count of a source word is polynomial-time computable in unary. -/
theorem fp_sampleCount (m : ℕ) : FP sourceE bUnary (sampleCount m) := by
  have hcount : FP sourceE bUnary (fun a : SourceWord => a.1.scopeEntryCount) :=
    ((FP.ofLocalProgram (SymPlGH.SheetSelector.zeroPinScopeCountProgram.comp
      (projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding))).comp
      PlanarHom.SourceUnaryRecode.fp_recode).congr fun a => by
        simp [SymPlGH.SheetSelector.zeroPinScopeCountProgram_run]
  have hm := ((fp_const sourceE bUnary m).pair hcount).comp UnaryPolynomialMachines.fp_mul
  exact (hm.comp UnaryArithmeticMachines.fp_succ).congr fun a => rfl

/-- Relabelling rows by a polynomial-time label list is polynomial-time computable. -/
theorem fp_labelRowsN {A : Type} {R : A → List NumericRow} {labs : A → List ℕ} {ea : PBE A}
    (hR : FP ea rowE.list R) (hlabs : FP ea bNat.list labs) :
    FP ea rowE.list (fun a => labelRowsN (R a) (labs a)) := by
  have hn : FP ea bUnary (fun a => (R a).length) := hR.comp (ListUnaryLengthMachine.fp_length rowE)
  have hrow : FP (ea.prod bUnary) rowE (fun p => (R p.1).getD p.2 (0, [])) := by
    have h := ((fp_fstOf.comp hR).pair (fp_toNat fp_sndOf)).comp
      (PlanarHom.ColoringEmitter.fp_getD rowE ((0 : ℕ), ([] : List ℕ)))
    exact h.congr fun p => by simp [List.getD_eq_getElem?_getD]
  have hports : FP (ea.prod bUnary) bNat.list (fun p => ((R p.1).getD p.2 (0, [])).2) :=
    hrow.comp fp_sndOf
  have hempty : FP (ea.prod bUnary) PlanarHom.Complexity.BitEncoding.bool
      (fun p => decide (((R p.1).getD p.2 (0, [])).2.length = 0)) :=
    fp_eq (hports.comp (ListCodecMachines.fp_length bNat)) (fp_natConst 0)
  have hlab : FP (ea.prod bUnary) bNat (fun p => (labs p.1).getD p.2 0) :=
    fp_natGetD (fp_fstOf.comp hlabs) (fp_toNat fp_sndOf)
  have hl : FP (ea.prod bUnary) bNat (fun p =>
      if ((R p.1).getD p.2 (0, [])).2.length = 0 then 0 else (labs p.1).getD p.2 0) :=
    FP.ite hempty (fp_natConst 0) hlab
  have h := fp_rangeMap hn _ (hl.pair hports)
  exact h.congr fun a => by
    unfold labelRowsN
    congr 1
    funext k
    simp

/-- **The batch writer is polynomial time.** -/
theorem fp_queriesN (B m : ℕ) : FP sourceE codeE.list (queriesN B m) := by
  have hrows := fp_labelRowsN fp_srcR fp_srcLabs
  have hq : FP (sourceE.prod bUnary) codeE (fun p =>
      numericQuery B (p.2 + 1) (labelRowsN (srcR p.1) (srcLabs p.1)) (srcE p.1) (srcL p.1)) :=
    fp_numericQuery B (fp_sndOf.comp UnaryArithmeticMachines.fp_succ) (fp_fstOf.comp hrows)
      (fp_fstOf.comp fp_srcE) (fp_fstOf.comp fp_srcL)
  exact (fp_rangeMap (fp_sampleCount m) _ hq).congr fun a => rfl

end SymPlGH.Hardness.Sorted.Cycles.Extract
