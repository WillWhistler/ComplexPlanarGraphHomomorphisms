module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessCapStep
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessPrograms
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedInputs
public import SymPlGH.Evaluation.Odd.Overlap.Programs.RecordMember

/-!
# The support witness of a resolution step

See Section 15.

`Resolved.hypWitness_of`: the support witness of the records (`Resolved.HypWitness`) from the kernel
identity of the cap rule (`Tests.KernelIdentityStatement`) and the commutation of the tests with the
compression (`Tests.CommutationStatement`). The witness is the cap-rule program
(`Summation.capWitness`) over the start frame of the live ket blocks and the steps of
`Resolved.exists_witnessPrograms`; one Mal'tsev operation preserving the supports of all pin
evaluations (`ClosedRecordFamily.exists_commonMalTsev` on `Resolved.recordFamily`) serves every step;
every bra-block step and every cap step is a positive cap step (`Tests.bra_step`, `Tests.capStep`); the
last support is the support of the record (`Tests.wSupp_cap` at the end of the word).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open Tests Twist CapBlocks
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.States
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- **The last support is the support of the record.** -/
theorem wSupp_last (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (hC : CommutationStatement)
    (homog : Doubling.Homogeneous (compSp K spinors)) :
    wSupp K spinors c0 x (x.val.2.2.length + x.val.1.length) = fun z => record K spinors c0 x z ≠ 0 := by
  funext z
  apply propext
  rw [wSupp_cap K spinors c0 x hC homog le_rfl z, record_eq_compY]
  have e := normSq_full_ne_zero_iff (compSp K spinors) (fun w => K.hconjE w) (compY K spinors c0 x z)
  rwa [compY_length] at e

/-- **The support witness of a resolution step** from the kernel identity and the commutation of the
tests with the compression. -/
theorem hypWitness_of (hK : KernelIdentityStatement) (hC : CommutationStatement) : HypWitness := by
  intro L S conj C m r K hres hpin hq spinors hsp _hfull hcond c0 hnext
  obtain ⟨start, stepList, same, keep, hstart, hsteps, hsame, hkeep⟩ :=
    exists_witnessPrograms K hres hpin spinors hsp hcond c0 hnext
  obtain ⟨op, hmal, hpres, -⟩ := ClosedRecordFamily.exists_commonMalTsev
    (K.E.toMatrixValuePresentation (labelCount m)) (recordFamily hq) (recordFamily_finite hq _)
  have hop : PinPreserving K op := fun n f hf => hpres n f hf
  have homog := compSp_homogeneous K spinors hres hpin hsp
  let rr := Fintype.card (BIdx K.S'.spin) + Fintype.card (Fin (bmax spinors) → Fin (labelCount m)) + 1
  have hpos : 0 < rr := by omega
  let ebits := prodBitEncoding (overlapInstanceBits (spinors.map K.ι)) natBitEncoding
  refine ⟨capWitness ebits same keep rr hpos ⟨0, labelCount_pos m⟩ op (overlapInstanceBits (spinors.map K.ι))
    start stepList, fun x => ?_⟩
  have hlen : (stepList.run x).length = x.val.2.2.length + x.val.1.length := by simp [hsteps x]
  refine capWitness_isSupportWitness_of_positive (overlapInstanceBits (spinors.map K.ι)) ebits same keep rr hpos
    ⟨0, labelCount_pos m⟩ op K.E start stepList x (record K spinors c0 x) (wSupp K spinors c0 x)
    (Pass K spinors c0 x) (fun j => rfl) (fun i hi => ?_) (hstart x) (by rw [hlen]; exact wSupp_last K spinors c0 x hC homog)
  have hi' : i < x.val.2.2.length + x.val.1.length := hlen ▸ hi
  have e : (stepList.run x)[i] = (x, i) := by simp [hsteps x]
  rw [e]
  by_cases hb : i < x.val.2.2.length
  · exact bra_step K spinors c0 x ebits same keep rr (by omega) hres hpin hq hsp hmal hop (x, i) hb
      (fun a b => hsame x i a b hi') (fun a => hkeep x i a hi')
  · obtain ⟨j, rfl⟩ : ∃ j, i = x.val.2.2.length + j := ⟨i - x.val.2.2.length, by omega⟩
    exact capStep K spinors c0 x ebits same keep rr (by omega) hK hC hres hpin hq hsp hmal hop (x, _) (by omega)
      (fun a b => hsame x _ a b hi') (fun a => hkeep x _ a hi')

end Resolved

/-- **(Theorem 15.22) as programs** from Step 1, the terminal case, the kernel identity of the cap rule and the
commutation of the tests with the compression. -/
theorem overlapProgramsExist_of_kernel (h1 : Step1Reduction) (ht : TerminalCase)
    (hK : Tests.KernelIdentityStatement) (hC : Tests.CommutationStatement) : OverlapProgramsExist :=
  overlapProgramsExist_of_witness h1 ht Resolved.hypMember (Resolved.hypWitness_of hK hC)

end SymPlGH.Evaluation.Odd.Overlap
