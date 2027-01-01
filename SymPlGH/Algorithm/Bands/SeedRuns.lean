module

public import SymPlGH.Algorithm.Bands.SeedValues
public import SymPlGH.Algorithm.Bands.FnValues

/-!
# Operation 2 with the resets at the least points, by run steps

Section 14 (operation 2 of the reduction, with a complete turn repeated `k` times reconstructed at
once). The isolations of operation 2 with seeds write the seeds of their own coordinates (`seedWriter`, the writer of
`seedWord`); the moves and the batches of whole turns are those of operation 2. So the records of the reduction by run
steps, appended with the seed writer, give the word of the single steps (`seedFold_runRecordsF`, by `crruns_expandG`),
which solves the seeded equations (`seedRuns_spec`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## The seed writer -/

section Writer

variable {B V : Type}

/-- **The isolation writer of the seeds** (`seedWord`), for codes acting as functions. -/
def seedWriter (σ : ℕ → V) : ℕ → ℕ → Bool → Function.End V → List V :=
  fun P w ρ c => seedWord σ (fun v => c • v) P w ρ

/-- The seed writer produces a word of length `w`. -/
theorem length_seedWriter (σ : ℕ → V) (P w : ℕ) (ρ : Bool) (c : Function.End V) :
    (seedWriter σ P w ρ c).length = w :=
  length_seedWord σ _ P w ρ

/-- The values appended by a record of the reduction are those of its coded record with the seed writer. -/
theorem seedPart_eq (σ : ℕ → V) (act : ℕ → V → V) (u : List V) (r : Record) :
    seedPart σ act u r = valPartG (seedWriter σ) u (toCRec (fun f => endOf (act f)) r) := by
  cases r <;> rfl

/-- **The seeded word from the run steps**: the records of the reduction by run steps, read through the functions of
their addresses and appended with the seed writer, give the word of the records of the reduction by single steps. -/
theorem seedFold_runRecordsF {S : System B} (hS : S.WF) (ι : B → V → V) (σ : ℕ → V) :
    ((runRecordsF S).1.map (CRecord.map fun f => endOf (fnEval ι (runRecordsF S).2 f))).foldl
        (cexpandG (seedWriter σ)) [] = seedFold σ (fnEval ι (reduce S).2) (reduce S).1 := by
  obtain ⟨⟨rs, fpR⟩, hred⟩ := rreduceF_complete (B := B) hS.initSys (fnAll_initSys S)
  have hrr : runRecordsF S = (rs, fpR) := by unfold runRecordsF; rw [hred]; rfl
  obtain ⟨-, -, hCRR⟩ := rreduceF_sound ι _ _ _ rs fpR hS.initSys (fnAll_initSys S) hred
  obtain ⟨crs, hc⟩ := exists_cruns (hS.initSys.fnView (ι := ι) (fp := initFp S))
  rw [hrr]
  simp only
  rw [crruns_expandG (seedWriter σ) (length_seedWriter σ) hCRR hS.initSys.fnView hc,
    hc.unique (runs_fnView ι (runs_reduce hS) hS.initSys (fnAll_initSys S))]
  unfold seedFold
  rw [List.foldl_map]
  congr 1
  funext u r
  rw [cexpandG, seedPart_eq]

/-- **Operation 2 with seeds by run steps** (Lemma 14.34): the records of the reduction by run steps, appended with the
seed writer, solve the equations of the transitions with the seeds `σ` at the least points of the orbits. -/
theorem seedRuns_spec {S : System B} (hS : S.WF) (ι : B → V → V) (σ : ℕ → V) :
    ValsOK S.perm S.size (seedT S.perm (S.transOf ι) σ)
      (((runRecordsF S).1.map (CRecord.map fun f => endOf (fnEval ι (runRecordsF S).2 f))).foldl
        (cexpandG (seedWriter σ)) []) := by
  rw [seedFold_runRecordsF hS ι σ]
  exact seedFold_reduce hS ι σ

end Writer

end SymPlGH.Algorithm.Bands
