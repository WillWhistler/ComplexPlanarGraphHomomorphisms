module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars
public import SymPlGH.Paper.Section14RecordProgramBits
public import SymPlGH.Evaluation.Odd.Record.Even.EvenNodeSlots
public import SymPlGH.Paper.Section14RecordPlusEntryPrivValueListP

/-!
# The public tuple read back from the private tuple (Section 14.10; Lemma 14.23, Lemma 14.43)

The private tuple is the public tuple converted on the sites of the comparison (`fillTuple`): a kept position carries
the value of its public variable. The public tuple is **read back** from it (`readBack`): at a forced variable its
forced label, at the other variables the value at the private copy (`Record.privVarOf`). When every public variable is
kept or forced and the public tuple has the forced labels, the read-back of the converted tuple is the public tuple
(`readBack_fillTuple`). The read-back is a program on a record with a tuple (`readBackP`, `readBackP_run`), and so is a
program of a record with a tuple read at the record with the read-back tuple (`readBackAtP`, `readBackAtP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run enumProgram enumProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run optCaseE optCaseE_run)

variable {d : ℕ}

/-! ## The read-back -/

/-- **The public tuple read back from a private tuple** `ys`: at the variable `v` its forced label, else the value of
`ys` at the private copy `varOf v` (`dflt` past the end). -/
def readBack (dflt : Fin d) (varOf : ℕ → ℕ) (forced : List (Option (Fin d))) (ys : List (Fin d)) : List (Fin d) :=
  forced.mapIdx fun v o => o.getD (ys.getD (varOf v) dflt)

theorem length_readBack (dflt : Fin d) (varOf : ℕ → ℕ) (forced : List (Option (Fin d))) (ys : List (Fin d)) :
    (readBack dflt varOf forced ys).length = forced.length := by
  simp [readBack]

/-- **The read-back of the converted tuple is the public tuple**, when there is one forced entry per public variable,
every public variable is kept or forced, and the public tuple has the forced labels. -/
theorem readBack_fillTuple (d₀ dflt : Fin d) (src : List (Option ℕ)) (forced : List (Option (Fin d)))
    (y w : List (Fin d)) (hlen : forced.length = y.length)
    (hcov : ∀ v < y.length, some v ∈ src ∨ ∃ a, forced[v]? = some (some a)) (hF : ForcedOK forced y) :
    readBack d₀ (Record.privVarOf src) forced (fillTuple dflt src y w) = y := by
  apply List.ext_getElem
  · rw [length_readBack, hlen]
  · intro v h1 h2
    have hv : v < forced.length := by rw [length_readBack] at h1; exact h1
    simp only [readBack, List.getElem_mapIdx]
    cases hf : forced[v] with
    | some c =>
        have := hF v c (by rw [List.getElem?_eq_getElem hv, hf])
        rw [List.getElem?_eq_getElem h2] at this
        simp only [Option.getD_some]
        exact (Option.some.inj this).symm
    | none =>
        simp only [Option.getD_none]
        rcases hcov v h2 with hk | ⟨a, ha⟩
        · have := getElem?_fillTuple_privVarOf dflt src y w hk h2
          rw [List.getD_eq_getElem?_getD, this, List.getElem?_eq_getElem h2, Option.getD_some]
        · rw [List.getElem?_eq_getElem hv, hf] at ha
          cases ha

/-! ## The read-back as a program -/

/-- The encoding of a record with a tuple. -/
local notation "𝐑𝐘" => prodBitEncoding recordData (listBitEncoding (finBitEncoding d))

/-- The input of one entry of the read-back: the variable with its forced label, the record and the tuple. -/
local notation "𝐄𝐑𝐘" => prodBitEncoding (prodBitEncoding NB (optionBitEncoding (finBitEncoding d))) 𝐑𝐘

variable (vP : Program (ℕ × Record) ℕ (prodBitEncoding NB recordData) NB)
  (fP : Program Record (List (Option (Fin d))) recordData (listBitEncoding (optionBitEncoding (finBitEncoding d))))
  (dflt : Fin d)

/-- **One entry of the read-back**, as a program: the forced label, else the value at the private copy. -/
def readBackEntryP : Program ((ℕ × Option (Fin d)) × (Record × List (Fin d))) (Fin d) 𝐄𝐑𝐘 (finBitEncoding d) :=
  optCaseE ((projectSecond NB (optionBitEncoding (finBitEncoding d))).comp (projectFirst _ 𝐑𝐘))
    (projectFirst (finBitEncoding d) 𝐄𝐑𝐘)
    (getDP (vP.comp (((projectFirst NB (optionBitEncoding (finBitEncoding d))).comp (projectFirst _ 𝐑𝐘)).fanout
        ((projectFirst recordData (listBitEncoding (finBitEncoding d))).comp (projectSecond _ 𝐑𝐘))))
      ((projectSecond recordData (listBitEncoding (finBitEncoding d))).comp (projectSecond _ 𝐑𝐘)) dflt)

/-- **The read-back of the tuple of a record**, as a program on the record with the tuple. -/
def readBackP : Program (Record × List (Fin d)) (List (Fin d)) 𝐑𝐘 (listBitEncoding (finBitEncoding d)) :=
  mapWithProgram (enumProgram (fP.comp (projectFirst recordData (listBitEncoding (finBitEncoding d)))))
    (readBackEntryP vP dflt)

theorem readBackP_run {varOf : ℕ → ℕ} {forced : List (Option (Fin d))} (r : Record)
    (hv : ∀ v, vP.run (v, r) = varOf v) (hf : fP.run r = forced) (ys : List (Fin d)) :
    (readBackP vP fP dflt).run (r, ys) = readBack dflt varOf forced ys := by
  simp only [readBackP, mapWithProgram_run, enumProgram_run, Program.comp_run, projectFirst_run, hf, readBack]
  apply List.ext_getElem
  · simp
  · intro v h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx]
    simp only [readBackEntryP, optCaseE_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run,
      Program.fanout_run, hv]
    cases forced[v]'(by simpa using h2) <;> rfl


/-- **The record with the read-back tuple**, as a program on the record with a tuple. -/
def readBackB : Program (Record × List (Fin d)) (Record × List (Fin d)) 𝐑𝐘 𝐑𝐘 :=
  (projectFirst recordData (listBitEncoding (finBitEncoding d))).fanout (readBackP vP fP dflt)

theorem readBackB_run {varOf : ℕ → ℕ} {forced : List (Option (Fin d))} (r : Record)
    (hv : ∀ v, vP.run (v, r) = varOf v) (hf : fP.run r = forced) (ys : List (Fin d)) :
    (readBackB vP fP dflt).run (r, ys) = (r, readBack dflt varOf forced ys) := by
  simp only [readBackB, Program.fanout_run, projectFirst_run, readBackP_run vP fP dflt r hv hf ys]

/-- **An address with the record and the read-back tuple**, as a program on an address with a record and a tuple:
the address is kept. -/
def readBackCopyB : Program (ℕ × (Record × List (Fin d))) (ℕ × (Record × List (Fin d))) (prodBitEncoding NB 𝐑𝐘)
    (prodBitEncoding NB 𝐑𝐘) :=
  (projectFirst NB 𝐑𝐘).fanout ((readBackB vP fP dflt).comp (projectSecond NB 𝐑𝐘))

theorem readBackCopyB_run (h : ℕ) (z : Record × List (Fin d)) :
    (readBackCopyB vP fP dflt).run (h, z) = (h, (readBackB vP fP dflt).run z) := by
  simp only [readBackCopyB, Program.fanout_run, projectFirst_run, Program.comp_run, projectSecond_run]

variable {V : Type} {eV : BitEncoding V}

/-- **A program of a record with a tuple read at the read-back tuple.** -/
def readBackAtP (LvP : Program (Record × List (Fin d)) V 𝐑𝐘 eV) : Program (Record × List (Fin d)) V 𝐑𝐘 eV :=
  LvP.comp ((projectFirst recordData (listBitEncoding (finBitEncoding d))).fanout (readBackP vP fP dflt))

theorem readBackAtP_run (LvP : Program (Record × List (Fin d)) V 𝐑𝐘 eV) {varOf : ℕ → ℕ}
    {forced : List (Option (Fin d))} (r : Record) (hv : ∀ v, vP.run (v, r) = varOf v) (hf : fP.run r = forced)
    (ys : List (Fin d)) :
    (readBackAtP vP fP dflt LvP).run (r, ys) = LvP.run (r, readBack dflt varOf forced ys) := by
  simp only [readBackAtP, Program.comp_run, Program.fanout_run, projectFirst_run, readBackP_run vP fP dflt r hv hf ys]

/-! ## The list of the values at a changed input -/

section ValList

variable {V : Type} [Group V] [Fintype V] {Z : Type} {eZ : BitEncoding Z} {A : Type} {eA : BitEncoding A}
  (posProgram : Program Z (List A) eZ (listBitEncoding eA)) (pdP : Program Z ℕ eZ NB)
  (dvP : Program Z (List V) eZ (listBitEncoding (valB V)))
  (cvP : Program (ℕ × Z) V (prodBitEncoding NB eZ) (valB V)) (memP : Program Z (List V) eZ (listBitEncoding (valB V)))

/-- **The list of the values with its parts read at a changed input** `B` (the address of a copy kept by `Bc`) is the
list of the values at the changed input, when the decorated program has the same length at both. -/
theorem valListP_comp_run (B : Program Z Z eZ eZ) (Bc : Program (ℕ × Z) (ℕ × Z) (prodBitEncoding NB eZ)
    (prodBitEncoding NB eZ)) (z : Z) (hc : ∀ h, Bc.run (h, z) = (h, B.run z))
    (hpos : (posProgram.run z).length = (posProgram.run (B.run z)).length) :
    (valListP posProgram (pdP.comp B) (dvP.comp B) (cvP.comp Bc) (memP.comp B)).run z =
      (valListP posProgram pdP dvP cvP memP).run (B.run z) := by
  rw [valListP_run, valListP_run, hpos]
  simp only [Program.comp_run, hc]

/-- **The list of the values depends on the decorated program through its length only.** -/
theorem valListP_run_congr_pos (posP' : Program Z (List A) eZ (listBitEncoding eA)) (z : Z)
    (hpos : (posProgram.run z).length = (posP'.run z).length) :
    (valListP posProgram pdP dvP cvP memP).run z = (valListP posP' pdP dvP cvP memP).run z := by
  rw [valListP_run, valListP_run, hpos]

end ValList

end SymPlGH.Paper.Section14Record
