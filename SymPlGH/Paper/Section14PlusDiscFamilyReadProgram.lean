module

public import SymPlGH.Paper.Section14PlusDiscFamilyCrossProg
public import SymPlGH.Paper.Section14PlusDiscFamilyReadTrail
public import SymPlGH.Paper.Section14PlusDiscFamilyReadRefs

/-! The readout of a detached tree with all its absorbed crossings (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  wordLens flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run dropP dropP_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  isNatProgram isNatProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}


theorem sCrossWraps_append (ws : WordProgram) (s : Bool) (u v : List (ℕ × Bool)) (D : SDisc P) :
    sCrossWraps Cat ws s (u ++ v) D =
      sCrossWraps Cat ws s u (sCrossWraps Cat ws s v D) := by
  simp only [sCrossWraps, List.foldr_append]

variable (Cat) in
/-- Splitting a readout and then wrapping one concatenated list of references. -/
theorem sDetRead_trail (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ),
    sDetRead Cat ws leg i s k d p j G =
      (readTrail ws d p).bind fun y =>
        (sDetRead Cat ws leg i s k 0 y.1 j []).map fun Δ => sCrossWraps Cat ws s (readRefs Cat ws y.2 G) Δ
  | 0, p, j, G => by
    simp [sDetRead, readTrail, readRefs, sCrossWraps, Function.comp_def]
  | d + 1, p, j, G => by
    rw [sDetRead, readTrail]
    cases h : readoutSplit ws p with
    | none => rfl
    | some xz =>
      simp only [Option.bind_some, sDetRead_trail ws leg i s k d xz.2 j]
      cases ht : readTrail ws d xz.2 with
      | none => rfl
      | some y => simp only [Option.bind_some, Option.map_some, Option.map_map,
          Function.comp_def, readRefs, sCrossWraps_append]


variable (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits)
    (lens : Program I (List ℕ) eI LNB) (s : Program I Bool eI BB)
    (d p : Program I ℕ eI NB) (G : Program I (List ℕ) eI LNB)
    (base : Program (ℕ × I) (Option (TD P)) (prodBitEncoding NB eI) (optionBitEncoding (TDB P)))

/-- Run the depth-zero printer at the terminal index, then emit all the wraps in order. -/
def sDetReadTP : Program I (Option (TD P)) eI (optionBitEncoding (TDB P)) :=
  let trail := entProgram (eI := eI) (prodBitEncoding NB trailBits)
  let terminal := (projectFirst NB trailBits).comp trail
  let xs := (projectSecond NB trailBits).comp trail
  let refs := readRefsP CP (inProgram ws) (inProgram lens) xs (inProgram G)
  let seed := base.comp (terminal.fanout (projectSecond (prodBitEncoding NB trailBits) eI))
  obindProgram (readTrailP ws d p) (0, []) (obindProgram seed ([], 0)
    ((optionSome (TDB P)).comp (sCrossWrapsTP CP (inProgram (inProgram ws))
      (inProgram (inProgram lens)) (inProgram (inProgram s)) (inProgram refs) (entProgram (TDB P)))))


theorem sDetReadTP_run (x : I) (hb : Backward (ws.run x))
    (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x)))
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i k j : ℕ)
    (hbase : ∀ n, base.run (n, x) =
      (sDetRead Cat (ws.run x) leg i (s.run x) k 0 n j []).map (tdOf Cat (ws.run x))) :
    (sDetReadTP CP ws lens s d p G base).run x =
      (sDetRead Cat (ws.run x) leg i (s.run x) k (d.run x) (p.run x) j (G.run x)).map
        (tdOf Cat (ws.run x)) := by
  rw [sDetRead_trail]
  unfold sDetReadTP
  rw [obindProgram_run, readTrailP_run ws d p x hb]
  cases ht : readTrail (ws.run x) (d.run x) (p.run x) with
  | none => rfl
  | some y =>
    simp only [Option.bind_some, obindProgram_run, Program.comp_run, Program.fanout_run,
      projectFirst_run, projectSecond_run, entProgram_run, hbase]
    cases he : sDetRead Cat (ws.run x) leg i (s.run x) k 0 y.1 j [] with
    | none => rfl
    | some Δ =>
      simp only [Option.map_some, Option.bind_some, optionSome_run, Option.some.injEq]
      rw [sCrossWrapsTP_run _ _ _ _ _ _ _ (by simpa only [inProgram_run] using hl) Δ (by rfl),
        inProgram_run, inProgram_run, inProgram_run, inProgram_run, inProgram_run, readRefsP_run]
      · simp only [Program.comp_run, projectSecond_run, entProgram_run, inProgram_run]
      · simpa only [inProgram_run] using hl


end SymPlGH.Paper.Section14Record
