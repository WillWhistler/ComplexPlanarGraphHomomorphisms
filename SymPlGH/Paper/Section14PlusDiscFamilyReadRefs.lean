module

public import SymPlGH.Paper.Section14PlusWrapGaps
public import SymPlGH.Paper.Section14PlusDiscFamilyTrailDef

/-! Reading the cut blocks of a trail of splits by the widths of its successive prefixes. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (RB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run flatMapWithProgram
  flatMapWithProgram_run enumProgram enumProgram_run entProgram entProgram_run inProgram
  inProgram_run takeP takeP_run wordLens)

variable {P : PlusData}

/-- The references of the wraps in order along the trail. -/
def readRefs (Cat : PlusCatalogue P) (ws : WordProgram) : List (ℕ × ℕ) → List ℕ → List (ℕ × Bool)
  | [], _ => []
  | xz :: tail, G =>
    refsCut Cat ws (xz.1 + 1) xz.1 true
      (wrapCuts (oflat Cat ws xz.1 true).length (oflat Cat ws xz.2 true).length G) ++
    readRefs Cat ws tail (innerGaps (oflat Cat ws xz.1 true).length G)

theorem innerGaps_zero (G : List ℕ) : innerGaps 0 G = G := by
  simp [innerGaps]

/-- Reindexing a list of gaps twice is the same as crossing both widths at once. -/
theorem innerGaps_add (a b : ℕ) (G : List ℕ) :
    innerGaps (a+b) G = innerGaps b (innerGaps a G) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    by_cases h : a ≤ g
    · by_cases h' : a+b ≤ g
      · have hb : b ≤ g - a := by omega
        simpa [innerGaps, h, h', hb, Nat.sub_sub] using ih
      · have hb : ¬ b ≤ g - a := by omega
        simpa [innerGaps, h, h', hb] using ih
    · have h' : ¬ a+b ≤ g := by omega
      simpa [innerGaps, h, h'] using ih

theorem readRefs_eq_mapIdx (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (trail : List (ℕ × ℕ)) (G : List ℕ), readRefs Cat ws trail G =
    (trail.mapIdx fun j xz =>
      refsCut Cat ws (xz.1 + 1) xz.1 true
        (wrapCuts (oflat Cat ws xz.1 true).length (oflat Cat ws xz.2 true).length
          (innerGaps (((trail.take j).map fun y => (oflat Cat ws y.1 true).length).sum) G))).flatten
  | [], _ => rfl
  | xz :: tail, G => by
    rw [readRefs, List.mapIdx_cons, List.flatten_cons, readRefs_eq_mapIdx Cat ws tail]
    simp only [List.take_zero, List.map_nil, List.sum_nil, innerGaps_zero, List.take_succ_cons,
      List.map_cons, List.sum_cons, innerGaps_add]

variable {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (prefixTrail : Program I (List (ℕ × ℕ)) eI trailBits)

/-- The total width of all left children before the next split. -/
def readShiftP : Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram prefixTrail (cutWidthP CP (inProgram ws) (inProgram lens)
    ((projectFirst NB NB).comp (entProgram _))))

theorem readShiftP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (readShiftP CP ws lens prefixTrail).run x =
      ((prefixTrail.run x).map fun xz => (oflat Cat (ws.run x) xz.1 true).length).sum := by
  rw [readShiftP, Program.comp_run, naturalListSum_run, mapWithProgram_run]
  apply congrArg List.sum
  apply List.map_congr_left
  intro xz _
  rw [cutWidthP_run _ _ _ _ _ (by simpa only [inProgram_run] using hl) true]
  rfl

variable (trail : Program I (List (ℕ × ℕ)) eI trailBits) (G : Program I (List ℕ) eI LNB)

/-- Compute each cut relative to the prefix preceding its split, retaining the
two original child indices for the outer and inner widths. -/
def readRefsP : Program I (List (ℕ × Bool)) eI RB :=
  let q := entProgram (eI := eI) (prodBitEncoding NB (prodBitEncoding NB NB))
  let j := (projectFirst NB _).comp q
  let xz := (projectSecond NB _).comp q
  let i := (projectFirst NB NB).comp xz
  let z := (projectSecond NB NB).comp xz
  let m := cutWidthP CP (inProgram ws) (inProgram lens) i
  let n := cutWidthP CP (inProgram ws) (inProgram lens) z
  let off := readShiftP CP (inProgram ws) (inProgram lens) (takeP j (inProgram trail))
  let cuts := wrapCutsP m n (innerGapsP off (inProgram G))
  flatMapWithProgram (enumProgram trail)
    (refsCutP CP (inProgram ws) (inProgram lens) i (constant _ BB true) cuts)

theorem readRefsP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (readRefsP CP ws lens trail G).run x = readRefs Cat (ws.run x) (trail.run x) (G.run x) := by
  rw [readRefsP, flatMapWithProgram_run, enumProgram_run, readRefs_eq_mapIdx]
  simp only [List.flatMap_def, List.mapIdx_eq_zipIdx_map, List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]
  rw [refsCutP_run _ _ _ _ _ _ _ (by simpa only [inProgram_run] using hl), wrapCutsP_run,
      cutWidthP_run _ _ _ _ _ (by simpa only [inProgram_run] using hl) true,
      cutWidthP_run _ _ _ _ _ (by simpa only [inProgram_run] using hl) true, innerGapsP_run,
      readShiftP_run _ _ _ _ _ (by simpa only [inProgram_run] using hl)]
  simp only [takeP_run, inProgram_run, constant_run, Program.comp_run, entProgram_run,
    projectFirst_run, projectSecond_run]


end SymPlGH.Paper.Section14Record
