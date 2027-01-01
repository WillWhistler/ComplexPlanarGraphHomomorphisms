module

public import SymPlGH.Paper.Section14PlusWrapSplitProgram

/-! Computing the gap lists of the wraps, in binary coordinates. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run natProgram natProgram_run wordLens)
open SymPlGH.Record.Direct.CompileProg (andP andP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (ltP ltP_run leP leP_run appP appP_run
  addP addP_run subP subP_run getDP getDP_run)

variable {I : Type} {eI : BitEncoding I} (m n : Program I ℕ eI NB)
  (G : Program I (List ℕ) eI LNB)

def innerGapsP : Program I (List ℕ) eI LNB :=
  mapWithProgram (filterWithProgram G (leP (inProgram m) (entProgram NB)))
    (subP (entProgram NB) (inProgram m))

theorem innerGapsP_run (x : I) :
    (innerGapsP m G).run x = innerGaps (m.run x) (G.run x) := by
  simp only [innerGapsP, innerGaps, mapWithProgram_run, filterWithProgram_run,
    subP_run, leP_run, inProgram_run, entProgram_run]
  rfl

/-- Interior positions. Endpoints of each block are excluded. -/
def cutMiddleP : Program I (List ℕ) eI LNB :=
  filterWithProgram G (andP (ltP (inProgram m) (entProgram NB)) (ltP (entProgram NB) (inProgram n)))

theorem cutMiddleP_run (x : I) :
    (cutMiddleP m n G).run x = (G.run x).filter (fun c => decide (m.run x < c ∧ c < n.run x)) := by
  simp only [cutMiddleP, filterWithProgram_run, andP_run, ltP_run,
    entProgram_run, inProgram_run]
  rfl

/-- Compute the cuts of a wrap, including the reflected cuts from the dual. -/
def wrapCutsP : Program I (List ℕ) eI LNB :=
  let top := addP (addP m m) n
  appP (cutMiddleP (natProgram 0) m G)
    (mapWithProgram (cutMiddleP (addP m n) top G) (subP (inProgram top) (entProgram NB)))

theorem wrapCutsP_run (x : I) :
    (wrapCutsP m n G).run x = wrapCuts (m.run x) (n.run x) (G.run x) := by
  simp only [wrapCutsP, wrapCuts, appP_run, cutMiddleP_run, mapWithProgram_run,
    addP_run, subP_run, entProgram_run, inProgram_run, natProgram_run, two_mul]

/-- The doubled gap set used when placing a cup in a front. -/
def cupCutsP : Program I (List ℕ) eI LNB :=
  wrapCutsP m (natProgram 0) (appP G (mapWithProgram G (addP (inProgram m) (entProgram NB))))

theorem cupCutsP_run (x : I) :
    (cupCutsP m G).run x = wrapCuts (m.run x) 0 (G.run x ++ (G.run x).map (m.run x + ·)) := by
  simp only [cupCutsP, wrapCutsP_run, appP_run, mapWithProgram_run, addP_run, entProgram_run,
    inProgram_run, natProgram_run]

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)
  (ws : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
  (p : Program I ℕ eI NB)

/-- Width of the expanded word of a source node, including out-of-range nodes. -/
def cutWidthP : Program I ℕ eI NB :=
  getDP p ((projectSecond LNB LNB).comp ((projectSecond programBits (prodBitEncoding LNB LNB)).comp
    ((cutDBP Cat CP).comp (ws.fanout lens)))) 0

theorem cutWidthP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) (b : Bool) :
    (cutWidthP CP ws lens p).run x = (oflat Cat (ws.run x) (p.run x) b).length := by
  simp only [cutWidthP, getDP_run, Program.comp_run, Program.fanout_run,
    projectSecond_run, hl, cutDBP_run, cutDB_width Cat _ _ b]

/-- References for the blocks of a cup placed in a front. -/
def cupBlockRefsP (gaps : Program I (List ℕ) eI LNB) : Program I (List (ℕ × Bool)) eI cutRefsB :=
  refsCutP CP ws lens p (constant eI BB false) (cupCutsP (cutWidthP CP ws lens p) gaps)

theorem cupBlockRefsP_run (gaps : Program I (List ℕ) eI LNB)
    (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    let m := (Cat.flatW ((ws.run x).word (p.run x))).length
    (cupBlockRefsP CP ws lens p gaps).run x =
      refsCut Cat (ws.run x) (p.run x + 1) (p.run x) false
        (wrapCuts m 0 (gaps.run x ++ (gaps.run x).map (m + ·))) := by
  rw [cupBlockRefsP, refsCutP_run CP ws lens _ _ _ x hl, constant_run, cupCutsP_run,
    cutWidthP_run CP ws lens p x hl false]
  rfl

theorem cupBlockRefsP_spell (gaps : Program I (List ℕ) eI LNB)
    (x : I) (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    ((cupBlockRefsP CP ws lens p gaps).run x).map (fun u => oflat Cat (ws.run x) u.1 u.2) =
      cupBlocks Cat (ws.run x) (p.run x) (gaps.run x) := by
  rw [cupBlockRefsP_run CP ws lens p gaps x hl]
  rfl

end SymPlGH.Paper.Section14Composite
