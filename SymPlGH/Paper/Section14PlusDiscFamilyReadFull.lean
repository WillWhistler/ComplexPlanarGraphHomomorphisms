module

public import SymPlGH.Paper.Section14PlusDiscFamilyReadZero
public import SymPlGH.Paper.Section14PlusDiscFamilyReadProgram

/-! Token programs for the full detached readout (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB TB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run appP appP_run
  addP addP_run)

open SymPlGH.Record.Direct.CoreProg (wordLens entProgram entProgram_run inProgram inProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}
    (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (s : Program I Bool eI BB)

variable (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (r : Program I Record eI recordData) (i j k p : Program I ℕ eI NB)

/-- Look up the listed readout, including the actual legs at the local tensor. -/
def detReadOccP : Program I (Option (CExpr P.R.signature)) eI (optionBitEncoding compressBits) :=
  occSelAtP CP legP legOf hleg ws r i j (CP.readout.comp (s.fanout k))
    (fun x => Cat.readout (s.run x) (k.run x)) (by intro x; simp [CP.readout_run])
    (singleProgram (sColourLetterP (Cat := Cat) s false)) (detWireP CP s k)

theorem detReadOccP_run (x : I) :
    (detReadOccP CP ws s legP legOf hleg r i j k).run x =
      Cat.occSelAt (ws.run x) (legOf (r.run x)) (i.run x) (j.run x) (Cat.readout (s.run x) (k.run x))
        [Cat.colourLetter (s.run x) false] (Cat.wl (Cat.readoutWire (s.run x) (k.run x))) := by
  change Cat.occSelAt (ws.run x) (legOf (r.run x)) (i.run x) (j.run x) (Cat.readout (s.run x) (k.run x)) ((singleProgram (sColourLetterP (Cat := Cat) s false)).run x)
    ((detWireP CP s k).run x) = _
  simp

def detReadZeroP : Program I (Option (TD P)) eI (optionBitEncoding (TDB P)) :=
  obindProgram (detReadOccP CP ws s legP legOf hleg r i j k) (.identity (0,false))
    ((optionSome (TDB P)).comp (sReadDisc0TP CP (inProgram ws) (inProgram s) (inProgram k)
      (inProgram p) (entProgram compressBits)))

theorem detReadZeroP_run (x : I) :
    (detReadZeroP CP ws s legP legOf hleg r i j k p).run x =
      (sDetRead Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (k.run x) 0 (p.run x) (j.run x) []).map
        (tdOf Cat (ws.run x)) := by
  simp only [detReadZeroP, obindProgram_run, detReadOccP_run, Program.comp_run, optionSome_run,
    sReadDisc0TP_run, inProgram_run, entProgram_run, sDetRead, Option.map_map, Function.comp_def]
  cases Cat.occSelAt (ws.run x) (legOf (r.run x)) (i.run x) (j.run x) (Cat.readout (s.run x) (k.run x))
    [Cat.colourLetter (s.run x) false] (Cat.wl (Cat.readoutWire (s.run x) (k.run x))) <;> rfl

variable (lens : Program I (List ℕ) eI LNB) (d : Program I ℕ eI NB) (G : Program I (List ℕ) eI LNB)

/-- The readout at any depth, with its legs, the cap and the wraps for the absorbed crossings. -/
def detReadFullP : Program I (Option (TD P)) eI (optionBitEncoding (TDB P)) :=
  sDetReadTP CP ws lens s d p G (detReadZeroP CP (inProgram ws) (inProgram s)
    legP legOf hleg (inProgram r) (inProgram i) (inProgram j) (inProgram k) (entProgram NB))

theorem detReadFullP_run (x : I) (hb : Backward (ws.run x))
    (hl : lens.run x = wordLens (Cat.plusProgram (ws.run x))) :
    (detReadFullP CP ws s legP legOf hleg r i j k p lens d G).run x =
      (sDetRead Cat (ws.run x) (legOf (r.run x)) (i.run x) (s.run x) (k.run x)
        (d.run x) (p.run x) (j.run x) (G.run x)).map (tdOf Cat (ws.run x)) := by
  exact sDetReadTP_run CP ws lens s d p G _ x hb hl _ _ _ _
    (fun n => detReadZeroP_run CP (inProgram ws) (inProgram s) legP legOf hleg
      (inProgram r) (inProgram i) (inProgram j) (inProgram k) (entProgram NB) (n,x))


end SymPlGH.Paper.Section14Record
