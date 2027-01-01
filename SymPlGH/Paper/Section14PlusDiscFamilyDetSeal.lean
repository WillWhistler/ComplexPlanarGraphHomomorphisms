module

public import SymPlGH.Paper.Section14PlusDiscFamilyDetOcc

/-! Token programs for a detached disc given its subtree (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB TB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run appP appP_run
  addP addP_run)

open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run entProgram entProgram_run inProgram inProgram_run)

variable {P : PlusData} {Cat : PlusCatalogue P}
    (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (m : Program I Letter eI PB)

variable (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (r : Program I Record eI recordData) (i : Program I ℕ eI NB)

/-- Check one option, keeping its value in the original input type. -/
def detBindP {A B : Type} {a : BitEncoding A} {b : BitEncoding B}
    (p : Program I (Option A) eI (optionBitEncoding a))
    (q : Program I (Option B) eI (optionBitEncoding b)) : Program I (Option B) eI (optionBitEncoding b) :=
  ifProgram ((optionIsSome a).comp p) q (constant eI _ none)

abbrev detEvalB (P : PlusData) := optionBitEncoding (prodBitEncoding (TDB P) NB)

variable (tree : Program I (Option (TD P × ℕ)) eI (detEvalB P))

/-- Close the two ends around a computed subtree. -/
def sDetachedTP : Program I (Option (TD P)) eI (optionBitEncoding (TDB P)) :=
  let side := CP.side.comp m
  let inc := inclOccP CP legP legOf hleg ws r i 0 m
  let first := detOneP CP ws side legP legOf hleg r i
  let y := (optionGetD (prodBitEncoding (TDB P) NB) (([], 0), 0)).comp tree
  let last := detTwoP CP ws side legP legOf hleg r i ((projectSecond (TDB P) NB).comp y)
  let e := optionGetD (compressBits (S := P.R.signature)) (.identity (0, false))
  let top := sDetTopTP CP ws side m (e.comp inc) (e.comp first) (e.comp last) ((projectFirst _ NB).comp y)
  detBindP inc (detBindP first (detBindP tree
    (detBindP last ((optionSome (TDB P)).comp top))))

theorem sDetachedTP_run (x : I) (t : RTree) (G : List ℕ)
    (ht : tree.run x = (sDetTree Cat (ws.run x) (legOf (r.run x)) (i.run x)
      (Cat.side (m.run x)) t 2 G).map fun v => (tdOf Cat (ws.run x) v.1, v.2)) :
    (sDetachedTP CP ws m legP legOf hleg r i tree).run x =
      (sDetachedDisc Cat (ws.run x) (legOf (r.run x)) (i.run x) (m.run x) t G).map (tdOf Cat (ws.run x)) := by
  simp only [sDetachedTP, detBindP, ifProgram_run, Program.comp_run, optionIsSome_run, inclOccP_run,
    detOneP_run, ht, optionGetD_run, projectSecond_run, detTwoP_run, CP.side_run, constant_run, sDetachedDisc,
    colourPair]
  generalize hp : Cat.occAt _ _ _ 0 _ _ _ = p
  generalize hq : Cat.occAt _ _ _ 1 _ _ _ = q
  generalize hd : sDetTree _ _ _ _ _ _ _ _ = d
  cases p with
  | none => simp
  | some incl =>
    cases q with
    | none => simp
    | some one =>
      cases d with
      | none => simp
      | some a =>
        simp only [Option.isSome_some, ite_true, Option.bind_some, Option.getD_some, Option.map_some]
        obtain hu | ⟨two, hu⟩ := Option.eq_none_or_eq_some (Cat.occAt (ws.run x) (legOf (r.run x)) (i.run x) a.2 (Cat.eqTwo (Cat.side (m.run x)))
          [Cat.colourLetter (Cat.side (m.run x)) true, Cat.colourLetter (Cat.side (m.run x)) false] [])
        · simp [hu]
        · simp only [hu, Option.isSome_some, ite_true, Option.map_some, optionSome_run]
          rw [sDetTopTP_run _ _ _ _ _ _ _ _ x a.1]
          · simp only [Program.comp_run, optionGetD_run, CP.side_run, inclOccP_run, colourPair,
              detOneP_run, detTwoP_run, hp, hq, ht, hd, hu, Option.getD_some, Option.map_some, projectSecond_run]
          · simp only [Program.comp_run, optionGetD_run, ht, hd, Option.map_some, Option.getD_some, projectFirst_run]


end SymPlGH.Paper.Section14Record
