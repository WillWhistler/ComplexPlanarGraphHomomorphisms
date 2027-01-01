module

public import SymPlGH.Paper.Section14PlusDiscFamilyDetEq
public import SymPlGH.Paper.Section14PlusDiscFamilyDetTop

/-! Token programs for the equality and the two ends of a detached tree (Lemma 14.36). -/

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
    (ws : Program I WordProgram eI programBits) (s : Program I Bool eI BB)

variable (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (r : Program I Record eI recordData) (i j : Program I ℕ eI NB)

def detAtSideP {A : Type} (b : BitEncoding A) (f : Bool → A) : Program I A eI b :=
  ifProgram s (constant eI b (f true)) (constant eI b (f false))

@[simp] theorem detAtSideP_run {A : Type} (b : BitEncoding A) (f : Bool → A) (x : I) :
    (detAtSideP s b f).run x = f (s.run x) := by
  cases hs : s.run x <;> simp [detAtSideP, ifProgram_run, hs, constant_run]

variable (f : Bool → Option (Fin P.R.signature.coupons)) (u v : Bool → Word)

def detOccP : Program I (Option (CExpr P.R.signature)) eI (optionBitEncoding compressBits) :=
  occAtP CP legP legOf hleg ws r i j
    (detAtSideP s (optionBitEncoding NB) fun b => (f b).map Fin.val)
    (fun x => f (s.run x)) (by intro x; simp) (detAtSideP s WB u) (detAtSideP s WB v)

theorem detOccP_run (x : I) :
    (detOccP CP ws s legP legOf hleg r i j f u v).run x =
      Cat.occAt (ws.run x) (legOf (r.run x)) (i.run x) (j.run x) (f (s.run x))
        (u (s.run x)) (v (s.run x)) := by
  simp [detOccP]

def detDupP : Program I (Option (CExpr P.R.signature)) eI (optionBitEncoding compressBits) :=
  detOccP CP ws s legP legOf hleg r i j Cat.eqDup (fun b => [Cat.colourLetter b false])
    (fun b => [Cat.colourLetter b false, Cat.colourLetter b false])

theorem detDupP_run (x : I) :
    (detDupP CP ws s legP legOf hleg r i j).run x =
      Cat.occAt (ws.run x) (legOf (r.run x)) (i.run x) (j.run x) (Cat.eqDup (s.run x))
        [Cat.colourLetter (s.run x) false] [Cat.colourLetter (s.run x) false, Cat.colourLetter (s.run x) false] := by
  rw [detDupP, detOccP_run]

def detOneP : Program I (Option (CExpr P.R.signature)) eI (optionBitEncoding compressBits) :=
  detOccP CP ws s legP legOf hleg r i (natProgram 1) Cat.eqOne (fun _ => []) (fun b => [Cat.colourLetter b false])

theorem detOneP_run (x : I) :
    (detOneP CP ws s legP legOf hleg r i).run x =
      Cat.occAt (ws.run x) (legOf (r.run x)) (i.run x) 1 (Cat.eqOne (s.run x))
        [] [Cat.colourLetter (s.run x) false] := by
  rw [detOneP, detOccP_run, natProgram_run]

def detTwoP : Program I (Option (CExpr P.R.signature)) eI (optionBitEncoding compressBits) :=
  detOccP CP ws s legP legOf hleg r i j Cat.eqTwo
    (fun b => [Cat.colourLetter b true, Cat.colourLetter b false]) (fun _ => [])

theorem detTwoP_run (x : I) :
    (detTwoP CP ws s legP legOf hleg r i j).run x =
      Cat.occAt (ws.run x) (legOf (r.run x)) (i.run x) (j.run x) (Cat.eqTwo (s.run x))
        [Cat.colourLetter (s.run x) true, Cat.colourLetter (s.run x) false] [] := by
  rw [detTwoP, detOccP_run]


end SymPlGH.Paper.Section14Record
