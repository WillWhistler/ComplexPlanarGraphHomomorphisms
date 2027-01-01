module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffArP
public import SymPlGH.Paper.Section14PlusDiscFamilyOffWeight
public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapAsm
public import SymPlGH.Paper.Section14PlusDiscFamilyScansProgram
public import SymPlGH.Paper.Section14PlusHidReindex
public import SymPlGH.Paper.Section14PlusDiscFamilyOffLocalP

/-! # The expansion arity of a symbolic atom

A stored expression supplies its own arity. An omitted pairing is the cap
of half the source, and an omitted bend is the cup of half the target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run entProgram entProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run optCaseE optCaseE_run)

variable {P : PlusData}

def coAtomAr (lens : List ℕ) : Option (SPiece P) → ℕ
  | none => 0
  | some sp =>
    match sp.expr with
    | some e => ecAr (coLW lens) e
    | none => if sp.kind = .pairing then coCapAr (wlenL lens sp.src / 2) else coCupAr (wlenL lens sp.tgt / 2)

variable {I : Type} {eI : BitEncoding I} (lensP : Program I (List ℕ) eI LNB)

def coPieceArP (sp : Program I (SPiece P) eI (spieceBits P)) : Program I ℕ eI NB :=
  let f := pieceFieldsP sp
  let e := (projectFirst (optionBitEncoding compressBits) _).comp ((projectSecond NB _).comp f)
  let pair := isNatProgram ((projectFirst NB _).comp f) (pieceKindCode .pairing)
  let src := hidHalfP (wlenP lensP (pieceSrcP sp))
  let tgt := hidHalfP (wlenP lensP (pieceTgtP sp))
  optCaseE e (coLocalP (inProgram lensP) (entProgram compressBits))
    (ifProgram pair (coCapArP src) (coCupArP tgt))

theorem coPieceArP_run (sp : Program I (SPiece P) eI (spieceBits P)) (x : I) :
    (coPieceArP lensP sp).run x = coAtomAr (lensP.run x) (some (sp.run x)) := by
  have hp (k : PieceKind) : pieceKindCode k = pieceKindCode .pairing ↔ k = .pairing :=
    ⟨fun he => pieceKindCode_injective he, congrArg pieceKindCode⟩
  simp only [coPieceArP, optCaseE_run, Program.comp_run, projectFirst_run, projectSecond_run,
    pieceFieldsP_run, SPiece.fields, ifProgram_run, isNatProgram_run, decide_eq_true_eq, hp,
    coCapArP_run, coCupArP_run, hidHalfP_run, wlenP_run, pieceSrcP_run, pieceTgtP_run, coAtomAr]
  cases (sp.run x).expr with
  | none => rfl
  | some e => simp only [coLocalP_run, inProgram_run, entProgram_run]

variable (op : Program I (Option (SPiece P)) eI (optionBitEncoding (spieceBits P)))

def coAtomArP : Program I ℕ eI NB :=
  optCaseE op (coPieceArP (inProgram lensP) (entProgram (spieceBits P))) (natProgram 0)

@[simp] theorem coAtomArP_run (x : I) :
    (coAtomArP lensP op).run x = coAtomAr (lensP.run x) (op.run x) := by
  rw [coAtomArP, optCaseE_run]
  cases op.run x with
  | none => rfl
  | some sp => simp only [coPieceArP_run, inProgram_run, entProgram_run]


end SymPlGH.Paper.Section14Composite
