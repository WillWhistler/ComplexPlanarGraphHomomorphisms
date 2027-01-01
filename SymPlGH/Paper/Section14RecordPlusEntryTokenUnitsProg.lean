module

public import SymPlGH.Paper.Section14RecordPlusEntryTokenUnits
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Paper.Section14RecordProgramBits

/-!
# The pass over the tokens for the local tensors and the decoders, as a program (Section 14.10; Lemma 14.37)

The summary of a subexpression is encoded by its fields (`usumBits`), the coupon of an occurrence as a pair so that it
moves to positions of no larger weight; one token of the pass is a program (`unitStepP`) growing the encoded state by
at most a fixed multiple of the size of the token (`unitStep_size`), so the pass is a program (`unitFoldP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run optCase optCase_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run isNatProgram
  isNatProgram_run optMapProgram optMapProgram_run)

/-! ## The encoding of a summary -/

/-- The fields of a summary. -/
abbrev USumTup := Bool × Bool × Bool × List Bool × Option ((ℕ × Bool) × Bool) × Option ℕ × Bool × List Bool ×
  Option (List Bool) × Option (List Bool) × Option (ℕ × List Bool) × List (ℕ × List Bool)

/-- The encoding of the fields of a summary. -/
abbrev usumTupBits : BitEncoding USumTup :=
  prodBitEncoding BB (prodBitEncoding BB (prodBitEncoding BB (prodBitEncoding (listBitEncoding BB) (prodBitEncoding (optionBitEncoding (prodBitEncoding (prodBitEncoding NB BB) BB)) (prodBitEncoding (optionBitEncoding NB) (prodBitEncoding BB (prodBitEncoding (listBitEncoding BB) (prodBitEncoding (optionBitEncoding (listBitEncoding BB)) (prodBitEncoding (optionBitEncoding (listBitEncoding BB)) (prodBitEncoding (optionBitEncoding (prodBitEncoding NB (listBitEncoding BB))) (listBitEncoding (prodBitEncoding NB (listBitEncoding BB)))))))))))))

/-- The fields of a summary, the coupon of an occurrence paired. -/
def USum.tup (s : USum) : USumTup :=
  (s.leg, s.piece, s.read, s.flags, s.occK.map (fun k => ((k, false), false)), s.ocK, s.ocLeg, s.ocFlags, s.sel, s.tsel, s.dc, s.decs)

theorem USum.tup_injective : Function.Injective USum.tup := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ h
  simp only [USum.tup, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have h5' : a5 = b5 := by
    cases a5 <;> cases b5 <;> simp_all
  subst h1 h2 h3 h4 h5' h6 h7 h8 h9 h10 h11 h12
  rfl

/-- **The encoding of a summary.** -/
def usumBits : BitEncoding USum := injBits usumTupBits USum.tup USum.tup_injective

/-- The encoding of a local tensor of the output list. -/
abbrev uunitBits : BitEncoding UUnit := prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding BB))

/-- The encoding of the state of the pass. -/
abbrev ustBits : BitEncoding (List USum × List UUnit) :=
  prodBitEncoding (listBitEncoding usumBits) (listBitEncoding uunitBits)

/-! ## Programs on summaries -/

section Fields

variable {X : Type} {eX : BitEncoding X} (p : Program X USum eX usumBits)

/-- The fields of a summary, as a program. -/
abbrev tupP : Program X USumTup eX usumTupBits := (injOutP usumTupBits USum.tup USum.tup_injective).comp p

@[simp] theorem tupP_run (x : X) : (tupP p).run x = (p.run x).tup := rfl

abbrev f1 {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B} (q : Program X (A × B) eX (prodBitEncoding eA eB)) :
    Program X A eX eA := (projectFirst eA eB).comp q
abbrev f2 {A B : Type} {eA : BitEncoding A} {eB : BitEncoding B} (q : Program X (A × B) eX (prodBitEncoding eA eB)) :
    Program X B eX eB := (projectSecond eA eB).comp q

abbrev legP := f1 (tupP p)
abbrev pieceP := f1 (f2 (tupP p))
abbrev readP := f1 (f2 (f2 (tupP p)))
abbrev flagsP := f1 (f2 (f2 (f2 (tupP p))))
abbrev occK2P := f1 (f2 (f2 (f2 (f2 (tupP p)))))
abbrev ocKP := f1 (f2 (f2 (f2 (f2 (f2 (tupP p))))))
abbrev ocLegP := f1 (f2 (f2 (f2 (f2 (f2 (f2 (tupP p)))))))
abbrev ocFlagsP := f1 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (tupP p))))))))
abbrev unitSelP := f1 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (tupP p)))))))))
abbrev tselP := f1 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (tupP p))))))))))
abbrev dcP := f1 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (tupP p)))))))))))
abbrev decsP := f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (f2 (tupP p)))))))))))

theorem decsP_run (x : X) : (decsP p).run x = (p.run x).decs := rfl

/-- The coupon of an occurrence of a summary, as a program. -/
def occKP : Program X (Option ℕ) eX (optionBitEncoding NB) :=
  optMapProgram (occK2P p) (constant eX BB false)
    ((projectFirst NB BB).comp ((projectFirst _ BB).comp (projectFirst _ BB))) ((0, false), false) 0

@[simp] theorem occKP_run (x : X) : (occKP p).run x = (p.run x).occK := by
  simp only [occKP, optMapProgram_run, Program.comp_run, projectFirst_run]
  show ((p.run x).occK.map (fun k => ((k, false), false))).map _ = _
  cases (p.run x).occK <;> rfl

end Fields

section Mk

variable {X : Type} {eX : BitEncoding X}

/-- **A summary from programs of its fields**, the coupon of an occurrence paired as it is encoded. -/
def mkUSumP (leg piece read : Program X Bool eX BB) (flags : Program X (List Bool) eX (listBitEncoding BB))
    (occK ocK : Program X (Option ℕ) eX (optionBitEncoding NB)) (ocLeg : Program X Bool eX BB)
    (ocFlags : Program X (List Bool) eX (listBitEncoding BB))
    (sel tsel : Program X (Option (List Bool)) eX (optionBitEncoding (listBitEncoding BB)))
    (dc : Program X (Option (ℕ × List Bool)) eX (optionBitEncoding (prodBitEncoding NB (listBitEncoding BB))))
    (decs : Program X (List (ℕ × List Bool)) eX (listBitEncoding (prodBitEncoding NB (listBitEncoding BB)))) : Program X USum eX usumBits :=
  castP usumBits (leg.fanout (piece.fanout (read.fanout (flags.fanout
      ((optMapProgram occK (constant eX BB false) (((projectFirst NB BB).fanout (projectSecond NB BB)).fanout
          (projectSecond NB BB)) 0 ((0, false), false)).fanout
        (ocK.fanout (ocLeg.fanout (ocFlags.fanout (sel.fanout (tsel.fanout (dc.fanout decs)))))))))))
    (fun x => ⟨leg.run x, piece.run x, read.run x, flags.run x, occK.run x, ocK.run x, ocLeg.run x, ocFlags.run x,
      sel.run x, tsel.run x, dc.run x, decs.run x⟩)
    (fun x => by
      show usumTupBits.encode _ = usumTupBits.encode (USum.tup _)
      congr 1
      simp [USum.tup, optMapProgram_run])

@[simp] theorem mkUSumP_run (leg piece read : Program X Bool eX BB) (flags : Program X (List Bool) eX (listBitEncoding BB))
    (occK ocK : Program X (Option ℕ) eX (optionBitEncoding NB)) (ocLeg : Program X Bool eX BB)
    (ocFlags : Program X (List Bool) eX (listBitEncoding BB))
    (sel tsel : Program X (Option (List Bool)) eX (optionBitEncoding (listBitEncoding BB)))
    (dc : Program X (Option (ℕ × List Bool)) eX (optionBitEncoding (prodBitEncoding NB (listBitEncoding BB))))
    (decs : Program X (List (ℕ × List Bool)) eX (listBitEncoding (prodBitEncoding NB (listBitEncoding BB)))) (x : X) :
    (mkUSumP leg piece read flags occK ocK ocLeg ocFlags sel tsel dc decs).run x =
      ⟨leg.run x, piece.run x, read.run x, flags.run x, occK.run x, ocK.run x, ocLeg.run x, ocFlags.run x,
        sel.run x, tsel.run x, dc.run x, decs.run x⟩ := rfl

end Mk

/-! ## The composite and the tensor product -/

section Comb

variable {X : Type} {eX : BitEncoding X} (sf sg : Program X USum eX usumBits)

abbrev π2 {A : Type} (eA : BitEncoding A) : Program (A × X) X (prodBitEncoding eA eX) eX := projectSecond eA eX

/-- **The summary of a composite**, as a program. -/
def combCompP : Program X USum eX usumBits :=
  mkUSumP (constant _ BB false) (constant _ BB false) (constant _ BB false) (constant _ _ []) (constant _ _ none)
    (occKP sf) (andP ((optionIsSome NB).comp (occKP sf)) (legP sg))
    (ifProgram ((optionIsSome NB).comp (occKP sf)) (flagsP sg) (constant _ _ []))
    (constant _ _ none) (constant _ _ none)
    (optCase (occKP sf) 0
      (optCase ((tselP sg).comp (π2 NB)) []
        ((optionSome (prodBitEncoding NB (listBitEncoding BB))).comp
          (((projectFirst NB _).comp (projectSecond (listBitEncoding BB) _)).fanout (projectFirst (listBitEncoding BB) _)))
        (constant _ _ none))
      (constant _ _ none))
    (optCase (unitSelP sf) []
      (optCase ((dcP sg).comp (π2 (listBitEncoding BB))) (0, []) (singleProgram (projectFirst _ _))
        (appP ((decsP sf).comp (π2 (listBitEncoding BB))) ((decsP sg).comp (π2 (listBitEncoding BB)))))
      (appP (decsP sf) (decsP sg)))

/-- **The local tensor a composite completes**, as a program. -/
def combUnitsP : Program X (List UUnit) eX (listBitEncoding uunitBits) :=
  optCase (ocKP sg) 0
    (ifProgram (andP ((legP sf).comp (π2 NB)) ((ocLegP sg).comp (π2 NB)))
      (singleProgram ((projectFirst NB eX).fanout (((flagsP sf).comp (π2 NB)).fanout ((ocFlagsP sg).comp (π2 NB)))))
      (constant _ _ []))
    (constant _ _ [])

/-- **The summary of a tensor product**, as a program. -/
def combTensP : Program X USum eX usumBits :=
  mkUSumP (andP (pieceP sf) (legP sg)) (constant _ BB false) (constant _ BB false) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (readP sf) (flagsP sg))
    (constant _ _ none) (constant _ _ none) (constant _ BB false) (constant _ _ []) (constant _ _ none) (unitSelP sf)
    (constant _ _ none) (appP (decsP sf) (decsP sg))

theorem combCompP_run (x : X) : (combCompP sf sg).run x = (combComp (sf.run x) (sg.run x)).1 := by
  rcases hA : sf.run x with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  rcases hB : sg.run x with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  simp only [combCompP, mkUSumP_run, combComp, USum.plain, occKP_run, Program.comp_run, tupP_run, hA, hB, USum.tup,
    constant_run, andP_run, optionIsSome_run, projectFirst_run, projectSecond_run]
  cases a5 <;> cases b10 <;> cases a9 <;> cases b11 <;>
    simp [optCase_run, ifProgram_run, appP_run, singleProgram_run, optionSome_run, Program.comp_run, projectFirst_run,
      projectSecond_run, tupP_run, hA, hB, USum.tup, constant_run]

theorem combUnitsP_run (x : X) : (combUnitsP sf sg).run x = (combComp (sf.run x) (sg.run x)).2 := by
  rcases hA : sf.run x with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  rcases hB : sg.run x with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  simp only [combUnitsP, combComp, optCase_run, Program.comp_run, tupP_run, hB, USum.tup, projectFirst_run,
    projectSecond_run]
  cases b6 <;> simp [ifProgram_run, andP_run, singleProgram_run, Program.comp_run, tupP_run, hA, hB, USum.tup, constant_run,
    Program.fanout_run, projectFirst_run, projectSecond_run]

theorem combTensP_run (x : X) : (combTensP sf sg).run x = combTens (sf.run x) (sg.run x) := by
  rcases hA : sf.run x with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  rcases hB : sg.run x with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  simp [combTensP, combTens, USum.plain, hA, hB, USum.tup, appP_run, andP_run]

end Comb

/-! ## One token of the pass -/

section Step

abbrev UStIn := (List USum × List UUnit) × CToken
abbrev ustInBits : BitEncoding UStIn := prodBitEncoding ustBits ctokenBits

abbrev stkP : Program UStIn (List USum) ustInBits (listBitEncoding usumBits) :=
  (projectFirst _ _).comp (projectFirst ustBits ctokenBits)
abbrev uniP : Program UStIn (List UUnit) ustInBits (listBitEncoding uunitBits) :=
  (projectSecond _ _).comp (projectFirst ustBits ctokenBits)
abbrev unitTokTagP : Program UStIn ℕ ustInBits NB := (projectFirst NB _).comp (projectSecond ustBits ctokenBits)
abbrev numTP : Program UStIn ℕ ustInBits NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond ustBits ctokenBits))
abbrev top0P : Program UStIn USum ustInBits usumBits := getDP (natProgram 0) stkP USum.plain
abbrev top1P : Program UStIn USum ustInBits usumBits := getDP (natProgram 1) stkP USum.plain

/-- A summary pushed on the stack. -/
abbrev unitPushP (x : Program UStIn USum ustInBits usumBits) : Program UStIn (List USum × List UUnit) ustInBits ustBits :=
  (SymPlGH.Evaluation.Odd.Record.EvenProg.consP x stkP).fanout uniP

/-- The selection on top extended by one letter. -/
def selTopP : Program UStIn USum ustInBits usumBits :=
  mkUSumP (legP top0P) (pieceP top0P) (readP top0P) (flagsP top0P) (occKP top0P) (ocKP top0P) (ocLegP top0P)
    (ocFlagsP top0P) (optMapProgram (unitSelP top0P) (constant _ BB false)
      (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (projectSecond (listBitEncoding BB) BB)
        (projectFirst (listBitEncoding BB) BB)) [] [])
    (tselP top0P) (dcP top0P) (decsP top0P)

/-- **One token of the pass**, as a program. -/
def unitStepP : Program UStIn (List USum × List UUnit) ustInBits ustBits :=
  ifProgram (isNatProgram unitTokTagP 0) (unitPushP (mkUSumP (constant _ BB false) (constant _ BB false) (constant _ BB false)
      (constant _ _ []) ((optionSome NB).comp numTP) (constant _ _ none) (constant _ BB false) (constant _ _ [])
      (constant _ _ none) (constant _ _ none) (constant _ _ none) (constant _ _ []))) <|
  ifProgram (isNatProgram unitTokTagP 1) (unitPushP (constant _ usumBits { USum.plain with piece := true, read := true })) <|
  ifProgram (isNatProgram unitTokTagP 3) (unitPushP (constant _ usumBits { USum.plain with leg := true, piece := true })) <|
  ifProgram (isNatProgram unitTokTagP 6) (unitPushP (constant _ usumBits { USum.plain with piece := true, read := true, sel := some [] })) <|
  ifProgram (isNatProgram unitTokTagP 7) ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP selTopP (dropP (natProgram 1) stkP)).fanout uniP) <|
  ifProgram (isNatProgram unitTokTagP 8) ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP (combCompP top1P top0P) (dropP (natProgram 2) stkP)).fanout
    (appP uniP (combUnitsP top1P top0P))) <|
  ifProgram (isNatProgram unitTokTagP 9) ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP (combTensP top1P top0P) (dropP (natProgram 2) stkP)).fanout uniP) <|
  unitPushP (constant _ usumBits USum.plain)

@[simp] theorem unitStepP_run (st : List USum × List UUnit) (t : CToken) :
    unitStepP.run (st, t) = unitStep st t := by
  obtain ⟨σ, U⟩ := st
  obtain ⟨tg, num, w1, w2⟩ := t
  simp only [unitStepP, unitStep, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    Program.fanout_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, constant_run, dropP_run, natProgram_run, getDP_run, appP_run, combCompP_run,
    combUnitsP_run, combTensP_run, mkUSumP_run, optionSome_run, selTopP, occKP_run, optMapProgram_run, addP_run, unitPushP,
    tupP_run, USum.tup]
  by_cases h0 : tg = 0
  · subst h0; simp [USum.plain]
  by_cases h1 : tg = 1
  · subst h1; simp
  by_cases h3 : tg = 3
  · subst h3; simp
  by_cases h6 : tg = 6
  · subst h6; simp
  by_cases h7 : tg = 7
  · subst h7; simp [Function.comp_def]
  by_cases h8 : tg = 8
  · subst h8; simp
  by_cases h9 : tg = 9
  · subst h9; simp
  simp [h0, h1, h3, h6, h7, h8, h9]

end Step

/-! ## The growth of the state -/

section Size

/-- The sizes of the fields of a summary. -/
theorem usumBits_size (s : USum) :
    usumBits.size s = 2 * 1 + 1 + (2 * 1 + 1 + (2 * 1 + 1 + (2 * (listBitEncoding BB).size s.flags + 1 +
      (2 * (optionBitEncoding (prodBitEncoding (prodBitEncoding NB BB) BB)).size (s.occK.map (fun k => ((k, false), false))) + 1 +
      (2 * (optionBitEncoding NB).size s.ocK + 1 + (2 * 1 + 1 + (2 * (listBitEncoding BB).size s.ocFlags + 1 +
      (2 * (optionBitEncoding (listBitEncoding BB)).size s.sel + 1 +
      (2 * (optionBitEncoding (listBitEncoding BB)).size s.tsel + 1 +
      (2 * (optionBitEncoding (prodBitEncoding NB (listBitEncoding BB))).size s.dc + 1 +
        (listBitEncoding (prodBitEncoding NB (listBitEncoding BB))).size s.decs)))))))))) := by
  rw [usumBits, injBits_size]
  simp only [USum.tup, prodBitEncoding_size, boolBitEncoding_size]

theorem lsize_drop_two {α : Type} (e : BitEncoding α) (d : α) (σ : List α) :
    (listBitEncoding e).size (σ.drop 2) + 2 * (e.size (σ.getD 0 d) + 1) + 2 * (e.size (σ.getD 1 d) + 1) ≤
      (listBitEncoding e).size σ + 4 * (e.size d + 1) := by
  rcases σ with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp only [List.drop_nil, List.getD_nil]; omega
  · simp only [List.drop_succ_cons, List.drop_nil, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
      listBitEncoding_size_cons']; omega
  · simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      listBitEncoding_size_cons']; omega

theorem lsize_drop_one {α : Type} (e : BitEncoding α) (d : α) (σ : List α) :
    (listBitEncoding e).size (σ.drop 1) + 2 * (e.size (σ.getD 0 d) + 1) ≤
      (listBitEncoding e).size σ + 2 * (e.size d + 1) := by
  rcases σ with _ | ⟨a, r⟩
  · simp only [List.drop_nil, List.getD_nil]; omega
  · simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, listBitEncoding_size_cons']; omega

theorem combComp_size (f g : USum) (U : List UUnit) :
    4 * usumBits.size (combComp f g).1 + (listBitEncoding uunitBits).size (U ++ (combComp f g).2) ≤
      4 * usumBits.size f + 4 * usumBits.size g + (listBitEncoding uunitBits).size U + 400 := by
  rw [usumBits_size, usumBits_size, usumBits_size]
  obtain ⟨fl, fp, fr, ff, fo, foc, fol, fof, fs, fts, fdc, fds⟩ := f
  obtain ⟨gl, gp, gr, gf, go, goc, gol, gof, gs, gts, gdc, gds⟩ := g
  have hD := lsize_append_le (prodBitEncoding NB (listBitEncoding BB)) fds gds
  have hnil := lsize_nil BB
  have hnilD := lsize_nil (prodBitEncoding NB (listBitEncoding BB))
  simp only [combComp, USum.plain]
  cases fo with
  | none =>
    cases fs with
    | none =>
      cases goc with
      | none => simp at *; omega
      | some k =>
        by_cases hc : (fl && gol) = true
        · simp only [hc, ↓reduceIte, lsize_snoc]
          simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          simp at *; omega
    | some m =>
      cases gdc with
      | none =>
        cases goc with
        | none => simp at *; omega
        | some k =>
          by_cases hc : (fl && gol) = true
          · simp only [hc, ↓reduceIte, lsize_snoc]
            simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            simp at *; omega
      | some km =>
        have hs := lsize_singleton (prodBitEncoding NB (listBitEncoding BB)) km
        cases goc with
        | none => simp [prodBitEncoding_size] at *; omega
        | some k =>
          by_cases hc : (fl && gol) = true
          · simp only [hc, ↓reduceIte, lsize_snoc]
            simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            simp [prodBitEncoding_size] at *; omega
  | some k0 =>
    cases gts with
    | none =>
      cases fs with
      | none =>
        cases goc with
        | none => simp [prodBitEncoding_size] at *; omega
        | some k =>
          by_cases hc : (fl && gol) = true
          · simp only [hc, ↓reduceIte, lsize_snoc]
            simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            simp [prodBitEncoding_size] at *; omega
      | some m =>
        cases gdc with
        | none =>
          cases goc with
          | none => simp [prodBitEncoding_size] at *; omega
          | some k =>
            by_cases hc : (fl && gol) = true
            · simp only [hc, ↓reduceIte, lsize_snoc]
              simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
              simp [prodBitEncoding_size] at *; omega
        | some km =>
          have hs := lsize_singleton (prodBitEncoding NB (listBitEncoding BB)) km
          cases goc with
          | none => simp [prodBitEncoding_size] at *; omega
          | some k =>
            by_cases hc : (fl && gol) = true
            · simp only [hc, ↓reduceIte, lsize_snoc]
              simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
              simp [prodBitEncoding_size] at *; omega
    | some m0 =>
      cases fs with
      | none =>
        cases goc with
        | none => simp [prodBitEncoding_size] at *; omega
        | some k =>
          by_cases hc : (fl && gol) = true
          · simp only [hc, ↓reduceIte, lsize_snoc]
            simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            simp [prodBitEncoding_size] at *; omega
      | some m =>
        cases gdc with
        | none =>
          cases goc with
          | none => simp [prodBitEncoding_size] at *; omega
          | some k =>
            by_cases hc : (fl && gol) = true
            · simp only [hc, ↓reduceIte, lsize_snoc]
              simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
              simp [prodBitEncoding_size] at *; omega
        | some km =>
          have hs := lsize_singleton (prodBitEncoding NB (listBitEncoding BB)) km
          cases goc with
          | none => simp [prodBitEncoding_size] at *; omega
          | some k =>
            by_cases hc : (fl && gol) = true
            · simp only [hc, ↓reduceIte, lsize_snoc]
              simp [prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none] at *; omega
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
              simp [prodBitEncoding_size] at *; omega

theorem combTens_size (f g : USum) :
    usumBits.size (combTens f g) ≤ usumBits.size f + usumBits.size g + 100 := by
  rw [usumBits_size, usumBits_size, usumBits_size]
  obtain ⟨fl, fp, fr, ff, fo, foc, fol, fof, fs, fts, fdc, fds⟩ := f
  obtain ⟨gl, gp, gr, gf, go, goc, gol, gof, gs, gts, gdc, gds⟩ := g
  have hD := lsize_append_le (prodBitEncoding NB (listBitEncoding BB)) fds gds
  have hnil := lsize_nil BB
  have hnilD := lsize_nil (prodBitEncoding NB (listBitEncoding BB))
  simp only [combTens, USum.plain, listBitEncoding_size_cons']
  cases fs <;> simp [boolBitEncoding_size] at * <;> omega

theorem selTop_size (s : USum) :
    usumBits.size { s with sel := s.sel.map (false :: ·) } ≤ usumBits.size s + 8 := by
  rw [usumBits_size, usumBits_size]
  cases h : s.sel with
  | none => simp [h]
  | some m =>
      simp only [h, Option.map_some, optionBitEncoding_size_some, listBitEncoding_size_cons', boolBitEncoding_size]
      omega

theorem natSize_le_tok (t : CToken) : Nat.size t.2.1 ≤ ctokenBits.size t := by
  obtain ⟨a, b, c, e⟩ := t
  simp only [prodBitEncoding_size, natBitEncoding_size_eq_natSize]
  omega

/-- **One token grows the state of the pass by at most a fixed multiple of its size.** -/
theorem unitStep_size (st : List USum × List UUnit) (t : CToken) :
    ustBits.size (unitStep st t) ≤ ustBits.size st + 64 * ctokenBits.size t + 4000 := by
  obtain ⟨σ, U⟩ := st
  have hk := natSize_le_tok t
  have h2 := lsize_drop_two usumBits USum.plain σ
  have h1 := lsize_drop_one usumBits USum.plain σ
  have hpl : usumBits.size USum.plain ≤ 60 := by
    rw [usumBits_size]; simp only [USum.plain, lsize_nil, optionBitEncoding_size_none, optionBitEncoding_size_some, Option.map_none,
      Option.map_some, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]; omega
  unfold unitStep
  split_ifs <;> simp only [prodBitEncoding_size, listBitEncoding_size_cons']
  · rw [usumBits_size]; simp only [USum.plain, lsize_nil, optionBitEncoding_size_none, optionBitEncoding_size_some, Option.map_none,
      Option.map_some, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]; omega
  · rw [usumBits_size]; simp only [USum.plain, lsize_nil, optionBitEncoding_size_none, optionBitEncoding_size_some, Option.map_none,
      Option.map_some, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]; omega
  · rw [usumBits_size]; simp only [USum.plain, lsize_nil, optionBitEncoding_size_none, optionBitEncoding_size_some, Option.map_none,
      Option.map_some, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]; omega
  · rw [usumBits_size]; simp only [USum.plain, lsize_nil, optionBitEncoding_size_none, optionBitEncoding_size_some, Option.map_none,
      Option.map_some, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]; omega
  · have := selTop_size (σ.getD 0 USum.plain)
    omega
  · have := combComp_size (σ.getD 1 USum.plain) (σ.getD 0 USum.plain) U
    omega
  · have := combTens_size (σ.getD 1 USum.plain) (σ.getD 0 USum.plain)
    omega
  · omega

end Size

/-! ## The pass -/

/-- **The pass over a token list**, as a program. -/
def unitFoldP : Program ((List USum × List UUnit) × List CToken) (List USum × List UUnit)
    (prodBitEncoding ustBits (listBitEncoding ctokenBits)) ustBits :=
  linFold ustBits ctokenBits unitStepP 64 4000 (fun s x => by rw [unitStepP_run]; exact unitStep_size s x)

section Pass

variable {X : Type} {eX : BitEncoding X} (toks : Program X (List CToken) eX (listBitEncoding ctokenBits))

/-- The state after the pass over a token list. -/
abbrev passP : Program X (List USum × List UUnit) eX ustBits :=
  unitFoldP.comp ((constant eX ustBits ([], [])).fanout toks)

/-- **The local tensors of the expression of a token list**, as a program. -/
def unitsTokP : Program X (List UUnit) eX (listBitEncoding uunitBits) := (projectSecond _ _).comp (passP toks)

/-- **The decoders of the expression of a token list**, as a program. -/
def decsTokP : Program X (List (ℕ × List Bool)) eX (listBitEncoding (prodBitEncoding NB (listBitEncoding BB))) :=
  decsP (getDP (natProgram 0) ((projectFirst _ _).comp (passP toks)) USum.plain)

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n}

theorem passProgram_run (c : CExpr S) (x : X) (h : toks.run x = c.tokens) :
    (passP toks).run x = ([usumOf c], unitsOf c) := by
  simp only [passP, Program.comp_run, Program.fanout_run, constant_run, unitFoldP, linFold_run, h, unitStepP_run]
  rw [foldl_unitStep_tokens]
  simp

theorem unitsTokP_run (c : CExpr S) (x : X) (h : toks.run x = c.tokens) :
    (unitsTokP toks).run x = unitsOf c := by
  simp only [unitsTokP, Program.comp_run, projectSecond_run]
  rw [show unitFoldP.run (((constant eX ustBits ([], [])).fanout toks).run x) = (passP toks).run x from rfl,
    passProgram_run toks c x h]

theorem decsTokP_run (c : CExpr S) (x : X) (h : toks.run x = c.tokens) :
    (decsTokP toks).run x = (decoderUnits c).map fun p => (p.1.val, List.replicate p.2 false) := by
  have hp := passProgram_run toks c x h
  rw [decsTokP, decsP_run, getDP_run, Program.comp_run, projectFirst_run, hp]
  rfl

end Pass

end SymPlGH.Paper.Section14Record
