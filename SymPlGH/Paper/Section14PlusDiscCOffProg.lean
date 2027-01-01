module

public import SymPlGH.Paper.Section14PlusDiscCOffToks
public import SymPlGH.Paper.Section14PlusDiscCOffFold

/-!
# The coordinates of the positions of the term of a disc, as a program (proof of Lemma 14.36)

From a program of the tokens of a symbolic disc, a program of the bits of its tokens, programs of the numbers of labels
of the identities, the cups and the parts, and a program of a position, the coordinate and the number of labels of the
part at the position in the expansion of the term of the disc it spells are one program (`coPosP`): the operations of
the tokens (`coOpsP`), their fold on the stack of frames (`coFoldP`), and the table read at the position (`coLookP`).

* `coTokOpsP`, `coOpsP`: the operations of the tokens, as programs;
* `coPathEqP`, `coLookP`: the equality of two positions and the table read at a position, as programs;
* `coPosP`, `coPosP_run`: **the coordinate and the number of labels of the part at a position, as a program**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run mapWithProgram mapWithProgram_run
  entProgram entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run revProgram
  revProgram_run zipP zipP_run lengthProgram lengthProgram_run eqP eqP_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run consP consP_run andBP andBP_run isNatProgram
  isNatProgram_run)
open SymPlGH.Record.Direct (WordProgram CompressedExpansion CExpr Letter)

/-! ## Lists of operations -/

section Lists

variable {J : Type} {eJ : BitEncoding J}

/-- A list of operations, each given by a program. -/
def coListP : List (Program J COffOp eJ coOpB) → Program J (List COffOp) eJ (listBitEncoding coOpB)
  | [] => constant _ _ []
  | p :: ps => consP p (coListP ps)

theorem coListP_run : ∀ (ps : List (Program J COffOp eJ coOpB)) (x : J), (coListP ps).run x = ps.map (·.run x)
  | [], x => by simp [coListP]
  | p :: ps, x => by simp [coListP, coListP_run ps x]

/-- The operation pushing a leaf, as a program. -/
def coPushP (n : Program J ℕ eJ NB) : Program J COffOp eJ coOpB := (natProgram 0).fanout n

/-- A fixed operation, as a program. -/
def coCstP (o : COffOp) : Program J COffOp eJ coOpB := constant _ _ o

@[simp] theorem coPushP_run (n : Program J ℕ eJ NB) (x : J) : (coPushP n).run x = coPush (n.run x) := by
  simp [coPushP]

@[simp] theorem coCstP_run (o : COffOp) (x : J) : (coCstP (eJ := eJ) o).run x = o := by simp [coCstP]

end Lists

/-! ## The operations of the tokens -/

section Toks

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
  (iSP dSP cSP : Program (List SItem × I) ℕ (prodBitEncoding swBits eI) NB)
  (aTP : Program ((Option (SPiece P) × Bool) × I) ℕ
    (prodBitEncoding (prodBitEncoding (optionBitEncoding (spieceBits P)) BB) eI) NB)

/-- The context of the operations of a token: the token, its bit, the input. -/
abbrev coJB (P : PlusData) {I : Type} (eI : BitEncoding I) : BitEncoding ((DTok P × Bool) × I) :=
  prodBitEncoding (prodBitEncoding (dtokBits P) BB) eI

/-- The token. -/
def coTokP : Program ((DTok P × Bool) × I) (DTok P) (coJB P eI) (dtokBits P) :=
  (projectFirst (dtokBits P) BB).comp (entProgram (eI := eI) (prodBitEncoding (dtokBits P) BB))

/-- The input. -/
def coXP : Program ((DTok P × Bool) × I) I (coJB P eI) eI := projectSecond (prodBitEncoding (dtokBits P) BB) eI

/-- The tag of the token. -/
def coTagP : Program ((DTok P × Bool) × I) ℕ (coJB P eI) NB := (projectFirst NB _).comp (coTokP (P := P) (eI := eI))

/-- The string `k` of the token. -/
def coStrP (k : ℕ) : Program ((DTok P × Bool) × I) (List SItem) (coJB P eI) swBits :=
  getDP (natProgram k) ((projectFirst (listBitEncoding swBits) _).comp ((projectSecond NB _).comp
    (coTokP (P := P) (eI := eI)))) []

/-- The part of the token with its bit. -/
def coPartP : Program ((DTok P × Bool) × I) (Option (SPiece P) × Bool) (coJB P eI)
    (prodBitEncoding (optionBitEncoding (spieceBits P)) BB) :=
  ((projectFirst (optionBitEncoding (spieceBits P)) _).comp ((projectSecond (listBitEncoding swBits) _).comp
    ((projectSecond NB _).comp (coTokP (P := P) (eI := eI))))).fanout
  ((projectSecond (dtokBits P) BB).comp (entProgram (eI := eI) (prodBitEncoding (dtokBits P) BB)))

@[simp] theorem coTokP_run (t : DTok P) (b : Bool) (x : I) : (coTokP (eI := eI)).run ((t, b), x) = t := by
  simp [coTokP]

@[simp] theorem coXP_run (t : DTok P) (b : Bool) (x : I) : (coXP (eI := eI)).run ((t, b), x) = x := by
  simp [coXP]

@[simp] theorem coTagP_run (t : DTok P) (b : Bool) (x : I) : (coTagP (eI := eI)).run ((t, b), x) = t.1 := by
  simp [coTagP]

@[simp] theorem coStrP_run (k : ℕ) (t : DTok P) (b : Bool) (x : I) :
    (coStrP (eI := eI) k).run ((t, b), x) = t.2.1.getD k [] := by
  simp [coStrP]

@[simp] theorem coPartP_run (t : DTok P) (b : Bool) (x : I) :
    (coPartP (eI := eI)).run ((t, b), x) = (t.2.2.1, b) := by
  simp [coPartP]

/-- The operations of a wrap, as a program. -/
def coWrapOpsP {J : Type} {eJ : BitEncoding J} (a c v y : Program J ℕ eJ NB) : Program J (List COffOp) eJ
    (listBitEncoding coOpB) :=
  coListP [coCstP coSwapOp, coPushP v, coCstP coSwapOp, coCstP coTensOp, coPushP y, coCstP coTensOp, coCstP coSwapOp,
    coPushP v, coCstP coSwapOp, coCstP coTensOp, coCstP coCompOp, coPushP c, coPushP a, coCstP coTensOp,
    coCstP coCompOp]

/-- The operations of a pairing, as a program. -/
def coPairOpsP {J : Type} {eJ : BitEncoding J} (l a r : Program J ℕ eJ NB) : Program J (List COffOp) eJ
    (listBitEncoding coOpB) :=
  coListP [coPushP r, coPushP a, coCstP coTensOp, coPushP l, coCstP coTensOp, coCstP coSwapOp, coCstP coCompOp]

/-- The operations of a bending into the front, as a program. -/
def coBendFrontOpsP {J : Type} {eJ : BitEncoding J} (a c v : Program J ℕ eJ NB) : Program J (List COffOp) eJ
    (listBitEncoding coOpB) :=
  coListP [coPushP v, coCstP coSwapOp, coCstP coTensOp, coPushP c, coPushP a, coCstP coTensOp, coCstP coCompOp]

@[simp] theorem coWrapOpsP_run {J : Type} {eJ : BitEncoding J} (a c v y : Program J ℕ eJ NB) (z : J) :
    (coWrapOpsP a c v y).run z = coWrapOps (a.run z) (c.run z) (v.run z) (y.run z) := by
  simp [coWrapOpsP, coListP_run, coWrapOps]

@[simp] theorem coPairOpsP_run {J : Type} {eJ : BitEncoding J} (l a r : Program J ℕ eJ NB) (z : J) :
    (coPairOpsP l a r).run z = coPairOps (l.run z) (a.run z) (r.run z) := by
  simp [coPairOpsP, coListP_run, coPairOps]

@[simp] theorem coBendFrontOpsP_run {J : Type} {eJ : BitEncoding J} (a c v : Program J ℕ eJ NB) (z : J) :
    (coBendFrontOpsP a c v).run z = coBendFrontOps (a.run z) (c.run z) (v.run z) := by
  simp [coBendFrontOpsP, coListP_run, coBendFrontOps]

/-- A number of a string of the token, by a program on the string and the input. -/
def coNumP (f : Program (List SItem × I) ℕ (prodBitEncoding swBits eI) NB)
    (w : Program ((DTok P × Bool) × I) (List SItem) (coJB P eI) swBits) :
    Program ((DTok P × Bool) × I) ℕ (coJB P eI) NB :=
  f.comp (w.fanout coXP)

@[simp] theorem coNumP_run (f : Program (List SItem × I) ℕ (prodBitEncoding swBits eI) NB)
    (w : Program ((DTok P × Bool) × I) (List SItem) (coJB P eI) swBits) (t : DTok P) (b : Bool) (x : I) :
    (coNumP f w).run ((t, b), x) = f.run (w.run ((t, b), x), x) := by
  simp [coNumP]

/-- **The operations of one token with its bit, as a program.** -/
def coTokOpsP : Program ((DTok P × Bool) × I) (List COffOp) (coJB P eI) (listBitEncoding coOpB) :=
  let tag := coTagP (P := P) (eI := eI)
  let iN := coNumP iSP
  let dN := coNumP dSP
  let cN := coNumP cSP
  let aN := aTP.comp ((coPartP (P := P) (eI := eI)).fanout coXP)
  ifProgram (isNatProgram tag 1) (coListP [coCstP coCompOp]) <|
  ifProgram (isNatProgram tag 2) (coWrapOpsP (iN (coStrP 0)) (cN (coStrP 1)) (dN (coStrP 1)) (iN (coStrP 1))) <|
  ifProgram (isNatProgram tag 3) (coListP [coPushP (cN (coStrP 1))]) <|
  ifProgram (isNatProgram tag 4) (coPairOpsP (iN (coStrP 1)) aN (iN (coStrP 3))) <|
  ifProgram (isNatProgram tag 5) (coBendFrontOpsP (iN (coStrP 0)) (cN (coStrP 1)) (dN (coStrP 1))) <|
  ifProgram (isNatProgram tag 6) (coListP [coPushP (iN (constant _ _ []))]) <|
  ifProgram (isNatProgram tag 7) (coListP [coCstP coTensOp]) <|
  ifProgram (isNatProgram tag 8) (coListP [coPushP (iN (coStrP 0)), coCstP coTensOp]) <|
  ifProgram (isNatProgram tag 9) (coListP [coPushP aN]) <|
  ifProgram (isNatProgram tag 10) (coListP [coPushP (iN (coStrP 0))]) <|
  ifProgram (isNatProgram tag 11) (coListP [coCstP coCompOp]) <|
  ifProgram (isNatProgram tag 12) (coListP [coCstP coTensOp]) (constant _ _ [])

theorem coTokOpsP_run (t : DTok P) (b : Bool) (x : I) :
    (coTokOpsP iSP dSP cSP aTP).run ((t, b), x) =
      coTokOps (fun w => iSP.run (w, x)) (fun w => dSP.run (w, x)) (fun w => cSP.run (w, x))
        (fun a c => aTP.run ((a, c), x)) (t, b) := by
  obtain ⟨k, w, a, l, n⟩ := t
  simp only [coTokOpsP, coTokOps, ifProgram_run, isNatProgram_run, coTagP_run]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [decide_eq_true_eq, ↓reduceIte, Nat.reduceEqDiff] <;> rfl

variable (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (bitsP : Program I (List Bool) eI (listBitEncoding BB))

/-- **The operations of the tokens with their bits, as a program.** -/
def coOpsP : Program I (List COffOp) eI (listBitEncoding coOpB) :=
  flatMapWithProgram (revProgram (zipP false toksP bitsP)) (coTokOpsP iSP dSP cSP aTP)

theorem coOpsP_run (x : I) :
    (coOpsP iSP dSP cSP aTP toksP bitsP).run x =
      coOpsOf (fun w => iSP.run (w, x)) (fun w => dSP.run (w, x)) (fun w => cSP.run (w, x))
        (fun a c => aTP.run ((a, c), x)) (toksP.run x) (bitsP.run x) := by
  simp only [coOpsP, flatMapWithProgram_run, revProgram_run, zipP_run, coOpsOf]
  congr 1
  funext tb
  exact coTokOpsP_run iSP dSP cSP aTP tb.1 tb.2 x

end Toks

/-! ## The table read at a position -/

section Look

variable {I : Type} {eI : BitEncoding I}

/-- `Step` is finite. -/
@[instance_reducible] def coStepFin : Fintype Step :=
  ⟨{Step.compL, Step.compR, Step.tens_l, Step.tens_r}, fun x => by cases x <;> simp⟩

/-- The test of two different steps. -/
def coStepNeP : Program (Step × Step) Bool (prodBitEncoding stepBits stepBits) BB :=
  @ofFiniteDomain (Step × Step) Bool (@instFintypeProd Step Step coStepFin coStepFin) _ BB
    (fun z => !decide (z.1 = z.2))

theorem coStepNeP_run (z : Step × Step) : coStepNeP.run z = !decide (z.1 = z.2) := by
  simp [coStepNeP]

/-- **The equality of two positions, as a program.** -/
def coPathEqP (a b : Program I (List Step) eI stepsBits) : Program I Bool eI BB :=
  andBP (eqP (lengthProgram a) (lengthProgram b))
    (eqP (lengthProgram (filterWithProgram (zipP Step.compL a b)
      (coStepNeP.comp (entProgram (eI := eI) (prodBitEncoding stepBits stepBits))))) (natProgram 0))

private theorem coZip_eq : ∀ (a b : List Step), a.length = b.length →
    ((a.zip b).filter fun z => !decide (z.1 = z.2)).length = 0 → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | s :: a, t :: b, h, hz => by
      simp only [List.zip_cons_cons, List.filter_cons, List.length_cons, Nat.add_right_cancel_iff] at h hz
      by_cases hst : s = t
      · subst hst
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz
        rw [coZip_eq a b h hz]
      · simp [hst] at hz

theorem coPathEqP_run (a b : Program I (List Step) eI stepsBits) (x : I) :
    (coPathEqP a b).run x = decide (a.run x = b.run x) := by
  simp only [coPathEqP, andBP_run, eqP_run, lengthProgram_run, filterWithProgram_run, zipP_run, Program.comp_run,
    entProgram_run, coStepNeP_run, natProgram_run]
  generalize a.run x = u
  generalize b.run x = v
  by_cases h : u = v
  · subst h
    have hz : ∀ l : List Step, ((l.zip l).filter fun z => !decide (z.1 = z.2)) = [] := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [List.zip_cons_cons, ih]
    simp [hz]
  · simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hl : u.length = v.length
    · exact Or.inr fun hz => h (coZip_eq u v hl (by simpa using hz))
    · exact Or.inl hl

/-- **The table of a frame read at a position, as a program.** -/
def coLookP (p : Program I (List Step) eI stepsBits) (F : Program I COffFrame eI coFrameB) :
    Program I (Option (ℕ × ℕ)) eI (optionBitEncoding (prodBitEncoding NB NB)) :=
  let filt := filterWithProgram ((projectSecond NB _).comp F)
    (coPathEqP ((projectFirst stepsBits _).comp (entProgram (eI := eI) coEntB)) (inProgram p))
  ifProgram (eqP (lengthProgram filt) (natProgram 0)) (constant _ _ none)
    ((optionSome _).comp ((projectSecond stepsBits _).comp (getDP (natProgram 0) filt ([], 0, 0))))

theorem coLookP_run (p : Program I (List Step) eI stepsBits) (F : Program I COffFrame eI coFrameB) (x : I) :
    (coLookP p F).run x = coLook (p.run x) (F.run x) := by
  simp only [coLookP, ifProgram_run, eqP_run, lengthProgram_run, filterWithProgram_run, coPathEqP_run,
    Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, natProgram_run,
    constant_run, getDP_run]
  have key : ∀ m : List COffEnt, (if decide (m.length = 0) = true then none
      else (optionSome (prodBitEncoding NB NB)).run ((m.getD 0 ([], 0, 0)).2)) = m.head?.map Prod.snd := by
    intro m; cases m <;> simp [optionSome]
  rw [coLook, ← List.head?_filter]
  exact key _

end Look

/-! ## The program of the coordinates -/

section Pos

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
  (iSP dSP cSP : Program (List SItem × I) ℕ (prodBitEncoding swBits eI) NB)
  (aTP : Program ((Option (SPiece P) × Bool) × I) ℕ
    (prodBitEncoding (prodBitEncoding (optionBitEncoding (spieceBits P)) BB) eI) NB)
  (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (bitsP : Program I (List Bool) eI (listBitEncoding BB))
  (pP : Program I (List Step) eI stepsBits)

/-- **The frame of the term of the disc of the tokens, as a program.** -/
def coFrameP : Program I COffFrame eI coFrameB :=
  getDP (natProgram 0) (coFoldP.comp (coOpsP iSP dSP cSP aTP toksP bitsP)) coNil

/-- **The coordinate and the number of labels of the part at a position, as a program.** -/
def coPosP : Program I (Option (ℕ × ℕ)) eI (optionBitEncoding (prodBitEncoding NB NB)) :=
  coLookP pP (coFrameP iSP dSP cSP aTP toksP bitsP)

variable (Cat : PlusCatalogue P) (ws : WordProgram) (X : CompressedExpansion P.R.signature) (ws' : WordProgram)
  (pb : Section14Composite.Piece P → Bool) {RA RL : SPiece P → Section14Composite.Piece P → Prop}

/-- **The program of the coordinates at a symbolic disc**: where the tokens are those of a symbolic disc spelling a
disc, the bits those of the disc, the numbers of labels of the identities, cups and parts those of their expansions,
and the flattened term of the disc expands, the program reads, at every position of a part of the term, the coordinate
`offAt` and the number of labels `subArity` of the part in the expansion, and nothing at every other position. -/
theorem coPosP_run (x : I) {Δs : SDisc P} {Δ : Disc Letter (Section14Composite.Piece P)}
    (hrel : DiscRel (spellW Cat ws) RA RL Δs Δ)
    (hA : ∀ sp p, RA sp p → aTP.run ((some sp, pb p), x) = coPieceAr X ws' p)
    (hL : ∀ sp p, RL sp p → aTP.run ((some sp, pb p), x) = coPieceAr X ws' p)
    (hi : ∀ w, iSP.run (w, x) = coIdentAr Cat ws X ws' (spellW Cat ws w))
    (hd : ∀ w, dSP.run (w, x) = coIdentAr Cat ws X ws' (dualStr (plusKinds Cat ws) (spellW Cat ws w)))
    (hc : ∀ w, cSP.run (w, x) = coPieceAr X ws' ((plusKinds Cat ws).cup (spellW Cat ws w)))
    (ht : toksP.run x = Disc.stoks Cat ws Δs) (hb : bitsP.run x = Disc.coBits pb Δ)
    {E : Σ u v, SymPlGH.Evaluation.Odd.Record.Expr P.R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws' (flatten Cat ws (Δ.term (plusKinds Cat ws))) = some (E, ps)) :
    (coPosP iSP dSP cSP aTP toksP bitsP pP).run x =
      ((Δ.term (plusKinds Cat ws)).sub (pP.run x)).map fun _ =>
        (offAt E.2.2 (pP.run x), subArity E.2.2 (pP.run x)) := by
  have hops := (coOpsOf_disc Cat ws (fun w => iSP.run (w, x)) (fun w => dSP.run (w, x)) (fun w => cSP.run (w, x))
    (fun a c => aTP.run ((a, c), x)) (coPieceAr X ws') (coIdentAr Cat ws X ws') pb hA hL hi hd hc Δs Δ hrel).2
  rw [coPosP, coLookP_run, coFrameP, getDP_run, natProgram_run, Program.comp_run, coFoldP_run, coOpsP_run, ht, hb,
    hops]
  have e : (List.foldl coStep [] (coDOps (plusKinds Cat ws) (coPieceAr X ws') (coIdentAr Cat ws X ws') Δ)).getD 0
      coNil = ((List.foldl coStep [] (coDOps (plusKinds Cat ws) (coPieceAr X ws') (coIdentAr Cat ws X ws') Δ)).headD
      coNil) := by
    rw [coDOps_run]; rfl
  rw [e]
  exact coLook_disc_expand Δ hE _

end Pos

end SymPlGH.Paper.Section14Record
