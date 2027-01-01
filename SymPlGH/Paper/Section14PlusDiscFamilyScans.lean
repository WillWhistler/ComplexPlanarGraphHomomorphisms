module

public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg
public import SymPlGH.Paper.Section14PlusDiscFamilyNodes

/-!
# Reading a composite and a construction (C1) off their tokens (Lemma 14.36)

A composite before a construction (C1) of a node makes a new disc whose port is the source of the composite, and the
length of its front is that of the construction. Both are read off the tokens by one pass with a stack: the source of
a composite is that of the first map of every composite and of both parts of every juxtaposition (`srcStep`,
`srcFold`), and the length of the front of a construction (C1) adds the lengths of the fronts of its discs, read from
their first tokens, and of its legs (`blStep`, `blFold_body`). The number of parts and the expressions of the local
tensors of a composite are read token by token (`atoms_stoks`, `locals_stoks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData}

/-! ## The source of a composite -/

/-- **One step of the pass for the source**: the stack says, for every part still expected, whether its source is
collected. -/
def srcStep (s : List SItem × List Bool) (t : DTok P) : List SItem × List Bool :=
  match s.2 with
  | [] => s
  | f :: st =>
      if t.1 = 9 then (if f then s.1 ++ (t.2.2.1.map SPiece.src).getD [] else s.1, st)
      else if t.1 = 10 then (if f then s.1 ++ t.2.1.headD [] else s.1, st)
      else if t.1 = 11 then (s.1, f :: false :: st)
      else if t.1 = 12 then (s.1, f :: f :: st)
      else (s.1, st)

/-- **The pass collects the source of a composite.** -/
theorem srcFold : ∀ (l : STerm P) (o : List SItem) (f : Bool) (st : List Bool),
    (Term.stoks l).foldl srcStep (o, f :: st) = (if f then o ++ l.src (sKinds (P := P)) else o, st)
  | .atom a, o, f, st => by simp [Term.stoks, srcStep, Term.src, sKinds]
  | .ident w, o, f, st => by simp [Term.stoks, srcStep, Term.src]
  | .comp g h, o, f, st => by
      simp only [Term.stoks, List.foldl_cons, List.foldl_append, srcStep]
      simp only [show (11 : ℕ) ≠ 9 by omega, show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]
      rw [srcFold g, srcFold h]
      cases f <;> simp [Term.src]
  | .tensor g h, o, f, st => by
      simp only [Term.stoks, List.foldl_cons, List.foldl_append, srcStep]
      simp only [show (12 : ℕ) ≠ 9 by omega, show (12 : ℕ) ≠ 10 by omega, show (12 : ℕ) ≠ 11 by omega, ↓reduceIte]
      rw [srcFold g, srcFold h]
      cases f <;> simp [Term.src]

/-! ## The parts and the local tensors of a composite -/

/-- Whether a token is a part. -/
def isAtomTok (t : DTok P) : Bool := decide (t.1 = 9)

/-- The expression of a token of a local tensor. -/
def tokLocal (t : DTok P) : List (CExpr P.R.signature) :=
  if t.1 = 9 then (match t.2.2.1 with
    | some a => if a.kind = .local then a.expr.toList else []
    | none => []) else []

theorem atoms_stoks : ∀ l : STerm P, (Term.stoks l).countP isAtomTok = l.atoms
  | .atom _ => by simp [Term.stoks, isAtomTok, Term.atoms]
  | .ident _ => by simp [Term.stoks, isAtomTok, Term.atoms]
  | .comp g h => by
      simp only [Term.stoks, List.countP_cons, List.countP_append, atoms_stoks g, atoms_stoks h, Term.atoms]
      simp [isAtomTok]
  | .tensor g h => by
      simp only [Term.stoks, List.countP_cons, List.countP_append, atoms_stoks g, atoms_stoks h, Term.atoms]
      simp [isAtomTok]

theorem locals_stoks : ∀ l : STerm P, (Term.stoks l).flatMap tokLocal = sTermLocals l
  | .atom a => by simp [Term.stoks, tokLocal, sTermLocals]
  | .ident _ => by simp [Term.stoks, tokLocal, sTermLocals]
  | .comp g h => by
      simp only [Term.stoks, List.flatMap_cons, List.flatMap_append, locals_stoks g, locals_stoks h, sTermLocals]
      simp [tokLocal]
  | .tensor g h => by
      simp only [Term.stoks, List.flatMap_cons, List.flatMap_append, locals_stoks g, locals_stoks h, sTermLocals]
      simp [tokLocal]

/-! ## The length of the front of a construction (C1) -/

/-- The length of a symbolic string from the lengths of the words of the program. -/
def wlenL (lens : List ℕ) (w : List SItem) : ℕ := (w.map fun q => lens.getD q.1 0).sum

/-- The parts expected after a disc token, none of them counted. -/
def blPushes (t : DTok P) : List (ℕ × Bool) :=
  if t.1 = 0 then [(1, false)]
  else if t.1 = 1 then [(2, false), (1, false)]
  else if t.1 = 2 then [(2, false), (0, false)]
  else if t.1 = 4 then [(0, false)]
  else if t.1 = 5 then [(0, false)]
  else []

/-- **One step of the pass for the length of a front**: the stack says, for every part still expected, its kind and
whether its front is counted. -/
def blStep (lens : List ℕ) (s : ℕ × List (ℕ × Bool)) (t : DTok P) : ℕ × List (ℕ × Bool) :=
  match s.2 with
  | [] => s
  | (k, c) :: st =>
      if k = 0 then (s.1 + (if c then t.2.2.2.2 else 0), blPushes t ++ st)
      else if k = 1 then
        if t.1 = 7 then (s.1, (0, c) :: (1, c) :: st)
        else if t.1 = 8 then (s.1 + (if c then wlenL lens (t.2.1.headD []) else 0), (1, c) :: st)
        else (s.1, st)
      else if t.1 = 11 ∨ t.1 = 12 then (s.1, (2, false) :: (2, false) :: st) else (s.1, st)

theorem blFold_term (lens : List ℕ) : ∀ (l : STerm P) (n : ℕ) (c : Bool) (st : List (ℕ × Bool)),
    (Term.stoks l).foldl (blStep lens) (n, (2, c) :: st) = (n, st)
  | .atom _, n, c, st => by simp [Term.stoks, blStep]
  | .ident _, n, c, st => by simp [Term.stoks, blStep]
  | .comp g h, n, c, st => by
      simp only [Term.stoks, List.foldl_cons, List.foldl_append, blStep]
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, true_or, ↓reduceIte]
      rw [blFold_term lens g, blFold_term lens h]
  | .tensor g h, n, c, st => by
      simp only [Term.stoks, List.foldl_cons, List.foldl_append, blStep]
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, or_true, ↓reduceIte]
      rw [blFold_term lens g, blFold_term lens h]

variable {Cat : PlusCatalogue P} {ws : WordProgram} {lens : List ℕ}

mutual
/-- **The pass adds the length of the front of a disc**, when counted. -/
theorem blFold_disc (hl : ∀ w, wlenL lens w = sWLen Cat ws w) : ∀ (d : SDisc P) (n : ℕ) (c : Bool) (st : List (ℕ × Bool)),
    (Disc.stoks Cat ws d).foldl (blStep lens) (n, (0, c) :: st) = (n + (if c then sFrontLen Cat ws d else 0), st)
  | .local p none b, n, c, st => by
      simp only [Disc.stoks, List.foldl_cons, blStep, ↓reduceIte, blPushes, List.cons_append, List.nil_append]
      rw [blFold_body hl b _ false st]
      simp [sFrontLen]
  | .local p (some l) b, n, c, st => by
      simp only [Disc.stoks, List.foldl_cons, List.foldl_append, blStep, ↓reduceIte, blPushes,
        show (1 : ℕ) ≠ 0 by omega, List.cons_append, List.nil_append]
      rw [blFold_term lens l, blFold_body hl b _ false st]
      simp [sFrontLen]
  | .wrap p X chi d, n, c, st => by
      simp only [Disc.stoks, List.foldl_cons, List.foldl_append, blStep, ↓reduceIte, blPushes,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, List.cons_append, List.nil_append]
      rw [blFold_term lens chi, blFold_disc hl d _ false st]
      simp
  | .bend X, n, c, st => by
      simp [Disc.stoks, blStep, blPushes]
  | .pairing d L Y R pp, n, c, st => by
      simp only [Disc.stoks, List.foldl_cons, blStep, ↓reduceIte, blPushes, show (4 : ℕ) ≠ 0 by omega,
        show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, List.cons_append, List.nil_append]
      rw [blFold_disc hl d _ false st]
      simp [sFrontLen]
  | .bendFront q d X, n, c, st => by
      simp only [Disc.stoks, List.foldl_cons, blStep, ↓reduceIte, blPushes, show (5 : ℕ) ≠ 0 by omega,
        show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 4 by omega, List.cons_append,
        List.nil_append]
      rw [blFold_disc hl d _ false st]
      simp

/-- **The pass adds the length of the front of a construction (C1)**, when counted. -/
theorem blFold_body (hl : ∀ w, wlenL lens w = sWLen Cat ws w) : ∀ (b : SBody P) (n : ℕ) (c : Bool) (st : List (ℕ × Bool)),
    (Body.stoks Cat ws b).foldl (blStep lens) (n, (1, c) :: st) = (n + (if c then sBodyFrontLen Cat ws b else 0), st)
  | .nil, n, c, st => by simp [Body.stoks, blStep, sBodyFrontLen]
  | .disc d r, n, c, st => by
      simp only [Body.stoks, List.foldl_cons, List.foldl_append, blStep, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [blFold_disc hl d _ c _, blFold_body hl r _ c st]
      cases c <;> simp [sBodyFrontLen, Nat.add_assoc]
  | .leg w r, n, c, st => by
      simp only [Body.stoks, List.foldl_cons, blStep, show (1 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 7 by omega,
        ↓reduceIte, List.headD_cons]
      rw [blFold_body hl r _ c st]
      cases c <;> simp [sBodyFrontLen, hl, Nat.add_assoc]
end

end SymPlGH.Paper.Section14Record
