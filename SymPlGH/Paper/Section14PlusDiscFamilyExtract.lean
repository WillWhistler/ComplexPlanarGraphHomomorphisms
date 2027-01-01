module

public import SymPlGH.Paper.Section14PlusDiscFamilyTokens

/-!
# The pruned family of a symbolic disc read off its tokens (Lemma 14.36)

The tokens of a symbolic disc are in prefix order, and so is its pruned family (a disc before the discs inside it).
One pass over the tokens with a stack of the parts still expected (a disc at a position, a construction (C1) at a
position, a composite) lists the entries of the discs at their positions (`mStep`); a pairing marked by the readout
test has the disc it pairs skipped, the discs inside that one kept. The pass lists the entries of the pruned family
in reverse order (`mFold_disc`), where the positions are cut at a bound `Bd` at least four times the number of tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData}

/-- **A raw entry**: the construction, the port, the position and the expressions of the local tensors of a disc. -/
abbrev REntry (P : PlusData) : Type := ℕ × List SItem × List Step × List (CExpr P.R.signature)

/-- **A part still expected**: a disc (`0`), a construction (C1) (`1`) or a composite (`2`), at a position, and for a
disc whether its own entry is skipped. -/
abbrev MFrame : Type := ℕ × List Step × Bool

/-- The state of the pass: the entries so far (the last first) and the parts still expected. -/
abbrev MState (P : PlusData) : Type := List (REntry P) × List MFrame

/-- A position with steps added, cut at `Bd`. -/
def posAdd (Bd : ℕ) (pos s : List Step) : List Step := (pos ++ s).take Bd

variable (leafOf : List SItem → Bool) (Bd : ℕ)

/-- **One step of the pass.** -/
def mStep (s : MState P) (t : DTok P) : MState P :=
  match s.2 with
  | [] => s
  | (k, pos, skip) :: st =>
      if k = 0 then
        if t.1 = 0 then (if skip then s.1 else (t.1, t.2.1.headD [], pos.take Bd, t.2.2.2.1) :: s.1, (1, pos.take Bd, false) :: st)
        else if t.1 = 1 then (if skip then s.1 else (t.1, t.2.1.headD [], pos.take Bd, t.2.2.2.1) :: s.1,
          (2, [], false) :: (1, posAdd Bd pos [Step.compR], false) :: st)
        else if t.1 = 2 then (if skip then s.1 else (t.1, t.2.1.headD [], pos.take Bd, t.2.2.2.1) :: s.1,
          (2, [], false) :: (0, posAdd Bd pos [Step.compR, Step.compR, Step.tens_r, Step.tens_l], false) :: st)
        else if t.1 = 4 then (if skip then s.1 else (t.1, t.2.1.headD [], pos.take Bd, t.2.2.2.1) :: s.1,
          (0, posAdd Bd pos [Step.compL], leafOf (t.2.1.getD 2 [])) :: st)
        else if t.1 = 5 then (if skip then s.1 else (t.1, t.2.1.headD [], pos.take Bd, t.2.2.2.1) :: s.1,
          (0, posAdd Bd pos [Step.compR, Step.tens_l], false) :: st)
        else (if skip then s.1 else (t.1, t.2.1.headD [], pos.take Bd, t.2.2.2.1) :: s.1, st)
      else if k = 1 then
        if t.1 = 7 then (s.1, (0, posAdd Bd pos [Step.tens_l], false) :: (1, posAdd Bd pos [Step.tens_r], false) :: st)
        else if t.1 = 8 then (s.1, (1, posAdd Bd pos [Step.tens_r], false) :: st)
        else (s.1, st)
      else
        if t.1 = 11 ∨ t.1 = 12 then (s.1, (2, [], false) :: (2, [], false) :: st) else (s.1, st)

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The raw entry of a symbolic disc at a position. -/
def rEntry (d : SDisc P) (pos : List Step) : REntry P := (discTag d, d.port, pos, sDiscLocals d)

variable (sleaf : SDisc P → Bool)

/-- The raw entries of the pruned family of a symbolic disc, at a position. -/
def famR (pos : List Step) (d : SDisc P) : List (REntry P) :=
  (discPrunedFamily sleaf d).map fun e => rEntry e.1 (pos ++ e.2)

/-- The raw entries of the pruned families of a symbolic construction (C1), at a position. -/
def bodyFamR (pos : List Step) (b : SBody P) : List (REntry P) :=
  (bodyPrunedFamily sleaf b).map fun e => rEntry e.1 (pos ++ e.2)

variable {leafOf Bd Cat ws sleaf}

theorem posAdd_eq {pos s : List Step} (h : pos.length + s.length ≤ Bd) : posAdd Bd pos s = pos ++ s := by
  unfold posAdd; rw [List.take_of_length_le (by simp; omega)]

/-- **A composite is passed over.** -/
theorem mFold_term : ∀ (t : STerm P) (o : List (REntry P)) (p : List Step) (f : Bool) (st : List MFrame),
    (Term.stoks t).foldl (mStep leafOf Bd) (o, (2, p, f) :: st) = (o, st)
  | .atom _, o, p, f, st => by simp [Term.stoks, mStep]
  | .ident _, o, p, f, st => by simp [Term.stoks, mStep]
  | .comp g h, o, p, f, st => by
      simp only [Term.stoks, List.foldl_cons, List.foldl_append]
      simp only [mStep, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, true_or, ↓reduceIte]
      rw [mFold_term g, mFold_term h]
  | .tensor g h, o, p, f, st => by
      simp only [Term.stoks, List.foldl_cons, List.foldl_append]
      simp only [mStep, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, or_true, ↓reduceIte]
      rw [mFold_term g, mFold_term h]

theorem map_shift_cons (l : List (SDisc P × List Step)) (pos : List Step) (q : List Step) :
    ((l.map fun e => (e.1, q ++ e.2)).map fun e => rEntry e.1 (pos ++ e.2)) =
      l.map fun e => rEntry e.1 ((pos ++ q) ++ e.2) := by
  simp [List.map_map, Function.comp_def, List.append_assoc]

theorem take_of_le {pos : List Step} (h : pos.length ≤ Bd) : pos.take Bd = pos := List.take_of_length_le h

variable (hleaf : ∀ (d : SDisc P) L Y R pp, sleaf (.pairing d L Y R pp) = leafOf Y)
include hleaf

mutual
/-- **The pass over the tokens of a symbolic disc lists the entries of its pruned family**, the last first, the own
entry skipped when asked. -/
theorem mFold_disc : ∀ (d : SDisc P) (o : List (REntry P)) (pos : List Step) (skip : Bool) (st : List MFrame),
    pos.length + 4 * (Disc.stoks Cat ws d).length ≤ Bd →
    (Disc.stoks Cat ws d).foldl (mStep leafOf Bd) (o, (0, pos, skip) :: st) =
      ((if skip then (famR sleaf pos d).tail else famR sleaf pos d).reverse ++ o, st)
  | .local p none b, o, pos, skip, st, hB => by
      simp only [Disc.stoks, List.length_cons] at hB
      simp only [Disc.stoks, List.foldl_cons, mStep, ↓reduceIte, take_of_le (show pos.length ≤ Bd by omega)]
      rw [mFold_body b _ pos false st (by omega)]
      cases skip <;> simp [famR, discPrunedFamily, rEntry, discTag, sDiscLocals, Disc.port, bodyFamR]
  | .local p (some l) b, o, pos, skip, st, hB => by
      simp only [Disc.stoks, List.length_cons, List.length_append] at hB
      have hl : 1 ≤ (Term.stoks l).length := by cases l <;> simp [Term.stoks]
      simp only [Disc.stoks, List.foldl_cons, List.foldl_append, mStep, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        ↓reduceIte, take_of_le (show pos.length ≤ Bd by omega)]
      rw [mFold_term, posAdd_eq (by simp; omega), mFold_body b _ _ false st (by simp; omega)]
      cases skip <;> simp [famR, discPrunedFamily, rEntry, discTag, sDiscLocals, Disc.port, bodyFamR,
        List.map_map, Function.comp_def, List.append_assoc]
  | .wrap p X chi d, o, pos, skip, st, hB => by
      simp only [Disc.stoks, List.length_cons, List.length_append] at hB
      have hl : 1 ≤ (Term.stoks chi).length := by cases chi <;> simp [Term.stoks]
      simp only [Disc.stoks, List.foldl_cons, List.foldl_append, mStep, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, ↓reduceIte, take_of_le (show pos.length ≤ Bd by omega)]
      rw [mFold_term, posAdd_eq (by simp; omega), mFold_disc d _ _ false st (by simp; omega)]
      cases skip <;> simp [famR, discPrunedFamily, rEntry, discTag, sDiscLocals, Disc.port,
        List.map_map, Function.comp_def, List.append_assoc]
  | .bend X, o, pos, skip, st, hB => by
      simp only [Disc.stoks, List.length_cons, List.length_nil] at hB
      simp only [Disc.stoks, List.foldl_cons, List.foldl_nil, mStep, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 5 by omega,
        ↓reduceIte, ↓reduceIte, take_of_le (show pos.length ≤ Bd by omega)]
      cases skip <;> simp [famR, discPrunedFamily, rEntry, discTag, sDiscLocals, Disc.port]
  | .pairing d L Y R pp, o, pos, skip, st, hB => by
      simp only [Disc.stoks, List.length_cons] at hB
      simp only [Disc.stoks, List.foldl_cons, mStep, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, ↓reduceIte, ↓reduceIte, take_of_le (show pos.length ≤ Bd by omega)]
      rw [posAdd_eq (by simp; omega)]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [mFold_disc d _ _ _ st (by simp; omega)]
      have hlf := hleaf d L Y R pp
      cases skip <;> cases hY : leafOf Y <;>
        simp [famR, discPrunedFamily, rEntry, discTag, sDiscLocals, Disc.port, hlf, hY, List.map_map,
          Function.comp_def, List.append_assoc, List.map_tail]
  | .bendFront q d X, o, pos, skip, st, hB => by
      simp only [Disc.stoks, List.length_cons] at hB
      simp only [Disc.stoks, List.foldl_cons, mStep, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
        show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte, ↓reduceIte,
        take_of_le (show pos.length ≤ Bd by omega)]
      rw [posAdd_eq (by simp; omega), mFold_disc d _ _ false st (by simp; omega)]
      cases skip <;> simp [famR, discPrunedFamily, rEntry, discTag, sDiscLocals, Disc.port,
        List.map_map, Function.comp_def, List.append_assoc]

/-- **The pass over the tokens of a symbolic construction (C1) lists the entries of its pruned families.** -/
theorem mFold_body : ∀ (b : SBody P) (o : List (REntry P)) (pos : List Step) (f : Bool) (st : List MFrame),
    pos.length + 4 * (Body.stoks Cat ws b).length ≤ Bd →
    (Body.stoks Cat ws b).foldl (mStep leafOf Bd) (o, (1, pos, f) :: st) = ((bodyFamR sleaf pos b).reverse ++ o, st)
  | .nil, o, pos, f, st, _ => by
      simp [Body.stoks, mStep, bodyFamR, bodyPrunedFamily]
  | .disc d r, o, pos, f, st, hB => by
      simp only [Body.stoks, List.length_cons, List.length_append] at hB
      have hd : 1 ≤ (Disc.stoks Cat ws d).length := by
        rcases d with ⟨p, _ | l, b⟩ | _ | _ | _ | _ <;> simp [Disc.stoks]
      have hr : 1 ≤ (Body.stoks Cat ws r).length := by cases r <;> simp [Body.stoks]
      simp only [Body.stoks, List.foldl_cons, List.foldl_append, mStep, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        ↓reduceIte]
      rw [posAdd_eq (by simp; omega), posAdd_eq (by simp; omega), mFold_disc d _ _ false _ (by simp; omega),
        mFold_body r _ _ false st (by simp; omega)]
      simp [bodyFamR, famR, bodyPrunedFamily, List.map_map, Function.comp_def, List.append_assoc]
  | .leg w r, o, pos, f, st, hB => by
      simp only [Body.stoks, List.length_cons] at hB
      simp only [Body.stoks, List.foldl_cons, mStep, show (1 : ℕ) ≠ 0 by omega, show (8 : ℕ) ≠ 7 by omega,
        ↓reduceIte, ↓reduceIte]
      rw [posAdd_eq (by simp; omega), mFold_body r _ _ false st (by simp; omega)]
      simp [bodyFamR, bodyPrunedFamily, List.map_map, Function.comp_def, List.append_assoc]
end

end SymPlGH.Paper.Section14Record
