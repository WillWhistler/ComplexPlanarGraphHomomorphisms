module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainLaw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledGlue

/-!
# The plain roles read at their tags and at the labels of their faces

See Lemma 17.27. A line swap and a collected
block act on strands that were last read by readers. Their programs are preceded by the reader slots of their
input words, one letter per strand: the readers of a line (`strandReaders`), and on the sort strands the grade readers
(`gradeReaders`), read at the first tag of the configuration (the last reader of the sort wire), to which the input
resolution is folded back through the plain roles Lemma 17.27.

Every entry of such a program is drawn at a face of the coupon, given by the wires crossed from its left face
(`FaceSteps`), and its letter is read with the slot matrices at the label of that face (`faceLabel`, `progMovesT`): a
line steps the label by its permutation, the sort wire by the action of the transition of the first tag. A line takes
the coordinate of its labels: the first two reader slots of a line letter read it at the label of the face of the
input, the last two (`lineMarks`) at the label of the face of the output, so a line crossing a wire changes its
coordinate with its labels. The cups of a block are drawn at the faces after the lines before them (`lineCupsT`). The
programs of the other roles are unchanged, at the left face (`roleProgT_of_not_plain`).

Over the closed tables these give the strand matrices of the atoms at a label (`atomMatAtP`) and, with the law of
`fibreLawP` at the permutations of the labels, the labelled strand matrices `compiledMLP` (the strand matrix of an atom
at the label of its left face where the law takes the input path to the output path, zero elsewhere). Away from the
plain roles they are the labelled strand matrices `compiledML` (`compiledMLP_eq`), so labelled frames with reflections
of those atoms carry over (`AtomFramesL.congrM`). The kernel of a role atom is the program of the role at its faces
(`roleAtom_kernelP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## The programs -/

section Programs

variable {N L C D : ℕ} [NeZero D] (letterOf : CompiledLetter N → Fin L) {W : Type} (words : W → List (LineLetter N))
  (blockC : W → Fin C)

/-- **The reader slots of a letter on its strands** from a position: one reader letter per strand. -/
def strandReaders (pos : ℕ) (a : Fin L) (m : ℕ) :
    List (LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C)) :=
  (List.range m).map fun j => slotE 1 (pos + j) (Slot.reader a ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)

/-- **The grade reader slots of a sort letter on its strands** from a position: one grade reader letter per strand. -/
def gradeReaders (pos : ℕ) (a : Fin L) (m : ℕ) :
    List (LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C)) :=
  (List.range m).map fun j => slotE 1 (pos + j) (Slot.gradeReader a ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩)

/-- **The marks of a line letter on its two strands** from a position: its last two reader slots. -/
def lineMarks (pos : ℕ) (a : Fin L) : List (LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C)) :=
  [slotE 1 pos (Slot.reader a 2), slotE 1 (pos + 1) (Slot.reader a 3)]

/-- **The steps from the left face of a coupon to one of its faces**: the wires crossed, a line by its letter and the
sort wire by `none`. -/
abbrev FaceSteps (N : ℕ) := List (Option (LineLetter N))

/-- An entry of a program drawn at a face. -/
abbrev FacedEntry (N L C D : ℕ) := LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C) × FaceSteps N

/-- **The cups of the lines of a word**, the last line first, each drawn at the face after the lines before it. -/
def lineCupsT : FaceSteps N → List (LineLetter N) → List (FacedEntry N L C D)
  | _, [] => []
  | pre, b :: ws => lineCupsT (pre ++ [some b]) ws ++ [(slotE 2 0 (Slot.lineCup b), pre)]

/-- **The program of a role read at its tags, every entry drawn at its face**: a line swap reads its first line at
the left face, its second after the first, and marks the second at the left face and the first after the second; a
collected block reads the grade of its `A` at the left face and draws the cup of each line after the lines before it;
the other roles are drawn at the left face. -/
def roleProgT : CompiledRole N W → List (FacedEntry N L C D)
  | .swap ℓ ℓ' =>
      (strandReaders 0 (letterOf (CompiledLetter.ofLine ℓ)) 2).map (·, []) ++
        (strandReaders 2 (letterOf (CompiledLetter.ofLine ℓ')) 2).map (·, [some ℓ]) ++
        (roleProg words blockC (.swap ℓ ℓ')).map (·, []) ++
        (lineMarks 0 (letterOf (CompiledLetter.ofLine ℓ'))).map (·, []) ++
        (lineMarks 2 (letterOf (CompiledLetter.ofLine ℓ))).map (·, [some ℓ'])
  | .block w =>
      (gradeReaders 0 (letterOf .even) 2 ++
          [slotE 1 0 (Slot.blockA (blockC w) 0), slotE 1 1 (Slot.blockA (blockC w) 1)]).map (·, []) ++
        lineCupsT [] (words w)
  | k => (roleProg words blockC k).map (·, [])

/-- **The program of a role read at its tags.** -/
def roleProgP (k : CompiledRole N W) : List (LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C)) :=
  (roleProgT (D := D) letterOf words blockC k).map Prod.fst

/-- The first components of the line cups. -/
theorem lineCupsT_fst : ∀ (pre : FaceSteps N) (ws : List (LineLetter N)),
    (lineCupsT (L := L) (C := C) (D := D) pre ws).map Prod.fst = ws.reverse.map fun b => slotE 2 0 (Slot.lineCup b)
  | _, [] => rfl
  | pre, b :: ws => by simp [lineCupsT, lineCupsT_fst (pre ++ [some b]) ws]

/-- The tag program of a non-plain role. -/
theorem roleProgT_of_not_plain {k : CompiledRole N W} (hk : isPlain k = false) :
    roleProgT (D := D) letterOf words blockC k = (roleProg words blockC k).map (·, []) := by
  cases k <;> simp_all [isPlain, roleProgT]

/-- The plain program of a non-plain role. -/
theorem roleProgP_of_not_plain {k : CompiledRole N W} (hk : isPlain k = false) :
    roleProgP (D := D) letterOf words blockC k = roleProg words blockC k := by
  simp [roleProgP, roleProgT_of_not_plain letterOf words blockC hk, List.map_map, Function.comp_def]

variable {G : Type} [CommGroup G] [DecidableEq G] {n sd : ℕ} [NeZero sd]
  (crd : G × Fin n ↪ Fin sd) {K : Type} [Field K] (trs : SlotKey N → Config D → G × G × G)
    (fr : Slot N L C → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) K)
  (frR : Slot N L C → Fin D → G → Matrix (Fin n) (Fin n) K)
  (frSh : Slot N L C → Config D → ZMod 2) (plainM : Slot N L C → Matrix (Fin sd) (Fin sd) K)

/-- **The moves of the reader slots of a letter**: the reader letters at the first tag on its strands. -/
theorem progMoves_strandReaders (pos : ℕ) (a : Fin L) (m : ℕ) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (strandReaders (C := C) pos a m) τ =
      (List.range m).map fun j => Move.mat (pos + j)
        (readerL crd fun h => frR (.reader a ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) := by
  simp only [progMoves, strandReaders, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader]

/-- **The moves of the grade reader slots of a letter**: the grade reader letters at the first tag on its strands. -/
theorem progMoves_gradeReaders (pos : ℕ) (a : Fin L) (m : ℕ) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (gradeReaders (C := C) pos a m) τ =
      (List.range m).map fun j => Move.mat (pos + j)
        (readerL crd fun h => frR (.gradeReader a ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) := by
  simp only [progMoves, gradeReaders, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader]

/-- **The moves of the marks of a line letter**: its last two reader letters at the first tag on its strands. -/
theorem progMoves_lineMarks (pos : ℕ) (a : Fin L) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (lineMarks (C := C) pos a) τ =
      (List.range 2).map fun j => Move.mat (pos + j)
        (readerL crd fun h => frR (.reader a ⟨(j + 2) % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) := by
  simp only [progMoves, lineMarks, List.map_cons, List.map_nil]
  rw [progMoves_slotE, progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader, List.range_succ]

/-- The moves of a concatenated program are the concatenated moves. -/
theorem progMoves_append (P Q : List (LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C))) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (P ++ Q) τ =
      progMoves crd trs fr frR frSh plainM P τ ++ progMoves crd trs fr frR frSh plainM Q τ := by
  simp [progMoves]

end Programs

/-! ## The labels of the faces -/

section Faces

variable {G : Type} [CommGroup G] {N D : ℕ} (tagTr : Fin D → G) {J₀ : Type} [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)

/-- **The step of a wire crossed to reach a face**: a line by its permutation of the labels, the sort wire by the action
of the transition of the first tag. -/
def crossedStep (τ : Config D) : Option (LineLetter N) → Equiv.Perm J₀
  | none => MulAction.toPerm (tagTr τ.1)
  | some ℓ => lineR ℓ

/-- **The label of a face of a coupon** at a configuration, from the label of its left face. -/
def faceLabel (τ : Config D) (l : J₀) (f : FaceSteps N) : J₀ := f.foldl (fun x s => crossedStep tagTr lineR τ s • x) l

/-- The face label after no steps is the starting label. -/
@[simp] theorem faceLabel_nil (τ : Config D) (l : J₀) : faceLabel tagTr lineR τ l [] = l := rfl

/-- The face label after concatenated face steps. -/
theorem faceLabel_append (τ : Config D) (l : J₀) (f f' : FaceSteps N) :
    faceLabel tagTr lineR τ l (f ++ f') = faceLabel tagTr lineR τ (faceLabel tagTr lineR τ l f) f' := by
  simp [faceLabel, List.foldl_append]

/-- The face label after one line step is the transported label. -/
@[simp] theorem faceLabel_line (τ : Config D) (l : J₀) (ℓ : LineLetter N) :
    faceLabel tagTr lineR τ l [some ℓ] = lineR ℓ l := rfl

/-- After a sort step, the face label is transported by the tag `tagTr τ.1`. -/
@[simp] theorem faceLabel_sort (τ : Config D) (l : J₀) :
    faceLabel (N := N) tagTr lineR τ l [none] = tagTr τ.1 • l := rfl

end Faces

/-- **The lines of a word with the labels of their left faces**, from a label, each line stepping the label. -/
def pairsFrom {β Gl J₀ : Type} [_root_.Group Gl] [MulAction Gl J₀] (step : β → Gl) (x : J₀) : List β → List (β × J₀)
  | [] => []
  | b :: bs => (b, x) :: pairsFrom step (step b • x) bs

/-! ## The labelled strand matrices of the compiled atoms -/

section Atoms

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The moves of a program drawn at faces**: every letter read with the slot matrices at the label of its face. -/
def progMovesT (P : List (FacedEntry N T.letters T.signature.coupons d)) (τ : Config d) (l : J₀) :
    List (Move Lp.K sd) :=
  P.map fun e => (localMove
    (strandTab crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τ l e.2)) (frAt frL (faceLabel tagTr lineR τ l e.2))
      (frRAt frRL (faceLabel tagTr lineR τ l e.2)) (frShAt frSh (faceLabel tagTr lineR τ l e.2)) (plainAt plainML
          (faceLabel tagTr lineR τ l e.2)))
    (strandTabOf crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τ l e.2)) (frAt frL (faceLabel tagTr lineR τ l e.2))
      (frRAt frRL (faceLabel tagTr lineR τ l e.2)) (frShAt frSh (faceLabel tagTr lineR τ l e.2)) (plainAt plainML
          (faceLabel tagTr lineR τ l e.2))) τ e.1).1

/-- The tagged moves of a concatenated program are the concatenated moves. -/
theorem progMovesT_append (P Q : List (FacedEntry N T.letters T.signature.coupons d)) (τ : Config d) (l : J₀) :
    progMovesT tagTr lineR trXL crd frL frRL frSh plainML (P ++ Q) τ l =
      progMovesT tagTr lineR trXL crd frL frRL frSh plainML P τ l ++
        progMovesT tagTr lineR trXL crd frL frRL frSh plainML Q τ l := by
  simp [progMovesT]

/-- **Entries drawn at one face** move as the program with the slot matrices at the label of that face. -/
theorem progMovesT_at (P : List (LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) d)
    (slotCount N T.letters T.signature.coupons))) (f : FaceSteps N) (τ : Config d) (l : J₀) :
    progMovesT tagTr lineR trXL crd frL frRL frSh plainML (P.map (·, f)) τ l =
      progMoves crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τ l f)) (frAt frL (faceLabel tagTr lineR τ l f))
        (frRAt frRL (faceLabel tagTr lineR τ l f))
        (frShAt frSh (faceLabel tagTr lineR τ l f)) (plainAt plainML (faceLabel tagTr lineR τ l f)) P τ := by
  simp [progMovesT, progMoves, List.map_map, Function.comp_def]

/-- **The cups of the lines of a word drawn after the lines before them**: the cup of each line at the label of its
left face, the last line first. -/
theorem progMovesT_lineCups (τ : Config d) (l : J₀) : ∀ (pre : FaceSteps N) (ws : List (LineLetter N)),
    progMovesT tagTr lineR trXL crd frL frRL frSh plainML (lineCupsT pre ws) τ l =
      (pairsFrom lineR (faceLabel tagTr lineR τ l pre) ws).reverse.map fun p =>
        Move.cup 0 (plainML (Slot.lineCup p.1) p.2)
  | _, [] => rfl
  | pre, b :: ws => by
    rw [lineCupsT, progMovesT_append, progMovesT_lineCups τ l (pre ++ [some b]) ws, faceLabel_append]
    simp only [pairsFrom, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, faceLabel_line]
    congr 1
    simp only [progMovesT, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [progMoves_slotE]
    simp [tabLetter, Slot.Plain]

/-- The program of a coupon read at its tags, every entry at its face. -/
def couponLSPT (c : Fin T.signature.coupons) : List (FacedEntry N T.letters T.signature.coupons d) :=
  roleProgT ρ.letter ρ.words (fun w => ρ.coupon (.block w)) (roleOf c)

/-- The program of a coupon read at its tags. -/
def couponLSP (c : Fin T.signature.coupons) :
    List (LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) d)
      (slotCount N T.letters T.signature.coupons)) :=
  (couponLSPT ρ roleOf (d := d) c).map Prod.fst

/-- **The program of a coupon read at its tags, over the closed tables.** -/
def couponLCP (c : Fin T.signature.coupons) : List (LocalEntry (closedSlotLetters N T d) (closedSlots N T)) :=
  (couponLSP ρ roleOf (d := d) c).map closeEntry

/-- **The faces of the entries of the program of a coupon.** -/
def couponFaces (c : Fin T.signature.coupons) : List (FaceSteps N) :=
  (couponLSPT ρ roleOf (d := d) c).map Prod.snd

/-- **The moves of an atom at a tuple of tags and a label**: the program of the coupon of its role read at its tags,
every letter at the label of its face, or the reader program at the label, over the closed tables. -/
def atomMovesP {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature)) : List (Move Lp.K sd) :=
  Fin.addCases (motive := fun _ => List (Move Lp.K sd))
    (fun c => (couponLSPT ρ roleOf c).map fun e => (localMove
      (strandTabC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2))
        (frAt frL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2))
        (frRAt frRL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2)) (frShAt frSh (faceLabel
            tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2))
        (plainAt plainML (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2)) σc)
      (strandTabOfC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2))
          (frAt frL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2))
          (frRAt frRL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2)) (frShAt frSh (faceLabel
              tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2))
        (plainAt plainML (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) a.2) l e.2)) σc)
      (refConfig (List.ofFn t, List.ofFn t) a.2) (closeEntry e.1)).1)
    (fun x => (readerLC ρ (D := d) x).map fun e => (localMove
      (strandTabC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l) σc)
      (strandTabOfC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l) σc)
      (refConfig (List.ofFn t, List.ofFn t) a.2) e).1) a.1

/-- **The strand matrix of an atom at a tuple of tags and a label**: the kernel of its moves. -/
def atomMatAtP {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature)) :
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K :=
  fun y x => kern par (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a)
    (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)

open Classical in
/-- **The labelled strand matrix of an atom of the compiled expression, the plain roles read at their tags and faces**:
its strand matrix at the label of its left face where the law takes the input path to the output path, zero
elsewhere. -/
def compiledMLP {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1)) :
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders T.signature).input a.1)) Lp.K :=
  if fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q then
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a
  else 0

/-- Along paths satisfying the law, the plain labelled matrix is the compiled one. -/
theorem compiledMLP_of_law {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    {p : Path J₀ ((withReaders T.signature).input a.1)} {q : Path J₀ ((withReaders T.signature).output a.1)}
    (h : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q) :
    compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q =
      atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a := by
  classical
  unfold compiledMLP
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Along paths not satisfying the law, the plain labelled matrix vanishes. -/
theorem compiledMLP_of_not {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    {p : Path J₀ ((withReaders T.signature).input a.1)} {q : Path J₀ ((withReaders T.signature).output a.1)}
    (h : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q) :
    compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a p q = 0 := by
  classical
  unfold compiledMLP
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- **Away from the plain roles the strand matrices are those of the programs.** -/
theorem atomMatAtP_eq {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature))
    (ha : NotPlainAtom roleOf a) :
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a =
      atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a := by
  obtain ⟨i, r⟩ := a
  funext y x
  simp only [atomMatAtP, atomMatAt, atomMat, matWithReaders]
  congr 1
  induction i using Fin.addCases with
  | left c =>
    rw [progAt_withReaders_coupon]
    simp only [atomMovesP, Fin.addCases_left, couponLSPT]
    rw [roleProgT_of_not_plain _ _ _ (ha c rfl)]
    simp [couponLC, couponLS, List.map_map, Function.comp_def]
  | right x => rw [progAt_withReaders_reader]; simp [atomMovesP, List.map_map, Function.comp_def]

/-- **Away from the plain roles the labelled strand matrices are those of the programs and law.** -/
theorem compiledMLP_eq {kt : ℕ} (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (ha : NotPlainAtom roleOf a) :
    compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a =
      compiledML ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a := by
  funext p q
  unfold compiledMLP compiledML
  rw [fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ a ha,
    atomMatAtP_eq ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a ha]

/-- **The kernel of the coupon of a role read at its tags** is the program of the role at its faces, with the slot
matrices at the labels of the faces. -/
theorem roleAtom_kernelP (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) {kt : ℕ} (t : Fin kt → Fin d)
    (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (x' : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) :
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l (Fin.castAdd T.letters (ρ.coupon k),
        refs) y x' =
      kern par (progMovesT tagTr lineR trXL crd frL frRL frSh plainML
        (roleProgT ρ.letter ρ.words (fun w => ρ.coupon (.block w)) k) (refConfig (List.ofFn t, List.ofFn t) refs) l)
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x') := by
  simp only [atomMatAtP, atomMovesP, Fin.addCases_left, couponLSPT, hinj, progMovesT]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [localMove_mapEntry closeLetter (closedKind false false) _ _ _ _
    (strandTabC_close crd _ _ _ (frShAt frSh _) _ σc)
    (strandTabOfC_close crd _ _ _ (frShAt frSh _) _ σc)]

end Atoms

end Ribbon

/-! ## Labelled frames along equal strand matrices -/

section Congr

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {n : ℕ} {σ' : Fin n → ι} {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ}
  {e : Fin d ≃ Fin Dp} {sd : ℕ} [NeZero sd] {s : Fin n → ℕ} {σ : P.K →+* P.K}

/-- **Labelled frames with reflections of a set of atoms carry over to strand matrices equal on the set.** -/
def AtomFramesL.congrM {A : Type} {inp out : A → List (Fin n)} {S : Set A} {k : ℕ}
    {M M' : (Fin k → Fin d) → ∀ a, Path J₀ (inp a) → Path J₀ (out a) →
      Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (h : ∀ t, ∀ a ∈ S, M t a = M' t a) (Fr : AtomFramesL Φ C σ' P κ e s σ S k M W) :
    AtomFramesL Φ C σ' P κ e s σ S k M' W where
  toAtomRelL := { Fr.toAtomRelL with
    rel := fun t a ha p q hpq => by rw [← h t a ha]; exact Fr.rel t a ha p q hpq }
  relR t a ha q p hpq := by rw [← h t a ha]; exact Fr.relR t a ha q p hpq

end Congr

end SymPlGH.Evaluation.Ordinary.TypedRecord
