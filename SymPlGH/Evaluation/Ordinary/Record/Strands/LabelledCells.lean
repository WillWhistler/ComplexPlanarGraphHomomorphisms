module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCompiler
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainGlue

/-!
# The letters of the labelled template of the compiled expression

See Lemma 17.27. The labels step across the wires by a group
acting on them. A code is read as the unit or as the step of its line (`codeTrOf`). The label references of a role step
the labels as its law prescribes (`outLabs_steps`). The law of an atom at a configuration and an input path (`AdmAt`) is
checked at the label of the left face and the first two input wires (`lawChk`).

The programs of the roles read at their tags have the strand widths of their words (`roleProgP_range`), and two moves
of the same kind on the same slot act on the same widths (`SameSlot`, `inRange_widthOut_of_sameSlot`).

The letters of the labelled template are the identity, the zero letter, and the letters of the closed slot tables at
every configuration and label (`TabLc`). An entry of a program is keyed by its slot and its position in the program
(`keyE`), and the labelled table gives the letter of its slot at the label of the face where the entry is drawn when
the check passes, the zero letter where it fails (`cellLc`, `tabLabc`). The programs over these letters are those of the
closed tables with every untabled letter read as the identity, since the untabled entries are crossings (`couponLLc`,
`readerLLc`, `CrossPlain`). Where the check passes the move of a keyed entry is that of the closed strand data at the
label of its face (`localMoveL_key_pass`); where it fails a tabled move has the zero letter (`localMoveL_key_fail`).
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

/-! ## Codes and label steps -/

section Codes

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} (lineS : LineLetter N → Gl)

/-- **The step of a code**: the unit, or the step of its line. -/
def codeTrOf (c : Fin (1 + 2 * N)) : Gl :=
  if h : c.val = 0 then 1 else lineS (⟨(c.val - 1) / 2, by have := c.isLt; omega⟩, decide ((c.val - 1) % 2 = 1))

/-- The code transport of the unit code is trivial. -/
theorem codeTrOf_unit : codeTrOf lineS unitTrCode = 1 := by
  simp [codeTrOf, unitTrCode]

/-- The code transport of a line code is the line transport. -/
theorem codeTrOf_line (ℓ : LineLetter N) : codeTrOf lineS (lineTrCode ℓ) = lineS ℓ := by
  obtain ⟨r, b⟩ := ℓ
  have h0 : (lineTrCode (N := N) (r, b)).val ≠ 0 := by simp [lineTrCode]
  have h1 : ((lineTrCode (N := N) (r, b)).val - 1) / 2 = r.val := by
    cases b
    · simp [lineTrCode]
    · simp [lineTrCode]; omega
  have h2 : decide (((lineTrCode (N := N) (r, b)).val - 1) % 2 = 1) = b := by
    cases b
    · simp [lineTrCode]
    · simp [lineTrCode]
  unfold codeTrOf
  simp only [h0, ↓reduceDIte]
  congr 1
  exact Prod.ext (Fin.ext h1) h2

variable {D : ℕ} [NeZero D] (tagS : Fin D → Gl) (zz : List (Fin D) × List (Fin D))

/-- The label step of a tag label reference. -/
@[simp] theorem labStep_tagLab (r : TagRef) :
    labStep tagS (codeTrOf lineS) (refLab zz (tagLab r : LabRef (1 + 2 * N))) = tagS (refTag zz r) := by
  simp [labStep, labTr, refLab, tagLab]

/-- The label step of a code label reference. -/
@[simp] theorem labStep_codeLab (c : Fin (1 + 2 * N)) :
    labStep tagS (codeTrOf lineS) (refLab (D := D) zz (codeLab c)) = codeTrOf lineS c := by
  simp [labStep, labTr, refLab, codeLab]

/-- **The label references of a word step the labels as the constraints of the word prescribe**, the unit where
nothing is prescribed. -/
theorem wordLabs_steps : ∀ (ts : List TagRef) (w : List (CompiledLetter N)),
    (wordLabs ts w).1.map (fun r => labStep tagS (codeTrOf lineS) (refLab zz r)) =
        (wordCs lineS (ts.map fun r => tagS (refTag zz r)) w).1.map (fun c => c.getD 1) ∧
      (wordLabs ts w).2.map (fun r => tagS (refTag zz r)) = (wordCs lineS (ts.map fun r => tagS (refTag zz r)) w).2
  | ts, [] => ⟨rfl, rfl⟩
  | ts, .line r d :: w => by
    obtain ⟨h1, h2⟩ := wordLabs_steps ts w
    simp only [wordLabs, wordCs, List.map_cons, h1, h2, labStep_codeLab, codeTrOf_line, Option.getD_some, and_self]
  | ts, .even :: w => by
    obtain ⟨h1, h2⟩ := wordLabs_steps ts.tail w
    rcases ts with _ | ⟨r, ts⟩
    · simp only [wordLabs, wordCs, List.map_nil, List.head?_nil, List.tail_nil] at h1 h2 ⊢
      simp [h1, h2, codeTrOf_unit]
    · simp only [wordLabs, wordCs, List.map_cons, List.head?_cons, List.tail_cons] at h1 h2 ⊢
      simp [h1, h2]
  | ts, .odd o :: w => by
    obtain ⟨h1, h2⟩ := wordLabs_steps ts.tail w
    rcases ts with _ | ⟨r, ts⟩
    · simp only [wordLabs, wordCs, List.map_nil, List.head?_nil, List.tail_nil] at h1 h2 ⊢
      simp [h1, h2, codeTrOf_unit]
    · simp only [wordLabs, wordCs, List.map_cons, List.head?_cons, List.tail_cons] at h1 h2 ⊢
      simp [h1, h2]

variable {W : Type} (words : W → List (LineLetter N))

/-- The tag references of a role. -/
theorem roleTagRefsP_map (k : CompiledRole N W) (refs : TagRefs) :
    (roleTagRefsP k refs).map (fun r => tagS (refTag zz r)) = roleTagsP tagS k (refConfig zz refs) := by
  unfold roleTagRefsP roleTagsP
  split_ifs <;> rfl

/-- **The output label references of a role step the labels as its law prescribes on its output**, the unit where
nothing is prescribed. -/
theorem outLabs_steps (k : CompiledRole N W) (refs : TagRefs) :
    (outLabs words k refs).map (fun r => labStep tagS (codeTrOf lineS) (refLab zz r)) =
      (roleCsP lineS tagS words k (refConfig zz refs)).2.map (fun c => c.getD 1) := by
  have h1 := (wordLabs_steps lineS tagS zz (roleTagRefsP k refs) k.input).2
  rw [roleTagRefsP_map] at h1
  have h2 := (wordLabs_steps lineS tagS zz (wordLabs (roleTagRefsP k refs) k.input).2 (k.output words)).1
  rw [h1] at h2
  exact h2

end Codes

/-! ## The law at a configuration -/

section Law

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (lineS : LineLetter N → Gl) {D : ℕ} [NeZero D] (tagS : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀]

/-- **The constraints of an atom of a given kind at a configuration.** -/
def atomCsAt (τ : Config D) (c : Fin (withReaders T.signature).coupons) : List (Option Gl) × List (Option Gl) :=
  Fin.addCases (motive := fun _ => List (Option Gl) × List (Option Gl))
    (fun c' => roleCsP lineS tagS ρ.words (roleOf c') τ) (fun x => readerCs tagS ρ x τ) c

/-- **The admissible pairs of label paths of an atom of a given kind at a configuration.** -/
def AdmAt (τ : Config D) (c : Fin (withReaders T.signature).coupons) (p : Path J₀ ((withReaders T.signature).input c))
    (q : Path J₀ ((withReaders T.signature).output c)) : Prop :=
  q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) ∧ StepsOK (atomCsAt ρ roleOf lineS tagS τ c).1 (lab p) ∧
    StepsOK (atomCsAt ρ roleOf lineS tagS τ c).2 (lab q)

open Classical in
/-- **The check of the law of an atom** at a configuration, from the label of its left face and its first two input
wires. -/
def lawChk (c : Fin (withReaders T.signature).coupons) (τ : Config D) (l : J₀) (v₀ v₁ : LabVal D (1 + 2 * N)) : Bool :=
  decide (∃ q, AdmAt ρ roleOf lineS tagS τ c
    (wiresPath tagS (codeTrOf lineS) l [v₀, v₁] (w := (withReaders T.signature).input c)) q)

end Law

/-! ## Moves of the same kind on the same slot -/

section Slots

variable {K K' : Type} [CommRing K] [CommRing K'] {d d' : ℕ} [NeZero d] [NeZero d']

/-- **Two moves of the same kind on the same slot.** -/
def SameSlot : Move K d → Move K' d' → Prop
  | .mat i _, .mat j _ => i = j
  | .cup i _, .cup j _ => i = j
  | .cap i _, .cap j _ => i = j
  | .cross i, .cross j => i = j
  | _, _ => False

/-- Moves on the same slot have the same output width. -/
theorem SameSlot.widthAfter_eq {μ : Move K d} {μ' : Move K' d'} (h : SameSlot μ μ') (L : ℕ) :
    widthAfter μ L = widthAfter μ' L := by
  cases μ <;> cases μ' <;> simp_all [SameSlot, widthAfter]

/-- Moves on the same slot are in range together. -/
theorem SameSlot.moveInRange_iff {μ : Move K d} {μ' : Move K' d'} (h : SameSlot μ μ') (L : ℕ) :
    MoveInRange μ L ↔ MoveInRange μ' L := by
  cases μ <;> cases μ' <;> simp_all [SameSlot, MoveInRange]

/-- **Programs of moves of the same kinds on the same slots** act on the same widths. -/
theorem inRange_widthOut_of_sameSlot : ∀ (P : List (Move K d)) (P' : List (Move K' d')),
    List.Forall₂ SameSlot P P' → ∀ L, (InRange P L ↔ InRange P' L) ∧ widthOut P L = widthOut P' L
  | [], [], _, _ => ⟨Iff.rfl, rfl⟩
  | μ :: P, μ' :: P', .cons h hP, L => by
    obtain ⟨h1, h2⟩ := inRange_widthOut_of_sameSlot P P' hP (widthAfter μ L)
    refine ⟨?_, ?_⟩
    · simp only [InRange]
      rw [h.moveInRange_iff, h1, h.widthAfter_eq]
    · simp only [widthOut]
      rw [h2, h.widthAfter_eq]

/-- **Unary moves on slots of a word** act on its strands and keep its width. -/
theorem inRange_mats (pos m L : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) K) (h : pos + m ≤ L) :
    InRange ((List.range m).map fun j => Move.mat (pos + j) (A j)) L ∧
      widthOut ((List.range m).map fun j => Move.mat (pos + j) (A j)) L = L := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.map_append]
    refine ⟨inRange_append _ _ _ h1 ?_, ?_⟩
    · rw [h2]; exact ⟨by simp [MoveInRange]; omega, trivial⟩
    · rw [widthOut_append, h2]; rfl

end Slots

/-! ## The strand widths of the programs read at their tags -/

section Shapes

variable {N L C D : ℕ} [NeZero D] (letterOf : CompiledLetter N → Fin L) {W : Type} (words : W → List (LineLetter N))
  (blockC : W → Fin C) {G : Type} [CommGroup G] [DecidableEq G] {n sd : ℕ} [NeZero sd]
  (crd : G × Fin n ↪ Fin sd) {K : Type} [Field K] (trs : SlotKey N → Config D → G × G × G)
  (fr : Slot N L C → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) K)
  (frR : Slot N L C → Fin D → G → Matrix (Fin n) (Fin n) K) (frSh : Slot N L C → Config D → ZMod 2)
  (plainM : Slot N L C → Matrix (Fin sd) (Fin sd) K)

/-- The program of a collected block read at its tags: the grade reader slots of its `A`, then its program. -/
theorem roleProgP_block (w : W) :
    roleProgP (D := D) letterOf words blockC (.block w) =
      gradeReaders 0 (letterOf .even) 2 ++ roleProg words blockC (.block w) := by
  simp [roleProgP, roleProgT, roleProg, lineCupsT_fst, List.map_map, Function.comp_def]

/-- **The program of a role read at its tags has the strand widths of its words.** -/
theorem roleProgP_range (k : CompiledRole N W) (τ : Config D) :
    InRange (progMoves crd trs fr frR frSh plainM (roleProgP (D := D) letterOf words blockC k) τ)
        (k.input.map ksOf).sum ∧
      widthOut (progMoves crd trs fr frR frSh plainM (roleProgP (D := D) letterOf words blockC k) τ)
        (k.input.map ksOf).sum = ((k.output words).map ksOf).sum := by
  have hcore := role_range crd trs fr frR frSh plainM words blockC k τ
  cases k with
  | swap ℓ ℓ' =>
    have e : roleProgP (D := D) letterOf words blockC (.swap ℓ ℓ') =
        strandReaders 0 (letterOf (CompiledLetter.ofLine ℓ)) 2 ++ strandReaders 2 (letterOf (CompiledLetter.ofLine ℓ')) 2 ++
          roleProg words blockC (.swap ℓ ℓ') ++ lineMarks 0 (letterOf (CompiledLetter.ofLine ℓ')) ++
          lineMarks 2 (letterOf (CompiledLetter.ofLine ℓ)) := by
      simp [roleProgP, roleProgT, List.map_map, Function.comp_def]
    have hin : ((CompiledRole.swap ℓ ℓ' : CompiledRole N W).input.map ksOf).sum = 4 := by
      simp [CompiledRole.input, CompiledLetter.ofLine, ksOf]
    have hout : (((CompiledRole.swap ℓ ℓ' : CompiledRole N W).output words).map ksOf).sum = 4 := by
      simp [CompiledRole.output, CompiledLetter.ofLine, ksOf]
    rw [hin, hout] at hcore ⊢
    rw [e, progMoves_append, progMoves_append, progMoves_append, progMoves_append, progMoves_strandReaders,
      progMoves_strandReaders, progMoves_lineMarks, progMoves_lineMarks]
    obtain ⟨r1, w1⟩ := inRange_mats 0 2 4 (fun j => readerL crd fun h => frR (.reader (letterOf (CompiledLetter.ofLine
        ℓ))
      ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) (by norm_num)
    obtain ⟨r2, w2⟩ := inRange_mats 2 2 4 (fun j => readerL crd fun h => frR (.reader
      (letterOf (CompiledLetter.ofLine ℓ')) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) (by norm_num)
    obtain ⟨r3, w3⟩ := inRange_mats 0 2 4 (fun j => readerL crd fun h => frR (.reader
      (letterOf (CompiledLetter.ofLine ℓ')) ⟨(j + 2) % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) (by norm_num)
    obtain ⟨r4, w4⟩ := inRange_mats 2 2 4 (fun j => readerL crd fun h => frR (.reader
      (letterOf (CompiledLetter.ofLine ℓ)) ⟨(j + 2) % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) (by norm_num)
    refine ⟨inRange_append _ _ _ (inRange_append _ _ _ (inRange_append _ _ _ (inRange_append _ _ _ r1
      (by rw [w1]; exact r2)) (by rw [widthOut_append, w1, w2]; exact hcore.1))
      (by rw [widthOut_append, widthOut_append, w1, w2, hcore.2]; exact r3))
      (by rw [widthOut_append, widthOut_append, widthOut_append, w1, w2, hcore.2, w3]; exact r4), ?_⟩
    rw [widthOut_append, widthOut_append, widthOut_append, widthOut_append, w1, w2, hcore.2, w3, w4]
  | block w =>
    have e := roleProgP_block (D := D) letterOf words blockC w
    have hin : ((CompiledRole.block w : CompiledRole N W).input.map ksOf).sum = 2 := by
      simp [CompiledRole.input, ksOf]
    rw [hin] at hcore ⊢
    rw [e, progMoves_append, progMoves_gradeReaders]
    obtain ⟨r1, w1⟩ := inRange_mats 0 2 2 (fun j => readerL crd fun h => frR (.gradeReader (letterOf .even)
      ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩) τ.1 h) (by norm_num)
    exact ⟨inRange_append _ _ _ r1 (by rw [w1]; exact hcore.1), by rw [widthOut_append, w1]; exact hcore.2⟩
  | root | copy | counit | split _ | cup _ | edge _ | cap _ | evenField _ | oddField _ _ | oddLeaf _ _
  | exch _ _ =>
    rw [roleProgP_of_not_plain _ _ _ rfl]
    exact hcore

/-- **Every entry of the program of a role is an entry of its program read at its tags.** -/
theorem mem_roleProgP_of_mem_roleProg (k : CompiledRole N W)
    (e : LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C)) (he : e ∈ roleProg words blockC k) :
    e ∈ roleProgP (D := D) letterOf words blockC k := by
  cases k with
  | swap ℓ ℓ' => simp [roleProgP, roleProgT, List.map_map, Function.comp_def, he]
  | block w =>
    rw [roleProgP_block]
    exact List.mem_append_right _ he
  | root | copy | counit | split _ | cup _ | edge _ | cap _ | evenField _ | oddField _ _ | oddLeaf _ _
  | exch _ _ =>
    rw [roleProgP_of_not_plain _ _ _ rfl]; exact he

end Shapes

/-! ## The letters and the table -/

section Letters

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)

/-- **The closed slot tables at a configuration and an enumerated label.** -/
def tabLLc (κ : Fin (closedSlots N T)) (τ : Config d) (j : Fin nJ) : Matrix (Fin sd) (Fin sd) Lp.K × ZMod 2 :=
  closedTab σc (slotTab crd (xTrs tagTr lineR trXL (eJ.symm j)) (frAt frL (eJ.symm j)) (frRAt frRL (eJ.symm j)) (frShAt
      frSh (eJ.symm j))
    (plainAt plainML (eJ.symm j))) κ τ

/-- The constant letters: the identity and the zero letter. -/
def constLc : Fin 2 → Matrix (Fin sd) (Fin sd) Lp.K := ![1, 0]

/-- **The letters of the labelled template.** -/
def TabLc : Fin (lettersOfL 2 (closedSlots N T) d nJ) → Matrix (Fin sd) (Fin sd) Lp.K :=
  TabOfL constLc (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)

/-- The zero letter. -/
def zeroLc : Fin (lettersOfL 2 (closedSlots N T) d nJ) := constOfL 1

/-- The table of the zero letter is zero. -/
theorem TabLc_zero : TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc (zeroLc (N := N) (T := T)) = 0 := by
  simp [TabLc, zeroLc, TabOfL_constOfL, constLc]

/-- The number of positions of the entries of the programs of the coupons. -/
def posBound : ℕ := (Finset.univ.sup fun c : Fin T.signature.coupons => (couponLSPT ρ roleOf (d := d) c).length) + 1

instance : NeZero (posBound ρ roleOf (d := d)) := ⟨by simp [posBound]⟩

/-- The positions of the coupon entries are below the position bound. -/
theorem lt_posBound (c : Fin T.signature.coupons) {i : ℕ} (hi : i < (couponLSPT ρ roleOf (d := d) c).length) :
    i < posBound ρ roleOf (d := d) := by
  have := Finset.le_sup (f := fun c : Fin T.signature.coupons => (couponLSPT ρ roleOf (d := d) c).length)
    (Finset.mem_univ c)
  simp only [posBound]
  omega

/-- **An entry keyed by its slot and its position.** -/
def keyE {m : ℕ} (i : ℕ) (e : LocalEntry m (closedSlots N T)) :
    LocalEntry m (closedSlots N T * posBound ρ roleOf (d := d)) :=
  (e.1, (e.2.1, finProdFinEquiv (e.2.2, ⟨i % posBound ρ roleOf (d := d), Nat.mod_lt _ (NeZero.pos _)⟩)))

/-- **The face where the entry at a position of the program of an atom of a given kind is drawn**: that of the entry of
a coupon, the left face for a reader. -/
def faceOf (c : Fin (withReaders T.signature).coupons) (i : ℕ) : FaceSteps N :=
  Fin.addCases (motive := fun _ => FaceSteps N) (fun c' => (couponFaces ρ roleOf (d := d) c').getD i [])
    (fun _ => []) c

/-- **The cell of the labelled template**: the letter of the slot of the entry at the label of the face where it is
drawn when the law passes, the zero letter elsewhere. -/
def cellLc (κ' : Fin (closedSlots N T * posBound ρ roleOf (d := d))) (c : Fin (withReaders T.signature).coupons)
    (τ : Config d) (l : J₀) (v₀ v₁ : LabVal d (1 + 2 * N)) : Fin (lettersOfL 2 (closedSlots N T) d nJ) × ZMod 2 :=
  if lawChk ρ roleOf lineR (tagSteps tagTr) c τ l v₀ v₁ then
    tabOfL (c := 2) (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (finProdFinEquiv.symm κ').1 τ
      (eJ (faceLabel tagTr lineR τ l (faceOf ρ roleOf (d := d) c (finProdFinEquiv.symm κ').2)))
  else (zeroLc, 0)

/-- **The labelled table of the compiled expression.** -/
def tabLabc : Fin (closedSlots N T * posBound ρ roleOf (d := d)) → Fin (withReaders T.signature).coupons →
    ConfigL d (1 + 2 * N) → Fin (lettersOfL 2 (closedSlots N T) d nJ) × ZMod 2 :=
  tabLab (tagSteps tagTr) (codeTrOf lineR) x₀ (cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc)

/-- Every letter of the closed tables, read in the labelled letters, as the identity. -/
def toLetterL : Fin (closedSlotLetters N T d) → Fin (lettersOfL 2 (closedSlots N T) d nJ) := fun _ => constOfL 0

/-- **The programs of the coupons over the labelled letters**, every entry keyed by its position. -/
def couponLLc (c : Fin T.signature.coupons) :
    List (LocalEntry (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))) :=
  (couponLCP ρ roleOf (d := d) c).mapIdx fun i e => keyE ρ roleOf i (mapEntry toLetterL id e)

/-- **The programs of the readers over the labelled letters.** -/
def readerLLc (x : Fin T.letters) :
    List (LocalEntry (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d))) :=
  (readerLC ρ (D := d) x).map fun e => keyE ρ roleOf 0 (mapEntry toLetterL id e)

/-! ### The untabled entries are crossings -/

/-- An entry whose letter is not read from a table is a crossing. -/
def CrossPlain {m R : ℕ} (e : LocalEntry m R) : Prop := e.2.1 = false → e.1.1 = 0

/-- The coupon entries are plain crossings. -/
theorem couponLCP_crossPlain (c : Fin T.signature.coupons) : ∀ e ∈ couponLCP ρ roleOf (d := d) c, CrossPlain e := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  have h : CrossPlain e' := by
    simp only [couponLSP, couponLSPT] at he'
    obtain ⟨⟨e₀, f⟩, hmem, rfl⟩ := List.mem_map.1 he'
    have key : ∀ x ∈ roleProgT (D := d) ρ.letter ρ.words (fun w => ρ.coupon (.block w)) (roleOf c), CrossPlain x.1 := by
      have hs : ∀ (kind : Fin 4) pos (sl : Slot N T.letters T.signature.coupons),
          CrossPlain (slotE (D := d) kind pos sl) := fun _ _ _ hb => absurd hb (by simp [slotE, tabEntry])
      have hc : ∀ pos, CrossPlain (crossE (N := N) (L := T.letters) (C := T.signature.coupons) (D := d) pos) :=
        fun _ _ => rfl
      have hR := roleProg_forall (D := d) ρ.words (fun w => ρ.coupon (.block w)) CrossPlain hs hc
      have hcups : ∀ (pre : FaceSteps N) (ws : List (LineLetter N)),
          ∀ x ∈ lineCupsT (L := T.letters) (C := T.signature.coupons) (D := d) pre ws, CrossPlain x.1 := by
        intro pre ws x hx
        have : x.1 ∈ (lineCupsT (L := T.letters) (C := T.signature.coupons) (D := d) pre ws).map Prod.fst :=
          List.mem_map_of_mem hx
        rw [lineCupsT_fst] at this
        obtain ⟨b, -, hb⟩ := List.mem_map.1 this
        rw [← hb]; exact hs _ _ _
      intro x hx
      cases hk : roleOf c with
      | swap ℓ ℓ' =>
        rw [hk] at hx
        simp only [roleProgT, List.mem_append, List.mem_map] at hx
        rcases hx with (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
        · simp only [strandReaders, List.mem_map] at hy; obtain ⟨j, -, rfl⟩ := hy; exact hs _ _ _
        · simp only [strandReaders, List.mem_map] at hy; obtain ⟨j, -, rfl⟩ := hy; exact hs _ _ _
        · exact hR _ _ hy
        · simp only [lineMarks, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact hs _ _ _
        · simp only [lineMarks, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact hs _ _ _
      | block w =>
        rw [hk] at hx
        simp only [roleProgT, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩ | hy
        · simp only [gradeReaders, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with ⟨j, -, rfl⟩ | rfl | rfl <;> exact hs _ _ _
        · exact hcups _ _ x hy
      | root | copy | counit | split _ | cup _ | edge _ | cap _ | evenField _ | oddField _ _ | oddLeaf _ _
      | exch _ _ =>
        rw [hk] at hx
        simp only [roleProgT, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hR _ _ hy
    exact key _ hmem
  intro hb
  exact h (by simpa [mapEntry] using hb)

/-- The reader entries are plain crossings. -/
theorem readerLC_crossPlain (x : Fin T.letters) : ∀ e ∈ readerLC ρ (D := d) x, CrossPlain e := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  simp only [readerLS, readerProg, List.mem_mapIdx] at he'
  obtain ⟨j, hj, rfl⟩ := he'
  intro hb
  exact absurd hb (by simp [mapEntry])

/-! ### The moves where the law passes and where it fails -/

variable (par : Fin sd → ZMod 2)

/-- Decoding the key of an entry. -/
theorem keyE_decode {m : ℕ} (i : ℕ) (e : LocalEntry m (closedSlots N T)) (hi : i < posBound ρ roleOf (d := d)) :
    finProdFinEquiv.symm (keyE ρ roleOf i e).2.2 = (e.2.2, ⟨i, hi⟩) := by
  simp only [keyE, Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt hi)

/-- **Where the law passes, the move of a keyed entry is that of the closed strand data at the label of the face where
the entry is drawn.** -/
theorem localMoveL_key_pass (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N))
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) c τL.1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)
      (τL.2.2.getD 0 labDflt) (τL.2.2.getD 1 labDflt) = true)
    (i : ℕ) (hi : i < posBound ρ roleOf (d := d))
    (e : LocalEntry (closedSlotLetters N T d) (closedSlots N T)) (he : CrossPlain e) :
    (localMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL
        (keyE ρ roleOf i (mapEntry toLetterL id e))).1 =
      (localMove (strandTabC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c
                i))) (frAt frL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c
                i))) (frRAt frRL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i))) (frShAt frSh
                (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i)))
          (plainAt plainML (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i))) σc)
        (strandTabOfC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c
                i))) (frAt frL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c
                i))) (frRAt frRL (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i))) (frShAt frSh
                (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i)))
          (plainAt plainML (faceLabel tagTr lineR τL.1
            (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (faceOf ρ roleOf (d := d) c i))) σc) τL.1 e).1 := by
  obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
  cases b
  · obtain rfl : k = 0 := he rfl
    simp [localMoveL, instLocalL, localMove, instLocal, codeMove, MoveCode.decode, mapEntry, keyE, SMove.toMove]
  · have hdec := keyE_decode ρ roleOf i (mapEntry (toLetterL (N := N) (T := T) (d := d) (nJ := nJ)) id
          ((k, p, a, z), (true, κ))) hi
    simp only [mapEntry, id] at hdec
    have hcell : tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc
          (keyE ρ roleOf i (mapEntry (toLetterL (N := N) (T := T) (d := d) (nJ := nJ)) id
          ((k, p, a, z), (true, κ)))).2.2 c τL =
        tabOfL (c := 2) (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) κ τL.1
          (eJ (faceLabel tagTr lineR τL.1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)
            (faceOf ρ roleOf (d := d) c i))) := by
      simp only [tabLabc, tabLab, cellLc, hchk, ↓reduceIte, mapEntry, id, hdec]
    have hletter : ∀ L' : J₀, TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc
        (tabOfL (c := 2) (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) κ τL.1 (eJ L')).1 =
        strandTabC crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L') (frShAt frSh L') (plainAt plainML L') σc
          (strandTabOfC crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L') (frShAt frSh L') (plainAt plainML
              L') σc κ
            τL.1).1 := by
      intro L'
      rw [TabLc, TabOfL_tabOfL]
      simp [tabLLc, strandTabC, strandTabOfC, closedLetters, TabOf_tabOf]
    have hsh : ∀ L' : J₀, (tabOfL (c := 2) (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) κ τL.1 (eJ L')).2 =
        (strandTabOfC crd (xTrs tagTr lineR trXL L') (frAt frL L') (frRAt frRL L') (frShAt frSh L') (plainAt plainML
            L') σc κ
          τL.1).2 := by
      intro L'
      simp [tabOfL, tabLLc, strandTabOfC, tabOf]
    simp only [localMoveL, instLocalL, localMove, instLocal, mapEntry, id, ↓reduceIte, codeMove, MoveCode.decode, keyE]
    simp only [keyE, mapEntry, id] at hcell
    rw [hcell]
    split_ifs <;> simp [SMove.toMove, hletter]

/-- **Where the law fails, a tabled move of a keyed entry has the zero letter.** -/
theorem localMoveL_key_fail (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N))
    (hchk : lawChk ρ roleOf lineR (tagSteps tagTr) c τL.1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)
      (τL.2.2.getD 0 labDflt) (τL.2.2.getD 1 labDflt) = false) (i : ℕ)
    (e : LocalEntry (closedSlotLetters N T d) (closedSlots N T)) (hb : e.2.1 = true) (hk : e.1.1 ≠ 0)
    (ψ : List (Fin sd) → Lp.K) :
    step par (localMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
      (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL
      (keyE ρ roleOf i (mapEntry toLetterL id e))).1 ψ = 0 := by
  obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
  simp only at hb hk
  subst hb
  have hcell : tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc
      (keyE ρ roleOf i (mapEntry (toLetterL (N := N) (T := T) (d := d) (nJ := nJ)) id
          ((k, p, a, z), (true, κ)))).2.2 c τL = (zeroLc, 0) := by
    simp only [tabLabc, tabLab, cellLc, hchk, Bool.false_eq_true, ↓reduceIte]
  simp only [keyE, mapEntry, id] at hcell
  simp only [localMoveL, instLocalL, mapEntry, id, ↓reduceIte, codeMove, MoveCode.decode, keyE, hcell, hk]
  have h0 := TabLc_zero tagTr lineR trXL eJ crd frL frRL frSh plainML σc (N := N) (T := T)
  split_ifs <;> funext w <;> simp [SMove.toMove, h0, step]

/-- **A program with a move vanishing on every state has the zero kernel.** -/
theorem kern_zero_of_mem {K : Type} [Field K] {sd' : ℕ} [NeZero sd'] (par' : Fin sd' → ZMod 2) (P : List (Move K sd'))
    (μ : Move K sd') (hμ : μ ∈ P) (h0 : ∀ ψ, step par' μ ψ = 0) (ys xs : List (Fin sd')) : kern par' P ys xs = 0 := by
  obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hμ
  simp only [kern]
  rw [run_append, show μ :: P₂ = [μ] ++ P₂ from rfl, run_append]
  have e1 : run par' [μ] (run par' P₁ (delta xs)) = 0 := h0 _
  rw [e1, run_zero_state]
  rfl

/-- Every role program has a tabled move that is not a crossing. -/
theorem roleProg_tabled (k : CompiledRole N W) :
    ∃ e ∈ roleProg (L := T.letters) (D := d) ρ.words (fun w => ρ.coupon (.block w)) k, e.2.1 = true ∧ e.1.1 ≠ 0 := by
  cases k with
  | root => exact ⟨slotE 2 0 .rootU, by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | copy => exact ⟨slotE 1 0 .copyR, by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | counit => exact ⟨slotE 3 0 .counitU, by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | split o => exact ⟨slotE 1 0 (.split o 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | cup o => exact ⟨slotE 1 0 (.cup o 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | edge o => exact ⟨slotE 1 0 (.edge o 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | cap o => exact ⟨slotE 3 3 (.cap o 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | evenField r => exact ⟨slotE 3 0 (.even r 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | oddField r o => exact ⟨slotE 3 0 (.oddF r o 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | oddLeaf r o => exact ⟨slotE 3 0 (.leaf r o 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | exch ℓ o => exact ⟨slotE 1 0 (.exch ℓ o 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | swap ℓ ℓ' => exact ⟨slotE 1 0 (.swap ℓ ℓ'), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩
  | block w => exact ⟨slotE 1 0 (.blockA (ρ.coupon (.block w)) 0), by simp [roleProg], rfl, by simp [slotE, tabEntry]⟩

/-- Every coupon program has a tabled move that is not a crossing. -/
theorem couponLCP_tabled (c : Fin T.signature.coupons) :
    ∃ e ∈ couponLCP ρ roleOf (d := d) c, e.2.1 = true ∧ e.1.1 ≠ 0 := by
  obtain ⟨e, he, h1, h2⟩ := roleProg_tabled ρ (d := d) (roleOf c)
  have he' : e ∈ couponLSP ρ roleOf (d := d) c := by
    simp only [couponLSP, couponLSPT]
    exact mem_roleProgP_of_mem_roleProg ρ.letter ρ.words (fun w => ρ.coupon (.block w)) (roleOf c) e he
  exact ⟨closeEntry e, List.mem_map_of_mem he', by simpa [mapEntry] using h1, by simpa [mapEntry] using h2⟩

/-- Every reader program has a tabled move that is not a crossing. -/
theorem readerLC_tabled (x : Fin T.letters) : ∃ e ∈ readerLC ρ (D := d) x, e.2.1 = true ∧ e.1.1 ≠ 0 := by
  have hs : 0 < sOf ρ x := sOf_pos ρ x
  have h : ∃ e ∈ readerLS ρ (D := d) x, e.2.1 = true ∧ e.1.1 ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, sOf ρ x = m + 1 := ⟨sOf ρ x - 1, by omega⟩
    simp only [readerLS, readerProg, hm]
    refine ⟨_, List.mem_mapIdx.2 ⟨0, by simp, rfl⟩, rfl, ?_⟩
    show (1 : Fin 4) ≠ 0
    decide
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨closeEntry e, List.mem_map_of_mem he, by simpa [mapEntry] using h1, by simpa [mapEntry] using h2⟩

end Letters

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
