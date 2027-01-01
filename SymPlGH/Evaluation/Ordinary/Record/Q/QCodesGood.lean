module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpTemplate
public import SymPlGH.Evaluation.Ordinary.Record.Q.QStepTemplates
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelRefsGood

/-!
# The codes of the printed templates read one tuple and cover their inputs

A coupon is tabulated at the full list of labels of its incident faces, and the copies
read the first or the second tuple (Lemmas 17.26 and 17.27).

A code is good (`CodeGood`) when, as a coupon, its three tag references read one tuple and its input label references
are one for every letter of its input word; cups and caps are good. The codes of the copies of labelled atoms with
covering inputs are good, whichever tuple they read and whatever label references are put before them
(`codeGood_lift`, `codeGood_which`, `codeGood_prependWhich`), and so are the codes of the tests, of the copies and of
the comparisons of good atoms (`codeGood_test`, `codeGood_copy`, `codeGood_qCmpExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace LabelProp

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (s : Fin n → ℕ)

/-- The atoms of the layers are the atoms of the expression. -/
theorem layers_atoms : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    (PExpr.layers s e).map (fun l => l.2.2) = PExpr.atoms e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by simp only [PExpr.layers, PExpr.atoms, List.map_append, layers_atoms f, layers_atoms g]
  | _, _, .tensor f g => by
    simp only [PExpr.layers, PExpr.atoms, List.map_append, List.map_map, Function.comp_def, layers_atoms f]
    rw [← layers_atoms g]

/-- The atoms of the slot atoms are the atoms of the expression. -/
theorem slotAtoms_atoms {u v : List (Fin n)} (e : PExpr A inp out u v) :
    (PExpr.slotAtoms s e).map Prod.snd = PExpr.atoms e := by
  rw [PExpr.slotAtoms, List.map_map]
  exact layers_atoms s e

end LabelProp

namespace Ribbon

section Good

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}

/-- **A good code**: as a coupon, its tag references read one tuple and its input label references are one for every
letter of its input word. -/
def CodeGood (o : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) : Prop :=
  ∀ k, o.2.1 = Fin.castAdd T.letters k →
    (o.2.2.1.2.1.1 = o.2.2.1.1.1 ∧ o.2.2.1.2.2.1 = o.2.2.1.1.1) ∧
      o.2.2.2.2.length = ((withReaders T.signature).input k).length

/-- The input label references of a labelled atom are one for every letter of its input word. -/
def InputsCover (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) : Prop :=
  a.2.2.2.length = ((withReaders T.signature).input a.1).length

/-- Goodness of a code depends only on its atom. -/
theorem codeGood_of_snd {o o' : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)} (h : o.2 = o'.2)
    (ho : CodeGood o) : CodeGood o' := by
  intro k hk
  rw [← h] at hk ⊢
  exact ho k hk

/-- The lifted code of an atom with good references is good. -/
theorem codeGood_lift (b : Bool) (a : RefAtomL (withReaders T.signature) (1 + 2 * N))
    (h1 : a.2.1.2.1.1 = a.2.1.1.1) (h2 : a.2.1.2.2.1 = a.2.1.1.1) (hc : InputsCover a) :
    CodeGood ((b, qLiftAtom a) : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) := by
  intro k hk
  have e : a.1 = k := Fin.castAdd_injective _ _ hk
  subst e
  exact ⟨⟨h1, h2⟩, hc⟩

/-- The selected code of an atom covering its inputs is good. -/
theorem codeGood_which (b c : Bool) (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) (hc : InputsCover a) :
    CodeGood ((b, qLiftAtom (qWhichAtom c a)) : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :=
  codeGood_lift b _ rfl rfl (by
    show (a.2.2.2.map (whichLabRef c)).length = _
    rw [List.length_map]; exact hc)

/-- The selected code with a prepended context is good. -/
theorem codeGood_prependWhich (b c : Bool) (ctx : List (LabRef (1 + 2 * N)))
    (a : RefAtomL (withReaders T.signature) (1 + 2 * N)) (hc : InputsCover a) :
    CodeGood ((b, qLiftAtom (qPrependAtom ctx (qWhichAtom c a))) :
      QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :=
  codeGood_lift b _ rfl rfl (by
    show (a.2.2.2.map (whichLabRef c)).length = _
    rw [List.length_map]; exact hc)

/-- The cup codes are good. -/
theorem codeGood_cup (b : Bool) (ctx : List (LabRef (1 + 2 * N))) (x : Fin T.letters) (r : LabRef (1 + 2 * N)) :
    CodeGood ((b, qCupAtom ctx x r) : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) := by
  intro k hk
  exfalso
  have := congrArg Fin.val hk
  simp only [qCupAtom, Fin.val_natAdd, Fin.val_castAdd] at this
  omega

/-- Atoms with good references cover their inputs. -/
theorem refsGood_inputsCover {a : RefAtomL (withReaders T.signature) (1 + 2 * N)} (h : RefsGood a) :
    InputsCover a := h.2

/-- An atom with good references gives a good code. -/
theorem codeGood_of_refsGood (b : Bool) {a : RefAtomL (withReaders T.signature) (1 + 2 * N)} (h : RefsGood a) :
    CodeGood ((b, qLiftAtom a) : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)) :=
  codeGood_lift b a (h.1.2.1.trans h.1.1.symm) (h.1.2.2.trans h.1.1.symm) h.2

/-- **The codes of the tests of good atoms are good.** -/
theorem codeGood_test (x : (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) ⊕
    (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))) (h : RefsGood (Sum.elim id id x)) :
    CodeGood (qTestOc (T := T) (N := N) x) := by
  rcases x with a | a
  · exact codeGood_of_refsGood false h
  · exact codeGood_of_refsGood true h

/-- **The codes of the copies of atoms covering their inputs are good.** -/
theorem codeGood_copy (x : (Bool × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))) ⊕
    (Bool × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))))
    (h : InputsCover (Sum.elim id id x).2) : CodeGood (qCopyOc (T := T) (N := N) x) := by
  rcases x with a | a
  · exact codeGood_which false a.1 a.2 h
  · exact codeGood_which true a.1 a.2 h

/-- Every member of a tails map comes from some tail and element. -/
theorem mem_tailsMap {X Y : Type} (f : List X → X → Y) : ∀ (l : List X) (y : Y), y ∈ tailsMap f l →
    ∃ rest x, y = f rest x
  | [], _, h => by simp [tailsMap] at h
  | x :: l, y, h => by
    simp only [tailsMap, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨l, x, rfl⟩
    · exact mem_tailsMap f l y h

/-- The rotation codes are good. -/
theorem codeGood_qRotCodes (ctx : List (LabRef (1 + 2 * N))) (legs : List (QLeg T.letters (1 + 2 * N)))
    (Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (h : ∀ p ∈ Lc, CodeGood p.2) : ∀ p ∈ qRotCodes ctx legs Lc, CodeGood p.2 := by
  intro p hp
  simp only [qRotCodes, shiftSlots, List.mem_append, List.mem_map, List.mem_reverse] at hp
  rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
  · obtain ⟨rest, g, rfl⟩ := mem_tailsMap _ _ q hq
    exact codeGood_cup _ _ _ _
  · exact h q hq
  · obtain ⟨rest, g, rfl⟩ := mem_tailsMap _ _ q hq
    exact codeGood_cup _ _ _ _

/-- The flipped codes are good. -/
theorem codeGood_qFlipCodes (Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (h : ∀ p ∈ Lc, CodeGood p.2) : ∀ p ∈ qFlipCodes Lc, CodeGood p.2 := by
  intro p hp
  simp only [qFlipCodes, List.mem_map, List.mem_reverse] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact codeGood_of_snd rfl (h q hq)

/-- Shifting slots preserves good codes. -/
theorem codeGood_shiftSlots (k : ℕ) (Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (h : ∀ p ∈ Lc, CodeGood p.2) : ∀ p ∈ shiftSlots k Lc, CodeGood p.2 := by
  intro p hp
  simp only [shiftSlots, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

/-- **The coded layers of a comparison of atoms covering their inputs are good.** -/
theorem codeGood_qCmpCodes (P : List (ℕ × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))))
    (legsL legsU : List (QLeg T.letters (1 + 2 * N))) (hP : ∀ p ∈ P, InputsCover p.2) :
    ∀ p ∈ (qCmpCodes P legsL legsU : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))),
      CodeGood p.2 := by
  have hW : ∀ c, ∀ p ∈ (qCopyCodes (nL := T.letters) (qWhichAtom c) P), CodeGood p.2 := by
    intro c p hp
    simp only [qCopyCodes, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact codeGood_which false c q.2 (hP q hq)
  have hPW : ∀ (c : Bool) (ctx : List (LabRef (1 + 2 * N))),
      ∀ p ∈ (qCopyCodes (nL := T.letters) (fun a => qPrependAtom ctx (qWhichAtom c a)) P), CodeGood p.2 := by
    intro c ctx p hp
    simp only [qCopyCodes, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact codeGood_prependWhich false c ctx q.2 (hP q hq)
  intro p hp
  simp only [qCmpCodes, List.mem_append] at hp
  rcases hp with ((h1 | h2) | h3) | h4
  · exact hW false p h1
  · exact codeGood_shiftSlots _ _ (codeGood_qRotCodes _ _ _ (hPW true _)) p h2
  · exact codeGood_shiftSlots _ _ (codeGood_qFlipCodes _ (codeGood_qRotCodes _ _ _ (hPW true _))) p h3
  · exact codeGood_qFlipCodes _ (hW false) p h4

variable (ρ : CompiledRoles T N W) [NeZero T.letters] (s : Fin T.letters → ℕ)
  (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))

include hsd in
/-- **The codes of a comparison of atoms covering their inputs are good.** -/
theorem codeGood_qCmpExpr (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (r : List (CompiledLetter N))
    (P : RefExprL (withReaders T.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter))
    (hP : ∀ a ∈ PExpr.atoms P, InputsCover a) : ∀ o ∈ PExpr.atoms (qCmpExpr ρ Lx Ux r P), CodeGood o := by
  intro o ho
  rw [← slotAtoms_atoms s, slotAtoms_qCmpExpr ρ s hsd] at ho
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
  refine codeGood_qCmpCodes _ _ _ (fun q hq => hP q.2 ?_) p hp
  rw [← slotAtoms_atoms s]
  exact List.mem_map_of_mem hq

end Good

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
