module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPrefixStates
public import SymPlGH.Evaluation.Ordinary.Record.StrandWidth

@[expose] public section

attribute [local simp] Function.swap

/-!
# Templates of the tests on labelled atoms

See Lemmas 17.26 and 17.27.

The operations on template entries of labelled atoms that build the tests, each read at two tuples and an exterior label
as the corresponding operation on strand programs:
* **the copy of a tuple** (`whichEL`): every tag reference, also inside the label references, reads the first or the
  second tuple (`instantiateRefL_whichEL`);
* **wires to the left** (`prependL`): label references put before those of the wires to the left of the atom, read as
  the table at the label reached over these wires (`instantiateRefL_prependL`); **letters bent back** (`bentLabs`) are
  crossed in the other direction and in reverse order, so they return the label (`wiresLabel_bentLabs`,
  `wiresLabel_then_bent`);
* **identity cups and caps** and the **rotation** of a template (`rotTL`), read as the rotation of the strand program
  (`refMoves_rotTL`); **the mirror** (`mirrorTL`): adjoint and conjugate letters, the labelled references kept since a
  reflected atom has the same faces, read as the mirror of the strand program (`refMoves_mirrorTL`).

**The comparison template** (`compareTL`) of a state on `L U R`: the copy reading the first tuple; the copy reading the
second, rotated to `U R L` after the first `L`, with the first `L` and its own bent `L` to the left of its atoms; the
mirror of the second copy rotated to `R L U` after the first `L` and the second `U`; the mirror of the first copy. Read
at two tuples and an exterior label it is the comparison program of the two states, the second at the exterior label
reached over the first `L` and back over the bent second `L` (`refMoves_compareTL`, `cmpExt`); both mirrored parts of
the second copy see that label. **The norm template** (`normTL`) is the state and its mirror (`refMoves_normTL`).

The labelled letters of the compiled expression have adjoint and conjugate letters, and the keyed slots adjoint and
conjugate tables (`adjLetterLc`, `adjTabLc`, `TabLc_adjLetterLc`, `tabLabc_adjTabLc` and the conjugate versions), from
the closed slot tables.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand
open scoped Matrix

section Copies

variable {m R D nA nC : ℕ} [NeZero D]

/-- A label reference whose tag reference reads the first (`false`) or second (`true`) tuple. -/
def whichLabRef (b : Bool) (r : LabRef nC) : LabRef nC := (r.1, (b, r.2.1.2), r.2.2.1, r.2.2.2)

/-- Labelled references whose tag references, also inside the label references, read the first or second tuple. -/
def whichRefsL (b : Bool) (rs : TagRefsL nC) : TagRefsL nC :=
  (((b, rs.1.1.2), (b, rs.1.2.1.2), (b, rs.1.2.2.2)), rs.2.1.map (whichLabRef b), rs.2.2.map (whichLabRef b))

/-- **The copy of a template entry reading the first or the second tuple.** -/
def whichEL (b : Bool) (e : RefEntryL m R nA nC) : RefEntryL m R nA nC :=
  (e.1, (e.2.1, (e.2.2.1.1, whichRefsL b e.2.2.1.2), e.2.2.2))

/-- The tuple a copy reads, given twice. -/
def whichPair (b : Bool) (z : List (Fin D) × List (Fin D)) : List (Fin D) × List (Fin D) :=
  if b then (z.2, z.2) else (z.1, z.1)

/-- Reading a tag at a selected reference. -/
theorem refTag_which (z : List (Fin D) × List (Fin D)) (b : Bool) (r : TagRef) :
    refTag z (b, r.2) = refTag (whichPair b z) r := by
  cases b <;> simp [refTag, whichPair]

/-- Resolving a selected reference is resolving at the selected pair. -/
theorem refLab_whichLabRef (z : List (Fin D) × List (Fin D)) (b : Bool) (r : LabRef nC) :
    refLab z (whichLabRef b r) = refLab (whichPair b z) r := by
  simp only [refLab, whichLabRef, refTag_which]

/-- The configuration of selected labelled references. -/
theorem refConfigL_whichRefsL (z : List (Fin D) × List (Fin D)) (b : Bool) (rs : TagRefsL nC) :
    refConfigL z (whichRefsL b rs) = refConfigL (whichPair b z) rs := by
  simp only [refConfigL, whichRefsL, refConfig, refTag_which, List.map_map, Function.comp_def,
    refLab_whichLabRef]

/-- Instantiating a selected entry is instantiating at the selected pair. -/
theorem instantiateRefL_whichEL (tabL : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2)
    (z : List (Fin D) × List (Fin D)) (b : Bool) (e : RefEntryL m R nA nC) :
    instantiateRefL tabL z (whichEL b e) = instantiateRefL tabL (whichPair b z) e := by
  simp only [instantiateRefL, whichEL, refConfigL_whichRefsL]

end Copies

section Context

variable {m R D nA nC : ℕ} [NeZero D] [NeZero nC] {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀]
  (tagS : Fin D → G) (codeS : Fin nC → G)

/-- **A template entry with label references put before those of the wires to its left.** -/
def prependL (ctx : List (LabRef nC)) (e : RefEntryL m R nA nC) : RefEntryL m R nA nC :=
  (e.1, (e.2.1, (e.2.2.1.1, (e.2.2.1.2.1, ctx ++ e.2.2.1.2.2.1, e.2.2.1.2.2.2)), e.2.2.2))

/-- **The table of a labelled configuration with wires put to the left** is the table at the label reached over these
wires. -/
theorem tabLab_prepend (x : J₀) (cellF : Fin R → Fin nA → Config D → J₀ → LabVal D nC → LabVal D nC → Fin m × ZMod 2)
    (κ : Fin R) (k : Fin nA) (z : List (Fin D) × List (Fin D)) (ctx : List (LabRef nC)) (rs : TagRefsL nC) :
    Ribbon.tabLab tagS codeS x cellF κ k (refConfigL z (rs.1, ctx ++ rs.2.1, rs.2.2)) =
      Ribbon.tabLab tagS codeS (wiresLabel tagS codeS x (ctx.map (refLab z))) cellF κ k (refConfigL z rs) := by
  simp only [Ribbon.tabLab, refConfigL, List.map_append, wiresLabel_append]

/-- Instantiating an entry with a prepended context. -/
theorem instantiateRefL_prependL (x : J₀)
    (cellF : Fin R → Fin nA → Config D → J₀ → LabVal D nC → LabVal D nC → Fin m × ZMod 2)
    (z : List (Fin D) × List (Fin D)) (ctx : List (LabRef nC)) (e : RefEntryL m R nA nC) :
    instantiateRefL (Ribbon.tabLab tagS codeS x cellF) z (prependL ctx e) =
      instantiateRefL (Ribbon.tabLab tagS codeS (wiresLabel tagS codeS x (ctx.map (refLab z))) cellF) z e := by
  simp only [instantiateRefL, prependL, tabLab_prepend tagS codeS]

/-- **The label references of letters bent back**: crossed in the other direction and in reverse order. -/
def bentLabs (ls : List (LabRef nC)) : List (LabRef nC) := (ls.map revLab).reverse

/-- Resolving bent label references gives the reversed list of the resolved references, each value
    reversed. -/
theorem map_bentLabs (z : List (Fin D) × List (Fin D)) (ls : List (LabRef nC)) :
    (bentLabs ls).map (refLab z) = (ls.map (refLab z)).reverse.map revVal := by
  simp only [bentLabs, List.map_reverse, List.map_map, Function.comp_def, refLab_revLab]

/-- **Over letters bent back and then the letters themselves, the label returns.** -/
theorem wiresLabel_bentLabs (x : J₀) (z : List (Fin D) × List (Fin D)) (ls : List (LabRef nC)) :
    wiresLabel tagS codeS (wiresLabel tagS codeS x ((bentLabs ls).map (refLab z))) (ls.map (refLab z)) = x := by
  have h := wiresLabel_reverse tagS codeS x ((ls.map (refLab z)).reverse.map revVal)
  have hrr : ∀ v : LabVal D nC, revVal (revVal v) = v := fun ⟨a, b, c, o⟩ => by simp [revVal]
  have hrev : ((ls.map (refLab z)).reverse.map revVal).reverse.map revVal = ls.map (refLab z) := by
    simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, hrr]
  rw [hrev] at h
  rw [map_bentLabs]
  exact h

end Context

section Rotations

variable {m R D nA nC : ℕ} [NeZero D] [NeZero nA] [NeZero R] {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (tabL : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2) (idL : Fin m)

/-- A template entry without table. -/
def plainRefL (μ : MoveCode m) : RefEntryL m R nA nC :=
  (μ, (false, (0, ((false, 0), (false, 0), (false, 0)), [], []), 0))

/-- An identity cup at the slot `q`. -/
def idCupEL (q : ℕ) : RefEntryL m R nA nC := plainRefL (2, q, idL, 0)

/-- An identity cap at the slot `q`. -/
def idCapEL (q : ℕ) : RefEntryL m R nA nC := plainRefL (3, q, idL, 0)

/-- **Bend the first leg of a template around to the end.** -/
def rot1TL (S : List (RefEntryL m R nA nC)) : List (RefEntryL m R nA nC) :=
  [idCupEL idL 0] ++ S.map (shiftRefL 1) ++ [idCapEL idL 0]

/-- **Rotate a template**: the first `k` legs become the last. -/
def rotTL (k : ℕ) (S : List (RefEntryL m R nA nC)) : List (RefEntryL m R nA nC) := (rot1TL idL)^[k] S

variable (hid : Tab idL = 1)

include hid in
/-- The move of the labelled identity cup at `q` is `Move.cup q 1`. -/
theorem refMoveL_idCupEL (z : List (Fin D) × List (Fin D)) (q : ℕ) :
    refMoveL Tab tabL z (idCupEL (R := R) (nA := nA) (nC := nC) idL q) = Move.cup q 1 := by
  simp [refMoveL, idCupEL, plainRefL, instantiateRefL, codeMove, MoveCode.decode, SMove.toMove, hid]

include hid in
/-- The move of the labelled identity cap at `q` is `Move.cap q 1`. -/
theorem refMoveL_idCapEL (z : List (Fin D) × List (Fin D)) (q : ℕ) :
    refMoveL Tab tabL z (idCapEL (R := R) (nA := nA) (nC := nC) idL q) = Move.cap q 1 := by
  simp [refMoveL, idCapEL, plainRefL, instantiateRefL, codeMove, MoveCode.decode, SMove.toMove, hid]

include hid in
/-- **The rotated template is read as the rotated strand program.** -/
theorem refMoves_rotTL (z : List (Fin D) × List (Fin D)) :
    ∀ (k : ℕ) (S : List (RefEntryL m R nA nC)),
      (rotTL idL k S).map (refMoveL Tab tabL z) = rotate k (S.map (refMoveL Tab tabL z))
  | 0, _ => rfl
  | k + 1, S => by
    rw [rotTL, Function.iterate_succ_apply', ← rotTL, rotate, Function.iterate_succ_apply', ← rotate,
      ← refMoves_rotTL z k S]
    simp only [rot1TL, rot1, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      refMoveL_idCupEL Tab tabL idL hid, refMoveL_idCapEL Tab tabL idL hid, refMoveL_shiftRefL]

end Rotations

section Mirror

variable {m R D nA nC : ℕ} [NeZero D] {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (tabL : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2)
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

/-- **The mirror of a template entry**: the adjoint letter of a matrix, a cup and a cap exchanged with the conjugate
letter; the labelled references are kept, since the reflected atom has the same faces. -/
def mirrorEL (e : RefEntryL m R nA nC) : RefEntryL m R nA nC :=
  if e.1.1 = 1 then ((1, e.1.2.1, adjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, adjTab e.2.2.2))
  else if e.1.1 = 2 then ((3, e.1.2.1, conjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, conjTab e.2.2.2))
  else if e.1.1 = 3 then ((2, e.1.2.1, conjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, e.2.2.1, conjTab e.2.2.2))
  else e

/-- **The mirror of a template.** -/
def mirrorTL (S : List (RefEntryL m R nA nC)) : List (RefEntryL m R nA nC) :=
  (S.map (mirrorEL adjLetter conjLetter adjTab conjTab)).reverse

variable (σ : K →+* K) (hadj : ∀ a, Tab (adjLetter a) = ((Tab a).map σ)ᵀ)
  (hconj : ∀ a, Tab (conjLetter a) = (Tab a).map σ)
  (hadjTab : ∀ κ k τ, tabL (adjTab κ) k τ = (adjLetter (tabL κ k τ).1, (tabL κ k τ).2))
  (hconjTab : ∀ κ k τ, tabL (conjTab κ) k τ = (conjLetter (tabL κ k τ).1, (tabL κ k τ).2))

include hadj hconj hadjTab hconjTab in
/-- **The mirror of an entry is read as the adjoint of its move.** -/
theorem refMoveL_mirrorEL (z : List (Fin D) × List (Fin D)) (e : RefEntryL m R nA nC) :
    refMoveL Tab tabL z (mirrorEL adjLetter conjLetter adjTab conjTab e) = mirrorMove σ (refMoveL Tab tabL z e) := by
  obtain ⟨⟨kind, i, a, s⟩, b, ak, κ⟩ := e
  fin_cases kind <;> cases b <;>
    simp [refMoveL, mirrorEL, instantiateRefL, codeMove, MoveCode.decode, SMove.toMove, mirrorMove, hadj, hconj,
      hadjTab, hconjTab]

include hadj hconj hadjTab hconjTab in
/-- **The mirror of a template is read as the mirror of its strand program.** -/
theorem refMoves_mirrorTL (z : List (Fin D) × List (Fin D)) (S : List (RefEntryL m R nA nC)) :
    (mirrorTL adjLetter conjLetter adjTab conjTab S).map (refMoveL Tab tabL z) =
      mirror σ (S.map (refMoveL Tab tabL z)) := by
  simp only [mirrorTL, mirror, List.map_reverse, List.map_map, Function.comp_def,
    refMoveL_mirrorEL Tab tabL adjLetter conjLetter adjTab conjTab σ hadj hconj hadjTab hconjTab]

end Mirror

section Compare

variable {m R D nA nC : ℕ} [NeZero D] [NeZero nA] [NeZero R] [NeZero nC] {K : Type} [CommRing K] {sd : ℕ}
  [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (idL : Fin m) (adjLetter conjLetter : Fin m → Fin m)
  (adjTab conjTab : Fin R → Fin R) {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀]
  (tagS : Fin D → G) (codeS : Fin nC → G)
  (cellF : Fin R → Fin nA → Config D → J₀ → LabVal D nC → LabVal D nC → Fin m × ZMod 2)

/-- Selection commutes with reversal of label references. -/
theorem whichLabRef_revLab (b : Bool) (r : LabRef nC) : whichLabRef b (revLab r) = revLab (whichLabRef b r) := rfl

/-- Bending commutes with selection. -/
theorem bentLabs_which (b : Bool) (ls : List (LabRef nC)) :
    bentLabs (ls.map (whichLabRef b)) = (bentLabs ls).map (whichLabRef b) := by
  simp only [bentLabs, List.map_map, List.map_reverse, Function.comp_def, whichLabRef_revLab]

/-- Bending a concatenation reverses the order of the parts. -/
theorem bentLabs_append (ls ls' : List (LabRef nC)) : bentLabs (ls ++ ls') = bentLabs ls' ++ bentLabs ls := by
  simp only [bentLabs, List.map_append, List.reverse_append]

/-- **Over letters and then the same letters bent back, the label returns.** -/
theorem wiresLabel_then_bent (x : J₀) (z : List (Fin D) × List (Fin D)) (ls : List (LabRef nC)) :
    wiresLabel tagS codeS (wiresLabel tagS codeS x (ls.map (refLab z))) ((bentLabs ls).map (refLab z)) = x := by
  rw [map_bentLabs]
  exact wiresLabel_reverse tagS codeS x (ls.map (refLab z))

/-- The move of a selected entry with a prepended context. -/
theorem refMoveL_prependL_whichEL (x : J₀) (z : List (Fin D) × List (Fin D)) (ctx : List (LabRef nC)) (b : Bool)
    (e : RefEntryL m R nA nC) :
    refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z (prependL ctx (whichEL b e)) =
      refMoveL Tab (Ribbon.tabLab tagS codeS (wiresLabel tagS codeS x (ctx.map (refLab z))) cellF)
        (whichPair b z) e := by
  simp only [refMoveL, instantiateRefL_prependL tagS codeS, instantiateRefL_whichEL]

/-- The move of a selected labelled entry. -/
theorem refMoveL_whichEL (tabL : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2) (z : List (Fin D) × List (Fin D))
    (b : Bool) (e : RefEntryL m R nA nC) : refMoveL Tab tabL z (whichEL b e) = refMoveL Tab tabL (whichPair b z) e := by
  simp only [refMoveL, instantiateRefL_whichEL]

/-- **The comparison template** of a template `P` of a state on `L U R`, with the label references `Ls` of `L` and
`Us` of `U` and the strand counts `i` of `L` and `w` of `U`: the copy reading the first tuple; the copy reading the
second, rotated from `L U R` to `U R L` after the first `L`, its atoms with the first `L` and the bent letters of its
own `L` to their left; the mirror of the second copy rotated to `R L U` after the first `L` and the second `U`; and
the mirror of the first copy. -/
def compareTL (P : List (RefEntryL m R nA nC)) (Ls Us : List (LabRef nC)) (i w : ℕ) : List (RefEntryL m R nA nC) :=
  P.map (whichEL false) ++
    (rotTL idL i ((P.map (whichEL true)).map
      (prependL (Ls.map (whichLabRef false) ++ bentLabs (Ls.map (whichLabRef true)))))).map (shiftRefL i) ++
    (mirrorTL adjLetter conjLetter adjTab conjTab (rotTL idL (i + w) ((P.map (whichEL true)).map
      (prependL (Ls.map (whichLabRef false) ++ Us.map (whichLabRef true) ++
        bentLabs ((Ls ++ Us).map (whichLabRef true))))))).map (shiftRefL (i + w)) ++
    mirrorTL adjLetter conjLetter adjTab conjTab (P.map (whichEL false))

/-- **The norm template** of a template `P` of a state: the state and its mirror. -/
def normTL (P : List (RefEntryL m R nA nC)) : List (RefEntryL m R nA nC) :=
  P ++ mirrorTL adjLetter conjLetter adjTab conjTab P

/-- The exterior label of the second copy in the comparison: over the first `L` and back over the bent second `L`. -/
def cmpExt (x : J₀) (z : List (Fin D) × List (Fin D)) (Ls : List (LabRef nC)) : J₀ :=
  wiresLabel tagS codeS (wiresLabel tagS codeS x (Ls.map (refLab (z.1, z.1)))) ((bentLabs Ls).map (refLab (z.2, z.2)))

variable (σ : K →+* K) (hid : Tab idL = 1) (hadj : ∀ a, Tab (adjLetter a) = ((Tab a).map σ)ᵀ)
  (hconj : ∀ a, Tab (conjLetter a) = (Tab a).map σ)
  (hadjTab : ∀ x κ k τ, Ribbon.tabLab tagS codeS x cellF (adjTab κ) k τ =
    (adjLetter (Ribbon.tabLab tagS codeS x cellF κ k τ).1, (Ribbon.tabLab tagS codeS x cellF κ k τ).2))
  (hconjTab : ∀ x κ k τ, Ribbon.tabLab tagS codeS x cellF (conjTab κ) k τ =
    (conjLetter (Ribbon.tabLab tagS codeS x cellF κ k τ).1, (Ribbon.tabLab tagS codeS x cellF κ k τ).2))

/-- Resolving selected label references at the selected pair. -/
theorem refLab_whichPair (z : List (Fin D) × List (Fin D)) (b : Bool) (ls : List (LabRef nC)) :
    (ls.map (whichLabRef b)).map (refLab z) = ls.map (refLab (whichPair b z)) := by
  simp only [List.map_map, Function.comp_def, refLab_whichLabRef]

include hid hadj hconj hadjTab hconjTab in
/-- **The comparison template read at two tuples and an exterior label is the comparison program** of the copies of the
template read at the first tuple at the exterior label and at the second tuple at the exterior label of the second
copy. -/
theorem refMoves_compareTL (x : J₀) (z : List (Fin D) × List (Fin D)) (P : List (RefEntryL m R nA nC))
    (Ls Us : List (LabRef nC)) (i w : ℕ) :
    (compareTL idL adjLetter conjLetter adjTab conjTab P Ls Us i w).map
        (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) =
      compareProgW σ (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) (z.1, z.1)))
        (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS (cmpExt tagS codeS x z Ls) cellF) (z.2, z.2))) i w := by
  have e2 : wiresLabel tagS codeS x ((Ls.map (whichLabRef false) ++ bentLabs (Ls.map (whichLabRef true))).map
      (refLab z)) = cmpExt tagS codeS x z Ls := by
    rw [List.map_append, wiresLabel_append, refLab_whichPair, bentLabs_which, refLab_whichPair]
    rfl
  have e3 : wiresLabel tagS codeS x ((Ls.map (whichLabRef false) ++ Us.map (whichLabRef true) ++
      bentLabs ((Ls ++ Us).map (whichLabRef true))).map (refLab z)) = cmpExt tagS codeS x z Ls := by
    rw [List.map_append, bentLabs_which, bentLabs_append, List.map_append, List.map_append, List.map_append,
      wiresLabel_append, wiresLabel_append, wiresLabel_append, refLab_whichPair, refLab_whichPair, refLab_whichPair,
      refLab_whichPair, wiresLabel_then_bent]
    rfl
  have hP : ∀ (ctx : List (LabRef nC)), ((P.map (whichEL true)).map (prependL ctx)).map
      (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) =
      P.map (refMoveL Tab (Ribbon.tabLab tagS codeS (wiresLabel tagS codeS x (ctx.map (refLab z))) cellF)
        (z.2, z.2)) := by
    intro ctx
    simp only [List.map_map, Function.comp_def, refMoveL_prependL_whichEL Tab tagS codeS cellF]
    rfl
  have hshift : ∀ (k : ℕ) (Q : List (RefEntryL m R nA nC)),
      (Q.map (shiftRefL k)).map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) =
        (Q.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z)).map (shiftMove k) := by
    intro k Q
    simp only [List.map_map, Function.comp_def, refMoveL_shiftRefL]
  have p1 : (P.map (whichEL false)).map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) =
      P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) (z.1, z.1)) := by
    simp only [List.map_map, Function.comp_def, refMoveL_whichEL]
    rfl
  rw [compareTL, compareProgW, List.map_append, List.map_append, List.map_append, p1, hshift, hshift,
    refMoves_rotTL Tab _ idL hid, refMoves_mirrorTL Tab _ adjLetter conjLetter adjTab conjTab σ hadj hconj
      (hadjTab x) (hconjTab x), refMoves_rotTL Tab _ idL hid, hP, hP, e2, e3, refMoves_mirrorTL Tab _ adjLetter
      conjLetter adjTab conjTab σ hadj hconj (hadjTab x) (hconjTab x), p1]

include hadj hconj hadjTab hconjTab in
/-- **The norm template read at a tuple and an exterior label is the state followed by its mirror.** -/
theorem refMoves_normTL (x : J₀) (z : List (Fin D) × List (Fin D)) (P : List (RefEntryL m R nA nC)) :
    (normTL adjLetter conjLetter adjTab conjTab P).map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) =
      P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) ++
        mirror σ (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z)) := by
  rw [normTL, List.map_append, refMoves_mirrorTL Tab _ adjLetter conjLetter adjTab conjTab σ hadj hconj
    (hadjTab x) (hconjTab x)]

end Compare

namespace Ribbon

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
  (hσ : ∀ x, σc (σc x) = x)

/-- The adjoint letter of a labelled letter. -/
def adjLetterLc : Fin (lettersOfL 2 (closedSlots N T) d nJ) → Fin (lettersOfL 2 (closedSlots N T) d nJ) :=
  mapOfL id adjKind'

/-- The conjugate letter of a labelled letter. -/
def conjLetterLc : Fin (lettersOfL 2 (closedSlots N T) d nJ) → Fin (lettersOfL 2 (closedSlots N T) d nJ) :=
  mapOfL id conjKind'

/-- The adjoint table of a keyed slot. -/
def adjTabLc (κ' : Fin (closedSlots N T * posBound ρ roleOf (d := d))) :
    Fin (closedSlots N T * posBound ρ roleOf (d := d)) :=
  finProdFinEquiv (adjKind' (finProdFinEquiv.symm κ').1, (finProdFinEquiv.symm κ').2)

/-- The conjugate table of a keyed slot. -/
def conjTabLc (κ' : Fin (closedSlots N T * posBound ρ roleOf (d := d))) :
    Fin (closedSlots N T * posBound ρ roleOf (d := d)) :=
  finProdFinEquiv (conjKind' (finProdFinEquiv.symm κ').1, (finProdFinEquiv.symm κ').2)

include hσ in
/-- The table of the adjoint letter is the adjoint table. -/
theorem TabLc_adjLetterLc (a : Fin (lettersOfL 2 (closedSlots N T) d nJ)) :
    TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc (adjLetterLc a) =
      ((TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc a).map σc)ᵀ :=
  TabOfL_mapOfL constLc (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) id adjKind' (fun A => (A.map σc)ᵀ)
    (fun i => by fin_cases i <;> simp [constLc]) (fun κ τ _ => (closedTab_adj σc hσ _ κ τ).1) a

include hσ in
/-- The table of the conjugate letter is the conjugate table. -/
theorem TabLc_conjLetterLc (a : Fin (lettersOfL 2 (closedSlots N T) d nJ)) :
    TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc (conjLetterLc a) =
      (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc a).map σc :=
  TabOfL_mapOfL constLc (tabLLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) id conjKind' (fun A => A.map σc)
    (fun i => by fin_cases i <;> simp [constLc]) (fun κ τ _ => (closedTab_conj σc hσ _ κ τ).1) a

include hσ in
/-- The labelled table of the adjoint kind is the adjoint labelled table. -/
theorem tabLabc_adjTabLc (κ' : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin (withReaders T.signature).coupons) (τ : ConfigL d (1 + 2 * N)) :
    tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc (adjTabLc ρ roleOf κ') k τ =
      (adjLetterLc (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ' k τ).1,
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ' k τ).2) := by
  simp only [tabLabc, tabLab, cellLc, adjTabLc, Equiv.symm_apply_apply]
  split_ifs
  · exact tabOfL_tabMap _ id adjKind' _ _ _ (closedTab_adj σc hσ _ _ _).2
  · simp [adjLetterLc, zeroLc, mapOfL, constOfL]

include hσ in
/-- The labelled table of the conjugate kind is the conjugate labelled table. -/
theorem tabLabc_conjTabLc (κ' : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin (withReaders T.signature).coupons) (τ : ConfigL d (1 + 2 * N)) :
    tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc (conjTabLc ρ roleOf κ') k τ =
      (conjLetterLc (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ' k τ).1,
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ' k τ).2) := by
  simp only [tabLabc, tabLab, cellLc, conjTabLc, Equiv.symm_apply_apply]
  split_ifs
  · exact tabOfL_tabMap _ id conjKind' _ _ _ (closedTab_conj σc hσ _ _ _).2
  · simp [conjLetterLc, zeroLc, mapOfL, constOfL]

end Letters

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
