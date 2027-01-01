module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCodedAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Q.QStepCodes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTestTemplates
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledKernels

@[expose] public section

attribute [local simp] Function.swap

/-!
# The flagged local entries of the kinds of a type Q record

See Lemma 17.27. The
kinds of the atoms of a step are the coupons and readers and the cups of the letters, each also reflected. The local
entries of an unreflected kind (`qTUp`) are the program of a coupon or reader with the entry of its `X` path flagged
(`flagAt`), and for the cup of a letter the pure cup: identity cups on its strands followed by the inversion letter on
the strands of the dual half (`pureCupProg`), with the inversion entry of the strand carrying the sector flagged on the
typed `X` and its dual (`cupFlag`). A reflected kind has the mirror of these entries (`qTM`):
adjoint and conjugate letters, in reverse order, flags kept (`mirrorLE`). So every kind has at most one flagged entry
(`qTM_flag_le`), a flagged entry is not a crossing when the flagged positions are not (`qTM_flag_kind`), and the moves
of a reflected atom at a twist are the mirror of those of the atom (`secMoves_mirror`); its kernel is the conjugate
transpose (`kern_secMoves_mirror`, through `kern_mirror`). With the programs of the coupons and readers over the
labelled letters, read in letters with any number of constants, this is the table `qTLc` of the kinds.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record LabelProp Strand Ribbon
open scoped BigOperators

namespace Strand

/-! ## Flags -/

section Flags

variable {α : Type} (p : Option ℕ)

/-- The entries of a list from the position `i` on, with the entry at the position `p` flagged. -/
def flagFrom : ℕ → List α → List (α × Bool)
  | _, [] => []
  | i, e :: l => (e, decide (p = some i)) :: flagFrom (i + 1) l

/-- **The entries of a list with the entry at the position `p` flagged.** -/
def flagAt (l : List α) : List (α × Bool) := flagFrom p 0 l

open Classical in
/-- Flagging flags at most one entry, and none for no position. -/
theorem flagFrom_flag_le : ∀ (i : ℕ) (l : List α),
    ((flagFrom p i l).filter (·.2)).length ≤ if ∃ j, p = some j ∧ i ≤ j then 1 else 0
  | _, [] => by simp [flagFrom]
  | i, e :: l => by
    have ih := flagFrom_flag_le (i + 1) l
    by_cases hp : p = some i
    · have hn : ¬ ∃ j, p = some j ∧ i + 1 ≤ j := by
        rintro ⟨j, hj, hle⟩
        rw [hp, Option.some.injEq] at hj
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at ih
      subst hp
      simp only [flagFrom, decide_true, List.filter_cons_of_pos, List.length_cons]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨i, rfl, le_rfl⟩)]
      omega
    · simp only [flagFrom, hp, decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
      refine ih.trans ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ⟨h1.choose, h1.choose_spec.1, by have := h1.choose_spec.2; omega⟩ h2
      · exact Nat.zero_le _
      · exact le_rfl

/-- Flagging a list at one position flags at most one entry. -/
theorem flagAt_flag_le (l : List α) : ((flagAt p l).filter (·.2)).length ≤ 1 := by
  refine (flagFrom_flag_le p 0 l).trans ?_
  split_ifs <;> omega

/-- A flagged entry sits at the flagged position. -/
theorem flagFrom_flagged : ∀ (i : ℕ) (l : List α) (tb : α × Bool), tb ∈ flagFrom p i l → tb.2 = true →
    ∃ j, p = some j ∧ i ≤ j ∧ l[j - i]? = some tb.1
  | _, [], _, h, _ => by simp [flagFrom] at h
  | i, e :: l, tb, h, hf => by
    simp only [flagFrom, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [decide_eq_true_eq] at hf
      exact ⟨i, hf, le_rfl, by simp⟩
    · obtain ⟨j, hj, hle, hget⟩ := flagFrom_flagged (i + 1) l tb h hf
      refine ⟨j, hj, by omega, ?_⟩
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact hget

/-- A flagged entry sits at the flagged position. -/
theorem flagAt_flagged (l : List α) (tb : α × Bool) (h : tb ∈ flagAt p l) (hf : tb.2 = true) :
    ∃ j, p = some j ∧ l[j]? = some tb.1 := by
  obtain ⟨j, hj, -, hget⟩ := flagFrom_flagged p 0 l tb h hf
  exact ⟨j, hj, by simpa using hget⟩

end Flags

/-! ## The entries of the kinds -/

section Kinds

variable {m R : ℕ} [NeZero R] (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)

/-- **The mirror of a local entry**: the adjoint letter of a matrix, a cup and a cap exchanged with the conjugate
letter. -/
def mirrorLE (e : LocalEntry m R) : LocalEntry m R :=
  if e.1.1 = 1 then ((1, e.1.2.1, adjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, adjTab e.2.2))
  else if e.1.1 = 2 then ((3, e.1.2.1, conjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, conjTab e.2.2))
  else if e.1.1 = 3 then ((2, e.1.2.1, conjLetter e.1.2.2.1, e.1.2.2.2), (e.2.1, conjTab e.2.2))
  else e

/-- Placing a mirrored entry is mirroring the placed entry. -/
theorem placeEntryL_mirrorLE {nA nC : ℕ} (a : Fin nA × TagRefsL nC) (e : LocalEntry m R) :
    placeEntryL a (mirrorLE adjLetter conjLetter adjTab conjTab e) =
      mirrorEL adjLetter conjLetter adjTab conjTab (placeEntryL a e) := by
  unfold mirrorLE mirrorEL placeEntryL
  split_ifs <;> rfl

/-- Mirroring preserves nonzero kinds. -/
theorem mirrorLE_kind_ne_zero (e : LocalEntry m R) (h : e.1.1 ≠ 0) :
    (mirrorLE adjLetter conjLetter adjTab conjTab e).1.1 ≠ 0 := by
  unfold mirrorLE
  split_ifs <;> first | exact h | exact (by decide : (1 : Fin 4) ≠ 0) | exact (by decide : (2 : Fin 4) ≠ 0) |
    exact (by decide : (3 : Fin 4) ≠ 0)

variable (idL jL : Fin m)

/-- **The pure cup of `k` strands**: identity cups on the strands, then the inversion letter on the strands of the
dual half. -/
def pureCupProg (k : ℕ) : List (LocalEntry m R) :=
  (List.range k).map (fun i => plainEntry 2 i idL 0) ++ (List.range k).map fun i => plainEntry 1 i jL 0

/-- The pure cup program has the stated length. -/
theorem pureCupProg_length (k : ℕ) : (pureCupProg (R := R) idL jL k).length = k + k := by
  simp [pureCupProg]

/-- **The entries of the pure cup from the strand count on are the inversion letters**, matrix entries. -/
theorem pureCupProg_kind (k j : ℕ) (e : LocalEntry m R) (hj : k ≤ j) (h : (pureCupProg idL jL k)[j]? = some e) :
    e.1.1 = 1 := by
  unfold pureCupProg at h
  rw [List.getElem?_append_right (by simpa using hj)] at h
  simp only [List.length_map, List.length_range, List.getElem?_map] at h
  obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

variable {nc nl : ℕ} (progs : Fin nc → List (LocalEntry m R)) (xFlag : Fin nc → Option ℕ) (sw : Fin nl → ℕ)
  (cupFlag : Fin nl → Option ℕ)

/-- **The flagged entries of an unreflected kind**: the program of a coupon or reader with the entry of its `X` path
flagged, or the pure cup of a letter with the inversion entry on the strand carrying the sector flagged (the typed
`X` and its dual; no flag on the other letters). -/
def qTUp (k : Fin (nc + nl)) : List (LocalEntry m R × Bool) :=
  Fin.addCases (motive := fun _ => List (LocalEntry m R × Bool)) (fun c => flagAt (xFlag c) (progs c))
    (fun a => flagAt (cupFlag a) (pureCupProg idL jL (sw a))) k

/-- **The flagged entries of a kind**: those of the unreflected kind, mirrored when the kind is reflected. -/
def qTM (c : Bool × Fin (nc + nl)) : List (LocalEntry m R × Bool) :=
  if c.1 then
    ((qTUp idL jL progs xFlag sw cupFlag c.2).map fun tb =>
      (mirrorLE adjLetter conjLetter adjTab conjTab tb.1, tb.2)).reverse
  else qTUp idL jL progs xFlag sw cupFlag c.2

/-- Each kind of the table has at most one flagged entry. -/
theorem qTUp_flag_le (k : Fin (nc + nl)) :
    ((qTUp idL jL progs xFlag sw cupFlag k).filter (·.2)).length ≤ 1 := by
  refine Fin.addCases (fun c => ?_) (fun a => ?_) k
  · simp only [qTUp, Fin.addCases_left]
    exact flagAt_flag_le _ _
  · simp only [qTUp, Fin.addCases_right]
    exact flagAt_flag_le _ _

/-- The flagged entries of the table have nonzero kind. -/
theorem qTUp_flag_kind (hxk : ∀ c j e, xFlag c = some j → (progs c)[j]? = some e → e.1.1 ≠ 0)
    (hck : ∀ a j, cupFlag a = some j → sw a ≤ j) (k : Fin (nc + nl)) :
    ∀ tb ∈ qTUp idL jL progs xFlag sw cupFlag k, tb.2 = true → tb.1.1.1 ≠ 0 := by
  refine Fin.addCases (fun c => ?_) (fun a => ?_) k
  · intro tb htb hf
    simp only [qTUp, Fin.addCases_left] at htb
    obtain ⟨j, hj, hget⟩ := flagAt_flagged _ _ tb htb hf
    exact hxk c j _ hj hget
  · intro tb htb hf
    simp only [qTUp, Fin.addCases_right] at htb
    obtain ⟨j, hj, hget⟩ := flagAt_flagged _ _ tb htb hf
    rw [pureCupProg_kind idL jL _ j _ (hck a j hj) hget]
    exact one_ne_zero

end Kinds

/-! ## The mirror of the moves at a twist -/

section Mirror

open Matrix

variable {m R D nA nC : ℕ} [NeZero D] {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (tabL : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2)
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (σ : K →+* K)
  (hadj : ∀ a, Tab (adjLetter a) = ((Tab a).map σ)ᵀ) (hconj : ∀ a, Tab (conjLetter a) = (Tab a).map σ)
  (hadjS : ∀ a τ, TabS (adjLetter a) τ = ((TabS a τ).map σ)ᵀ) (hconjS : ∀ a τ, TabS (conjLetter a) τ = (TabS a τ).map σ)
  (hadjTab : ∀ κ k τ, tabL (adjTab κ) k τ = (adjLetter (tabL κ k τ).1, (tabL κ k τ).2))
  (hconjTab : ∀ κ k τ, tabL (conjTab κ) k τ = (conjLetter (tabL κ k τ).1, (tabL κ k τ).2))

/-- **The moves of flagged entries at a twist**: the flagged entry reads the twisted part of its letter. -/
def secMoves (z : List (Fin D) × List (Fin D)) (τ : Fin 2) (L : List (RefEntryL m R nA nC × Bool)) :
    List (Move K sd) :=
  L.map fun tb => if tb.2 then (instantiateRefL tabL z tb.1).decode.1.toMove
      (fun _ => TabS (instantiateRefL tabL z tb.1).2.2.1 τ)
    else (codeMove Tab (instantiateRefL tabL z tb.1)).1

include hadjS hconjS hadjTab hconjTab in
/-- The twisted move of a mirrored entry. -/
theorem twistMove_mirrorEL (z : List (Fin D) × List (Fin D)) (τ : Fin 2) (e : RefEntryL m R nA nC) :
    (instantiateRefL tabL z (mirrorEL adjLetter conjLetter adjTab conjTab e)).decode.1.toMove
        (fun _ => TabS (instantiateRefL tabL z (mirrorEL adjLetter conjLetter adjTab conjTab e)).2.2.1 τ) =
      mirrorMove σ ((instantiateRefL tabL z e).decode.1.toMove (fun _ => TabS (instantiateRefL tabL z e).2.2.1 τ)) := by
  obtain ⟨⟨kind, i, a, s⟩, b, ak, κ⟩ := e
  fin_cases kind <;> cases b <;>
    simp [mirrorEL, instantiateRefL, MoveCode.decode, SMove.toMove, mirrorMove, hadjS, hconjS, hadjTab, hconjTab]

include hadj hconj hadjS hconjS hadjTab hconjTab in
/-- **The moves of the mirrored entries at a twist are the mirror of the moves.** -/
theorem secMoves_mirror (z : List (Fin D) × List (Fin D)) (τ : Fin 2) (L : List (RefEntryL m R nA nC × Bool)) :
    secMoves Tab TabS tabL z τ ((L.map fun tb => (mirrorEL adjLetter conjLetter adjTab conjTab tb.1, tb.2)).reverse) =
      mirror σ (secMoves Tab TabS tabL z τ L) := by
  simp only [secMoves, mirror, List.map_reverse, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun tb _ => ?_
  cases tb.2
  · exact refMoveL_mirrorEL Tab tabL adjLetter conjLetter adjTab conjTab σ hadj hconj hadjTab hconjTab z tb.1
  · exact twistMove_mirrorEL TabS tabL adjLetter conjLetter adjTab conjTab σ hadjS hconjS hadjTab hconjTab z τ tb.1

end Mirror

/-! ## The table of the kinds of a compiled expression -/

section Compiled

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d nJ c : ℕ} [NeZero d] [NeZero (closedSlots N T * posBound ρ roleOf (d := d))]
  (liftL : Fin (lettersOfL 2 (closedSlots N T) d nJ) → Fin (lettersOfL c (closedSlots N T) d nJ))
  (adjLetter conjLetter : Fin (lettersOfL c (closedSlots N T) d nJ) → Fin (lettersOfL c (closedSlots N T) d nJ))
  (adjTab conjTab :
    Fin (closedSlots N T * posBound ρ roleOf (d := d)) → Fin (closedSlots N T * posBound ρ roleOf (d := d)))
  (idL jL : Fin (lettersOfL c (closedSlots N T) d nJ)) (xFlag : Fin (withReaders T.signature).coupons → Option ℕ)
  (s : Fin T.letters → ℕ) (cupFlag : Fin T.letters → Option ℕ)

end Compiled

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
