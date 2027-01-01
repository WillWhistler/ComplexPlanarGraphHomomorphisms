module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCodedMirror
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpLabelData
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupSec
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCodesGood
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupMatKernels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLetterTables
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernels of the cup codes of type Q

See Lemma 17.27.

The flagged entries of the cup of a letter in the table of the kinds are the identity cups on its strands and the
inversion letters on the strands of the dual half, the entry `cupFlag` flagged (`flagAt_pureCupProg`). So the moves of
a cup code at a twist are the nested identity cups followed by a matrix on each strand of the first half: the inversion
letter, or the twisted letter at the flagged strand (`secMoves_qTM_cup`), and its kernel at a word of the two legs is
the product of their entries between every strand of the dual leg and its mirror strand of the letter leg
(`kern_qTM_cup`). With the inversion letter `jinvMat`, the twisted letter the inversion restricted to the sector of its
column (`cupTwS`) and the flag on the multiplicity strand of the dual of the typed `X` (`qCupFlag`), this is the matrix
part of the relaxed cup at the twist (`qRelM₀_eq_cupG`): the pairing with the reversed inverse strands, restricted to
the sector of the letter leg read on its multiplicity strand. Hence the local matrix parts of the cup codes are the
kernels of their programs (`qM₀C_cup`, the hypothesis `hM₀` of `atomForm_codes` at the cup codes of the letters), and
the cup programs have the widths of their words (`range_qTM_cup`).

The cups of a comparison are at the letters of the compiled expression (`cupAtLetter_qCmpExpr`), and the ribbon form
needs the kernel forms only at such codes (`atomForm_codes_on`). The adjoints and conjugates of the coded alphabet come
from those of its plain letters and twisted parts (`codedTab_adj`, `codedTab_conj`, `codedTwist_adj`, `codedTwist_conj`;
the twisted parts of the inversion letter are self-adjoint, `cupTwS_adj`, as the sector is kept by the inversion,
`qSecV_jinv`), and at the even parities every move with the shift zero is homogeneous (`hH_qTM_zero`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record LabelProp
open scoped BigOperators Matrix

namespace Strand

/-! ## Flags on concatenations and ranges -/

section Flags

variable {α : Type} (p : Option ℕ)

/-- Flagging a concatenation flags each part, with the second shifted. -/
theorem flagFrom_append : ∀ (i : ℕ) (l l' : List α),
    flagFrom p i (l ++ l') = flagFrom p i l ++ flagFrom p (i + l.length) l'
  | i, [], l' => by simp [flagFrom]
  | i, e :: l, l' => by
    rw [List.cons_append, flagFrom, flagFrom, flagFrom_append (i + 1) l l', List.cons_append, List.length_cons,
      show i + 1 + l.length = i + (l.length + 1) by omega]

/-- Flagging a mapped shifted range. -/
theorem flagFrom_map_range' (f : ℕ → α) : ∀ (i s k : ℕ),
    flagFrom p i ((List.range' s k).map f) =
      (List.range' s k).map fun j => (f j, decide (p = some (i + (j - s))))
  | _, _, 0 => rfl
  | i, s, k + 1 => by
    rw [List.range'_succ, List.map_cons, flagFrom, flagFrom_map_range' f (i + 1) (s + 1) k, List.map_cons,
      Nat.sub_self, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range'_1] at hj
    rw [show i + 1 + (j - (s + 1)) = i + (j - s) by omega]

/-- Flagging a mapped range flags the position `p`. -/
theorem flagFrom_map_range (f : ℕ → α) (i k : ℕ) :
    flagFrom p i ((List.range k).map f) = (List.range k).map fun j => (f j, decide (p = some (i + j))) := by
  rw [List.range_eq_range', flagFrom_map_range']
  simp only [Nat.sub_zero]

/-- Flagging position `j` of a list starting at `i` flags exactly one entry when `i ≤ j < i +
    length` and none otherwise. -/
theorem flagFrom_count_some (j : ℕ) : ∀ (i : ℕ) (l : List α),
    ((flagFrom (some j) i l).filter (·.2)).length = if i ≤ j ∧ j < i + l.length then 1 else 0
  | i, [] => by rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [List.length_nil]; omega))]; rfl
  | i, e :: l => by
    have ih := flagFrom_count_some j (i + 1) l
    by_cases hji : j = i
    · subst hji
      rw [flagFrom, List.filter_cons_of_pos (by simp), List.length_cons, ih,
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true (by simp only [List.length_cons]; omega))]
    · rw [flagFrom, List.filter_cons_of_neg (by simp [hji]), ih]
      simp only [List.length_cons]
      split_ifs <;> omega

/-- Flagging with no position flags nothing. -/
theorem flagFrom_count_none : ∀ (i : ℕ) (l : List α), ((flagFrom (none : Option ℕ) i l).filter (·.2)).length = 0
  | _, [] => rfl
  | i, e :: l => by
    rw [flagFrom, List.filter_cons_of_neg (by simp)]
    exact flagFrom_count_none (i + 1) l

end Flags

/-! ## The flagged pure cups -/

section PureCups

open Ribbon

variable {m R : ℕ} [NeZero R] (idL jL : Fin m)

/-- **The flagged entries of the pure cup**: the identity cups and the inversion letters, the entry at `p` flagged. -/
theorem flagAt_pureCupProg (p : Option ℕ) (k : ℕ) :
    flagAt p (pureCupProg (R := R) idL jL k) =
      (List.range k).map (fun i => (plainEntry 2 i idL 0, decide (p = some i))) ++
        (List.range k).map fun i => (plainEntry 1 i jL 0, decide (p = some (k + i))) := by
  simp only [flagAt, pureCupProg, flagFrom_append, flagFrom_map_range, List.length_map, List.length_range,
    Nat.zero_add]

/-- Flagging a position within the pure cup program flags one entry. -/
theorem flagAt_pureCupProg_count_some (j k : ℕ) (hj : j < k + k) :
    ((flagAt (some j) (pureCupProg (R := R) idL jL k)).filter (·.2)).length = 1 := by
  rw [flagAt, flagFrom_count_some, pureCupProg_length, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

/-- Flagging no position of the pure cup program flags nothing. -/
theorem flagAt_pureCupProg_count_none (k : ℕ) :
    ((flagAt none (pureCupProg (R := R) idL jL k)).filter (·.2)).length = 0 :=
  flagFrom_count_none 0 _

end PureCups

/-! ## The ranges of the matrices on the first half -/

section Mats

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d]

/-- A list of matrix moves at positions below `L` is in range. -/
theorem range_map_mat (J : ℕ → Matrix (Fin d) (Fin d) K) :
    ∀ (l : List ℕ) (L : ℕ), (∀ i ∈ l, i < L) →
      InRange (l.map fun i => Move.mat i (J i)) L ∧ widthOut (l.map fun i => Move.mat i (J i)) L = L
  | [], _, _ => ⟨trivial, rfl⟩
  | i :: l, L, h => by
    obtain ⟨h1, h2⟩ := range_map_mat J l L fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨⟨h i List.mem_cons_self, h1⟩, h2⟩

/-- **The nested cups followed by the matrices on the first half** act in range from the empty word and end on twice
the strands. -/
theorem range_cups_mats (J : ℕ → Matrix (Fin d) (Fin d) K) (k : ℕ) :
    InRange (cupsAt (K := K) (d := d) 0 k ++ matsAt J k) 0 ∧
      widthOut (cupsAt (K := K) (d := d) 0 k ++ matsAt J k) 0 = 2 * k := by
  have hw : widthOut (cupsAt (K := K) (d := d) 0 k) 0 = 2 * k := by rw [widthOut_cupsAt]; omega
  obtain ⟨h1, h2⟩ := range_map_mat J (List.range k) (2 * k) fun i hi => by rw [List.mem_range] at hi; omega
  refine ⟨inRange_append _ _ _ (cupsAt_range k 0 0 le_rfl) (by rw [hw]; exact h1), ?_⟩
  rw [widthOut_append, hw]
  exact h2

end Mats

section Digits

variable {d : ℕ} [NeZero d] {n : ℕ} (s : Fin n → ℕ)

/-- The entry of a digit list at a position within the first letter is that digit. -/
theorem at'_digits_append_left (a : Fin n) (c : Fin (d ^ s a)) (l : List (Fin d)) (i : ℕ) (hi : i < s a) :
    at' (digits s a c ++ l) i = finFunctionFinEquiv.symm c ⟨i, hi⟩ := by
  have h : i < (digits s a c).length := by rw [length_digits]; exact hi
  show (digits s a c ++ l).getD i 0 = _
  rw [List.getD_append _ _ _ _ h]
  simp [digits, List.getD_eq_getElem?_getD, hi]

/-- The entry of a digit list past the first letter is the entry of the rest. -/
theorem at'_digits_append_right (a : Fin n) (c : Fin (d ^ s a)) (l : List (Fin d)) (j : ℕ) :
    at' (digits s a c ++ l) (s a + j) = at' l j := by
  show (digits s a c ++ l).getD (s a + j) 0 = l.getD j 0
  rw [List.getD_append_right _ _ _ _ (by rw [length_digits]; omega), length_digits, Nat.add_sub_cancel_left]

end Digits

end Strand

namespace Ribbon

open Strand

/-! ## The moves and kernels of the cup codes -/

section Codes

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) [NeZero Tb.letters] {m R D : ℕ} [NeZero R] [NeZero D] {K : Type} [CommRing K]
  {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (tabL : Fin R → Fin ((withReaders Tb.signature).coupons + Tb.letters) → ConfigL D (1 + 2 * N) → Fin m × ZMod 2)
  (z : List (Fin D) × List (Fin D))
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m)
  (progs : Fin (withReaders Tb.signature).coupons → List (LocalEntry m R))
  (xFlag : Fin (withReaders Tb.signature).coupons → Option ℕ) (sw : Fin Tb.letters → ℕ)
  (cupFlag : Fin Tb.letters → Option ℕ)

open scoped Notation.QT

/-- **The matrix on the strand `i` of the first half of a cup**: the twisted part of the inversion letter at the twist
on the flagged strand, the inversion letter elsewhere. -/
def cupMatJ (p : Option ℕ) (k : ℕ) (τ : Fin 2) (i : ℕ) : Matrix (Fin sd) (Fin sd) K :=
  if p = some (k + i) then TabS jL τ else Tab jL

/-- The coded atom of a cup code. -/
theorem qAtomQC_qTM_cup (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N)) :
    qAtomQC (T := Tb) (N := N) QT (false, (Fin.natAdd _ a', rs)) =
      (flagAt (cupFlag a') (pureCupProg idL jL (sw a'))).map fun tb =>
        (placeEntryL (Fin.natAdd (withReaders Tb.signature).coupons a', rs) tb.1, tb.2) := by
  simp only [qAtomQC, qTM, qTUp, Fin.addCases_right, Bool.false_eq_true, ite_false]

/-- **The moves of a cup code at a twist**: the nested identity cups of its strands, then the inversion letters on the
strands of the dual half, the twisted part at the flagged strand. -/
theorem secMoves_qTM_cup (hid : Tab idL = 1) (hck : ∀ a j, cupFlag a = some j → sw a ≤ j) (a' : Fin Tb.letters)
    (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2) :
    secMoves Tab TabS tabL z τ (qAtomQC (T := Tb) (N := N) QT (false, (Fin.natAdd _ a', rs))) =
      cupsAt 0 (sw a') ++ matsAt (cupMatJ Tab TabS jL (cupFlag a') (sw a') τ) (sw a') := by
  rw [qAtomQC_qTM_cup, flagAt_pureCupProg]
  simp only [secMoves, List.map_append, List.map_map, cupsAt, matsAt]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hf : decide (cupFlag a' = some i) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      have := hck a' i h
      rw [List.mem_range] at hi
      omega
    simp only [Function.comp_apply, hf, Bool.false_eq_true, ite_false]
    simp [instantiateRefL, placeEntryL, plainEntry, codeMove, MoveCode.decode, SMove.toMove, hid]
  · refine List.map_congr_left fun i _ => ?_
    unfold cupMatJ
    by_cases hf : cupFlag a' = some (sw a' + i)
    · simp [hf, instantiateRefL, placeEntryL, plainEntry, MoveCode.decode, SMove.toMove]
    · simp [hf, instantiateRefL, placeEntryL, plainEntry, codeMove, MoveCode.decode, SMove.toMove]

/-- **The kernel of a cup code at a twist**: at a word of twice its strands the product over the strands of the dual
half of the entries of their matrices between the strand and its mirror strand. -/
theorem kern_qTM_cup (par : Fin sd → ZMod 2) (hid : Tab idL = 1) (hck : ∀ a j, cupFlag a = some j → sw a ≤ j)
    (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2) (w : List (Fin sd)) :
    kern par (secMoves Tab TabS tabL z τ (qAtomQC (T := Tb) (N := N) QT (false, (Fin.natAdd _ a', rs)))) w [] =
      if w.length = 2 * sw a' then
        ∏ i ∈ Finset.range (sw a'), cupMatJ Tab TabS jL (cupFlag a') (sw a') τ i (at' w i) (at' w (2 * sw a' - 1 - i))
      else 0 := by
  unfold kern
  rw [secMoves_qTM_cup Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag hid hck]
  exact run_mats_cupsAt par _ _ w

/-- A cup code with a flag has exactly one flagged entry. -/
theorem count_qTM_cup_some (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N)) (j : ℕ) (h : cupFlag a' = some j)
    (hj : j < sw a' + sw a') :
    ((qAtomQC (T := Tb) (N := N) QT (false, (Fin.natAdd _ a', rs))).filter (fun tb => tb.2)).length = 1 := by
  rw [qAtomQC_qTM_cup, List.filter_map, List.length_map, h]
  exact flagAt_pureCupProg_count_some idL jL j _ hj

/-- A cup code without a flag has no flagged entry. -/
theorem count_qTM_cup_none (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N)) (h : cupFlag a' = none) :
    ((qAtomQC (T := Tb) (N := N) QT (false, (Fin.natAdd _ a', rs))).filter (fun tb => tb.2)).length = 0 := by
  rw [qAtomQC_qTM_cup, List.filter_map, List.length_map, h]
  exact flagAt_pureCupProg_count_none idL jL _

/-- The cup code programs are in range. -/
theorem range_qTM_cup (hid : Tab idL = 1) (hck : ∀ a j, cupFlag a = some j → sw a ≤ j) (a' : Fin Tb.letters)
    (hsw : sw (qDualLetter ρ a') = sw a') (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2) :
    InRange (secMoves Tab TabS tabL z τ (qAtomQC (T := Tb) (N := N) QT (false, (Fin.natAdd _ a', rs))))
        (strandLen sw (qInpQ ρ (false, (Fin.natAdd _ a', rs)))) ∧
      widthOut (secMoves Tab TabS tabL z τ (qAtomQC (T := Tb) (N := N) QT (false, (Fin.natAdd _ a', rs))))
        (strandLen sw (qInpQ ρ (false, (Fin.natAdd _ a', rs)))) =
        strandLen sw (qOutQ ρ (false, (Fin.natAdd _ a', rs))) := by
  rw [secMoves_qTM_cup Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag hid hck]
  have hi : qInpQ ρ (false, (Fin.natAdd (withReaders Tb.signature).coupons a', rs)) = [] := (qWords_cup_inp ρ a').symm
  have ho : qOutQ ρ (false, (Fin.natAdd (withReaders Tb.signature).coupons a', rs)) = [qDualLetter ρ a', a'] :=
    (qWords_cup_out ρ a').symm
  rw [hi, ho, strandLen_nil, strandLen_cons, strandLen_cons, strandLen_nil, hsw]
  obtain ⟨h1, h2⟩ := range_cups_mats (cupMatJ Tab TabS jL (cupFlag a') (sw a') τ) (sw a')
  exact ⟨h1, by rw [h2]; omega⟩

end Codes

/-! ## The relaxed cups as kernels of the cup codes -/

section RelCups

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) [NeZero Tb.letters]
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] {m : ℕ}
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K) (jL : Fin m)
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {kq : ℕ} (crd : Gq × Fin kq ↪ Fin sd) (secV : Fin sd → Fin 2)
  (rdS : ∀ y, Fin (sd ^ sOf ρ y) → Fin 2)

/-- A letter and its dual have the same number of strands. -/
theorem sOf_qDualLetter (a' : Fin Tb.letters) : sOf ρ (qDualLetter ρ a') = sOf ρ a' := by
  by_cases h : ∃ x, ρ.letter x = a'
  · obtain ⟨x, rfl⟩ := h
    rw [qDualLetter_letter]
    exact sOf_dualL ρ x
  · unfold qDualLetter
    rw [dite_eq_right_of_eq_false (eq_false h)]

open Classical in
/-- **The flagged strand of the cup of a letter**: on the typed `X` the inversion entry on the multiplicity strand of
its dual, which faces the multiplicity strand of the letter leg; no flag on the other letters. -/
def qCupFlag (a' : Fin Tb.letters) : Option ℕ :=
  if h : ∃ b, a' = ρ.letter (.odd b) then some (sOf ρ a' + multIdx (!h.choose)) else none

/-- The cup flag of a letter is at least its number of strands. -/
theorem qCupFlag_le (a' : Fin Tb.letters) (j : ℕ) (h : qCupFlag ρ a' = some j) : sOf ρ a' ≤ j := by
  unfold qCupFlag at h
  split_ifs at h
  · rw [Option.some.injEq] at h
    omega

/-- The cup flag of an odd letter is at its multiplicity strand. -/
theorem qCupFlag_odd (b : Bool) :
    qCupFlag ρ (ρ.letter (.odd b)) = some (sOf ρ (ρ.letter (.odd b)) + multIdx (!b)) := by
  have h : ∃ b', ρ.letter (CompiledLetter.odd b : CompiledLetter N) = ρ.letter (.odd b') := ⟨b, rfl⟩
  have hc : h.choose = b := (CompiledLetter.odd.inj (ρ.letter_injective h.choose_spec)).symm
  unfold qCupFlag
  rw [dite_eq_left_of_eq_true (eq_true h), hc]

/-- Letters other than the odd letters have no cup flag. -/
theorem qCupFlag_of_not (a' : Fin Tb.letters) (h : ¬ ∃ b, a' = ρ.letter (.odd b)) : qCupFlag ρ a' = none := by
  unfold qCupFlag
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- **The twisted parts of the inversion letter**: the inversion restricted to the columns of the sector `τ`. -/
def cupTwS (τ : Fin 2) : Matrix (Fin sd) (Fin sd) K :=
  Matrix.of fun u v => if u = jinv crd v ∧ secV v = τ then 1 else 0

/-- **The matrix part of a cup code at a twist** read on the strand coordinates of its legs: the kernel of the nested
cups with the inversion letters, the twisted part at the flagged strand; zero at the twist `1` without a flag. -/
def cupG (a' : Fin Tb.letters) (τ : Fin 2) (w : List (Fin sd)) : K :=
  if (qCupFlag ρ a').isSome ∨ τ = 0 then
    (if w.length = 2 * sOf ρ a' then
      ∏ i ∈ Finset.range (sOf ρ a'),
        cupMatJ Tab TabS jL (qCupFlag ρ a') (sOf ρ a') τ i (at' w i) (at' w (2 * sOf ρ a' - 1 - i))
    else 0)
  else 0

variable (hTab : Tab jL = jinvMat crd) (hTabS : ∀ τ, TabS jL τ = cupTwS crd secV τ)

include hTab hTabS in
/-- The entries of the cup matrices. -/
theorem cupMatJ_apply (p : Option ℕ) (k : ℕ) (τ : Fin 2) (i : ℕ) (u v : Fin sd) :
    cupMatJ Tab TabS jL p k τ i u v = if u = jinv crd v ∧ (p = some (k + i) → secV v = τ) then 1 else 0 := by
  unfold cupMatJ
  by_cases hp : p = some (k + i)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), hTabS]
    simp [cupTwS, hp]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp), hTab]
    simp [jinvMat_apply, hp]

include hTab hTabS in
/-- The product of the cup matrices along a strand list. -/
theorem prod_cupMatJ (p : Option ℕ) (k : ℕ) (τ : Fin 2) (w : List (Fin sd)) :
    ∏ i ∈ Finset.range k, cupMatJ Tab TabS jL p k τ i (at' w i) (at' w (2 * k - 1 - i)) =
      if ∀ i ∈ Finset.range k, at' w i = jinv crd (at' w (2 * k - 1 - i)) ∧
        (p = some (k + i) → secV (at' w (2 * k - 1 - i)) = τ) then 1 else 0 := by
  rw [← Finset.prod_boole]
  exact Finset.prod_congr rfl fun i _ => cupMatJ_apply Tab TabS jL crd secV hTab hTabS p k τ i _ _

/-- An index is the relative partner of `e` iff their digits correspond. -/
theorem eq_relPartner_iff (x : CompiledLetter N) (d : Fin (sd ^ sOf ρ (ρ.letter (CompiledLetter.dualL x))))
    (e : Fin (sd ^ sOf ρ (ρ.letter x))) :
    d = relPartner ρ (sOf_dualL ρ) crd x e ↔ ∀ j, finFunctionFinEquiv.symm d j =
      jinv crd (finFunctionFinEquiv.symm e (cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x j)) := by
  unfold relPartner
  constructor
  · rintro rfl j
    rw [Equiv.symm_apply_apply]
  · intro h
    apply finFunctionFinEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    exact h j

variable (hrdX : ∀ b c (h : multIdx b < sOf ρ (ρ.letter (.odd b))),
    rdS (ρ.letter (.odd b)) c = secV (finFunctionFinEquiv.symm c ⟨multIdx b, h⟩))
  (hrd0 : ∀ y c, ¬ QIsX ρ y → rdS y c = 0)

include hTab hTabS hrdX hrd0 in
/-- **The matrix parts of the relaxed cup of a letter are the matrix parts of its cup code**: the pairing of the
strands of the letter leg with the reversed inverse strands of the dual leg is the product of the inversion letters
between the mirror strands, and the restriction to the sector of the letter leg, read on its multiplicity strand, is
the twisted part on the facing strand of the dual leg. -/
theorem qRelM₀_eq_cupG (x : CompiledLetter N) (τ : Fin 2)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ([] : List (Fin Tb.letters))) :
    qRelM₀ ρ (sOf_dualL ρ) crd (K := K) rdS x τ y c =
      cupG ρ Tab TabS jL (ρ.letter x) τ (toListS (sOf ρ) _ y) := by
  obtain ⟨d, e, ⟨⟩⟩ := y
  have hk' := sOf_dualL ρ x
  have hw : toListS (sOf ρ) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] (d, e, ()) =
      digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ []) := rfl
  rw [hw]
  have hlen : (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])).length = 2 * sOf ρ (ρ.letter x) := by
    simp only [List.length_append, length_digits, List.length_nil]
    omega
  have hL : ∀ i (hi : i < sOf ρ (ρ.letter (CompiledLetter.dualL x))),
      at' (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])) i = finFunctionFinEquiv.symm d ⟨i, hi⟩ :=
    fun i hi => at'_digits_append_left _ _ d _ i hi
  have hR : ∀ i (hi : i < sOf ρ (ρ.letter x)),
      at' (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])) (2 * sOf ρ (ρ.letter x) - 1 - i) =
        finFunctionFinEquiv.symm e ⟨sOf ρ (ρ.letter x) - 1 - i, by omega⟩ := fun i hi => by
    rw [show 2 * sOf ρ (ρ.letter x) - 1 - i =
        sOf ρ (ρ.letter (CompiledLetter.dualL x)) + (sOf ρ (ρ.letter x) - 1 - i) by omega,
      at'_digits_append_right, at'_digits_append_left _ _ e _ _ (by omega)]
  have hpart : d = relPartner ρ (sOf_dualL ρ) crd x e ↔ ∀ i ∈ Finset.range (sOf ρ (ρ.letter x)),
      at' (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])) i =
        jinv crd (at' (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])) (2 * sOf ρ (ρ.letter x) - 1 - i)) := by
    rw [eq_relPartner_iff]
    constructor
    · intro h i hi
      rw [Finset.mem_range] at hi
      rw [hL i (by omega), hR i hi, h ⟨i, by omega⟩]
      rfl
    · intro h j
      have := h j.val (Finset.mem_range.2 (by omega))
      rw [hL j.val j.isLt, hR j.val (by omega)] at this
      rw [this]
      rfl
  unfold qRelM₀ cupG
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlen), prod_cupMatJ Tab TabS jL crd secV hTab hTabS]
  by_cases hX : ∃ b, x = .odd b
  · obtain ⟨b, rfl⟩ := hX
    have hk4 := sOf_odd ρ b
    have hmb : multIdx b < sOf ρ (ρ.letter (.odd b)) := by rw [hk4]; cases b <;> simp [multIdx]
    have hmb' : multIdx (!b) < sOf ρ (ρ.letter (.odd b)) := by rw [hk4]; cases b <;> simp [multIdx]
    have hface : sOf ρ (ρ.letter (.odd b)) - 1 - multIdx (!b) = multIdx b := by rw [hk4]; cases b <;> simp [multIdx]
    rw [qCupFlag_odd]
    simp only [Option.isSome_some, true_or, ite_true]
    refine if_congr ?_ rfl rfl
    rw [hpart, hrdX b e hmb]
    constructor
    · rintro ⟨hτ, h⟩ i hi
      refine ⟨h i hi, fun hm => ?_⟩
      rw [Option.some.injEq, Nat.add_left_cancel_iff] at hm
      subst hm
      rw [hR _ hmb', ← hτ]
      exact congrArg (fun j => secV (finFunctionFinEquiv.symm e j)) (Fin.ext hface)
    · intro h
      refine ⟨?_, fun i hi => (h i hi).1⟩
      have := (h (multIdx (!b)) (Finset.mem_range.2 hmb')).2 rfl
      rw [hR _ hmb'] at this
      rw [← this]
      exact congrArg (fun j => secV (finFunctionFinEquiv.symm e j)) (Fin.ext hface.symm)
  · have hnX : ¬ ∃ b, ρ.letter x = ρ.letter (.odd b) := fun ⟨b, h⟩ => hX ⟨b, ρ.letter_injective h⟩
    rw [qCupFlag_of_not ρ _ hnX, hrd0 _ e hnX]
    simp only [Option.isSome_none, Bool.false_eq_true, false_or]
    by_cases hτ : τ = 0
    · subst hτ
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      refine if_congr ?_ rfl rfl
      rw [hpart]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ)]
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ h.1.symm)

/-- Casting a strand matrix along equal words, read on strand lists. -/
theorem castMatW_toListS {u u' v v' : List (Fin Tb.letters)} (hu : u = u') (hv : v = v')
    (X : Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) v) (WordIdx (strandDim (d := sd) (sOf ρ)) u) K)
    (F : List (Fin sd) → K) (h : ∀ y x, X y x = F (toListS (sOf ρ) v y))
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) v') (x : WordIdx (strandDim (d := sd) (sOf ρ)) u') :
    castMatW hu hv X y x = F (toListS (sOf ρ) v' y) := by
  subst hu; subst hv; exact h y x

/-- Casting blocks read on strand lists. -/
theorem castBlkW_toListS {Λ : Type} {u u' v v' : List (Fin Tb.letters)} (hu : u = u') (hv : v = v')
    (X : Path Λ u → Path Λ v →
      Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) v) (WordIdx (strandDim (d := sd) (sOf ρ)) u) K)
    (F : List (Fin sd) → K) (h : ∀ p q y x, X p q y x = F (toListS (sOf ρ) v y)) (p : Path Λ u') (q : Path Λ v')
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) v') (x : WordIdx (strandDim (d := sd) (sOf ρ)) u') :
    castBlkW hu hv X p q y x = F (toListS (sOf ρ) v' y) := by
  subst hu; subst hv; exact h p q y x

include hTab hTabS hrdX hrd0 in
/-- **The cups of the letters at the relaxed matrix parts are the matrix parts of the cup codes.** -/
theorem qCupBase_relM₀ {J₀ : Type} (x : CompiledLetter N) (τ : Fin 2) (p : Path J₀ ([] : List (Fin Tb.letters)))
    (q : Path J₀ [qDualLetter ρ (ρ.letter x), ρ.letter x])
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) [qDualLetter ρ (ρ.letter x), ρ.letter x])
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ([] : List (Fin Tb.letters))) :
    qCupBase ρ (fun x' (_ _ : J₀) => qRelM₀ ρ (sOf_dualL ρ) crd (K := K) rdS x' τ) (ρ.letter x) p q y c =
      cupG ρ Tab TabS jL (ρ.letter x) τ (toListS (sOf ρ) _ y) := by
  have h : ∃ x', ρ.letter x' = ρ.letter x := ⟨x, rfl⟩
  unfold qCupBase
  rw [dite_eq_left_of_eq_true (eq_true h)]
  refine (castBlkW_toListS ρ rfl _ _ (cupG ρ Tab TabS jL (ρ.letter h.choose) τ)
    (fun _ _ y c => qRelM₀_eq_cupG ρ Tab TabS jL crd secV rdS hTab hTabS hrdX hrd0 h.choose τ y c) p q y c).trans ?_
  rw [h.choose_spec]

end RelCups


/-! ## The strand-local sector reader on the cups -/

section SecStrand

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

open Classical in
/-- **The sector of a strand value**: the sector of its code, `0` off the codes. -/
def qSecV {Gq : Type} {sd : ℕ} (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (v : Fin sd) : Fin 2 :=
  if hv : ∃ p, crd p = v then qSecCode (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) hv.choose.2
  else 0

/-- The sector of a coordinate, inverted. -/
theorem qSecV_jinv {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {sd : ℕ}
    (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (v : Fin sd) :
    qSecV (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) crd (jinv crd v) =
      qSecV (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) crd v :=
  code_jinv crd _ 0 v

/-- **On the typed `X` the strand-local sector is the sector of the multiplicity strand** (the hypothesis `hrdX` of
`qM₀C_cup` at `rdS := qSecStrand`). -/
theorem qSecStrand_odd {Gq : Type} {sd : ℕ} (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (b : Bool)
    (c : Fin (sd ^ sOf ρ (ρ.letter (.odd b)))) (h : multIdx b < sOf ρ (ρ.letter (.odd b))) :
    qSecStrand (ρ := ρ) (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) crd (ρ.letter (.odd b)) c =
      qSecV (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) crd
        (finFunctionFinEquiv.symm c ⟨multIdx b, h⟩) := by
  have h2 : ∃ b', ρ.letter (CompiledLetter.odd b : CompiledLetter N) = ρ.letter (.odd b') := ⟨b, rfl⟩
  have c2 : h2.choose = b := (CompiledLetter.odd.inj (ρ.letter_injective h2.choose_spec)).symm
  have hs : strandAt c (multIdx b) = some (finFunctionFinEquiv.symm c ⟨multIdx b, h⟩) := by
    unfold strandAt
    rw [dite_eq_left_of_eq_true (eq_true h)]
  unfold qSecStrand
  rw [dite_eq_left_of_eq_true (eq_true h2), c2, hs]
  rfl

end SecStrand

/-! ## The adjoints and conjugates of the cup letters -/

section CupLetters

variable {K : Type} [CommRing K] {sd : ℕ} {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {kq : ℕ}
  (crd : Gq × Fin kq ↪ Fin sd) (secV : Fin sd → Fin 2) (σ : K →+* K)

/-- **The twisted parts of the inversion letter are symmetric** when the sector is kept by the inversion. -/
theorem cupTwS_transpose (hsec : ∀ v, secV (jinv crd v) = secV v) (τ : Fin 2) :
    (cupTwS (K := K) crd secV τ)ᵀ = cupTwS crd secV τ := by
  ext u v
  simp only [Matrix.transpose_apply, cupTwS, Matrix.of_apply]
  have : (v = jinv crd u ∧ secV u = τ) ↔ (u = jinv crd v ∧ secV v = τ) := by
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨(jinv_jinv crd u).symm, by rw [hsec]; exact h⟩
    · rintro ⟨rfl, h⟩; exact ⟨(jinv_jinv crd v).symm, by rw [hsec]; exact h⟩
  simp only [this]

/-- The twisted cup tables under a field map. -/
theorem cupTwS_map (τ : Fin 2) : (cupTwS (K := K) crd secV τ).map σ = cupTwS crd secV τ := by
  ext u v
  simp only [Matrix.map_apply, cupTwS, Matrix.of_apply]
  split_ifs <;> simp

/-- **The twisted parts of the inversion letter are their own adjoints** (`hadjS` at the inversion letter). -/
theorem cupTwS_adj (hsec : ∀ v, secV (jinv crd v) = secV v) (τ : Fin 2) :
    cupTwS (K := K) crd secV τ = ((cupTwS crd secV τ).map σ)ᵀ := by
  rw [cupTwS_map, cupTwS_transpose crd secV hsec]

/-- **The twisted parts of the inversion letter are their own conjugates** (`hconjS` at the inversion letter). -/
theorem cupTwS_conj (τ : Fin 2) : cupTwS (K := K) crd secV τ = (cupTwS crd secV τ).map σ :=
  (cupTwS_map crd secV σ τ).symm

end CupLetters


/-! ## The adjoints and conjugates on the coded alphabet -/

section CodedClosure

variable {K : Type} [CommRing K] {sd : ℕ} (ι : K) {m₀ : ℕ} (Tab₀ : Fin m₀ → Matrix (Fin sd) (Fin sd) K)
  (TabS₀ : Fin m₀ → Fin 2 → Matrix (Fin sd) (Fin sd) K) (σ : K →+* K) (f : Fin m₀ → Fin m₀)

/-- **A map of the plain letters on the coded alphabet**: the plain letters mapped, the coded letters mapped at the
opposite code. -/
def codedMap : Fin (m₀ + m₀ * 4) → Fin (m₀ + m₀ * 4) :=
  Fin.addCases (fun ℓ => Fin.castAdd (m₀ * 4) (f ℓ)) fun j =>
    Fin.natAdd m₀ (finProdFinEquiv (f (finProdFinEquiv.symm j).1, -(finProdFinEquiv.symm j).2))

/-- The base of a mapped coded letter. -/
theorem codedBase_codedMap (ℓ : Fin (m₀ + m₀ * 4)) : codedBase (codedMap f ℓ) = f (codedBase ℓ) := by
  refine Fin.addCases (fun a => ?_) (fun j => ?_) ℓ
  · simp only [codedMap, codedBase, Fin.addCases_left, id]
  · simp only [codedMap, codedBase, Fin.addCases_right, Equiv.symm_apply_apply]

/-- **The conjugate of a weight is the weight at the opposite code** when `σ ι = -ι` and `ι ^ 2 = -1`. -/
theorem qWeight_neg (hι : ι ^ 2 = -1) (hσ : σ ι = -ι) (c : Fin 4) (τ : Fin 2) :
    σ (qWeight ι (c : ZMod 4) τ) = qWeight ι ((-c : Fin 4) : ZMod 4) τ := by
  have h3 : ι ^ 3 = -ι := by rw [pow_succ, hι]; ring
  fin_cases τ <;> fin_cases c
  · show σ (ι ^ 0) = ι ^ 0
    simp
  · show σ (ι ^ 0) = ι ^ 0
    simp
  · show σ (ι ^ 0) = ι ^ 0
    simp
  · show σ (ι ^ 0) = ι ^ 0
    simp
  · show σ (ι ^ 0) = ι ^ 0
    simp
  · show σ (ι ^ 1) = ι ^ 3
    rw [map_pow, hσ, h3]; ring
  · show σ (ι ^ 2) = ι ^ 2
    rw [map_pow, hσ]; ring
  · show σ (ι ^ 3) = ι ^ 1
    rw [map_pow, hσ, neg_pow, h3]; ring

/-- The twist of a mapped coded letter. -/
theorem codedTwist_codedMap (ℓ : Fin (m₀ + m₀ * 4)) (τ : Fin 2) :
    codedTwist TabS₀ (codedMap f ℓ) τ = TabS₀ (f (codedBase ℓ)) τ := by
  rw [codedTwist, codedBase_codedMap]

/-- **`hadj` on the coded alphabet** from the adjoints of the plain letters and of their twisted parts. -/
theorem codedTab_adj (hι : ι ^ 2 = -1) (hσ : σ ι = -ι) (hadj₀ : ∀ a, Tab₀ (f a) = ((Tab₀ a).map σ)ᵀ)
    (hadjS₀ : ∀ a τ, TabS₀ (f a) τ = ((TabS₀ a τ).map σ)ᵀ) (ℓ : Fin (m₀ + m₀ * 4)) :
    codedTab ι Tab₀ TabS₀ (codedMap f ℓ) = ((codedTab ι Tab₀ TabS₀ ℓ).map σ)ᵀ := by
  refine Fin.addCases (fun a => ?_) (fun j => ?_) ℓ
  · simp only [codedMap, codedTab, Fin.addCases_left, hadj₀]
  · simp only [codedMap, codedTab, Fin.addCases_right, Equiv.symm_apply_apply, hadjS₀]
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul, map_sum,
      map_mul, qWeight_neg ι σ hι hσ]

/-- **`hconj` on the coded alphabet** from the conjugates of the plain letters and of their twisted parts. -/
theorem codedTab_conj (hι : ι ^ 2 = -1) (hσ : σ ι = -ι) (hconj₀ : ∀ a, Tab₀ (f a) = (Tab₀ a).map σ)
    (hconjS₀ : ∀ a τ, TabS₀ (f a) τ = (TabS₀ a τ).map σ) (ℓ : Fin (m₀ + m₀ * 4)) :
    codedTab ι Tab₀ TabS₀ (codedMap f ℓ) = (codedTab ι Tab₀ TabS₀ ℓ).map σ := by
  refine Fin.addCases (fun a => ?_) (fun j => ?_) ℓ
  · simp only [codedMap, codedTab, Fin.addCases_left, hconj₀]
  · simp only [codedMap, codedTab, Fin.addCases_right, Equiv.symm_apply_apply, hconjS₀]
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum, map_mul,
      qWeight_neg ι σ hι hσ]

/-- **`hadjS` on the coded alphabet.** -/
theorem codedTwist_adj (hadjS₀ : ∀ a τ, TabS₀ (f a) τ = ((TabS₀ a τ).map σ)ᵀ) (ℓ : Fin (m₀ + m₀ * 4)) (τ : Fin 2) :
    codedTwist TabS₀ (codedMap f ℓ) τ = ((codedTwist TabS₀ ℓ τ).map σ)ᵀ := by
  rw [codedTwist_codedMap, hadjS₀]
  rfl

/-- **`hconjS` on the coded alphabet.** -/
theorem codedTwist_conj (hconjS₀ : ∀ a τ, TabS₀ (f a) τ = (TabS₀ a τ).map σ) (ℓ : Fin (m₀ + m₀ * 4)) (τ : Fin 2) :
    codedTwist TabS₀ (codedMap f ℓ) τ = (codedTwist TabS₀ ℓ τ).map σ := by
  rw [codedTwist_codedMap, hconjS₀]
  rfl

end CodedClosure

/-! ## The ribbon form on the codes of an expression; homogeneity at the even parities -/

section OnCodes

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) {m R D : ℕ} [NeZero R] [NeZero D] {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (codeLetter : Fin m → Fin 4 → Fin m) (ι : K) (par : Fin sd → ZMod 2) (sc : Fin Tb.letters → ℕ)
  (tabL : Fin R → Fin ((withReaders Tb.signature).coupons + Tb.letters) → ConfigL D (1 + 2 * N) → Fin m × ZMod 2)
  (z : List (Fin D) × List (Fin D))
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (σ : K →+* K) (idL jL : Fin m)
  (progs : Fin (withReaders Tb.signature).coupons → List (LocalEntry m R))
  (xFlag : Fin (withReaders Tb.signature).coupons → Option ℕ) (sw : Fin Tb.letters → ℕ)
  (cupFlag : Fin Tb.letters → Option ℕ)
  (M₀C : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) sc) (qOutQ ρ o)) (WordIdx (strandDim (d := sd) sc) (qInpQ ρ o)) K)


open scoped Notation.QT Notation.QEntry_2

/-- The kernel form of the matrix parts of an unreflected code for a table of kinds `qT`. -/
def kernM₀Of (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
    (a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (τ : Fin 2) :
    Matrix (WordIdx (strandDim (d := sd) sc) (qOutQ ρ (false, a)))
      (WordIdx (strandDim (d := sd) sc) (qInpQ ρ (false, a))) K := fun y x =>
  if ((qAtomQC qT (false, a)).filter (fun tb : QEntry => tb.2)).length = 1 then
    kern par (secMoves Tab TabS tabL z τ (qAtomQC qT (false, a))) (toListS sc _ y) (toListS sc _ x)
  else if τ = 0 then
    kern par (secMoves Tab TabS tabL z 0 (qAtomQC qT (false, a))) (toListS sc _ y) (toListS sc _ x)
  else 0

open Classical in
/-- The matrix parts `M₀C` on the codes where `good` holds, the kernel forms of a table of kinds `qT` elsewhere. -/
def restrictM₀Of (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
    (good : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → Prop)
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (τ : Fin 2) :
    Matrix (WordIdx (strandDim (d := sd) sc) (qOutQ ρ o)) (WordIdx (strandDim (d := sd) sc) (qInpQ ρ o)) K :=
  if good o.2 then M₀C o τ else
    match o with
    | (false, a) => kernM₀Of ρ Tab TabS par sc tabL z qT a τ
    | (true, a) => (kernM₀Of ρ Tab TabS par sc tabL z qT a τ)ᵀ.map σ

/-- The kernel form of the matrix parts of an unreflected code (the right side of `hM₀` of `atomForm_codes`). -/
def kernM₀ (a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
    (τ : Fin 2) :
    Matrix (WordIdx (strandDim (d := sd) sc) (qOutQ ρ (false, a)))
      (WordIdx (strandDim (d := sd) sc) (qInpQ ρ (false, a))) K := fun y x =>
  if ((qAtomQC QT (false, a)).filter (fun tb : QEntry => tb.2)).length = 1 then
    kern par (secMoves Tab TabS tabL z τ (qAtomQC QT (false, a))) (toListS sc _ y) (toListS sc _ x)
  else if τ = 0 then
    kern par (secMoves Tab TabS tabL z 0 (qAtomQC QT (false, a))) (toListS sc _ y) (toListS sc _ x)
  else 0

variable (hadj : ∀ a, Tab (adjLetter a) = ((Tab a).map σ)ᵀ) (hconj : ∀ a, Tab (conjLetter a) = (Tab a).map σ)
  (hadjS : ∀ a τ, TabS (adjLetter a) τ = ((TabS a τ).map σ)ᵀ)
  (hconjS : ∀ a τ, TabS (conjLetter a) τ = (TabS a τ).map σ)
  (hadjTab : ∀ κ k τ, tabL (adjTab κ) k τ = (adjLetter (tabL κ k τ).1, (tabL κ k τ).2))
  (hconjTab : ∀ κ k τ, tabL (conjTab κ) k τ = (conjLetter (tabL κ k τ).1, (tabL κ k τ).2))

include hadj hconj hadjS hconjS hadjTab hconjTab in
/-- **The ribbon form of the codes of an expression for a table of kinds** `qT` with the mirror and flag properties of
`atomForm_codesOf`: `hM₀` asked only at the codes where `good` holds, read along a map `f` of indices to codes with
`good` codes. -/
theorem atomForm_codes_onOf (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) →
      List (LocalEntry m R × Bool))
    (htrue : ∀ a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), qAtomQC qT (true, a) =
      ((qAtomQC qT (false, a)).map fun tb => (mirrorEL adjLetter conjLetter adjTab conjTab tb.1, tb.2)).reverse)
    (hle : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      ((qAtomQC qT o).filter (fun tb : QEntry => tb.2)).length ≤ 1)
    (hkind : ∀ c, ∀ tb ∈ qT c, tb.2 = true → tb.1.1.1 ≠ 0)
    (good : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N) → Prop) {B : Type}
    (f : B → QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (hf : ∀ b, good (f b).2)
    (hcode : ∀ (ℓ : Fin m) (c : Fin 4), Tab (codeLetter ℓ c) = ∑ τ, qWeight ι (c : ZMod 4) τ • TabS ℓ τ)
    (hrange : ∀ a, InRange (secMoves Tab TabS tabL z 0 (qAtomQC qT (false, a))) (strandLen sc (qInpQ ρ (false, a))))
    (hwidth : ∀ a, widthOut (secMoves Tab TabS tabL z 0 (qAtomQC qT (false, a))) (strandLen sc (qInpQ ρ (false, a))) =
      strandLen sc (qOutQ ρ (false, a)))
    (hM₀ : ∀ a, good a → ∀ τ y x, M₀C (false, a) τ y x =
      kernM₀Of ρ Tab TabS par sc tabL z qT a τ y x)
    (hrefl : ∀ a τ, M₀C (true, a) τ = (M₀C (false, a) τ)ᵀ.map σ) :
    AtomForm (inp := fun bw : B × ZMod 4 => qInpQ ρ (f bw.1)) (out := fun bw => qOutQ ρ (f bw.1)) par sc
      (fun bw => ∑ τ, qWeight ι bw.2 τ • M₀C (f bw.1) τ)
      (qAtomProg (fun b => qAtomQC qT (f b)) (instantiateRefL tabL z) codeLetter Tab) := by
  classical
  have hA := atomForm_codesOf ρ Tab TabS codeLetter ι par sc tabL z adjLetter conjLetter adjTab conjTab σ
    (restrictM₀Of ρ Tab TabS par sc tabL z σ M₀C qT good)
    hadj hconj hadjS hconjS hadjTab hconjTab qT htrue hle hkind hcode hrange hwidth
    (fun a τ y x => by
      by_cases hg : good a
      · unfold restrictM₀Of
        rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
        exact hM₀ a hg τ y x
      · unfold restrictM₀Of
        rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
        rfl)
    (fun a τ => by
      by_cases hg : good a
      · unfold restrictM₀Of
        rw [ite_eq_left_of_eq_true _ _ (eq_true hg), ite_eq_left_of_eq_true _ _ (eq_true hg)]
        exact hrefl a τ
      · unfold restrictM₀Of
        rw [ite_eq_right_of_eq_false _ _ (eq_false hg), ite_eq_right_of_eq_false _ _ (eq_false hg)])
  have hB := AtomForm.comap hA (fun bw : B × ZMod 4 => (f bw.1, bw.2))
  have hM : ∀ b τ, restrictM₀Of ρ Tab TabS par sc tabL z σ M₀C qT good (f b) τ = M₀C (f b) τ := fun b τ => by
    simp only [restrictM₀Of, hf b, ite_true]
  exact ⟨hB.inRange, hB.widthOut, fun bw y x => by
    have := hB.mat_eq bw y x
    simp only [hM] at this
    exact this⟩

/-- **A move code with the shift zero is homogeneous at the even parities.** -/
theorem moveHomog_zero_of_shift (μ : MoveCode m) (h : μ.2.2.2 = 0) :
    MoveHomog (0 : Fin sd → ZMod 2) (codeMove Tab μ) := by
  obtain ⟨k, i, a, sh⟩ := μ
  simp only at h
  subst h
  unfold codeMove MoveCode.decode
  split_ifs <;> simp [SMove.toMove, MoveHomog, HomogMat]

/-- The entries of a flagged list come from the list. -/
theorem flagFrom_mem {α : Type} (p : Option ℕ) : ∀ (i : ℕ) (l : List α) (tb : α × Bool), tb ∈ flagFrom p i l →
    tb.1 ∈ l
  | _, [], _, h => by simp [flagFrom] at h
  | i, e :: l, tb, h => by
    simp only [flagFrom, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (flagFrom_mem p (i + 1) l tb h)

/-- Mirroring a local entry does not change its shift. -/
theorem mirrorLE_shift (e : LocalEntry m R) :
    (mirrorLE adjLetter conjLetter adjTab conjTab e).1.2.2.2 = e.1.2.2.2 := by
  unfold mirrorLE
  split_ifs <;> rfl

/-- **The local entries of the kinds have the shift zero** when the programs of the coupons and readers have. -/
theorem qTM_shift (hprog0 : ∀ c e, e ∈ progs c → e.1.2.2.2 = 0)
    (c : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters)) :
    ∀ tb ∈ QT c, tb.1.1.2.2.2 = 0 := by
  have hup : ∀ k, ∀ tb ∈ qTUp idL jL progs xFlag sw cupFlag k, tb.1.1.2.2.2 = 0 := fun k => by
    refine Fin.addCases (fun c' => ?_) (fun a => ?_) k
    · intro tb htb
      simp only [qTUp, Fin.addCases_left] at htb
      exact hprog0 c' _ (flagFrom_mem _ 0 _ tb htb)
    · intro tb htb
      simp only [qTUp, Fin.addCases_right] at htb
      have hm := flagFrom_mem _ 0 _ tb htb
      simp only [pureCupProg, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨i, -, he⟩ | ⟨i, -, he⟩ <;> rw [← he] <;> rfl
  intro tb htb
  unfold qTM at htb
  split_ifs at htb
  · rw [List.mem_reverse, List.mem_map] at htb
    obtain ⟨tb', htb', rfl⟩ := htb
    rw [mirrorLE_shift]
    exact hup c.2 tb' htb'
  · exact hup c.2 tb htb

/-- **The homogeneity of the coded atoms of a table of kinds at the even parities**: every move has the shift zero when
the cells of the tables and the entries of the kinds have. -/
theorem hH_codes_zero (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) →
      List (LocalEntry m R × Bool)) (hsh : ∀ c, ∀ tb ∈ qT c, tb.1.1.2.2.2 = 0) (htab0 : ∀ κ k τ, (tabL κ k τ).2 = 0)
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (c : Fin 4) :
    ∀ tb ∈ qAtomQC qT o, MoveHomog (0 : Fin sd → ZMod 2)
      (codeMove Tab (qCodeInst (instantiateRefL tabL z) codeLetter [c] (tb.1, (tb.2, 0)))) := by
  intro tb htb
  apply moveHomog_zero_of_shift
  obtain ⟨tb₀, htb₀, rfl⟩ := List.mem_map.1 htb
  have h0 := hsh (o.1, o.2.1) tb₀ htb₀
  have hi : (instantiateRefL tabL z (placeEntryL o.2 tb₀.1)).2.2.2 = 0 := by
    unfold instantiateRefL
    split_ifs
    · exact htab0 _ _ _
    · exact h0
  unfold qCodeInst
  split_ifs
  · exact hi
  · exact hi

end OnCodes


/-! ## The cups of a comparison are at the letters of the compiled expression -/

section CupAtLetters

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W) [NeZero T.letters]

/-- **A code at a letter of the compiled expression**: if it is the cup of a letter, the letter is one of the compiled
expression and the cup carries the label references of its two legs. -/
def CupAtLetter (o : QCodeAtom (withReaders T.signature).coupons T.letters (1 + 2 * N)) : Prop :=
  ∀ a', o.1 = Fin.natAdd (withReaders T.signature).coupons a' → (∃ x, ρ.letter x = a') ∧ o.2.2.2.length = 2

/-- A coupon code is not a cup at a letter. -/
theorem cupAtLetter_castAdd (o : QCodeAtom (withReaders T.signature).coupons T.letters (1 + 2 * N))
    (k : Fin (withReaders T.signature).coupons) (h : o.1 = Fin.castAdd T.letters k) : CupAtLetter ρ o := by
  intro a' ha
  exfalso
  have := congrArg Fin.val (h.symm.trans ha)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The cup atom is a cup at a letter. -/
theorem cupAtLetter_qCupAtom (ctx : List (LabRef (1 + 2 * N))) (x : CompiledLetter N) (r : LabRef (1 + 2 * N)) :
    CupAtLetter ρ (qCupAtom (nA := (withReaders T.signature).coupons) ctx (ρ.letter x) r) := by
  intro a' ha
  exact ⟨⟨x, (Fin.natAdd_inj _).mp ha⟩, rfl⟩

/-- Every member of a tails map comes from a member of the list. -/
theorem mem_tailsMap_mem {X Y : Type} (f : List X → X → Y) : ∀ (l : List X) (y : Y), y ∈ tailsMap f l →
    ∃ rest x, x ∈ l ∧ y = f rest x
  | [], _, h => by simp [tailsMap] at h
  | x :: l, y, h => by
    simp only [tailsMap, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨l, x, List.mem_cons_self, rfl⟩
    · obtain ⟨rest, x', hx', he⟩ := mem_tailsMap_mem f l y h
      exact ⟨rest, x', List.mem_cons_of_mem _ hx', he⟩

/-- The rotation codes are cups at letters. -/
theorem cupAtLetter_qRotCodes (ctx : List (LabRef (1 + 2 * N))) (legs : List (QLeg T.letters (1 + 2 * N)))
    (hlegs : ∀ g ∈ legs, ∃ x, ρ.letter x = g.2.1)
    (Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)))
    (h : ∀ p ∈ Lc, CupAtLetter ρ p.2.2) : ∀ p ∈ qRotCodes ctx legs Lc, CupAtLetter ρ p.2.2 := by
  intro p hp
  simp only [qRotCodes, shiftSlots, List.mem_append, List.mem_map, List.mem_reverse] at hp
  rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
  · obtain ⟨rest, g, hg, rfl⟩ := mem_tailsMap_mem _ _ q hq
    obtain ⟨x, hx⟩ := hlegs g hg
    rw [← hx]
    exact cupAtLetter_qCupAtom ρ _ x _
  · exact h q hq
  · obtain ⟨rest, g, hg, rfl⟩ := mem_tailsMap_mem _ _ q hq
    obtain ⟨x, hx⟩ := hlegs g hg
    rw [← hx]
    exact cupAtLetter_qCupAtom ρ _ x _

/-- **The cups of the coded layers of a comparison are at the letters of its legs.** -/
theorem cupAtLetter_qCmpCodes (P : List (ℕ × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))))
    (legsL legsU : List (QLeg T.letters (1 + 2 * N))) (hL : ∀ g ∈ legsL, ∃ x, ρ.letter x = g.2.1)
    (hU : ∀ g ∈ legsU, ∃ x, ρ.letter x = g.2.1) :
    ∀ p ∈ (qCmpCodes P legsL legsU : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))),
      CupAtLetter ρ p.2.2 := by
  have hC : ∀ (g : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) →
      Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)),
      ∀ p ∈ (qCopyCodes (nL := T.letters) g P), CupAtLetter ρ p.2.2 := by
    intro g p hp
    simp only [qCopyCodes, List.mem_map] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact cupAtLetter_castAdd ρ _ _ rfl
  have hW : ∀ legs : List (QLeg T.letters (1 + 2 * N)), (∀ g ∈ legs, ∃ x, ρ.letter x = g.2.1) →
      ∀ g ∈ legs.map (qWhichLeg true), ∃ x, ρ.letter x = g.2.1 := fun legs h g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact h g' hg'
  have hF : ∀ Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)),
      (∀ p ∈ Lc, CupAtLetter ρ p.2.2) → ∀ p ∈ qFlipCodes Lc, CupAtLetter ρ p.2.2 := fun Lc h p hp => by
    simp only [qFlipCodes, List.mem_map, List.mem_reverse] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact h q hq
  have hS : ∀ (k : ℕ) (Lc : List (ℕ × QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))),
      (∀ p ∈ Lc, CupAtLetter ρ p.2.2) → ∀ p ∈ shiftSlots k Lc, CupAtLetter ρ p.2.2 := fun k Lc h p hp => by
    simp only [shiftSlots, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact h q hq
  have hLU : ∀ g ∈ legsL ++ legsU, ∃ x, ρ.letter x = g.2.1 := fun g hg => by
    rcases List.mem_append.1 hg with h | h
    · exact hL g h
    · exact hU g h
  intro p hp
  simp only [qCmpCodes, List.mem_append] at hp
  rcases hp with ((h1 | h2) | h3) | h4
  · exact hC _ p h1
  · exact hS _ _ (cupAtLetter_qRotCodes ρ _ _ (hW _ hL) _ (hC _)) p h2
  · exact hS _ _ (hF _ (cupAtLetter_qRotCodes ρ _ _ (hW _ hLU) _ (hC _))) p h3
  · exact hF _ (hC _) p h4

/-- **The cups of a comparison are at the letters of the compiled expression** (the hypothesis `hf` of
`atomForm_codes_on` with `good := CupAtLetter ρ` at the atoms of a comparison). -/
theorem cupAtLetter_qCmpExpr (Lx Ux : List (CompiledLetter N × LabRef (1 + 2 * N))) (r : List (CompiledLetter N))
    (P : RefExprL (withReaders T.signature) (1 + 2 * N) []
      ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map ρ.letter)) :
    ∀ o ∈ PExpr.atoms (qCmpExpr ρ Lx Ux r P), CupAtLetter ρ o.2 := by
  intro o ho
  rw [← slotAtoms_atoms (sOf ρ), slotAtoms_qCmpExpr ρ (sOf ρ) (sOf_dualL ρ)] at ho
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
  refine cupAtLetter_qCmpCodes ρ _ _ _ (fun g hg => ?_) (fun g hg => ?_) p hp
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
    exact ⟨q.1, rfl⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hg
    exact ⟨q.1, rfl⟩

end CupAtLetters

/-! ## The local matrix parts of the cup codes -/

section CupCodes

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {K : Type} [CommRing K] {kt : ℕ} {sd : ℕ} [NeZero sd]
  (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) K)
  (σ : K →+* K)
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {kq : ℕ} (crd : Gq × Fin kq ↪ Fin sd) (secV : Fin sd → Fin 2)
  (rdS : ∀ y, Fin (sd ^ sOf ρ y) → Fin 2)
  {m R : ℕ} [NeZero R]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (tabL : Fin R → Fin ((withReaders Tb.signature).coupons + Tb.letters) → ConfigL D (1 + 2 * N) → Fin m × ZMod 2)
  (z : List (Fin D) × List (Fin D))
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m)
  (progs : Fin (withReaders Tb.signature).coupons → List (LocalEntry m R))
  (xFlag : Fin (withReaders Tb.signature).coupons → Option ℕ) (par : Fin sd → ZMod 2)
  (hid : Tab idL = 1) (hTab : Tab jL = jinvMat crd) (hTabS : ∀ τ, TabS jL τ = cupTwS crd secV τ)
  (hrdX : ∀ b c (h : multIdx b < sOf ρ (ρ.letter (.odd b))),
    rdS (ρ.letter (.odd b)) c = secV (finFunctionFinEquiv.symm c ⟨multIdx b, h⟩))
  (hrd0 : ∀ y c, ¬ QIsX ρ y → rdS y c = 0)

set_option hygiene false in
local notation "QTc" => qTM adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ)

include hid hTab hTabS hrdX hrd0 in
/-- **The local matrix parts of the cup codes are the kernels of their programs** (the hypothesis `hM₀` of
`atomForm_codes` at the cup code of a letter): at the relaxed matrix parts of the cups, for the table of the kinds with
the flags `qCupFlag`, the identity letter, the inversion letter and its twisted parts. -/
theorem qM₀C_cup (a b : Fin kt → Fin D) (x₀ : J₀) (x : CompiledLetter N) (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2)
    (yy : WordIdx (strandDim (d := sd) (sOf ρ)) (qOutQ ρ (false, (Fin.natAdd _ (ρ.letter x), rs))))
    (xx : WordIdx (strandDim (d := sd) (sOf ρ)) (qInpQ ρ (false, (Fin.natAdd _ (ρ.letter x), rs)))) :
    qM₀C ρ roleOf tagTr lineR (sOf ρ) M₀s (fun x' _ _ τ' => qRelM₀ ρ (sOf_dualL ρ) crd (K := K) rdS x' τ') σ a b x₀
        (false, (Fin.natAdd _ (ρ.letter x), rs)) τ yy xx =
      if ((qAtomQC (T := Tb) (N := N) QTc (false, (Fin.natAdd _ (ρ.letter x), rs))).filter
          (fun tb => tb.2)).length = 1 then
        kern par (secMoves Tab TabS tabL z τ (qAtomQC (T := Tb) (N := N) QTc (false, (Fin.natAdd _ (ρ.letter x), rs))))
          (toListS (sOf ρ) _ yy) (toListS (sOf ρ) _ xx)
      else if τ = 0 then
        kern par (secMoves Tab TabS tabL z 0 (qAtomQC (T := Tb) (N := N) QTc (false, (Fin.natAdd _ (ρ.letter x), rs))))
          (toListS (sOf ρ) _ yy) (toListS (sOf ρ) _ xx)
      else 0 := by
  have hx : toListS (sOf ρ) _ xx = [] := List.eq_nil_of_length_eq_zero (by
    rw [length_toListS, show qInpQ ρ (false, (Fin.natAdd (withReaders Tb.signature).coupons (ρ.letter x), rs)) = []
      from (qWords_cup_inp ρ _).symm]
    rfl)
  have hck : ∀ a j, qCupFlag ρ a = some j → sOf ρ a ≤ j := qCupFlag_le ρ
  rw [hx, kern_qTM_cup Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ) par
      hid hck (ρ.letter x) rs τ,
    kern_qTM_cup Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ) par
      hid hck (ρ.letter x) rs 0]
  simp only [qM₀C, qLocGen, Fin.addCases_right]
  rw [castMatW_toListS ρ _ _ _ (cupG ρ Tab TabS jL (ρ.letter x) τ)
    (fun y c => qCupBase_relM₀ ρ Tab TabS jL crd secV rdS hTab hTabS hrdX hrd0 x τ _ _ y c) yy xx]
  unfold cupG
  by_cases hX : ∃ b, x = .odd b
  · obtain ⟨b, rfl⟩ := hX
    rw [count_qTM_cup_some adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ) _ rs _
      (qCupFlag_odd ρ b) (by rw [sOf_odd ρ]; cases b <;> simp [multIdx])]
    rw [qCupFlag_odd]
    simp only [Option.isSome_some, true_or, ite_true]
  · have hnX : ¬ ∃ b, ρ.letter x = ρ.letter (.odd b) := fun ⟨b, h⟩ => hX ⟨b, ρ.letter_injective h⟩
    rw [count_qTM_cup_none adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ) _ rs
      (qCupFlag_of_not ρ _ hnX), qCupFlag_of_not ρ _ hnX]
    by_cases hτ : τ = 0
    · subst hτ
      simp
    · simp [hτ]

include hid hTab hTabS hrdX hrd0 in
/-- **`hM₀` of `atomForm_codes_on` at the cup codes**: at a cup of a letter of the compiled expression the local matrix
part is the kernel form. -/
theorem qM₀C_cup_kernM₀ (a b : Fin kt → Fin D) (x₀ : J₀) (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N))
    (hg : CupAtLetter ρ (Fin.natAdd (withReaders Tb.signature).coupons a', rs)) (τ : Fin 2)
    (yy : WordIdx (strandDim (d := sd) (sOf ρ)) (qOutQ ρ (false, (Fin.natAdd _ a', rs))))
    (xx : WordIdx (strandDim (d := sd) (sOf ρ)) (qInpQ ρ (false, (Fin.natAdd _ a', rs)))) :
    qM₀C ρ roleOf tagTr lineR (sOf ρ) M₀s (fun x' _ _ τ' => qRelM₀ ρ (sOf_dualL ρ) crd (K := K) rdS x' τ') σ a b x₀
        (false, (Fin.natAdd _ a', rs)) τ yy xx =
      kernM₀ ρ Tab TabS par (sOf ρ) tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ)
        (Fin.natAdd _ a', rs) τ yy xx := by
  obtain ⟨⟨x, rfl⟩, -⟩ := hg a' rfl
  exact qM₀C_cup ρ roleOf tagTr lineR M₀s σ crd secV rdS Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL
    progs xFlag par hid hTab hTabS hrdX hrd0 a b x₀ x rs τ yy xx

end CupCodes

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
