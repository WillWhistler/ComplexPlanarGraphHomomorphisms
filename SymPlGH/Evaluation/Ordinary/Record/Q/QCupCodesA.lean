module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodeKernels
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpCupsEps
public import SymPlGH.Evaluation.Ordinary.Record.Q.Notation

/-!
# The cup of `A` read from a table

The dual basis can be taken as the basis on a reversed wire; at the blocks of type Q, the sector `ε` of a
coordinate of `A` at its labels (Lemma 17.27).

At a sector `g` the cup of `A` pairs the strands of its letter leg with the reversed inverse strands of its dual leg
only on the coordinates of the letter leg whose sector at the labels of the cup is `g`; the sector is read on the
first strand of the letter leg. So the pure cup of `A` reads the inversion letter on the strand of the dual half facing
that strand from a table (`pureCupProgT`, the entry `cupEntryT`), and the table of the kinds `qTMA` is `qTM` with this
cup at the letter `a₀` (`qTMA_of_ne`). It has the mirror and flag properties of `qTM` (`qTMA_true_place`,
`qTMA_flag_le`, `qTMA_flag_kind`), so `atomForm_codesOf` applies; its moves have the shift zero (`qTMA_shift`); off the
cup of `a₀` its kernels are those of `qTM` (`kernM₀Of_qTMA_of_ne`). The moves of the cup of `a₀` are the nested
identity cups followed by the inversion letters, the letter read from the table on the last strand of the first half
(`secMoves_qTMA_cup`), with its kernel the product of their entries (`kern_qTMA_cup`) and the widths of its words
(`range_qTMA_cup`). With the inversion restricted to the columns of the sector `g` (`jinvMatε`) as the letter read, the
kernel of the cup of `A` is the matrix part of the cup of `A` at the sector `g` (`qM₀C_cupA`, the hypothesis `hM₀` of
`atomForm_codes_onOf` at the cup codes of `A`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record LabelProp
open scoped BigOperators Matrix

namespace Strand

open Ribbon

/-! ## The kinds with the cup of a letter read from a table -/

section KindsA

variable {m R : ℕ} [NeZero R] (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m)
  {nc nl : ℕ} (progs : Fin nc → List (LocalEntry m R)) (xFlag : Fin nc → Option ℕ) (sw : Fin nl → ℕ)
  (cupFlag : Fin nl → Option ℕ) (a₀ : Fin nl) (κ₀ : Fin R)

/-- **The entry of the pure cup of `k` strands on the strand `i` of the first half**: the inversion letter, read from
the table `κ₀` on the last strand. -/
def cupEntryT (k i : ℕ) : LocalEntry m R :=
  if i + 1 = k then ((1, i, jL, 0), (true, κ₀)) else plainEntry 1 i jL 0

/-- **The pure cup of `k` strands with the last inversion letter read from a table.** -/
def pureCupProgT (k : ℕ) : List (LocalEntry m R) :=
  (List.range k).map (fun i => plainEntry 2 i idL 0) ++ (List.range k).map (cupEntryT jL κ₀ k)

/-- **The flagged entries of an unreflected kind with the cup of `a₀` read from a table.** -/
def qTUpA (k : Fin (nc + nl)) : List (LocalEntry m R × Bool) :=
  if k = Fin.natAdd nc a₀ then flagAt (cupFlag a₀) (pureCupProgT idL jL κ₀ (sw a₀))
  else qTUp idL jL progs xFlag sw cupFlag k

/-- **The table of the kinds with the cup of `a₀` read from a table**: as `qTM`, the reflected kinds mirrored. -/
def qTMA (c : Bool × Fin (nc + nl)) : List (LocalEntry m R × Bool) :=
  if c.1 then
    ((qTUpA idL jL progs xFlag sw cupFlag a₀ κ₀ c.2).map fun tb =>
      (mirrorLE adjLetter conjLetter adjTab conjTab tb.1, tb.2)).reverse
  else qTUpA idL jL progs xFlag sw cupFlag a₀ κ₀ c.2

/-- Away from the cup of `A`, the two tables agree. -/
theorem qTMA_of_ne (c : Bool × Fin (nc + nl)) (h : c.2 ≠ Fin.natAdd nc a₀) :
    qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ c =
      qTM adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag c := by
  unfold qTMA qTM qTUpA
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The entries of the pure cup program past position `k` have the given kind. -/
theorem pureCupProgT_kind (k j : ℕ) (e : LocalEntry m R) (hj : k ≤ j)
    (h : (pureCupProgT idL jL κ₀ k)[j]? = some e) : e.1.1 = 1 := by
  unfold pureCupProgT at h
  rw [List.getElem?_append_right (by simpa using hj)] at h
  simp only [List.length_map, List.length_range, List.getElem?_map] at h
  obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold cupEntryT
  split_ifs <;> rfl

/-- Each kind of the table with the cup of `A` has at most one flagged entry. -/
theorem qTUpA_flag_le (k : Fin (nc + nl)) :
    ((qTUpA idL jL progs xFlag sw cupFlag a₀ κ₀ k).filter (·.2)).length ≤ 1 := by
  unfold qTUpA
  split_ifs
  · exact flagAt_flag_le _ _
  · exact qTUp_flag_le idL jL progs xFlag sw cupFlag k

/-- **Every kind has at most one flagged entry.** -/
theorem qTMA_flag_le (c : Bool × Fin (nc + nl)) :
    ((qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ c).filter (·.2)).length ≤ 1 := by
  unfold qTMA
  split_ifs
  · rw [List.filter_reverse, List.length_reverse, List.filter_map, List.length_map]
    exact qTUpA_flag_le idL jL progs xFlag sw cupFlag a₀ κ₀ c.2
  · exact qTUpA_flag_le idL jL progs xFlag sw cupFlag a₀ κ₀ c.2

/-- The flagged entries of the table with the cup of `A` have nonzero kind. -/
theorem qTUpA_flag_kind (hxk : ∀ c j e, xFlag c = some j → (progs c)[j]? = some e → e.1.1 ≠ 0)
    (hck : ∀ a j, cupFlag a = some j → sw a ≤ j) (k : Fin (nc + nl)) :
    ∀ tb ∈ qTUpA idL jL progs xFlag sw cupFlag a₀ κ₀ k, tb.2 = true → tb.1.1.1 ≠ 0 := by
  unfold qTUpA
  split_ifs
  · intro tb htb hf
    obtain ⟨j, hj, hget⟩ := flagAt_flagged _ _ tb htb hf
    rw [pureCupProgT_kind idL jL κ₀ _ j _ (hck a₀ j hj) hget]
    exact one_ne_zero
  · exact qTUp_flag_kind idL jL progs xFlag sw cupFlag hxk hck k

/-- **A flagged entry is not a crossing** when the flagged positions of the programs are not, and the flagged positions
of the cups are on the inversion entries. -/
theorem qTMA_flag_kind (hxk : ∀ c j e, xFlag c = some j → (progs c)[j]? = some e → e.1.1 ≠ 0)
    (hck : ∀ a j, cupFlag a = some j → sw a ≤ j) (c : Bool × Fin (nc + nl)) :
    ∀ tb ∈ qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ c, tb.2 = true →
      tb.1.1.1 ≠ 0 := by
  unfold qTMA
  split_ifs
  · intro tb htb hf
    rw [List.mem_reverse, List.mem_map] at htb
    obtain ⟨tb', htb', rfl⟩ := htb
    exact mirrorLE_kind_ne_zero adjLetter conjLetter adjTab conjTab _
      (qTUpA_flag_kind idL jL progs xFlag sw cupFlag a₀ κ₀ hxk hck c.2 tb' htb' hf)
  · exact qTUpA_flag_kind idL jL progs xFlag sw cupFlag a₀ κ₀ hxk hck c.2

/-- **The entries of a reflected kind placed with a labelled atom** are the mirrors of those of the kind, in reverse
order. -/
theorem qTMA_true_place {nA nC : ℕ} (a : Fin nA × TagRefsL nC) (k : Fin (nc + nl)) :
    (qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ (true, k)).map
        (fun tb => (placeEntryL a tb.1, tb.2)) =
      (((qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ (false, k)).map
        (fun tb => (placeEntryL a tb.1, tb.2))).map
          fun tb => (mirrorEL adjLetter conjLetter adjTab conjTab tb.1, tb.2)).reverse := by
  simp only [qTMA, ite_true, Bool.false_eq_true, ite_false, List.map_reverse, List.map_map, Function.comp_def,
    placeEntryL_mirrorLE]

end KindsA

end Strand

namespace Ribbon

open Strand

/-! ## The cup codes of the kinds read from a table -/

section CodesA

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W) [NeZero Tb.letters] {m R D : ℕ} [NeZero R] [NeZero D] {K : Type} [CommRing K]
  {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (tabL : Fin R → Fin ((withReaders Tb.signature).coupons + Tb.letters) → ConfigL D (1 + 2 * N) → Fin m × ZMod 2)
  (z : List (Fin D) × List (Fin D))
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m)
  (progs : Fin (withReaders Tb.signature).coupons → List (LocalEntry m R))
  (xFlag : Fin (withReaders Tb.signature).coupons → Option ℕ) (sw : Fin Tb.letters → ℕ)
  (cupFlag : Fin Tb.letters → Option ℕ) (a₀ : Fin Tb.letters) (κ₀ : Fin R)

open scoped Notation.QT

set_option hygiene false in
local notation "QTA" => qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀

open scoped Notation.QEntry_2

/-- **The coded atoms of a reflected code are the mirrors of those of the code** (the hypothesis `htrue` of
`atomForm_codesOf`). -/
theorem qAtomQC_qTMA_true (a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) :
    qAtomQC QTA (true, a) = ((qAtomQC QTA (false, a)).map fun tb =>
      (mirrorEL adjLetter conjLetter adjTab conjTab tb.1, tb.2)).reverse :=
  qTMA_true_place adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ a a.1

/-- **At most one flagged entry per code** (the hypothesis `hle` of `atomForm_codesOf`). -/
theorem qAtomQC_qTMA_flag_le (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) :
    ((qAtomQC QTA o).filter (fun tb : QEntry => tb.2)).length ≤ 1 := by
  have h := qTMA_flag_le adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ (o.1, o.2.1)
  simp only [qAtomQC, List.filter_map, List.length_map]
  exact h

/-- Away from the cup of `A`, the coded atoms of the two tables agree. -/
theorem qAtomQC_qTMA_of_ne (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
    (h : o.2.1 ≠ Fin.natAdd (withReaders Tb.signature).coupons a₀) : qAtomQC QTA o = qAtomQC QT o := by
  unfold qAtomQC
  rw [qTMA_of_ne adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ (o.1, o.2.1) h]

/-- The coded atom of the cup of `A`. -/
theorem qAtomQC_qTMA_cup (rs : TagRefsL (1 + 2 * N)) :
    qAtomQC QTA (false, (Fin.natAdd _ a₀, rs)) =
      (flagAt (cupFlag a₀) (pureCupProgT idL jL κ₀ (sw a₀))).map fun tb =>
        (placeEntryL (Fin.natAdd (withReaders Tb.signature).coupons a₀, rs) tb.1, tb.2) := by
  simp only [qAtomQC, qTMA, Bool.false_eq_true, ite_false]
  rw [qTUpA, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

variable (par : Fin sd → ZMod 2) (sc : Fin Tb.letters → ℕ)

/-- **Off the cup of `a₀` the kernels of the kinds read from a table are those of `qTM`.** -/
theorem kernM₀Of_qTMA_of_ne (a : QCodeAtom (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
    (h : a.1 ≠ Fin.natAdd (withReaders Tb.signature).coupons a₀) :
    kernM₀Of ρ Tab TabS par sc tabL z QTA a =
      kernM₀ ρ Tab TabS par sc tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a := by
  funext τ y x
  unfold kernM₀Of kernM₀
  rw [qAtomQC_qTMA_of_ne adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ (false, a) h]

/-- **The matrix on the strand `i` of the first half of the cup of `a₀`**: the letter `L` read from the table on the
last strand, the inversion letter elsewhere. -/
def cupMatA (k : ℕ) (Lt : Fin m) (i : ℕ) : Matrix (Fin sd) (Fin sd) K := if i + 1 = k then Tab Lt else Tab jL

/-- **The moves of the cup code of `a₀` at a twist**, without a flag: the nested identity cups of its strands, then the
inversion letters on the strands of the dual half, the letter of the table on the last one. -/
theorem secMoves_qTMA_cup (hid : Tab idL = 1) (hnf : cupFlag a₀ = none) (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2) :
    secMoves Tab TabS tabL z τ (qAtomQC QTA (false, (Fin.natAdd _ a₀, rs))) =
      cupsAt 0 (sw a₀) ++ matsAt (cupMatA Tab jL (sw a₀)
        (tabL κ₀ (Fin.natAdd (withReaders Tb.signature).coupons a₀) (refConfigL z rs)).1) (sw a₀) := by
  rw [qAtomQC_qTMA_cup, hnf]
  simp only [flagAt, pureCupProgT, flagFrom_append, flagFrom_map_range, List.length_map, List.length_range,
    Nat.zero_add]
  simp only [secMoves, List.map_append, List.map_map, cupsAt, matsAt]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    simp [instantiateRefL, placeEntryL, plainEntry, codeMove, MoveCode.decode, SMove.toMove, hid]
  · refine List.map_congr_left fun i _ => ?_
    unfold cupMatA cupEntryT
    by_cases hk : i + 1 = sw a₀
    · simp [hk, instantiateRefL, placeEntryL, codeMove, MoveCode.decode, SMove.toMove]
    · simp [hk, instantiateRefL, placeEntryL, plainEntry, codeMove, MoveCode.decode, SMove.toMove]

/-- **The kernel of the cup code of `a₀` at a twist**: at a word of twice its strands the product over the strands of
the dual half of the entries of their matrices between the strand and its mirror strand. -/
theorem kern_qTMA_cup (hid : Tab idL = 1) (hnf : cupFlag a₀ = none) (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2)
    (w : List (Fin sd)) :
    kern par (secMoves Tab TabS tabL z τ (qAtomQC QTA (false, (Fin.natAdd _ a₀, rs)))) w [] =
      if w.length = 2 * sw a₀ then
        ∏ i ∈ Finset.range (sw a₀), cupMatA Tab jL (sw a₀)
          (tabL κ₀ (Fin.natAdd (withReaders Tb.signature).coupons a₀) (refConfigL z rs)).1 i
          (at' w i) (at' w (2 * sw a₀ - 1 - i))
      else 0 := by
  unfold kern
  rw [secMoves_qTMA_cup Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ hid hnf]
  exact run_mats_cupsAt par _ _ w

/-- Without a flag, the cup of `A` has no flagged entry. -/
theorem count_qTMA_cup_none (hnf : cupFlag a₀ = none) (rs : TagRefsL (1 + 2 * N)) :
    ((qAtomQC QTA (false, (Fin.natAdd _ a₀, rs))).filter (fun tb => tb.2)).length = 0 := by
  rw [qAtomQC_qTMA_cup, List.filter_map, List.length_map, hnf]
  exact flagFrom_count_none 0 _

/-- **The cup program of `a₀` has the widths of its words.** -/
theorem range_qTMA_cup (hid : Tab idL = 1) (hnf : cupFlag a₀ = none) (hsw : sw (qDualLetter ρ a₀) = sw a₀)
    (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2) :
    InRange (secMoves Tab TabS tabL z τ (qAtomQC QTA (false, (Fin.natAdd _ a₀, rs))))
        (strandLen sw (qInpQ ρ (false, (Fin.natAdd _ a₀, rs)))) ∧
      widthOut (secMoves Tab TabS tabL z τ (qAtomQC QTA (false, (Fin.natAdd _ a₀, rs))))
        (strandLen sw (qInpQ ρ (false, (Fin.natAdd _ a₀, rs)))) =
        strandLen sw (qOutQ ρ (false, (Fin.natAdd _ a₀, rs))) := by
  rw [secMoves_qTMA_cup Tab TabS tabL z adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ hid hnf]
  have hi : qInpQ ρ (false, (Fin.natAdd (withReaders Tb.signature).coupons a₀, rs)) = [] := (qWords_cup_inp ρ a₀).symm
  have ho : qOutQ ρ (false, (Fin.natAdd (withReaders Tb.signature).coupons a₀, rs)) = [qDualLetter ρ a₀, a₀] :=
    (qWords_cup_out ρ a₀).symm
  rw [hi, ho, strandLen_nil, strandLen_cons, strandLen_cons, strandLen_nil, hsw]
  obtain ⟨h1, h2⟩ := range_cups_mats (cupMatA Tab jL (sw a₀)
    (tabL κ₀ (Fin.natAdd (withReaders Tb.signature).coupons a₀) (refConfigL z rs)).1) (sw a₀)
  exact ⟨h1, by rw [h2]; omega⟩

/-- **The local entries of the kinds read from a table have the shift zero** when the programs of the coupons and
readers have. -/
theorem qTMA_shift (hprog0 : ∀ c e, e ∈ progs c → e.1.2.2.2 = 0)
    (c : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters)) :
    ∀ tb ∈ QTA c, tb.1.1.2.2.2 = 0 := by
  by_cases h : c.2 = Fin.natAdd _ a₀
  · have hup : ∀ tb ∈ qTUpA idL jL progs xFlag sw cupFlag a₀ κ₀ c.2, tb.1.1.2.2.2 = 0 := by
      intro tb htb
      rw [qTUpA, ite_eq_left_of_eq_true _ _ (eq_true h)] at htb
      have hm := flagFrom_mem _ 0 _ tb htb
      simp only [pureCupProgT, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨i, -, he⟩ | ⟨i, -, he⟩
      · rw [← he]; rfl
      · rw [← he]; unfold cupEntryT; split_ifs <;> rfl
    intro tb htb
    unfold qTMA at htb
    split_ifs at htb
    · rw [List.mem_reverse, List.mem_map] at htb
      obtain ⟨tb', htb', rfl⟩ := htb
      rw [mirrorLE_shift]
      exact hup tb' htb'
    · exact hup tb htb
  · rw [qTMA_of_ne adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ c h]
    exact qTM_shift adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag hprog0 c

end CodesA

/-! ## The cup of `A` at a sector as the kernel of its cup code -/

section CupA

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) [NeZero Tb.letters]
  {K : Type} [Field K] {sd : ℕ} [NeZero sd]
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {kq : ℕ} (crd : Gq × Fin kq ↪ Fin sd)

/-- **The inversion letter restricted to the columns of the sector `g`** of a sector function `e`. -/
def jinvMatε (e : Fin sd → Fin 2) (g : Fin 2) : Matrix (Fin sd) (Fin sd) K :=
  Matrix.of fun u v => if u = jinv crd v ∧ e v = g then 1 else 0

variable {J₀ : Type} (εA : J₀ → J₀ → Fin sd → Fin 2)

/-- **The matrix on the strand `i` of the first half of the cup of `A` at the sector `g`** at the labels `l`, `m`: the
inversion letter restricted to the sector `g` of `εA m l` on the last strand, the inversion letter elsewhere. -/
def cupMatε (l m : J₀) (g : Fin 2) (k i : ℕ) : Matrix (Fin sd) (Fin sd) K :=
  if i + 1 = k then jinvMatε crd (εA m l) g else jinvMat crd

/-- **The matrix part of the cup of `A` at the sector `g` and a twist** read on the strand coordinates of its legs:
the kernel of the nested cups with the matrices `cupMatε` at the twist `0`, zero at the twist `1`. -/
def cupGε (g τ : Fin 2) (l m : J₀) (w : List (Fin sd)) : K :=
  if τ = 0 then
    (if w.length = 2 * sOf ρ (ρ.letter .even) then
      ∏ i ∈ Finset.range (sOf ρ (ρ.letter .even)),
        cupMatε crd εA l m g (sOf ρ (ρ.letter .even)) i (at' w i) (at' w (2 * sOf ρ (ρ.letter .even) - 1 - i))
    else 0)
  else 0

/-- The entries of the signed cup matrices. -/
theorem cupMatε_apply (l m : J₀) (g : Fin 2) (k i : ℕ) (u v : Fin sd) :
    (cupMatε crd εA l m g k i : Matrix (Fin sd) (Fin sd) K) u v =
      if u = jinv crd v ∧ (i + 1 = k → εA m l v = g) then 1 else 0 := by
  unfold cupMatε
  by_cases hk : i + 1 = k
  · simp [hk, jinvMatε]
  · simp [hk, jinvMat_apply]

/-- The product of the signed cup matrices along a strand list. -/
theorem prod_cupMatε (l m : J₀) (g : Fin 2) (k : ℕ) (w : List (Fin sd)) :
    ∏ i ∈ Finset.range k, (cupMatε crd εA l m g k i : Matrix (Fin sd) (Fin sd) K) (at' w i) (at' w (2 * k - 1 - i)) =
      if ∀ i ∈ Finset.range k, at' w i = jinv crd (at' w (2 * k - 1 - i)) ∧
        (i + 1 = k → εA m l (at' w (2 * k - 1 - i)) = g) then 1 else 0 := by
  rw [← Finset.prod_boole]
  exact Finset.prod_congr rfl fun i _ => cupMatε_apply crd εA l m g k i _ _

variable (rdS : ∀ y, Fin (sd ^ sOf ρ y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2)
  (hrd0 : ∀ y c, ¬ QIsX ρ y → rdS y c = 0)
  (hεA : ∀ m l u, εS (ρ.letter .even) m l u = εA m l (finFunctionFinEquiv.symm u ⟨0, sOf_pos ρ _⟩))

include hrd0 hεA in
/-- **The matrix part of the cup of `A` at the sector `g` is `cupGε`**: the pairing of the strands of the letter leg
with the reversed inverse strands of the dual leg on the coordinates whose first strand of the letter leg has the
sector `g`, at the twist `0`. -/
theorem qRelM₀ε_eq_cupGε (x : CompiledLetter N) (hx : x = .even) (l m : J₀) (g τ : Fin 2)
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ([] : List (Fin Tb.letters))) :
    qRelM₀ε ρ (sOf_dualL ρ) crd (K := K) rdS εS x l m g τ y c =
      cupGε ρ crd εA g τ l m (toListS (sOf ρ) _ y) := by
  subst hx
  obtain ⟨d, e, ⟨⟩⟩ := y
  have hk' := sOf_dualL ρ CompiledLetter.even
  have hk0 := sOf_pos ρ (ρ.letter (CompiledLetter.even : CompiledLetter N))
  have hw : toListS (sOf ρ) [ρ.letter (CompiledLetter.dualL .even), ρ.letter .even] (d, e, ()) =
      digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ []) := rfl
  rw [hw]
  have hlen : (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])).length = 2 * sOf ρ (ρ.letter .even) := by
    simp only [List.length_append, length_digits, List.length_nil]
    omega
  have hL : ∀ i (hi : i < sOf ρ (ρ.letter (CompiledLetter.dualL (CompiledLetter.even : CompiledLetter N)))),
      at' (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])) i = finFunctionFinEquiv.symm d ⟨i, hi⟩ :=
    fun i hi => at'_digits_append_left _ _ d _ i hi
  have hR : ∀ i (hi : i < sOf ρ (ρ.letter .even)),
      at' (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])) (2 * sOf ρ (ρ.letter .even) - 1 - i) =
        finFunctionFinEquiv.symm e ⟨sOf ρ (ρ.letter .even) - 1 - i, by omega⟩ := fun i hi => by
    rw [show 2 * sOf ρ (ρ.letter .even) - 1 - i =
        sOf ρ (ρ.letter (CompiledLetter.dualL .even)) + (sOf ρ (ρ.letter .even) - 1 - i) by omega,
      at'_digits_append_right, at'_digits_append_left _ _ e _ _ (by omega)]
  have hpart : d = relPartner ρ (sOf_dualL ρ) crd .even e ↔ ∀ i ∈ Finset.range (sOf ρ (ρ.letter .even)),
      at' (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])) i =
        jinv crd (at' (digits (sOf ρ) _ d ++ (digits (sOf ρ) _ e ++ [])) (2 * sOf ρ (ρ.letter .even) - 1 - i)) := by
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
  have h0 : ∀ i (hi : i < sOf ρ (ρ.letter .even)), i + 1 = sOf ρ (ρ.letter .even) →
      finFunctionFinEquiv.symm e ⟨sOf ρ (ρ.letter .even) - 1 - i, by omega⟩ =
        finFunctionFinEquiv.symm e ⟨0, hk0⟩ := fun i _ hi =>
    congrArg (finFunctionFinEquiv.symm e) (Fin.ext (by simp only; omega))
  unfold qRelM₀ε cupGε
  rw [hrd0 _ e (not_qIsX_even ρ), hεA]
  by_cases hτ : τ = 0
  · subst hτ
    rw [ite_eq_left_of_eq_true _ _ (eq_true (rfl : (0 : Fin 2) = 0)), ite_eq_left_of_eq_true _ _ (eq_true hlen),
      prod_cupMatε]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨-, hg, hd⟩ i hi
      refine ⟨hpart.1 hd i hi, fun hk => ?_⟩
      rw [hR i (Finset.mem_range.1 hi), h0 i (Finset.mem_range.1 hi) hk]
      exact hg
    · intro h
      have hk1 : sOf ρ (ρ.letter .even) - 1 < sOf ρ (ρ.letter .even) := by omega
      refine ⟨rfl, ?_, hpart.2 fun i hi => (h i hi).1⟩
      have := (h _ (Finset.mem_range.2 hk1)).2 (by omega)
      rwa [hR _ hk1, h0 _ hk1 (by omega)] at this
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hτ)]
    exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hτ h.1.symm)

/-- Casting labelled blocks read on strand lists. -/
theorem castBlkW_toListS_lab {Λ : Type} {u u' v v' : List (Fin Tb.letters)} (hu : u = u') (hv : v = v')
    (X : Path Λ u → Path Λ v →
      Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) v) (WordIdx (strandDim (d := sd) (sOf ρ)) u) K)
    (F : Λ → Λ → List (Fin sd) → K) (h : ∀ p q y x, X p q y x = F (p 0) (q 1) (toListS (sOf ρ) v y))
    (p : Path Λ u') (q : Path Λ v')
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) v') (x : WordIdx (strandDim (d := sd) (sOf ρ)) u') :
    castBlkW hu hv X p q y x = F (p 0) (q 1) (toListS (sOf ρ) v' y) := by
  subst hu; subst hv; exact h p q y x

include hrd0 hεA in
/-- **The cup of `A` at the relaxed matrix parts at the sector `g`** is `cupGε` at its outer and middle labels. -/
theorem qCupBase_relM₀ε_A (g τ : Fin 2) (p : Path J₀ ([] : List (Fin Tb.letters)))
    (q : Path J₀ [qDualLetter ρ (ρ.letter .even), ρ.letter .even])
    (y : WordIdx (strandDim (d := sd) (sOf ρ)) [qDualLetter ρ (ρ.letter .even), ρ.letter .even])
    (c : WordIdx (strandDim (d := sd) (sOf ρ)) ([] : List (Fin Tb.letters))) :
    qCupBase ρ (fun x' l m => qRelM₀ε ρ (sOf_dualL ρ) crd (K := K) rdS εS x' l m g τ) (ρ.letter .even) p q y c =
      cupGε ρ crd εA g τ (p 0) (q 1) (toListS (sOf ρ) _ y) := by
  have h : ∃ x', ρ.letter x' = ρ.letter (CompiledLetter.even : CompiledLetter N) := ⟨_, rfl⟩
  unfold qCupBase
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact castBlkW_toListS_lab ρ rfl _ _ (cupGε ρ crd εA g τ)
    (fun p q y c => qRelM₀ε_eq_cupGε ρ crd εA rdS εS hrd0 hεA h.choose (ρ.letter_injective h.choose_spec) _ _ g τ y c)
    p q y c

end CupA

section CupACodes

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {K : Type} [Field K] {kt : ℕ} {sd : ℕ} [NeZero sd]
  (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input a.1)) K)
  (σ : K →+* K)
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {kq : ℕ} (crd : Gq × Fin kq ↪ Fin sd)
  (rdS : ∀ y, Fin (sd ^ sOf ρ y) → Fin 2) (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2)
  (εA : J₀ → J₀ → Fin sd → Fin 2)
  {m R : ℕ} [NeZero R]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)
  (tabL : Fin R → Fin ((withReaders Tb.signature).coupons + Tb.letters) → ConfigL D (1 + 2 * N) → Fin m × ZMod 2)
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m)
  (progs : Fin (withReaders Tb.signature).coupons → List (LocalEntry m R))
  (xFlag : Fin (withReaders Tb.signature).coupons → Option ℕ) (par : Fin sd → ZMod 2) (κ₀ : Fin R)
  (hid : Tab idL = 1) (hTab : Tab jL = jinvMat crd)
  (hrd0 : ∀ y c, ¬ QIsX ρ y → rdS y c = 0)
  (hεA : ∀ m l u, εS (ρ.letter .even) m l u = εA m l (finFunctionFinEquiv.symm u ⟨0, sOf_pos ρ _⟩))

set_option hygiene false in
local notation "QTA" => qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ)
  (ρ.letter .even) κ₀

/-- The strand letter has no cup flag. -/
theorem qCupFlag_even : qCupFlag ρ (ρ.letter .even) = none :=
  qCupFlag_of_not ρ _ fun ⟨b, h⟩ => by
    have := ρ.letter_injective h
    cases this

include hid hTab hrd0 hεA in
/-- **`hM₀` of `atomForm_codes_onOf` at the cup codes of `A`**: when the letter read from the table at the cup of `A`
is the inversion letter restricted to the sector `g` at the labels of the cup (`hLt`), the local matrix part of the cup
code of `A` at the cups at the sector `g` is the kernel form of the kinds `qTMA`. -/
theorem qM₀C_cupA (a b : Fin kt → Fin D) (x₀ : J₀) (rs : TagRefsL (1 + 2 * N)) (g : Fin 2)
    (hLt : Tab (tabL κ₀ (Fin.natAdd (withReaders Tb.signature).coupons (ρ.letter .even))
        (refConfigL (List.ofFn a, List.ofFn b) rs)).1 =
      jinvMatε crd (εA (wiresLabel (tagSteps tagTr) (codeTrOf lineR)
          (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
          ((rs.2.2.map (refLab (List.ofFn a, List.ofFn b))).take 1))
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))) g)
    (τ : Fin 2)
    (yy : WordIdx (strandDim (d := sd) (sOf ρ)) (qOutQ ρ (false, (Fin.natAdd _ (ρ.letter .even), rs))))
    (xx : WordIdx (strandDim (d := sd) (sOf ρ)) (qInpQ ρ (false, (Fin.natAdd _ (ρ.letter .even), rs)))) :
    qM₀C ρ roleOf tagTr lineR (sOf ρ) M₀s (fun x' l m τ' => qRelM₀ε ρ (sOf_dualL ρ) crd (K := K) rdS εS x' l m g τ') σ
        a b x₀ (false, (Fin.natAdd _ (ρ.letter .even), rs)) τ yy xx =
      kernM₀Of ρ Tab TabS par (sOf ρ) tabL (List.ofFn a, List.ofFn b) QTA (Fin.natAdd _ (ρ.letter .even), rs) τ yy
        xx := by
  have hx : toListS (sOf ρ) _ xx = [] := List.eq_nil_of_length_eq_zero (by
    rw [length_toListS, show qInpQ ρ (false, (Fin.natAdd (withReaders Tb.signature).coupons (ρ.letter .even), rs)) =
      [] from (qWords_cup_inp ρ _).symm]
    rfl)
  unfold kernM₀Of
  rw [count_qTMA_cup_none adjLetter conjLetter adjTab conjTab idL jL progs xFlag (sOf ρ) (qCupFlag ρ) _ κ₀
    (qCupFlag_even ρ) rs, hx]
  simp only [qM₀C, qLocGen, Fin.addCases_right]
  rw [castMatW_toListS ρ _ _ _ (cupGε ρ crd εA g τ _ _)
    (fun y c => qCupBase_relM₀ε_A ρ crd εA rdS εS hrd0 hεA g τ _ _ y c) yy xx]
  have hcm : cupMatA Tab jL (sOf ρ (ρ.letter .even))
      (tabL κ₀ (Fin.natAdd (withReaders Tb.signature).coupons (ρ.letter .even))
        (refConfigL (List.ofFn a, List.ofFn b) rs)).1 =
      cupMatε crd εA (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀
          (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR)
          (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
          ((rs.2.2.map (refLab (List.ofFn a, List.ofFn b))).take 1)) g (sOf ρ (ρ.letter .even)) := by
    funext i
    unfold cupMatA cupMatε
    split_ifs
    · exact hLt
    · exact hTab
  unfold cupGε
  by_cases hτ : τ = 0
  · subst hτ
    simp only [Fin.isValue, ite_true]
    rw [kern_qTMA_cup Tab TabS tabL (List.ofFn a, List.ofFn b) adjLetter conjLetter adjTab conjTab idL jL progs xFlag
      (sOf ρ) (qCupFlag ρ) _ κ₀ par hid (qCupFlag_even ρ) rs 0, hcm]
    rfl
  · simp [hτ]

end CupACodes

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
