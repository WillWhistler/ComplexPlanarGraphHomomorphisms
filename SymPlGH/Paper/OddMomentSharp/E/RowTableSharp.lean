module

public import SymPlGH.Paper.OddMomentSharp.E.LineTuplesSharp
public import SymPlGH.Decision.Compile.Bal.OrdPal.LeafLits
public import SymPlGH.Paper.OddMomentBounds.PaperBounds

/-!
# The table of the ordinary line at the paper's counts

Step 2 of the proof of Theorem 43.9: at most `n_rep` representatives, of length at most `l_giv · 2 ^ n_rep`, and
prescribed maps with at most `3 l_rep` wires in their two strings together.

* **Five letters** (`leafLen_le_five`, `rowLen_pal_le_five`): every palette leaf of the ordinary table has at most
  five letters `A`. The products `μ_(r,s)` have three or five (two letters for each `X` among the three legs), the
  edge and the identity of `X` four, the unit, the identity of `A` and the weights at most two, and the
  self-pairing of `X` four.
* **The row table** (`exists_ordRowTable_sharp`): the existence lemma with the keys of the nonzero expressions only
  (`ordLine_nonzeroTuples`), at any bound `N ≥ 3 ^ (b (q²)²)`: at most `N` leaves, of depth at most `N` and length at
  most `2 ^ N w`.
* **The literal table** (`exists_ordLitTable_sharp`): the same with literal leaves.
* **The rows** (`rowLen_le_of_leaves`, `rowLen_add_le_preLen`): with leaves of length at most `l ≥ 5`, every row has
  at most `2 l` letters, and a row and its leaf together at most `3 l`; at the paper's numbers
  (`ordLitTable_paper`) the leaves are at most `n_rep = repCount T m`, of length at most `l_rep = repLen T m`, and a
  row with its leaf has at most `l_pre = preLen T m` letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory Matrix Module
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
  OrderedCoordinateMatrix SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Paper.OddMomentBounds
open scoped Kronecker

/-! ### Five letters -/

/-- The number of letters `A` of a list of sorts: one for `A`, two for `X`. -/
def sortLetters (ss : List Bool) : ℕ := (ss.map fun b => if b then 2 else 1).sum

theorem length_encCodes (a : ℕ) : ∀ ss : List Bool, (encCodes a ss).length = sortLetters ss
  | [] => rfl
  | b :: ss => by
    have h := length_encCodes a ss
    unfold encCodes at h ⊢
    rw [List.flatMap_cons, List.length_append, h]
    cases b <;> simp [sortLetters] <;> omega

theorem sortLetters_append (xs ys : List Bool) : sortLetters (xs ++ ys) = sortLetters xs + sortLetters ys := by
  simp [sortLetters]

theorem sortLetters_reverse (xs : List Bool) : sortLetters xs.reverse = sortLetters xs := by
  simp [sortLetters, List.sum_reverse]

/-- The legs of every generator have at most five letters `A`. -/
theorem sortLetters_gen_le (i : ℕ) : sortLetters (srcB i) + sortLetters (tgtB i) ≤ 5 := by
  rcases lt_or_ge i 8 with hi | hi
  · interval_cases i <;> decide
  · have hs : srcB i = [] := by unfold srcB; split_ifs <;> first | rfl | omega
    have ht : tgtB i = [decide ((i - 8) % 2 = 1)] := by unfold tgtB; split_ifs <;> first | rfl | omega
    rw [hs, ht]
    cases decide ((i - 8) % 2 = 1) <;> decide

/-- **The encoded primitive state of every palette entry has at most five letters `A`.** -/
theorem rowLen_pal_le_five (k : ℕ) : (encCodes 0 (palSorts k)).length ≤ 5 := by
  rw [length_encCodes, palSorts, sortLetters_append, sortLetters_reverse, srcSA, tgtSA]
  have := sortLetters_gen_le (k / 2)
  split_ifs <;> omega

/-- **Every palette leaf of the ordinary table has at most five letters `A`.** -/
theorem leafLen_le_fiveAt (c : SheetCode) (k : ℕ) : leafLenAt pf c k ≤ 5 := by
  unfold leafLenAt
  split_ifs
  · exact rowLen_pal_le_five k
  · omega

/-- `leafLen_le_fiveAt` at the period of the procedure. -/
theorem leafLen_le_five (c : SheetCode) (k : ℕ) : leafLen c k ≤ 5 :=
  leafLen_le_fiveAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (c := c) (k := k)

/-! ### The rows -/

/-- **A row over leaves of at most `l ≥ 5` letters has at most `2 l` letters.** -/
theorem rowLen_le_of_leavesAt {c : SheetCode} {nl l : ℕ} {len : ℕ → ℕ} (hl : 5 ≤ l) (hlen : ∀ a < nl, len a ≤ l)
    {r : ORow} (hr : r ∈ oRowsAt pf c nl) : rowLen len r ≤ 2 * l := by
  cases r with
  | empty => exact Nat.zero_le _
  | join a b =>
    obtain ⟨ha, hb⟩ := mem_oRows_joinAt pf hr
    have := hlen a ha
    have := hlen b hb
    simp only [rowLen]
    omega
  | bend a =>
    have := hlen a (mem_oRows_bendAt pf hr)
    simp only [rowLen]
    omega
  | pal k =>
    have := rowLen_pal_le_five k
    simp only [rowLen]
    omega
  | capX =>
    simp only [rowLen]
    omega

/-- **A row and a leaf together have at most `3 l` letters**, for leaves of at most `l ≥ 5` letters. -/
theorem rowLen_add_leAt {c : SheetCode} {nl l : ℕ} {len : ℕ → ℕ} (hl : 5 ≤ l) (hlen : ∀ a < nl, len a ≤ l)
    {r : ORow} (hr : r ∈ oRowsAt pf c nl) {b : ℕ} (hb : b < nl) : rowLen len r + len b ≤ 3 * l := by
  have := rowLen_le_of_leavesAt pf hl hlen hr
  have := hlen b hb
  omega

/-- The longest given string is at most the length of a representative. -/
theorem givenLen_le_repLen (T m : ℕ) : givenLen ≤ repLen T m := by
  unfold repLen
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

/-- **A row and a leaf of the table at the paper's lengths have at most `l_pre` letters together.** -/
theorem rowLen_add_le_preLenAt {c : SheetCode} {nl T m : ℕ} {len : ℕ → ℕ} (hlen : ∀ a < nl, len a ≤ repLen T m)
    {r : ORow} (hr : r ∈ oRowsAt pf c nl) {b : ℕ} (hb : b < nl) : rowLen len r + len b ≤ preLen T m :=
  rowLen_add_leAt pf (givenLen_le_repLen T m) hlen hr hb

/-! ### The row table -/

section Table

open SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary (classLibrary)
open SymPlGH.Evaluation.Ordinary.Palette (LibRep)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit)
  (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ())))
  (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOfAt pf c))
  (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
  (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)

include hpvl hcupl in
/-- **The row table of the ordinary line at a bound `N ≥ 3 ^ (b (q²)²)`** (Theorem 43.9, Step 2): at most `N` leaf
expressions, plain, of depth at most `N` and of length at most `2 ^ N w`, such that every row of the table over
them is a coefficient times one leaf, the coefficient the flat matrix of a map natural for the aggregate detector. -/
theorem exists_ordRowTable_sharpAt [CharZero K] [FiniteDimensional ℚ K]
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpwl : ∀ k < npAt pf c + 1, wlen (pw k) = leafLenAt pf c k)
    {w : ℕ} (hw : 2 ≤ w) (hpww : ∀ k < npAt pf c + 1, wlen (pw k) ≤ w)
    {N : ℕ} (hN : 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ≤ N) :
    ∃ (nl : ℕ) (e : ℕ → LeafExpr) (leaf : ORow → ℕ) (coef : ORow → FM),
      nl ≤ N ∧
      (∀ b < nl, (e b).Plain ∧ (e b).depth ≤ N ∧ wlen ((e b).word pw) ≤ 2 ^ N * w) ∧
      ∀ r ∈ oRowsAt pf c nl, leaf r < nl ∧
        rowValAt pf c Lv J (fun a => wlen ((e a).word pw)) (fun a => ordLeafValAt pf c Lv J pw (e a)) r =
          fmul (qOfAt pf c ^ rowLen (fun a => wlen ((e a).word pw)) r) (qOfAt pf c ^ wlen ((e (leaf r)).word pw)) 1 (coef r)
            (ordLeafValAt pf c Lv J pw (e (leaf r))) ∧
        Boxed (qOfAt pf c ^ rowLen (fun a => wlen ((e a).word pw)) r) (qOfAt pf c ^ wlen ((e (leaf r)).word pw)) (coef r) ∧
        ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩),
          wlen X = wlen ((e (leaf r)).word pw) ∧ wlen Y = rowLen (fun a => wlen ((e a).word pw)) r ∧
          (liftAggDetector L hdiag scale frt).Natural B ∧ coef r = matE (treeNum ev Y) (treeNum ev X) (sflat B) := by
  classical
  obtain ⟨reps, hlen, hreps, hrows⟩ := exists_line_table_nonzero (fun _ : Unit => liftAggDetector L hdiag scale frt)
    (leafLineData (npAt pf c + 1) pw pv cup) N [()]
    (ordLine_gram (npAt pf c + 1) pw pv cup) (ordLine_pos (npAt pf c + 1) pw pv cup)
    (ordLine_proj L hdiag scale frt (npAt pf c + 1) pw pv cup hpv hcup)
    ((ordLine_nonzeroTuples L hdiag scale frt (npAt pf c + 1) pw pv cup hpv hcup).mono _ _ hN)
  have hempty : ORow.empty ∈ oRowsAt pf c reps.length := List.mem_cons_self
  have hnl : 0 < reps.length := by
    rcases hrows _ (rowExpr_memAt pf pw pv cup c reps hempty) with h0 | ⟨r, hr, -⟩
    · exfalso
      have h1 := exprLeaf_valAt pf L c Lv J pw pv cup ev hpvl hcupl (unitLeaf (npAt pf c + 1) pw pv cup)
      have h2 : exprMat (npAt pf c + 1) pw pv cup (unitLeaf (npAt pf c + 1) pw pv cup) = 0 :=
        (congrArg sflat h0).trans sflat_zero
      rw [exprLeaf_unitLeaf, h2, matE_zero] at h1
      have h3 := congrFun (congrFun h1 0) 0
      simp [ordLeafValAt, fid] at h3
    · exact List.length_pos_of_mem hr
  have key := fun (r : ORow) (hr : r ∈ oRowsAt pf c reps.length) =>
    row_coefAt pf L hdiag scale frt c Lv J pw pv cup ev hpvl hcupl reps hnl (rowExprAt pf pw pv cup c reps r)
      (hrows _ (rowExpr_memAt pf pw pv cup c reps hr))
  choose! leaf hleaf coef hval hbox hnat using key
  refine ⟨reps.length, fun a => exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps a), leaf, coef, hlen,
    fun b hb => ?_, fun r hr => ?_⟩
  · obtain ⟨hd, -⟩ := hreps _ (repAt_memAt pf pw pv cup c reps hb)
    have hdep : (exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).depth ≤ N :=
      (depth_exprLeaf (npAt pf c + 1) pw pv cup _).trans_le hd
    refine ⟨plain_exprLeaf (npAt pf c + 1) pw pv cup _, hdep, ?_⟩
    have hl := LineExpr.len_wd_le (T := leafLineData (npAt pf c + 1) pw pv cup) wlen hw
      (fun i => by
        show wlen ((lineLeaf (npAt pf c + 1) i).word pw) ≤ w
        unfold lineLeaf
        split_ifs with h
        · exact Nat.zero_le _
        · exact hpww _ (by omega))
      (fun _ _ => rfl) (fun _ a => by show 1 + wlen a + 1 = wlen a + 2; omega) (repAtAt pf pw pv cup c reps b).2
    rw [← depth_exprLeaf (npAt pf c + 1) pw pv cup] at hl
    calc wlen ((exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).word pw)
        = wlen (exprWord (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)) :=
          (wlen_exprWord (npAt pf c + 1) pw pv cup _).symm
      _ ≤ 2 ^ (exprLeaf (npAt pf c + 1) pw pv cup (repAtAt pf pw pv cup c reps b)).depth * w := hl
      _ ≤ 2 ^ N * w := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) hdep)
  · refine ⟨hleaf r hr, ?_, ?_, ?_⟩
    · rw [rowVal_rowExprAt pf pw pv cup c reps Lv J hr, rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hval r hr
    · rw [rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hbox r hr
    · rw [rowLen_rowExprAt pf pw pv cup c reps hpwl hr]
      exact hnat r hr

/-- `exists_ordRowTable_sharpAt` at the period of the procedure. -/
theorem exists_ordRowTable_sharp {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k)) (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ()))) (ev : Fin ((scalarAlphabet L.order).dim ()) ≃ Fin (qOf c)) (hpvl : ∀ k, matE (treeNum ev (pw k)) finOneEquiv.symm (pv k) = leafPrim c Lv J k) (hcupl : matE (treeNum ev (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palVal c Lv 12) [CharZero K] [FiniteDimensional ℚ K]
    (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    (hpwl : ∀ k < np c + 1, wlen (pw k) = leafLen c k)
    {w : ℕ} (hw : 2 ≤ w) (hpww : ∀ k < np c + 1, wlen (pw k) ≤ w)
    {N : ℕ} (hN : 3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2) ≤ N) :
    ∃ (nl : ℕ) (e : ℕ → LeafExpr) (leaf : ORow → ℕ) (coef : ORow → FM),
      nl ≤ N ∧
      (∀ b < nl, (e b).Plain ∧ (e b).depth ≤ N ∧ wlen ((e b).word pw) ≤ 2 ^ N * w) ∧
      ∀ r ∈ oRows c nl, leaf r < nl ∧
        rowVal c Lv J (fun a => wlen ((e a).word pw)) (fun a => ordLeafVal c Lv J pw (e a)) r =
          fmul (qOf c ^ rowLen (fun a => wlen ((e a).word pw)) r) (qOf c ^ wlen ((e (leaf r)).word pw)) 1 (coef r)
            (ordLeafVal c Lv J pw (e (leaf r))) ∧
        Boxed (qOf c ^ rowLen (fun a => wlen ((e a).word pw)) r) (qOf c ^ wlen ((e (leaf r)).word pw)) (coef r) ∧
        ∃ (X Y : Word Unit) (B : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩),
          wlen X = wlen ((e (leaf r)).word pw) ∧ wlen Y = rowLen (fun a => wlen ((e a).word pw)) r ∧
          (liftAggDetector L hdiag scale frt).Natural B ∧ coef r = matE (treeNum ev Y) (treeNum ev X) (sflat B) :=
  exists_ordRowTable_sharpAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (q := q) (K := K) (ι := ι) (M := M) (L := L) (hdiag := hdiag) (scale := scale) (frt := frt) (c := c) (Lv := Lv) (J := J) (pw := pw) (pv := pv) (cup := cup) (ev := ev) (hpvl := hpvl) (hcupl := hcupl) (hpv := hpv) (hcup := hcup) (hpwl := hpwl) (w := w) (hw := hw) (hpww := hpww) (N := N) (hN := hN)

end Table

end SymPlGH.Paper.OddMomentSharp
