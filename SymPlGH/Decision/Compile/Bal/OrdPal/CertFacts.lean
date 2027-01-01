module

public import SymPlGH.Decision.Compile.Bal.OrdPal.CertMore
public import SymPlGH.Decision.Compile.Bal.RowsDec
public import SymPlGH.Decision.Compile.Bal.OrdPal.Lift
public import SymPlGH.Decision.Compile.Bal.OrdPal.Frt

@[expose] public section

attribute [local simp] Function.swap

/-!
# Facts read from the identities of an ordinary certificate in row form

See Theorems 43.4 and 45.2. At matrices passing the further
identities of a shape:

* a size identity fixes the sizes of its slot, a column identity its columns (`sizeId_sizes`,
  `colId_cols`); the false identity `1 = 0` cannot hold (`not_bad`);
* the decoded left unitor identity of the unit forces a nonzero reference (`kpos_of_luId`);
* a valid letter code is the code of a general letter (`exists_mcode`);
* at a shape whose first matrices are the literal palette, the palette slots are the flat matrices of the
  replicated primitive states (`pal_mat`), and the basis slots are unit columns (`basis_ucol`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile SymPlGH.Decision.Diagram
open RowsTok RowsEnc RowsCert SymPlGH.Decision.Branch SymPlGH.Assembly

variable {s : Shape} {A : ℕ → FM}

/-- If the size identity of slot `k` is listed and the extra identities hold, slot `k` has `r` rows
    and `c` columns. -/
theorem sizeId_sizes (hEx : s.Extra A) {k r c : ℕ} (h : sizeId k r c ∈ s.extra) :
    s.rows k = r ∧ s.cols k = c := by
  obtain ⟨r', c', F, G, h1, h2, -⟩ := hEx _ h
  simp only [sizeId, mres, List.foldl_append, List.foldl_cons, List.foldl_nil, mstep, fOps] at h1 h2
  by_cases hr : r = s.rows k
  · by_cases hc : s.cols k = c
    · exact ⟨hr.symm, hc⟩
    · simp [hr, hc] at h2
  · simp [hr] at h2

/-- If the column identity of slot `k` is listed and the extra identities hold, slot `k` has `c`
    columns. -/
theorem colId_cols (hEx : s.Extra A) {k c : ℕ} (h : colId k c ∈ s.extra) : s.cols k = c := by
  obtain ⟨r', c', F, G, h1, h2, -⟩ := hEx _ h
  simp only [colId, mres, List.foldl_append, List.foldl_cons, List.foldl_nil, mstep, fOps] at h2
  by_contra hc
  simp [hc] at h2

/-- When the extra identities hold, the false identity `1 = 0` is not listed. -/
theorem not_bad (hEx : s.Extra A) (h : ([(1, 1, 0)], zero1) ∈ s.extra) : False := by
  obtain ⟨r', c', F, G, h1, h2, h3⟩ := hEx _ h
  simp only [zero1, mres, List.foldl_cons, List.foldl_nil, mstep, fOps] at h1 h2
  simp only [and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h1
  obtain ⟨-, -, rfl⟩ := h2
  have := congrFun (congrFun h3 0) 0
  simp [fbox, fid] at this

/-- Folding the matrix stack step over any token list from `none` gives `none`. -/
theorem foldl_mstep_none (mat : ℕ → FM) (rows cols : ℕ → ℕ) :
    ∀ l : List MTok, l.foldl (mstep (fOps mat) rows cols) none = none
  | [] => rfl
  | t :: l => by rw [List.foldl_cons]; exact foldl_mstep_none mat rows cols l

/-- If a left unit identity is listed and the extra identities hold, the reference dimension is
    positive. -/
theorem kpos_of_luId (hEx : s.Extra A) {bas : List ℕ} {eta j : ℕ} (h : luId s.view bas eta 0 j ∈ s.extra) :
    0 < s.kdim := by
  by_contra hk
  have hk0 : s.view.2.2.2.1 = 0 := by show s.kdim = 0; omega
  obtain ⟨r', c', F, G, h1, -, -⟩ := hEx _ h
  simp only [luId, lactTok, projTok, hk0, List.range_zero, List.map_nil, sumTerms, List.nil_append,
    mres, List.foldl_append, List.foldl_cons] at h1
  simp [mstep] at h1

/-- Every nonzero code up to the number of listed letters is the code of a letter. -/
theorem exists_mcode {c : ℕ} (h0 : 0 < c) (h : c ≤ s.dims.length) : ∃ x : s.Sym ⊕ s.Rem, mcode x = c := by
  by_cases hs : c - 1 < s.nsym
  · exact ⟨.inl ⟨c - 1, hs⟩, by simp [mcode, Shape.gidx]; omega⟩
  · have hr : c - 1 - s.nsym < s.nrem := by simp only [Shape.nrem]; omega
    exact ⟨.inr ⟨c - 1 - s.nsym, hr⟩, by simp [mcode, Shape.gidx]; omega⟩

/-- At a shape whose first matrices are the literal palette, the slot `k` of the palette has the sizes
and the constant entries of the palette entry. -/
theorem mats_paletteAt {c : SheetCode} (hp : palOK (ordPalAt pf c) s.view = true) {k : ℕ}
    (hk : k < 2 * (ordLAt pf c + 8)) :
    s.mats.getD k (0, 0, none) = ((palStateAt pf c k).1, (palStateAt pf c k).2.1, some (palStateAt pf c k).2.2) := by
  have h : s.mats.take (ordPalAt pf c).length = (ordPalAt pf c).map fun x => (x.1, x.2.1, some x.2.2) :=
    Encodable.encode_injective (of_decide_eq_true hp)
  have hlen : k < (s.mats.take (ordPalAt pf c).length).length := by
    rw [h, List.length_map, length_ordPalAt]; exact hk
  have e1 : s.mats.getD k (0, 0, none) = (s.mats.take (ordPalAt pf c).length).getD k (0, 0, none) := by
    rw [List.getD_eq_getElem _ _ hlen, List.getElem_take, List.getD_eq_getElem]
  rw [e1]
  change (List.take (ordPalAt pf c).length s.mats).getD k (0, 0, none) = _
  rw [show (List.take (ordPalAt pf c).length s.mats) = (ordPalAt pf c).map fun x => (x.1, x.2.1, some x.2.2) from h,
    List.getD_eq_getElem _ _ (by rw [List.length_map, length_ordPalAt]; exact hk), List.getElem_map]
  have := ordPal_getDAt pf c k hk
  rw [List.getD_eq_getElem _ _ (by rw [length_ordPalAt]; exact hk)] at this
  rw [this]

/-- **The palette slots are the flat matrices of the replicated primitive states.** -/
theorem pal_matAt {c : SheetCode} [NeZero (nCls c)] {L : List ℝ} (hp : palOK (ordPalAt pf c) s.view = true)
    (hL : s.Lits L A) {k : ℕ} (hk : k < 2 * (ordLAt pf c + 8)) :
    s.rows k = Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) ^ lenI k ∧ s.cols k = 1 ∧
      s.mat A k = flat (C := Fin (ordDegAt pf c) → Fin (nCls c)) (lenI k) 0
        (fun ys _ => sigmaA (ordRepAt pf c (envOf L)) (genOf (k / 2)) (decide (k % 2 = 1)) ys []) := by
  have hm := mats_paletteAt pf hp hk
  have hr : s.rows k = (palStateAt pf c k).1 := by unfold Shape.rows; rw [hm]
  have hc : s.cols k = (palStateAt pf c k).2.1 := by unfold Shape.cols; rw [hm]
  have hq : Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) ^ lenI k = (palStateAt pf c k).1 := by
    rw [card_rep, ← pow_mul]; rfl
  have hlit : s.litOf k = some (palStateAt pf c k).2.2 := by unfold Shape.litOf; rw [hm]
  have hc1 : (palStateAt pf c k).2.1 = 1 := rfl
  refine ⟨hr.trans hq.symm, hc.trans hc1, ?_⟩
  refine Boxed.ext ((boxed_mat k).mono (hr.trans hq.symm) (hc.trans hc1))
    ((boxed_flat _ _ _).mono rfl (by simp)) fun i hi j hj => ?_
  have hi' : i < s.rows k := by rw [hr, ← hq]; exact hi
  have hj' : j < s.cols k := by rw [hc, hc1]; exact hj
  simp only [Shape.mat, fbox, hi', hj', and_self, ↓reduceIte]
  rw [(hL k _ hlit i hi' j hj').2]
  exact palState_litAt pf c (envOf L) k i j (by rw [← hr]; exact hi') (by rw [← hc]; exact hj')

/-- **The basis slots are the unit columns of the reference** (literal constants of the right size). -/
theorem basis_ucol {lay : RowsLayout} {L : List ℝ} (hb : basisOK s.view lay = true) (hL : s.Lits L A)
    (hsz : ∀ i < s.kdim, s.rows (lay.1.2.2.2.1.getD i 0) = s.kdim ∧ s.cols (lay.1.2.2.2.1.getD i 0) = 1) :
    BasisOK (s := s) (A := A) lay.1.2.2.2.1 := by
  intro i hi
  simp only [basisOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hb
  have he : s.litOf (lay.1.2.2.2.1.getD i 0) = some (SymPlGH.Decision.Compile.Bal.unitCol s.kdim i) :=
    Encodable.encode_injective (hb.2 i hi)
  obtain ⟨hr, hc⟩ := hsz i hi
  refine ⟨?_, hr, hc⟩
  refine Boxed.ext ((boxed_mat _).mono hr hc) (fun a b h => ?_) fun a ha b hb' => ?_
  · simp only [SymPlGH.Decision.Even.unitCol]
    split_ifs with h'
    · exact absurd ⟨h'.2.1, by omega⟩ h
    · rfl
  · have ha' : a < s.rows (lay.1.2.2.2.1.getD i 0) := by rw [hr]; exact ha
    have hb'' : b < s.cols (lay.1.2.2.2.1.getD i 0) := by rw [hc]; exact hb'
    have hb0 : b = 0 := by omega
    subst hb0
    simp only [Shape.mat, fbox, ha', hb'', and_self, ↓reduceIte]
    rw [(hL _ _ he a ha' 0 hb'').2]
    simp only [Shape.lnum, SymPlGH.Decision.Compile.Bal.unitCol,
      List.getD_eq_getElem _ _ (by simpa using ha : a < ((List.range s.kdim).map _).length),
      List.getElem_map, List.getElem_range, List.getD_cons_zero, SymPlGH.Decision.Even.unitCol]
    by_cases hai : a = i
    · subst hai; simp; exact hi
    · simp [hai]

/-- The target sort list of slot `j` is the target sort list of generator `j / 2`, adjoint when `j`
    is odd. -/
theorem tgtSA_eq (j : ℕ) : tgtSA j = (genOf (j / 2)).tgtA (decide (j % 2 = 1)) := by
  unfold tgtSA Gen.tgtA
  by_cases h : j % 2 = 1 <;> simp [h, srcB_eq, tgtB_eq]

/-- The primitive state of the identity of a sort is its cup. -/
theorem sigmaA_id {Col : Type} [DecidableEq Col] (P : PalData Col) (b : Bool) :
    sigmaA P (.id b) false = cupT P b := by
  funext y x
  rcases y with _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;>
    simp [sigmaA, Gen.srcA, Gen.src, Gen.tensA, Gen.tens, cupT, cwL]

section Period

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)

/-- When `z^(l/2) = 1`, every power of `z` only depends on the exponent modulo `l`. -/
theorem pow_mod_ordLAt {z : ℂ} (hz : z ^ ordLAt pf c = 1) (n : ℕ) : z ^ n = z ^ (n % ordLAt pf c) := by
  conv_lhs => rw [← Nat.mod_add_div n (ordLAt pf c), pow_add, pow_mul, hz, one_pow, mul_one]

/-- `pow_mod_ordLAt` at the period of the procedure. -/
theorem pow_mod_ordL {c : SheetCode} {z : ℂ} (hz : z ^ ordL c = 1) (n : ℕ) : z ^ n = z ^ (n % ordL c) :=
  pow_mod_ordLAt codePeriod (c := c) (z := z) (hz := hz) (n := n)

/-- The halved successor of `n` splits into the part from `n mod l` and `l/2` times `n / l`. -/
theorem half_mod_ordLAt (n : ℕ) : (n + 1) / 2 = (n % ordLAt pf c + 1) / 2 + ordLAt pf c / 2 * (n / ordLAt pf c) := by
  have h := Nat.mod_add_div n (ordLAt pf c)
  have h2 := ordL_eqAt pf c
  set l := ordLAt pf c
  set m := l / 2
  have : n + 1 = (n % l + 1) + 2 * (m * (n / l)) := by
    rw [h2] at h ⊢; nlinarith [h]
  rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

/-- A power of a number with `l / 2`-th power one has `l / 2`-th power one. -/
theorem pow_half_powAt {z : ℂ} (hz : z ^ (ordLAt pf c / 2) = 1) (a : ℕ) : (z ^ a) ^ (ordLAt pf c / 2) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]

include Lf hL hr hc he hcl hph in
/-- **The weights of the palette are periodic in the degree** with period `l`, at every exponent. -/
theorem valData_w_modAt (a : ℕ) {C : ℕ} (hC : C < nCls c) (n : ℕ) :
    NumC.val (envOf L) (wN c a n C) = NumC.val (envOf L) (wN c a (n % ordLAt pf c) C) := by
  simp only [wN, NumC.val_mul, NumC.val_npow]
  have hH := pow_half_powAt pf (hN_pow_halfAt pf Lf hL hr he hcl hph hC) a
  rw [(momN_val Lf hL hr hc he a n C).2, (momN_val Lf hL hr hc he a (n % ordLAt pf c) C).2, half_mod_ordLAt pf n,
    pow_add, pow_mul, hH, one_pow, mul_one]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have hxq : x < q := hr ▸ List.mem_range.mp (List.mem_filter.mp hx).1
  exact pow_mod_ordLAt pf
    (by rw [← pow_mul, mul_comm, pow_mul, alpha_pow_ordLAt pf Lf hL hr hc he hcl hph ⟨x, hxq⟩, one_pow]) n

include Lf hL hr hc he hcl hph in
/-- The weights of the digit product of the palettes at digit exponents are periodic in the degree. -/
theorem repData_w_modAt [NeZero (nCls c)] {d : ℕ} (e : Fin d → ℕ) (n : ℕ) :
    (repData fun t => valData c (envOf L) (e t)).w n = (repData fun t => valData c (envOf L) (e t)).w (n % ordLAt pf c) := by
  funext a
  simp only [repData, valData]
  exact Finset.prod_congr rfl fun t _ => valData_w_modAt pf Lf hL hr hc he hcl hph (e t) (a t).isLt n

end Period

/-- The parity of `n` equals the parity of `n` modulo the period `ordL c`. -/
theorem par_mod_ordLAt (c : SheetCode) (n : ℕ) : par n = par (n % ordLAt pf c) := by
  simp only [par]
  congr 1
  rw [ordL_eqAt pf c, Nat.mod_mul_right_mod]

/-- The primitive state of a weight depends on its degree modulo `l` through the weights. -/
theorem sigmaA_wt_modAt {Col : Type} [DecidableEq Col] (c : SheetCode) (P : PalData Col) (n : ℕ)
    (hw : P.w n = P.w (n % ordLAt pf c)) (adj : Bool) :
    sigmaA P (.wt n) adj = sigmaA P (.wt (n % ordLAt pf c)) adj := by
  funext y x
  simp only [sigmaA, Gen.srcA, Gen.tensA, Gen.src, Gen.tgt, ← par_mod_ordLAt pf c n]
  cases adj <;> rcases y with _ | ⟨e, _ | ⟨f, l⟩⟩ <;> simp [Gen.tens, hw]

/-- The number of a generator in the palette numbering (`genOf`), weights at their degree modulo `l`. -/
def genNum (l : ℕ) : Gen → ℕ
  | .mu r s => 2 * (if r then 1 else 0) + (if s then 1 else 0)
  | .eta => 4
  | .edge => 5
  | .id b => if b then 7 else 6
  | .wt n => 8 + n % l

/-- The palette slot of a generator or its adjoint. -/
def slotOf (l : ℕ) (g : Gen) (adj : Bool) : ℕ := 2 * genNum l g + (if adj then 1 else 0)

/-- The slot of a generator is below `2 (ordL c + 8)`. -/
theorem slotOf_ltAt (c : SheetCode) (g : Gen) (adj : Bool) : slotOf (ordLAt pf c) g adj < 2 * (ordLAt pf c + 8) := by
  have hl := ordL_half_posAt pf c
  have : genNum (ordLAt pf c) g < ordLAt pf c + 8 := by
    cases g with
    | mu r s => cases r <;> cases s <;> simp [genNum]
    | eta => simp [genNum]
    | edge => simp [genNum]
    | id b => cases b <;> simp [genNum]
    | wt n => simp only [genNum]; have := Nat.mod_lt n (show 0 < ordLAt pf c by omega); omega
  unfold slotOf; split_ifs <;> omega

/-- `slotOf_ltAt` at the period of the procedure. -/
theorem slotOf_lt (c : SheetCode) (g : Gen) (adj : Bool) : slotOf (ordL c) g adj < 2 * (ordL c + 8) :=
  slotOf_ltAt codePeriod (c := c) (g := g) (adj := adj)

/-- Half the slot of a generator is its number. -/
theorem slotOf_div (l : ℕ) (g : Gen) (adj : Bool) : slotOf l g adj / 2 = genNum l g := by
  unfold slotOf; split_ifs <;> omega

/-- The parity of the slot of a generator records whether it is the adjoint. -/
theorem slotOf_mod (l : ℕ) (g : Gen) (adj : Bool) : decide (slotOf l g adj % 2 = 1) = adj := by
  unfold slotOf; cases adj <;> simp

/-- The generator numbered by `genNum` is the generator itself, the weights at their degree modulo `l`. -/
theorem genOf_genNum (l : ℕ) (g : Gen) :
    genOf (genNum l g) = match g with | .wt n => .wt (n % l) | g => g := by
  cases g with
  | mu r s => cases r <;> cases s <;> simp [genOf, genNum]
  | eta => simp [genOf, genNum]
  | edge => simp [genOf, genNum]
  | id b => cases b <;> simp [genOf, genNum]
  | wt n =>
    have h1 : ¬ (8 + n % l < 4) := by omega
    have h2 : ¬ (8 + n % l = 4) := by omega
    have h3 : ¬ (8 + n % l = 5) := by omega
    have h4 : ¬ (8 + n % l = 6) := by omega
    have h5 : ¬ (8 + n % l = 7) := by omega
    simp only [genOf, genNum, h1, h2, h3, h4, h5, ↓reduceIte]
    congr 1; omega

end SymPlGH.Decision.Compile.Bal.OrdPal
