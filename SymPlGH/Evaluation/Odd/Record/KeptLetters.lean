module

public import SymPlGH.Evaluation.Odd.Record.DegreeLetters
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamilySum
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids

/-!
# The letters of charge `±1` and the literal carrier

See Section 15.

After the leg expansion every letter of the record datum is `V = l(s, −1)` or `V^v = l(s, 1)` on one of the two shores
(Section 15), so the new codes need passages only through the carriers of the charged letters of charge `±1`
(`Charged.IsKept`). These are the carriers of the grades `1` and `N − 1` (`Charged.IsKeptGrade`, numbered by
`Charged.KeptGrade`): the right letter `l(R, u)` is carried at the grade of `−u`, the left letter `l(L, u)` at the grade
of `u` (`Charged.keptGradeOf`, `Charged.keptSel`). The kept grades are exchanged by duality (`KeptGrade.dual`, the grade
of the dual letter: `keptGradeOf_dual`).

A letter of another charge enters no coupon of the expanded datum; over a family of codes it is carried by the literal
carrier (`FrobCodeFamily.Carrier.literalC`: every code passes it by the literal exchange), with algebraic entries and
its own mate. `Charged.keptSum` joins the carriers of two families at the kept grades (`Carrier.sum`, the mixed
half-braids being given there) and is the literal carrier at the other grades.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

open Matrix SymPlGH.CopyPartition

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The literal carrier** (Lemma 13.19): every code passes the letter by the literal exchange. -/
def Carrier.literalC (Y : Type) [Fintype Y] [DecidableEq Y] : F.Carrier Y where
  pass s := coordinateCodeExchange (D := (F.code s).H) (X := Y)
  laws s := FrobPassLaws.literal (F.code s) Y
  braid s t := probeHalfBraid_self_literal_literal (F.T s t)

variable {F}

/-- The passage of the literal carrier at a strand is the coordinate code exchange. -/
theorem Carrier.literalC_pass (Y : Type) [Fintype Y] [DecidableEq Y] (s : σ) :
    (Carrier.literalC F Y).pass s = coordinateCodeExchange (D := (F.code s).H) (X := Y) := rfl

/-- The literal carrier has algebraic passages. -/
theorem Carrier.literalC_algebraic (Y : Type) [Fintype Y] [DecidableEq Y] : (Carrier.literalC F Y).Algebraic :=
  fun s p r => by
    show IsAlgebraic ℚ (coordinateCodeExchange (D := (F.code s).H) (X := Y) p r)
    unfold coordinateCodeExchange
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

/-- **The literal carrier is its own mate.** -/
theorem Carrier.literalC_mateOf (Y : Type) [Fintype Y] [DecidableEq Y] :
    (Carrier.literalC F Y).MateOf (Carrier.literalC F Y) (Equiv.refl Y) := by
  intro s y₂ h' h y
  show coordinateCodeExchange (D := (F.code s).H) (X := Y) (y₂, h') (h, y) =
    starRingEnd ℂ (coordinateCodeExchange (D := (F.code s).H) (X := Y) (y₂, h) (h', y))
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    id, Prod.mk.injEq]
  by_cases e1 : h' = h <;> by_cases e2 : y₂ = y <;> simp [e1, e2, eq_comm]

/-- **Every matrix is a map of the literal carriers** (Lemma 13.19): the blocks of the literal exchange are scalars. -/
theorem Carrier.literalC_hom {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) : Carrier.Hom (Carrier.literalC F X) (Carrier.literalC F Y) M := fun s a b => by
  rw [Carrier.literalC_pass, Carrier.literalC_pass, coordinateCodeExchange_block, coordinateCodeExchange_block]
  split <;> simp

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes

namespace Charged

variable (N : ℕ) [NeZero N]

/-- **The grades of the carriers of the letters of charge `±1`**: `1` and `N − 1` (one grade when `N ≤ 2`). -/
def IsKeptGrade (m : ℕ) : Prop := m = 1 % N ∨ m = N - 1

instance (m : ℕ) : Decidable (IsKeptGrade N m) := by
  unfold IsKeptGrade
  infer_instance

/-- The kept grades. -/
abbrev KeptGrade : Type := {m : ℕ // IsKeptGrade N m}

/-- **The kept grade `1`** (`0` when `N = 1`): the carriers of `l(R, −1)` and of `l(L, 1)`. -/
def KeptGrade.one : KeptGrade N := ⟨1 % N, Or.inl rfl⟩

/-- **The kept grade `N − 1`**: the carriers of `l(R, 1)` and of `l(L, −1)`. -/
def KeptGrade.last : KeptGrade N := ⟨N - 1, Or.inr rfl⟩

/-- **A charged letter of charge `±1`**: the letter `V^v` or `V` of its shore (Lemma 15.17). -/
def IsKept (x : Fin (2 * N)) : Prop := (letterEquiv N x).2 = 1 ∨ (letterEquiv N x).2 = -1

instance (x : Fin (2 * N)) : Decidable (IsKept N x) := by
  unfold IsKept
  infer_instance

/-- **A degree letter whose charge is `±1`.** -/
abbrev IsKeptD (a : Fin (dLetters N)) : Prop := IsKept N (chargeOf N a)

/-- The value of `-1` in `ZMod N` is `N - 1`. -/
theorem negOne_val : ((-1 : ZMod N)).val = N - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 :=
    ⟨N - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))).symm⟩
  rw [ZMod.val_neg_one, Nat.add_sub_cancel]

/-- The grades of the charges `1` and `−1` are kept, read as the grade of `−u` and as the value of `u`. -/
theorem isKeptGrade_val {u : ZMod N} (h : u = 1 ∨ u = -1) : IsKeptGrade N u.val := by
  rcases h with rfl | rfl
  · exact Or.inl (ZMod.val_one_eq_one_mod N)
  · exact Or.inr (negOne_val N)

/-- The grade of a charge `±1` is a kept grade. -/
theorem isKeptGrade_grade {u : ZMod N} (h : u = 1 ∨ u = -1) : IsKeptGrade N (grade N u) :=
  isKeptGrade_val N (u := -u) (by rcases h with rfl | rfl <;> simp)

/-- **The kept grade of the carrier of a kept letter**: the grade of `−u` on the right shore, the value of `u` on the
left shore. -/
def keptGradeOf (x : Fin (2 * N)) (h : IsKept N x) : KeptGrade N :=
  if (letterEquiv N x).1 then ⟨grade N (letterEquiv N x).2, isKeptGrade_grade N h⟩
  else ⟨(letterEquiv N x).2.val, isKeptGrade_val N h⟩

/-- **The carrier of a kept letter** from carriers on the kept grades, for carriers of any kind: the right carrier at
the grade of `−u` for `l(R, u)`, the left carrier at the grade of `u` for `l(L, u)`. -/
def keptSel {α : Type} (V W : KeptGrade N → α) (x : Fin (2 * N)) (h : IsKept N x) : α :=
  if (letterEquiv N x).1 then V (keptGradeOf N x h) else W (keptGradeOf N x h)

/-- The carrier of a kept letter of the right shore is the right carrier at the grade of `−u`. -/
theorem keptSel_true {α : Type} (V W : KeptGrade N → α) (x : Fin (2 * N)) (h : IsKept N x)
    (hs : (letterEquiv N x).1 = true) :
    keptSel N V W x h = V ⟨grade N (letterEquiv N x).2, isKeptGrade_grade N h⟩ := by
  unfold keptSel keptGradeOf
  simp only [hs, ↓reduceIte]

/-- The carrier of a kept letter of the left shore is the left carrier at the grade of `u`. -/
theorem keptSel_false {α : Type} (V W : KeptGrade N → α) (x : Fin (2 * N)) (h : IsKept N x)
    (hs : (letterEquiv N x).1 = false) :
    keptSel N V W x h = W ⟨(letterEquiv N x).2.val, isKeptGrade_val N h⟩ := by
  unfold keptSel keptGradeOf
  simp only [hs, ↓reduceIte, Bool.false_eq_true]

/-- The selection from carriers of every grade at a kept letter is the selection from their kept grades. -/
theorem chargedSel_eq_keptSel {α : Type} (V W : ℕ → α) (x : Fin (2 * N)) (h : IsKept N x) :
    (if (letterEquiv N x).1 then V (grade N (letterEquiv N x).2) else W (letterEquiv N x).2.val) =
      keptSel N (fun m => V m.1) (fun m => W m.1) x h := by
  unfold keptSel keptGradeOf
  split <;> rfl

/-- **The dual kept grade**: `1 ↔ N − 1`, the grade of the dual letter. -/
def KeptGrade.dual (m : KeptGrade N) : KeptGrade N :=
  ⟨(N - m.1) % N, by
    have hN := Nat.pos_of_ne_zero (NeZero.ne N)
    rcases m with ⟨m, hm | hm⟩ <;> subst hm <;> unfold IsKeptGrade
    · rcases Nat.lt_or_ge 1 N with h | h
      · right
        have h1 : 1 % N = 1 := Nat.mod_eq_of_lt h
        rw [h1]
        exact Nat.mod_eq_of_lt (Nat.sub_lt hN Nat.one_pos)
      · left
        have h1 : N = 1 := by omega
        subst h1
        rfl
    · left
      rw [show N - (N - 1) = 1 by omega]⟩

/-- The dual of a kept grade `m` has value `(N - m) mod N`. -/
theorem KeptGrade.dual_val (m : KeptGrade N) : (KeptGrade.dual N m).1 = (N - m.1) % N := rfl

/-- The kept grades are below `N`. -/
theorem KeptGrade.lt (m : KeptGrade N) : m.1 < N := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  rcases m.2 with h | h <;> rw [h]
  · exact Nat.mod_lt _ hN
  · omega

/-- Above one, the grade `1` is kept. -/
theorem isKeptGrade_one (h : 1 < N) : IsKeptGrade N 1 := Or.inl (Nat.mod_eq_of_lt h).symm

/-- The grade `N − 1` is kept. -/
theorem isKeptGrade_sub_one : IsKeptGrade N (N - 1) := Or.inr rfl

/-- Above one, the dual of the kept grade `1` is the kept grade `N − 1`. -/
theorem KeptGrade.dual_one (h : 1 < N) :
    KeptGrade.dual N ⟨1, isKeptGrade_one N h⟩ = ⟨N - 1, isKeptGrade_sub_one N⟩ :=
  Subtype.ext (show (N - 1) % N = N - 1 from Nat.mod_eq_of_lt (by omega))

/-- A kept grade and its dual have sum `≡ 0`. -/
theorem KeptGrade.add_dual_mod (m : KeptGrade N) : (m.1 + (KeptGrade.dual N m).1) % N = 0 := by
  rw [KeptGrade.dual_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' (KeptGrade.lt N m).le,
    Nat.mod_self]

/-- Of two grades below `N` with sum `≡ 0`, the second is `(N − n) % N`. -/
theorem eq_sub_mod_of_add_mod {n m : ℕ} (hn : n < N) (hm : m < N) (h : (n + m) % N = 0) : m = (N - n) % N := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
  have hc2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := N) (by rw [← hc]; omega)
  interval_cases c
  · rw [Nat.mul_zero] at hc
    have h1 : n = 0 := by omega
    have h2 : m = 0 := by omega
    subst h1 h2
    rw [Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mul_one] at hc
    rw [show N - n = m by omega, Nat.mod_eq_of_lt hm]

/-- **A grade below `N` of sum `≡ 0` with a kept grade is its dual kept grade.** -/
theorem KeptGrade.eq_dual {n m : ℕ} (hm : m < N) (h : (n + m) % N = 0) (hn : IsKeptGrade N n) :
    m = (KeptGrade.dual N ⟨n, hn⟩).1 :=
  (eq_sub_mod_of_add_mod N (KeptGrade.lt N ⟨n, hn⟩) hm h).trans (KeptGrade.dual_val N ⟨n, hn⟩).symm

/-- A grade below `N` of sum `≡ 0` with a kept grade is kept. -/
theorem isKeptGrade_of_add_mod {n m : ℕ} (hn : n < N) (h : (n + m) % N = 0) (hm : IsKeptGrade N m) :
    IsKeptGrade N n := by
  rw [KeptGrade.eq_dual N hn (by rw [Nat.add_comm]; exact h) hm]
  exact (KeptGrade.dual N ⟨m, hm⟩).2

/-- The dual of a kept letter is kept. -/
theorem isKept_dual {x : Fin (2 * N)} (h : IsKept N x) : IsKept N (dual N x) := by
  unfold IsKept dual letter
  rw [Equiv.apply_symm_apply]
  rcases h with h | h <;> rw [h]
  · exact Or.inr rfl
  · exact Or.inl (neg_neg 1)

/-- Under the letter equivalence, the dual letter keeps the grade component and negates the charge. -/
theorem letterEquiv_dual (x : Fin (2 * N)) :
    letterEquiv N (dual N x) = ((letterEquiv N x).1, -(letterEquiv N x).2) := by
  unfold dual letter
  rw [Equiv.apply_symm_apply]

/-- **The kept grade of the dual letter is the dual kept grade.** -/
theorem keptGradeOf_dual (x : Fin (2 * N)) (h : IsKept N x) :
    keptGradeOf N (dual N x) (isKept_dual N h) = KeptGrade.dual N (keptGradeOf N x h) := by
  apply Subtype.ext
  rw [KeptGrade.dual_val]
  unfold keptGradeOf
  have e := letterEquiv_dual N x
  by_cases hs : (letterEquiv N x).1
  · have hs' : (letterEquiv N (dual N x)).1 = true := by rw [e]; exact hs
    simp only [hs, hs', ↓reduceIte]
    show (-(letterEquiv N (dual N x)).2).val = (N - (-(letterEquiv N x).2).val) % N
    have h2 := ZMod.neg_val' (-(letterEquiv N x).2)
    rw [neg_neg] at h2
    rw [e, neg_neg]
    exact h2
  · have hs' : (letterEquiv N (dual N x)).1 = false := by rw [e]; simpa using hs
    simp only [hs, hs', ↓reduceIte, Bool.false_eq_true]
    show (letterEquiv N (dual N x)).2.val = (N - (letterEquiv N x).2.val) % N
    rw [e]
    exact ZMod.neg_val' _

/-- The carrier of the dual of a kept letter is selected at the dual kept grade. -/
theorem keptSel_dual {α : Type} (V W : KeptGrade N → α) (x : Fin (2 * N)) (h : IsKept N x) :
    keptSel N V W (dual N x) (isKept_dual N h) =
      if (letterEquiv N x).1 then V (KeptGrade.dual N (keptGradeOf N x h))
      else W (KeptGrade.dual N (keptGradeOf N x h)) := by
  unfold keptSel
  rw [keptGradeOf_dual, letterEquiv_dual]

/-- The degree letters `l(s, 1)` and `l(s, −1)` are kept. -/
theorem isKeptD_one (s : Bool) : IsKeptD N (dletter N s Degree.one) := by
  unfold IsKeptD IsKept
  rw [chargeOf_dletter]
  unfold letter
  rw [Equiv.apply_symm_apply]
  exact Or.inl rfl

/-- The letter of degree `-1` is kept, for either side. -/
theorem isKeptD_negOne (s : Bool) : IsKeptD N (dletter N s Degree.negOne) := by
  unfold IsKeptD IsKept
  rw [chargeOf_dletter]
  unfold letter
  rw [Equiv.apply_symm_apply]
  exact Or.inr rfl

variable {N}

/-- The dual of a kept degree letter is kept. -/
theorem isKeptD_ddual {a : Fin (dLetters N)} (h : IsKeptD N a) : IsKeptD N (ddual N a) := by
  unfold IsKeptD
  rw [chargeOf_ddual]
  exact isKept_dual N h

end Charged

section KeptSum

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily σ}
  {G : FrobCodeFamily τ} (M : FrobMixedCrossing F G) (N : ℕ) [NeZero N] {Y : Type} [Fintype Y] [DecidableEq Y]
  (V : ℕ → F.Carrier Y) (V₂ : ℕ → G.Carrier Y)
  (bon : ∀ (m : Charged.KeptGrade N) s t, ProbeHalfBraid (M.mix s t) ((V m.1).pass s) ((V₂ m.1).pass t))
  (bno : ∀ (m : Charged.KeptGrade N) s t, ProbeHalfBraid (M.mix s t)ᴴ ((V₂ m.1).pass t) ((V m.1).pass s))

/-- **The carriers of both families at the kept grades** (Lemmas 13.19 and 15.17): the sum of the carriers of the two
families, with the mixed half-braids, at the grades `1` and `N − 1`; the literal carrier at the other grades, which
carry no letter of the expanded datum (Lemma 15.17). -/
def Charged.keptSum (m : ℕ) : (F.sum G M).Carrier Y :=
  if h : Charged.IsKeptGrade N m then FrobCodeFamily.Carrier.sum M (V m) (V₂ m) (bon ⟨m, h⟩) (bno ⟨m, h⟩)
  else FrobCodeFamily.Carrier.literalC _ Y

/-- At a kept grade the kept sum is the sum carrier of the two carriers at that grade. -/
theorem Charged.keptSum_kept (m : Charged.KeptGrade N) :
    Charged.keptSum M N V V₂ bon bno m.1 = FrobCodeFamily.Carrier.sum M (V m.1) (V₂ m.1) (bon m) (bno m) :=
  dite_eq_left m.2

/-- The passage of the kept sum at a strand of the first kind is the passage of the first carrier. -/
theorem Charged.keptSum_pass_inl (m : Charged.KeptGrade N) (s : σ) :
    (Charged.keptSum M N V V₂ bon bno m.1).pass (Sum.inl s) = (V m.1).pass s := by
  rw [Charged.keptSum_kept]
  rfl

/-- The passage of the kept sum at a strand of the second kind is the passage of the second carrier. -/
theorem Charged.keptSum_pass_inr (m : Charged.KeptGrade N) (t : τ) :
    (Charged.keptSum M N V V₂ bon bno m.1).pass (Sum.inr t) = (V₂ m.1).pass t := by
  rw [Charged.keptSum_kept]
  rfl

/-- **The joined carriers at grades below `N` of sum `≡ 0` are mates** (for Lemma 15.17) when the carriers of both
families at dual kept grades are: the literal carrier is its own mate. -/
theorem Charged.keptSum_mateOf
    (hV : ∀ m : Charged.KeptGrade N, (V (Charged.KeptGrade.dual N m).1).MateOf (V m.1) (Equiv.refl _))
    (hV₂ : ∀ m : Charged.KeptGrade N, (V₂ (Charged.KeptGrade.dual N m).1).MateOf (V₂ m.1) (Equiv.refl _))
    {n m : ℕ} (hn : n < N) (hm : m < N) (h : (n + m) % N = 0) :
    (Charged.keptSum M N V V₂ bon bno m).MateOf (Charged.keptSum M N V V₂ bon bno n) (Equiv.refl _) := by
  by_cases hk : Charged.IsKeptGrade N n
  · obtain rfl := Charged.KeptGrade.eq_dual N hm h hk
    rw [Charged.keptSum_kept M N V V₂ bon bno ⟨n, hk⟩,
      Charged.keptSum_kept M N V V₂ bon bno (Charged.KeptGrade.dual N ⟨n, hk⟩)]
    exact FrobCodeFamily.Carrier.sum_mateOf M (hV ⟨n, hk⟩) (hV₂ ⟨n, hk⟩)
  · have hk' : ¬ Charged.IsKeptGrade N m := fun hk' => hk (Charged.isKeptGrade_of_add_mod N hn h hk')
    unfold Charged.keptSum
    rw [dite_eq_right hk, dite_eq_right hk']
    exact FrobCodeFamily.Carrier.literalC_mateOf Y

/-- The joined carriers have algebraic passages when the carriers of both families have at the kept grades. -/
theorem Charged.keptSum_algebraic (hV : ∀ m : Charged.KeptGrade N, (V m.1).Algebraic)
    (hV₂ : ∀ m : Charged.KeptGrade N, (V₂ m.1).Algebraic) (m : ℕ) :
    (Charged.keptSum M N V V₂ bon bno m).Algebraic := by
  unfold Charged.keptSum
  split
  · next h => exact FrobCodeFamily.Carrier.sum_algebraic M _ _ _ _ (hV ⟨m, h⟩) (hV₂ ⟨m, h⟩)
  · exact FrobCodeFamily.Carrier.literalC_algebraic Y

end KeptSum

end SymPlGH.Evaluation.Odd.Record
