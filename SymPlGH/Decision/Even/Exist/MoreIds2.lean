module

public import SymPlGH.Decision.Even.Exist.MoreIds1

@[expose] public section

attribute [local simp] Function.swap

/-!
# The naturality and decoder identities from their laws

Theorem 42.1, tests 2–3, read in the converse direction. Every flat index below the size of a
word is the flat index of an assignment (`exists_valid_flatOf`), so the entrywise identities of word blocks follow
from the laws stated on assignments: the naturality identities of a state from `IsNaturalState`
(`natIds_of_laws`), the own-square identities of a decoder (`ownIds_of_laws`) and the opposite-square identities
(`oppIdsR_of_laws`, `oppIdsL_of_laws`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- **Every flat index below the size of a word is the flat index of a valid assignment.** -/
theorem exists_valid_flatOf (dim : ℕ → ℕ) : ∀ (W : Word) (r : ℕ), r < (dimsOf dim W).prod →
    ∃ y, Valid dim W y ∧ flatOf (dimsOf dim W) y = r
  | [], r, hr => ⟨[], List.Forall₂.nil, by simp [dimsOf] at hr; simp [flatOf]; omega⟩
  | x :: W, r, hr => by
    have hr' : r < dim x.1 * (dimsOf dim W).prod := by simpa [dimsOf] using hr
    have hp0 : 0 < (dimsOf dim W).prod := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hr'; omega
    obtain ⟨y, hy, hfy⟩ := exists_valid_flatOf dim W (r % (dimsOf dim W).prod) (Nat.mod_lt _ hp0)
    refine ⟨r / (dimsOf dim W).prod :: y, List.Forall₂.cons ?_ hy, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hp0]; exact hr'
    · show r / (dimsOf dim W).prod * (dimsOf dim W).prod + flatOf (dimsOf dim W) y = r
      rw [hfy]
      exact Nat.div_add_mod' r _

variable {q : ℕ} {u : ℕ → ℕ}

/-- If every letter slot of a word is `dim · q × q · dim`, so is every slot listed by `lettersOf`. -/
theorem lettersOf_sizes (dim : ℕ → ℕ) (slotOf : Letter → ℕ) {W : Word}
    (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) :
    ∀ x ∈ lettersOf dim slotOf W, rows x.2 = x.1 * q ∧ cols x.2 = q * x.1 := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  exact hl z hz

/-- The entries of a word block applied to a column, as a sum over assignments. -/
theorem wbF_col_entry (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (W : Word) {t : FM} {j i : ℕ} (hj : j < q) (hi : i < q)
    {y' : List ℕ} (hy' : Valid dim W y') :
    fmul (dimsOf dim W).prod (dimsOf dim W).prod 1 (wbF q mat (lettersOf dim slotOf W) j i) t
        (flatOf (dimsOf dim W) y') 0 =
      sumOver dim W (fun y => wordBlock q (hbOf (q := q) dim slotOf mat) W j i y' y * t (flatOf (dimsOf dim W) y) 0) := by
  have hfy := flatOf_lt (valid_forall₂ hy')
  rw [SymPlGH.Record.Direct.sumOver_congr dim (g := fun y => wbF q mat (lettersOf dim slotOf W) j i
      (flatOf (dimsOf dim W) y') (flatOf (dimsOf dim W) y) * t (flatOf (dimsOf dim W) y) 0) W (fun y hy => by
        rw [wb_entry dim slotOf W y' y hy' hy j i hj hi]),
    sumOver_eq_flat dim (fun z => wbF q mat (lettersOf dim slotOf W) j i (flatOf (dimsOf dim W) y') z * t z 0) W]
  simp [fmul, hfy]

/-- The entries of a row of a decoder times a word block, as a sum over assignments. -/
theorem row_wbF_entry (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (W : Word) (D : FM) {c j i : ℕ} (hc : c < q)
    (hj : j < q) (hi : i < q) {z : List ℕ} (hz : Valid dim W z) :
    fmul 1 (dimsOf dim W).prod (dimsOf dim W).prod (fmul 1 q (dimsOf dim W).prod (fadj q 1 (unitCol q c)) D)
        (wbF q mat (lettersOf dim slotOf W) j i) 0 (flatOf (dimsOf dim W) z) =
      sumOver dim W (fun z' => D c (flatOf (dimsOf dim W) z') *
        wordBlock q (hbOf (q := q) dim slotOf mat) W j i z' z) := by
  have hfz := flatOf_lt (valid_forall₂ hz)
  rw [SymPlGH.Record.Direct.sumOver_congr dim (g := fun z' => D c (flatOf (dimsOf dim W) z') *
      wbF q mat (lettersOf dim slotOf W) j i (flatOf (dimsOf dim W) z') (flatOf (dimsOf dim W) z)) W
      (fun z' hz' => by rw [wb_entry dim slotOf W z' z hz' hz j i hj hi]),
    sumOver_eq_flat dim (fun e => D c e * wbF q mat (lettersOf dim slotOf W) j i e (flatOf (dimsOf dim W) z)) W,
    fmul_row _ _ hfz]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [row_entry hc D e (Finset.mem_range.1 he)]

/-- The row `e_jᵀ D` of a decoder evaluates. -/
theorem ev_rowToks' {D : ℕ} {n : ℕ} {j : ℕ} (hj : j < q)
    (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k) (hD : rows D = q ∧ cols D = n) :
    Ev (fOps mat) rows cols (rowToks (u j) D) (1, n, fmul 1 q n (fadj q 1 (unitCol q j)) (mat D)) := by
  have e := Ev.mul (Ev.adj (ev_slot (o := fOps mat) (rows := rows) (cols := cols) (u j)))
    (ev_slot (o := fOps mat) (rows := rows) (cols := cols) D) (by simp only; rw [(hu j hj).1, hD.1])
  refine e.congr ?_
  simp [(hu j hj).1, (hu j hj).2.1, (hu j hj).2.2, hD.2, fOps]

/-- **The naturality identities of a state from its naturality.** -/
theorem natIds_of_laws (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (W : Word)
    (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) {t : ℕ}
    (ht : rows t = (dimsOf dim W).prod ∧ cols t = 1)
    (hn : IsNaturalState dim q (hbOf (q := q) dim slotOf mat) W (fun y => mat t (flatOf (dimsOf dim W) y) 0)) :
    ∀ e ∈ natIds (q := q) (u := u) (lettersOf dim slotOf W) t, PairAt mat rows cols e := by
  have hl' := lettersOf_sizes (rows := rows) (cols := cols) (q := q) dim slotOf hl
  have evt : Ev (fOps mat) rows cols (slotTok t) ((dimsOf dim W).prod, 1, mat t) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) t
    rwa [ht.1, ht.2] at this
  have key : ∀ j i, j < q → i < q → ∀ r < (dimsOf dim W).prod,
      fmul (dimsOf dim W).prod (dimsOf dim W).prod 1 (wbF q mat (lettersOf dim slotOf W) j i) (mat t) r 0 =
        if j = i then mat t r 0 else 0 := by
    intro j i hj hi r hr
    obtain ⟨y', hy', rfl⟩ := exists_valid_flatOf dim W r hr
    rw [wbF_col_entry dim slotOf W hj hi hy', hn i j hi hj y' hy']
  intro e he
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hj hi
  have ev := ev_wbT hq hu (lettersOf dim slotOf W) hl' j i hj hi
  rw [lettersOf_dims] at ev
  have evm := Ev.mul ev evt rfl
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl]
    refine pairAt_of_ev evm evt fun r hr c hc => ?_
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    show fmul _ _ _ _ _ r 0 = mat t r 0
    rw [key j j hj hj r hr, ite_eq_left rfl]
  · rw [ite_eq_right hji]
    refine pairAt_of_ev (Ev.add evm evm rfl rfl) evm fun r hr c hc => ?_
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    show fbox _ _ (fmul _ _ _ _ _ + fmul _ _ _ _ _) r 0 = fmul _ _ _ _ _ r 0
    simp only [fbox, hr, hc, and_self, ↓reduceIte, Pi.add_apply, key j i hj hi r hr, ite_eq_right hji, add_zero]

/-- **The own-square identities of a decoder from its own square.** -/
theorem ownIds_of_laws (hq : 0 < q) (hu : ∀ k < q, rows (u k) = q ∧ cols (u k) = 1 ∧ mat (u k) = unitCol q k)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (Z : Word)
    (hl : ∀ x ∈ Z, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) {D : ℕ}
    (hD : rows D = q ∧ cols D = (dimsOf dim Z).prod)
    (ho : ∀ i j, i < q → j < q → ∀ z, Valid dim Z z →
      sumOver dim Z (fun z' => mat D j (flatOf (dimsOf dim Z) z') *
        wordBlock q (hbOf (q := q) dim slotOf mat) Z j i z' z) =
      if i = j then mat D i (flatOf (dimsOf dim Z) z) else 0) :
    ∀ e ∈ ownIds (q := q) (u := u) (lettersOf dim slotOf Z) D, PairAt mat rows cols e := by
  have hl' := lettersOf_sizes (rows := rows) (cols := cols) (q := q) dim slotOf hl
  have key : ∀ j i, j < q → i < q → ∀ c < (dimsOf dim Z).prod,
      fmul 1 (dimsOf dim Z).prod (dimsOf dim Z).prod (fmul 1 q (dimsOf dim Z).prod (fadj q 1 (unitCol q j)) (mat D))
        (wbF q mat (lettersOf dim slotOf Z) j i) 0 c =
      if i = j then fmul 1 q (dimsOf dim Z).prod (fadj q 1 (unitCol q j)) (mat D) 0 c else 0 := by
    intro j i hj hi c hc
    obtain ⟨z, hz, rfl⟩ := exists_valid_flatOf dim Z c hc
    rw [row_wbF_entry dim slotOf Z (mat D) hj hj hi hz, ho i j hi hj z hz, row_entry hj (mat D) _ hc]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right hij, ite_eq_right hij]
  intro e he
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hj hi
  have ev := ev_wbT hq hu (lettersOf dim slotOf Z) hl' j i hj hi
  rw [lettersOf_dims] at ev
  have evr := ev_rowToks' hj hu hD
  have evm := Ev.mul evr ev rfl
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl]
    refine pairAt_of_ev evm evr fun r hr c hc => ?_
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    show fmul _ _ _ _ _ 0 c = _
    rw [key j j hj hj c hc, ite_eq_left rfl]
  · rw [ite_eq_right hji]
    refine pairAt_of_ev (Ev.add evm evm rfl rfl) evm fun r hr c hc => ?_
    obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
    show fbox _ _ (fmul _ _ _ _ _ + fmul _ _ _ _ _) 0 c = fmul _ _ _ _ _ 0 c
    simp only [fbox, hr, hc, and_self, ↓reduceIte, Pi.add_apply, key j i hj hi c hc, ite_eq_right (Ne.symm hji),
      add_zero]

/-- **A row identity of a decoder from the opposite-square equation** (the converse of `opp_of_id`). -/
theorem oppId_of_law (hq : 0 < q) (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (W : Word)
    (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) {D : ℕ}
    (hD : rows D = q ∧ cols D = (dimsOf dim W).prod) {κ : ℕ → List MTok} {K : ℕ → ℂ}
    (hκ : ∀ y < q, ∃ X : FM, Ev (fOps mat) rows cols (κ y) (1, 1, X) ∧ Boxed 1 1 X ∧ X 0 0 = K y)
    {c' a b : ℕ} (hc' : c' < q) (ha : a < q) (hb : b < q)
    (hlaw : ∀ w, Valid dim W w → ∑ y : Fin q, K y * mat D y (flatOf (dimsOf dim W) w) =
      sumOver dim W (fun w' => mat D c' (flatOf (dimsOf dim W) w') *
        wordBlock q (hbOf (q := q) dim slotOf mat) W a b w' w)) :
    PairAt mat rows cols (oppId q u κ D (lettersOf dim slotOf W) c' a b) := by
  have hl' := lettersOf_sizes (rows := rows) (cols := cols) (q := q) dim slotOf hl
  choose! X eX bX vX using hκ
  have eL := ev_sumToks (o := fOps mat) (rows := rows) (cols := cols) (fun _ _ _ _ => rfl)
    (r := 1) (c := (dimsOf dim W).prod)
    (T := fun y => bin (κ y) (rowToks (u y) D) 3)
    (F := fun y => K y • fmul 1 q (dimsOf dim W).prod (fadj q 1 (unitCol q y)) (mat D))
    (fun y => boxed_smul _ (boxed_fmul _ _ _ _ _)) (List.range q) (by simp; omega) (fun y hy => by
      have hy' := List.mem_range.1 hy
      refine (Ev.kron (eX y hy') (ev_rowToks' hy' hu hD)).congr ?_
      simp only [one_mul, fOps]
      rw [fkron_one (boxed_fmul _ _ _ _ _), vX y hy'])
  have ev := ev_wbT hq hu (lettersOf dim slotOf W) hl' a b ha hb
  rw [lettersOf_dims] at ev
  have eR := Ev.mul (ev_rowToks' hc' hu hD) ev rfl
  refine pairAt_of_ev eL eR fun r hr c hc => ?_
  obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
  obtain ⟨w, hw, rfl⟩ := exists_valid_flatOf dim W c hc
  show ((List.range q).map fun y => K y • fmul 1 q (dimsOf dim W).prod (fadj q 1 (unitCol q y)) (mat D)).sum 0
      (flatOf (dimsOf dim W) w) = fmul 1 _ _ _ _ 0 (flatOf (dimsOf dim W) w)
  rw [list_sum_apply, sum_range_fin, row_wbF_entry dim slotOf W (mat D) hc' ha hb hw, ← hlaw w hw]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [row_entry y.isLt (mat D) _ hc]

variable {H S D : ℕ} {v : ℕ → ℕ}

/-- **The opposite-square identities of a decoder of `A_R` from its opposite square.** -/
theorem oppIdsR_of_laws (hq : 0 < q) (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    (hS : rows S = q * q ∧ cols S = q * q)
    (hcross : ∀ f c y x, f < q → c < q → y < q → x < q →
      mat S (f * q + c) (y * q + x) = crossingEntry (hadOf q (mat H)) f c y x)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (W : Word)
    (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1)
    (hD : rows D = q ∧ cols D = (dimsOf dim W).prod)
    (hlaw : ∀ x f c, x < q → f < q → c < q → ∀ w, Valid dim W w →
      ∑ y : Fin q, star (crossingEntry (hadOf q (mat H)) x y c f) * mat D y (flatOf (dimsOf dim W) w) =
        sumOver dim W (fun w' => mat D c (flatOf (dimsOf dim W) w') *
          wordBlock q (hbOf (q := q) dim slotOf mat) W f x w' w)) :
    ∀ e ∈ oppIdsR q u v S D (lettersOf dim slotOf W), PairAt mat rows cols e := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hx hf hc
  refine oppId_of_law hq hu dim slotOf W hl hD (K := fun y => star (crossingEntry (hadOf q (mat H)) x y c f))
    (fun y hy => ?_) hc hf hx (hlaw x f c hx hf hc)
  have hr : c * q + f < q * q := by nlinarith
  have hcol : x * q + y < q * q := by nlinarith
  obtain ⟨Y, eY, bY, vY⟩ := ev_entX hv (ev_adjH (mat := mat) (rows := rows) (cols := cols) hS) hr hcol
  refine ⟨Y, eY, bY, ?_⟩
  rw [vY, ← hcross x y c f hx hy hc hf]
  simp [fadj, hr, hcol]

/-- **The opposite-square identities of a decoder of `A_L` from its opposite square.** -/
theorem oppIdsL_of_laws (hq : 0 < q) (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    (hS : rows S = q * q ∧ cols S = q * q)
    (hcross : ∀ f c y x, f < q → c < q → y < q → x < q →
      mat S (f * q + c) (y * q + x) = crossingEntry (hadOf q (mat H)) f c y x)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (Z : Word)
    (hl : ∀ x ∈ Z, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1)
    (hD : rows D = q ∧ cols D = (dimsOf dim Z).prod)
    (hlaw : ∀ y f c, y < q → f < q → c < q → ∀ z, Valid dim Z z →
      ∑ x : Fin q, crossingEntry (hadOf q (mat H)) f c y x * mat D x (flatOf (dimsOf dim Z) z) =
        sumOver dim Z (fun z' => mat D f (flatOf (dimsOf dim Z) z') *
          wordBlock q (hbOf (q := q) dim slotOf mat) Z c y z' z)) :
    ∀ e ∈ oppIdsL q u v S D (lettersOf dim slotOf Z), PairAt mat rows cols e := by
  intro e he
  obtain ⟨y, hy, he⟩ := List.mem_flatMap.1 he
  obtain ⟨f, hf, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hy hf hc
  refine oppId_of_law hq hu dim slotOf Z hl hD (K := fun x => crossingEntry (hadOf q (mat H)) f c y x)
    (fun x hx => ?_) hf hc hy (hlaw y f c hy hf hc)
  have hr : f * q + c < q * q := by nlinarith
  have hcol : y * q + x < q * q := by nlinarith
  obtain ⟨Y, eY, bY, vY⟩ := ev_entX hv (ev_slotH (mat := mat) (rows := rows) (cols := cols) hS) hr hcol
  exact ⟨Y, eY, bY, by rw [vY, hcross f c y x hf hc hy hx]⟩

end SymPlGH.Decision.Even.Exist
