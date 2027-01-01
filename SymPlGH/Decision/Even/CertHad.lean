module

public import SymPlGH.Decision.Even.CertMate

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Hadamard matrix, the crossing of the two shores and the opposite squares

Theorem 42.1, tests 1–3 (`|H_{xy}| = 1` and `U = H/√q` unitary; only the
cube of Section 14 with both crossings `s_1` is checked; for a decoder `l : W → A_R` the
opposite equation `s_1^*(1 ⊗ l) = (l ⊗ 1) p_L^W` is checked), with Section 14. The Hadamard matrix
of the table is a slot
`H` of the certificate; the identities `hadIds` make it Hadamard (`hadamard_of_ids`); the crossing at the
source one is a `q² × q²` slot whose entries are `q⁻¹ H_{xc} conj(H_{fc}) conj(H_{xy}) H_{fy}` (`crossIds`,
`cross_of_ids`). The opposite square of a decoder is a row identity with `1 × 1` coefficients (`oppIds`,
`opp_of_ids`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Finset SymPlGH.Record.Direct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- The entry `(a, b)` of a token expression `X` with the unit columns `u`. -/
def entX (u : ℕ → ℕ) (X : List MTok) (a b : ℕ) : List MTok :=
  bin (bin (slotTok (u a) ++ [(4, 0, 0)]) X 2) (slotTok (u b)) 2

/-- `q` copiesToks of a token expression, summed. -/
def copiesToks (q : ℕ) (X : List MTok) : List MTok := sumToks ((List.range q).map fun _ => X)

/-- The entry `(a, b)` of an `n × n` expression `X` with value `F`, read through unit columns,
    evaluates to a boxed `1 × 1` matrix holding `F a b`. -/
theorem ev_entX {u : ℕ → ℕ} {n : ℕ} {X : List MTok} {F : FM} (hu : ∀ a < n, rows (u a) = n ∧ cols (u a) = 1 ∧
    mat (u a) = unitCol n a) (hX : Ev (fOps mat) rows cols X (n, n, F)) {a b : ℕ} (ha : a < n) (hb : b < n) :
    ∃ Y : FM, Ev (fOps mat) rows cols (entX u X a b) (1, 1, Y) ∧ Boxed 1 1 Y ∧ Y 0 0 = F a b := by
  refine ⟨_, ev_entryToks ⟨(hu a ha).1, (hu a ha).2.1⟩ hX ⟨(hu b hb).1, (hu b hb).2.1⟩, boxed_fmul _ _ _ _ _, ?_⟩
  rw [(hu a ha).2.2, (hu b hb).2.2]
  exact entryToks_apply ha hb _

/-- For `q > 0`, the copies token expression of a boxed `F` evaluates to `q` copies of `F`. -/
theorem ev_copiesToks {q r c : ℕ} (hq : 0 < q) {X : List MTok} {F : FM} (hF : Boxed r c F)
    (hX : Ev (fOps mat) rows cols X (r, c, F)) : Ev (fOps mat) rows cols (copiesToks q X) (r, c, (q : ℂ) • F) := by
  have := ev_sumToks (o := fOps mat) (rows := rows) (cols := cols) (fun _ _ _ _ => rfl) (T := fun _ => X)
    (F := fun _ => F) (fun _ => hF) (List.range q) (by simp; omega) (fun _ _ => hX)
  refine this.congr ?_
  congr 2
  rw [List.map_const', List.sum_replicate, List.length_range, Nat.cast_smul_eq_nsmul]

/-- The slot token of an `n × n` slot `H` evaluates to its matrix. -/
theorem ev_slotH {H n : ℕ} (hH : rows H = n ∧ cols H = n) :
    Ev (fOps mat) rows cols (slotTok H) (n, n, mat H) := by
  have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) H
  rwa [hH.1, hH.2] at this

/-- The adjoint slot token of an `n × n` slot `H` evaluates to the adjoint of its matrix. -/
theorem ev_adjH {H n : ℕ} (hH : rows H = n ∧ cols H = n) :
    Ev (fOps mat) rows cols (slotTok H ++ [(4, 0, 0)]) (n, n, fadj n n (mat H)) := by
  have := Ev.adj (ev_slotH (mat := mat) (rows := rows) (cols := cols) hH)
  exact this

/-- The tokens of `H†`. -/
def adjT (H : ℕ) : List MTok := slotTok H ++ [(4, 0, 0)]

/-- **The Hadamard identities** of the slot `H`: unimodular entries, `H H† = q 1`, `H† H = q 1`. -/
def hadIds (q H : ℕ) (u : ℕ → ℕ) : List (List MTok × List MTok) :=
  ((List.range q).flatMap fun i => (List.range q).map fun j =>
    (bin (entX u (slotTok H) i j) (entX u (adjT H) j i) 2, [(1, 1, 0)])) ++
  [(bin (slotTok H) (adjT H) 2, copiesToks q [(1, q, 0)]), (bin (adjT H) (slotTok H) 2, copiesToks q [(1, q, 0)])]

/-- The Hadamard matrix read from a slot. -/
def hadOf (q : ℕ) (F : FM) : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => F i j

/-- The flat identity has entries `1` on the diagonal and `0` elsewhere. -/
theorem fid_entry {n i j : ℕ} (hi : i < n) : fid n i j = if i = j then 1 else 0 := by
  simp [fid, hi]

/-- **The Hadamard identities make the slot a Hadamard matrix.** -/
theorem hadamard_of_ids {q H : ℕ} {u : ℕ → ℕ} (hq : 0 < q)
    (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a) (hH : rows H = q ∧ cols H = q)
    (h : ∀ e ∈ hadIds q H u, PairAt mat rows cols e) : (hadOf q (mat H)).IsHadamard := by
  have eH := ev_slotH (mat := mat) (rows := rows) (cols := cols) hH
  have eA := ev_adjH (mat := mat) (rows := rows) (cols := cols) hH
  have eI := ev_copiesToks (mat := mat) (rows := rows) (cols := cols) hq (boxed_fid q) (ev_id q)
  have prodEq : ∀ (X Y : List MTok) (F G : FM), Ev (fOps mat) rows cols X (q, q, F) →
      Ev (fOps mat) rows cols Y (q, q, G) → (bin X Y 2, copiesToks q [(1, q, 0)]) ∈ hadIds q H u →
      ∀ i j : Fin q, ∑ k : Fin q, F i k * G k j = if i = j then (q : ℂ) else 0 := by
    intro X Y F G eX eY hm i j
    have := pairAt_eq (Ev.mul eX eY rfl) eI (h _ hm)
    have e := congrFun (congrFun this i) j
    simp only [fbox, i.isLt, j.isLt, and_self, ↓reduceIte, fOps, fmul, Pi.smul_apply, smul_eq_mul,
      fid_entry i.isLt] at e
    rw [← Fin.sum_univ_eq_sum_range (fun k => F i k * G k j)] at e
    rw [e]
    by_cases hij : (i : ℕ) = j
    · simp [Fin.ext hij]
    · simp [hij, Fin.ne_of_val_ne hij]
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · obtain ⟨Y1, e1, b1, v1⟩ := ev_entX hu eH i.isLt j.isLt
    obtain ⟨Y2, e2, b2, v2⟩ := ev_entX hu eA j.isLt i.isLt
    have hm : (bin (entX u (slotTok H) i j) (entX u (adjT H) j i) 2, [((1, 1, 0) : MTok)]) ∈ hadIds q H u :=
      List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 i.isLt,
        List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩⟩)
    have := pairAt_eq (Ev.mul e1 e2 rfl) (ev_id 1) (h _ hm)
    have e := congrFun (congrFun this 0) 0
    simp only [fbox, zero_lt_one, and_self, ↓reduceIte, fOps, fmul, Finset.range_one, Finset.sum_singleton,
      fid] at e
    rw [v1, v2] at e
    simp only [fadj, j.isLt, i.isLt, and_self, ↓reduceIte] at e
    have e' : mat H i j * star (mat H i j) = 1 := by simpa using e
    rw [Unitary.mem_iff]
    simp only [hadOf, Matrix.of_apply]
    exact ⟨by rw [mul_comm]; exact e', e'⟩
  · ext i j
    have := prodEq _ _ _ _ eH eA (List.mem_append_right _ List.mem_cons_self) i j
    simp only [hadOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.card_fin,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [fadj, k.isLt, j.isLt]
  · ext i j
    have := prodEq _ _ _ _ eA eH (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) i j
    simp only [hadOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.card_fin,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [fadj, k.isLt, i.isLt]

/-- **The crossing identities** of the slot `S` (Theorem 42.1 test 2, Theorem 14.1):
`q S(fq + c, yq + x) = H_{xc} conj(H_{fc}) conj(H_{xy}) H_{fy}`. -/
def crossIds (q H S : ℕ) (u v : ℕ → ℕ) : List (List MTok × List MTok) :=
  (List.range q).flatMap fun f => (List.range q).flatMap fun c => (List.range q).flatMap fun y =>
    (List.range q).map fun x =>
      (copiesToks q (entS v S (f * q + c) (y * q + x)),
       bin (bin (bin (entX u (slotTok H) x c) (entX u (adjT H) c f) 2) (entX u (adjT H) y x) 2)
         (entX u (slotTok H) f y) 2)

/-- The flat product of `1 × 1` matrices is the product of their entries. -/
theorem fmul11 (A B : FM) : fmul 1 1 1 A B 0 0 = A 0 0 * B 0 0 := by simp [fmul]

/-- **The crossing identities give the crossing of the two shores** (`crossingEntry` of the Hadamard
matrix). -/
theorem cross_of_ids {q H S : ℕ} {u v : ℕ → ℕ} (hq : 0 < q)
    (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    (hH : rows H = q ∧ cols H = q) (hS : rows S = q * q ∧ cols S = q * q)
    (h : ∀ e ∈ crossIds q H S u v, PairAt mat rows cols e) :
    ∀ f c y x, f < q → c < q → y < q → x < q →
      mat S (f * q + c) (y * q + x) = crossingEntry (hadOf q (mat H)) f c y x := by
  intro f c y x hf hc hy hx
  have eH := ev_slotH (mat := mat) (rows := rows) (cols := cols) hH
  have eA := ev_adjH (mat := mat) (rows := rows) (cols := cols) hH
  have hr : f * q + c < q * q := by nlinarith
  have hcol : y * q + x < q * q := by nlinarith
  obtain ⟨Y, eY', bY, hY⟩ := ev_entX hv (ev_slotH (mat := mat) (rows := rows) (cols := cols) hS) hr hcol
  have eY : Ev (fOps mat) rows cols (entS v S (f * q + c) (y * q + x)) (1, 1, Y) := eY'
  obtain ⟨A1, e1, -, v1⟩ := ev_entX hu eH hx hc
  obtain ⟨A2, e2, -, v2⟩ := ev_entX hu eA hc hf
  obtain ⟨A3, e3, -, v3⟩ := ev_entX hu eA hy hx
  obtain ⟨A4, e4, -, v4⟩ := ev_entX hu eH hf hy
  have hm : (copiesToks q (entS v S (f * q + c) (y * q + x)),
      bin (bin (bin (entX u (slotTok H) x c) (entX u (adjT H) c f) 2) (entX u (adjT H) y x) 2)
        (entX u (slotTok H) f y) 2) ∈ crossIds q H S u v :=
    List.mem_flatMap.2 ⟨f, List.mem_range.2 hf, List.mem_flatMap.2 ⟨c, List.mem_range.2 hc,
      List.mem_flatMap.2 ⟨y, List.mem_range.2 hy, List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩⟩⟩⟩
  have := pairAt_eq (ev_copiesToks hq bY eY) (Ev.mul (Ev.mul (Ev.mul e1 e2 rfl) e3 rfl) e4 rfl) (h _ hm)
  have e := congrFun (congrFun this 0) 0
  simp only [fbox, zero_lt_one, and_self, ↓reduceIte, fOps, Pi.smul_apply, smul_eq_mul, fmul11] at e
  rw [hY, v1, v2, v3, v4] at e
  simp only [fadj, hf, hc, hx, hy, and_self, ↓reduceIte] at e
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [crossingEntry, natEntry, hadOf, Matrix.of_apply, hx, hc, hf, hy, and_self, dite_true]
  field_simp
  linear_combination e

/-! ### Opposite squares -/

/-- **A row identity of a decoder** `D : W → A` (a `q × dim W` slot): `Σ_y κ_y e_yᵀ D = (e_{c'}ᵀ D) h^W_{ab}`, the
coefficients `κ_y` given by `1 × 1` token expressions `κ y`. -/
def oppId (q : ℕ) (u : ℕ → ℕ) (κ : ℕ → List MTok) (D : ℕ) (ls : List (ℕ × ℕ)) (c' a b : ℕ) :
    List MTok × List MTok :=
  (sumToks ((List.range q).map fun y => bin (κ y) (rowToks (u y) D) 3), bin (rowToks (u c') D) (wbT q u ls a b) 2)

/-- **A row identity gives the opposite square equation** at the flat assignments of the word. -/
theorem opp_of_id {q : ℕ} {u : ℕ → ℕ} (hq : 0 < q)
    (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (W : Word)
    (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1) {D : ℕ}
    (hD : rows D = q ∧ cols D = (dimsOf dim W).prod) {κ : ℕ → List MTok} {K : ℕ → ℂ}
    (hκ : ∀ y < q, ∃ X : FM, Ev (fOps mat) rows cols (κ y) (1, 1, X) ∧ Boxed 1 1 X ∧ X 0 0 = K y)
    {c' a b : ℕ} (hc' : c' < q) (ha : a < q) (hb : b < q)
    (h : PairAt mat rows cols (oppId q u κ D (lettersOf dim slotOf W) c' a b)) :
    ∀ w, Valid dim W w → ∑ y : Fin q, K y * mat D y (flatOf (dimsOf dim W) w) =
      sumOver dim W (fun w' => mat D c' (flatOf (dimsOf dim W) w') *
        wordBlock q (hbOf (q := q) dim slotOf mat) W a b w' w) := by
  intro w hw
  have hfw := flatOf_lt (valid_forall₂ hw)
  have hl' : ∀ x ∈ lettersOf dim slotOf W, rows x.2 = x.1 * q ∧ cols x.2 = q * x.1 := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact hl z hz
  have evRow : ∀ y < q, Ev (fOps mat) rows cols (rowToks (u y) D) (1, (dimsOf dim W).prod,
      fmul 1 q (dimsOf dim W).prod (fadj q 1 (unitCol q y)) (mat D)) := by
    intro y hy
    have e := Ev.mul (Ev.adj (ev_slot (o := fOps mat) (rows := rows) (cols := cols) (u y)))
      (ev_slot (o := fOps mat) (rows := rows) (cols := cols) D) (by simp only; rw [(hu y hy).1, hD.1])
    refine e.congr ?_
    simp [(hu y hy).1, (hu y hy).2.1, (hu y hy).2.2, hD.2, fOps]
  choose! X eX bX vX using hκ
  have eL := ev_sumToks (o := fOps mat) (rows := rows) (cols := cols) (fun _ _ _ _ => rfl)
    (r := 1) (c := (dimsOf dim W).prod)
    (T := fun y => bin (κ y) (rowToks (u y) D) 3)
    (F := fun y => K y • fmul 1 q (dimsOf dim W).prod (fadj q 1 (unitCol q y)) (mat D))
    (fun y => boxed_smul _ (boxed_fmul _ _ _ _ _)) (List.range q) (by simp; omega) (fun y hy => by
      have hy' := List.mem_range.1 hy
      refine (Ev.kron (eX y hy') (evRow y hy')).congr ?_
      simp only [one_mul, fOps]
      rw [fkron_one (boxed_fmul _ _ _ _ _), vX y hy'])
  have ev := ev_wbT hq hu (lettersOf dim slotOf W) hl' a b ha hb
  rw [lettersOf_dims] at ev
  have eR := Ev.mul (evRow c' hc') ev rfl
  have := pairAt_eq eL eR h
  have e := congrFun (congrFun this 0) (flatOf (dimsOf dim W) w)
  simp only [fbox, zero_lt_one, hfw, and_self, ↓reduceIte] at e
  rw [list_sum_apply, sum_range_fin] at e
  simp only [Pi.smul_apply, smul_eq_mul, fOps] at e
  rw [fmul_row _ _ hfw] at e
  have lhs : ∀ y : Fin q, fmul 1 q (dimsOf dim W).prod (fadj q 1 (unitCol q y)) (mat D) 0
      (flatOf (dimsOf dim W) w) = mat D y (flatOf (dimsOf dim W) w) := fun y => row_entry y.isLt _ _ hfw
  simp only [lhs] at e
  rw [e, SymPlGH.Record.Direct.sumOver_congr dim (g := fun w' => mat D c' (flatOf (dimsOf dim W) w') *
      wbF q mat (lettersOf dim slotOf W) a b (flatOf (dimsOf dim W) w') (flatOf (dimsOf dim W) w)) W
      (fun w' hw' => by rw [wb_entry dim slotOf W w' w hw' hw a b ha hb]),
    sumOver_eq_flat dim (fun z => mat D c' z * wbF q mat (lettersOf dim slotOf W) a b z
      (flatOf (dimsOf dim W) w)) W]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [row_entry hc' _ _ (Finset.mem_range.1 hz)]

/-- **The opposite-square identities of a decoder of `A_R`** (Theorem 42.1 test 3, Lemma 14.9,
`s_1^*(I_L ⊗ l) = (l ⊗ I_L) p^W_L`), with the crossing slot `S` and the passages of `A_L`. -/
def oppIdsR (q : ℕ) (u v : ℕ → ℕ) (S D : ℕ) (ls : List (ℕ × ℕ)) : List (List MTok × List MTok) :=
  (List.range q).flatMap fun x => (List.range q).flatMap fun f => (List.range q).map fun c =>
    oppId q u (fun y => entX v (adjT S) (c * q + f) (x * q + y)) D ls c f x

/-- **The opposite-square identities of a decoder of `A_L`** (the mirror, `s_1 (I_R ⊗ k) = (k ⊗ I_R) p^Z_R`),
with the passages of `A_R`. -/
def oppIdsL (q : ℕ) (u v : ℕ → ℕ) (S D : ℕ) (ls : List (ℕ × ℕ)) : List (List MTok × List MTok) :=
  (List.range q).flatMap fun y => (List.range q).flatMap fun f => (List.range q).map fun c =>
    oppId q u (fun x => entS v S (f * q + c) (y * q + x)) D ls f c y

variable {q H S D : ℕ} {u v : ℕ → ℕ}

/-- **The opposite square of a decoder of `A_R`** (the field `oppositeSquareR`, reading
`coupon (w ++ [y]) = D(y, w)`). -/
theorem oppR_of_ids (hq : 0 < q) (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    (hS : rows S = q * q ∧ cols S = q * q)
    (hcross : ∀ f c y x, f < q → c < q → y < q → x < q →
      mat S (f * q + c) (y * q + x) = crossingEntry (hadOf q (mat H)) f c y x)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (W : Word)
    (hl : ∀ x ∈ W, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1)
    (hD : rows D = q ∧ cols D = (dimsOf dim W).prod)
    (h : ∀ e ∈ oppIdsR q u v S D (lettersOf dim slotOf W), PairAt mat rows cols e) :
    ∀ x f c, x < q → f < q → c < q → ∀ w, Valid dim W w →
      ∑ y : Fin q, star (crossingEntry (hadOf q (mat H)) x y c f) * mat D y (flatOf (dimsOf dim W) w) =
        sumOver dim W (fun w' => mat D c (flatOf (dimsOf dim W) w') *
          wordBlock q (hbOf (q := q) dim slotOf mat) W f x w' w) := by
  intro x f c hx hf hc w hw
  have hm : oppId q u (fun y => entX v (adjT S) (c * q + f) (x * q + y)) D (lettersOf dim slotOf W) c f x ∈
      oppIdsR q u v S D (lettersOf dim slotOf W) :=
    List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, List.mem_flatMap.2 ⟨f, List.mem_range.2 hf,
      List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩⟩
  refine opp_of_id hq hu dim slotOf W hl hD (K := fun y => star (crossingEntry (hadOf q (mat H)) x y c f))
    (fun y hy => ?_) hc hf hx (h _ hm) w hw
  have hr : c * q + f < q * q := by nlinarith
  have hcol : x * q + y < q * q := by nlinarith
  obtain ⟨Y, eY, bY, vY⟩ := ev_entX hv (ev_adjH (mat := mat) (rows := rows) (cols := cols) hS) hr hcol
  refine ⟨Y, eY, bY, ?_⟩
  rw [vY, ← hcross x y c f hx hy hc hf]
  simp [fadj, hr, hcol]

/-- **The opposite square of a decoder of `A_L`** (the field `oppositeSquareL`, reading
`coupon (z ++ [x]) = D(x, z)`). -/
theorem oppL_of_ids (hq : 0 < q) (hu : ∀ a < q, rows (u a) = q ∧ cols (u a) = 1 ∧ mat (u a) = unitCol q a)
    (hv : ∀ a < q * q, rows (v a) = q * q ∧ cols (v a) = 1 ∧ mat (v a) = unitCol (q * q) a)
    (hS : rows S = q * q ∧ cols S = q * q)
    (hcross : ∀ f c y x, f < q → c < q → y < q → x < q →
      mat S (f * q + c) (y * q + x) = crossingEntry (hadOf q (mat H)) f c y x)
    (dim : ℕ → ℕ) (slotOf : Letter → ℕ) (Z : Word)
    (hl : ∀ x ∈ Z, rows (slotOf x) = dim x.1 * q ∧ cols (slotOf x) = q * dim x.1)
    (hD : rows D = q ∧ cols D = (dimsOf dim Z).prod)
    (h : ∀ e ∈ oppIdsL q u v S D (lettersOf dim slotOf Z), PairAt mat rows cols e) :
    ∀ y f c, y < q → f < q → c < q → ∀ z, Valid dim Z z →
      ∑ x : Fin q, crossingEntry (hadOf q (mat H)) f c y x * mat D x (flatOf (dimsOf dim Z) z) =
        sumOver dim Z (fun z' => mat D f (flatOf (dimsOf dim Z) z') *
          wordBlock q (hbOf (q := q) dim slotOf mat) Z c y z' z) := by
  intro y f c hy hf hc z hz
  have hm : oppId q u (fun x => entS v S (f * q + c) (y * q + x)) D (lettersOf dim slotOf Z) f c y ∈
      oppIdsL q u v S D (lettersOf dim slotOf Z) :=
    List.mem_flatMap.2 ⟨y, List.mem_range.2 hy, List.mem_flatMap.2 ⟨f, List.mem_range.2 hf,
      List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩⟩
  refine opp_of_id hq hu dim slotOf Z hl hD (K := fun x => crossingEntry (hadOf q (mat H)) f c y x)
    (fun x hx => ?_) hf hc hy (h _ hm) z hz
  have hr : f * q + c < q * q := by nlinarith
  have hcol : y * q + x < q * q := by nlinarith
  obtain ⟨Y, eY, bY, vY⟩ := ev_entX hv (ev_slotH (mat := mat) (rows := rows) (cols := cols) hS) hr hcol
  exact ⟨Y, eY, bY, by rw [vY, hcross f c y x hf hc hy hx]⟩

end SymPlGH.Decision.Even.Cert
