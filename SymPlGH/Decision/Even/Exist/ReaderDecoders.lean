module

public import SymPlGH.Even.Direct.IslandOppositeCube
public import SymPlGH.Even.Direct.CompressedNaturality
public import SymPlGH.Even.Direct.VacuumDecoders
public import SymPlGH.Decision.Even.CertBank
public import SymPlGH.Decision.Even.CertUDec

@[expose] public section

attribute [local simp] Function.swap

/-!
# The squares of the reader decoders and of the decoders of the unit

Theorem 42.1 and Section 14.
Test 3 checks a decoder `k : Z → A_s` on its input word, `k_j h^Z_{ji} = [j = i] k_i` in coordinate rows, and the
opposite squares `s_1^*(1 ⊗ l) = (l ⊗ 1) p_L^W` for a decoder `l` of `A_R` and the exchanged one for `A_L`. The reader
decoders sit on the dual letter of their current (test 4: `h^N_{xx} ω_N = √d_Q (1_N ⊗ (d_{N^∨})_x) coev_N`), so the
reader law fixes the rows `(d_{N^∨})_x = c⁻¹ h^N_{xx} ω` (`readerRow`). By the mate law the block of the dual letter
is `h^{N^∨}_{ji}(a', a) = h^N_{ij}(a, a')`, so the squares are read on the blocks of `N`:

* `readerRow_own`: the own square holds by the magic laws (orthogonality of the blocks of one column, idempotence);
* `vacuum_oppR`, `vacuum_oppL`: the opposite strand passes the own diagonal block of a vacuum natural for it,
  `Σ_y conj s_1(x, y; c, f) h^R_{yy} ω = h^L_{xf} h^R_{cc} ω` and `Σ_x s_1(f, c; y, x) h^L_{xx} ω = h^R_{yc} h^L_{ff} ω`:
  the source-1 cube of the letter of the current moves the opposite block past the own block, the crossing is
  inverted by its unitarity (`oppositeSwap_right`, `oppositeSwap_left`), and the contractions of the crossing with
  its adjoint keep the diagonal (`crossingEntry_star_contract_in`, `crossingEntry_star_contract_out`);
* `DecoderSquares`, `decoderLaws_of_squares`: the three decoder clauses of `RoleLaws` from the squares of each
  decoder; `decoderSquares_unit` for the constant decoder of the unit (Section 14), `decoderSquares_reader` for the
  decoder of a reader, and `readerLaw_of_rows` for the diagonal reader test of `BankLaws` at these rows.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Record.Direct
open scoped BigOperators

section Crossing

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ}

/-- **The crossing contracted with its adjoint over the colour `x` of `A_L`** (Theorem 14.1): only
`y = v` survives, with the
conjugate crossing of the transposed colours. -/
theorem crossingEntry_star_contract_in (hH : H.IsHadamard) (hq : (q : ℂ) ≠ 0) (f c y v x : Fin q) :
    ∑ x₀ : Fin q, star (crossingEntry H f.val c.val y.val x₀.val) * crossingEntry H x.val c.val v.val x₀.val =
      if y = v then star (crossingEntry H x.val y.val c.val f.val) else 0 := by
  simp only [crossingEntry, natEntry_fin_fin, star_mul', star_star, star_inv₀, star_natCast]
  have pt : ∀ x₀ : Fin q, (q : ℂ)⁻¹ * star (H x₀ c) * H f c * H x₀ y * star (H f y) *
      ((q : ℂ)⁻¹ * H x₀ c * star (H x c) * star (H x₀ v) * H x v) =
      (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * (H f c * star (H f y) * star (H x c) * H x v) * (star (H x₀ v) * H x₀ y) *
        (star (H x₀ c) * H x₀ c) := fun x₀ => by ring
  simp only [pt, hadamard_entry_norm hH, mul_one]
  rw [← Finset.mul_sum, hadamard_cols hH]
  by_cases hyv : v = y
  · subst hyv
    simp only [ite_true]
    field_simp
  · simp [hyv, Ne.symm hyv]

/-- **The crossing contracted with its adjoint over the colour `y` of `A_R`** (Theorem 14.1): only `x = k` survives. -/
theorem crossingEntry_star_contract_out (hH : H.IsHadamard) (hq : (q : ℂ) ≠ 0) (k l y x f : Fin q) :
    ∑ l₀ : Fin q, star (crossingEntry H k.val l₀.val y.val f.val) * crossingEntry H x.val l₀.val l.val f.val =
      if k = x then crossingEntry H f.val l.val y.val k.val else 0 := by
  simp only [crossingEntry, natEntry_fin_fin, star_mul', star_star, star_inv₀, star_natCast]
  have pt : ∀ l₀ : Fin q, (q : ℂ)⁻¹ * star (H f l₀) * H k l₀ * H f y * star (H k y) *
      ((q : ℂ)⁻¹ * H f l₀ * star (H x l₀) * star (H f l) * H x l) =
      (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * (H f y * star (H k y) * star (H f l) * H x l) * (H k l₀ * star (H x l₀)) *
        (star (H f l₀) * H f l₀) := fun l₀ => by ring
  simp only [pt, hadamard_entry_norm hH, mul_one]
  rw [← Finset.mul_sum]
  have rows : ∑ l₀ : Fin q, H k l₀ * star (H x l₀) = if x = k then (q : ℂ) else 0 := by
    rw [← hadamard_rows hH x k]
    exact Finset.sum_congr rfl fun l₀ _ => mul_comm _ _
  rw [rows]
  by_cases hkx : k = x
  · subst hkx
    simp only [ite_true]
    field_simp
  · simp [hkx, Ne.symm hkx]

end Crossing

section Reader

variable {q : ℕ}

/-- **The row `x` of a reader decoder** (Theorem 42.1 test 4): `c⁻¹ h_{xx} ω`, on a letter of dimension `d`. -/
def readerRow (d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → ℂ) (ω : ℕ → ℂ) (c : ℂ) (x a : ℕ) : ℂ :=
  c⁻¹ * ∑ b : Fin d, h x x a b * ω b

/-- A block of one column times the diagonal block of that column (the magic laws). -/
theorem block_mul_diag {d : ℕ} {h : ℕ → ℕ → ℕ → ℕ → ℂ} (hm : MagicAt q d h) {i j : ℕ} (hi : i < q) (hj : j < q)
    {a b : ℕ} (ha : a < d) (hb : b < d) :
    ∑ a' : Fin d, h i j a a' * h j j a' b = if i = j then h j j a b else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    exact hm.idempotent i i hi hi a b ha hb
  · rw [ite_eq_right hij]
    exact hm.orthogonal i j j hi hj hj hij a b ha hb

/-- **The own square of a reader decoder** (Theorem 42.1 test 3 on the dual letter): with the mate law the block of
the dual letter is `h_{ij}(a, a')`, and `Σ_{a'} (c⁻¹ h_{jj} ω)(a') h_{ij}(a, a') = [i = j] (c⁻¹ h_{ii} ω)(a)`. -/
theorem readerRow_own {d : ℕ} {h : ℕ → ℕ → ℕ → ℕ → ℂ} (hm : MagicAt q d h) (ω : ℕ → ℂ) (c : ℂ) {i j : ℕ}
    (hi : i < q) (hj : j < q) {a : ℕ} (ha : a < d) :
    ∑ a' : Fin d, readerRow d h ω c j a' * h i j a a' = if i = j then readerRow d h ω c i a else 0 := by
  unfold readerRow
  have e : ∀ a' : Fin d, c⁻¹ * (∑ b : Fin d, h j j a' b * ω b) * h i j a a' =
      ∑ b : Fin d, c⁻¹ * (h i j a a' * h j j a' b * ω b) := fun a' => by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun a' _ => e a', Finset.sum_comm]
  have e2 : ∀ b : Fin d, ∑ a' : Fin d, c⁻¹ * (h i j a a' * h j j a' b * ω b) =
      c⁻¹ * ((if i = j then h j j a b else 0) * ω b) := fun b => by
    rw [← block_mul_diag hm hi hj ha b.isLt, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun b _ => e2 b]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, Finset.mul_sum]
  · simp [hij]

end Reader

section Vacuum

variable {dim : ℕ → ℕ} {q : ℕ} {hL hR : Blocks ℂ} {H : Matrix (Fin q) (Fin q) ℂ}

/-- A one-letter word has the cube of its letter. -/
theorem wordCube_single {M : Letter} {σa σb : ℕ → ℕ → ℕ → ℕ → ℂ} (h : LetterCube dim q hL hR M σa σb) :
    WordCube dim q hL hR [M] σa σb :=
  WordCube.cons h (wordCube_nil hL hR σb)

/-- The assignments of a one-letter word. -/
theorem valid_one_letter {M : Letter} {w : List ℕ} (hw : Valid dim [M] w) : ∃ w₀, w = [w₀] ∧ w₀ < dim M.1 := by
  rcases hw with _ | ⟨h₀, rest⟩
  cases rest
  exact ⟨_, rfl, h₀⟩

/-- **The opposite strand `A_L` passes the own diagonal block of a vacuum of `A_R`** (Lemmas 14.9 and 14.20,
Theorem 42.1, test 3): for a letter `M` with the source-1 cube and a state `ψ` on `[M]` natural for `A_L`,
`Σ_{a'} h^L_{xf}(w₀, a') (h^R_{cc} ψ)(a') = Σ_y conj s_1(x, y; c, f) (h^R_{yy} ψ)(w₀)`. -/
theorem vacuum_oppR (hH : H.IsHadamard) (hq : (q : ℂ) ≠ 0) {M : Letter}
    (cube : LetterCube dim q hL hR M (crossingEntry H) (crossingEntry H)) (ψ : List ℕ → ℂ)
    (nat : IsNaturalState dim q hL [M] ψ) {x f c : ℕ} (hx : x < q) (hf : f < q) (hc : c < q) {w₀ : ℕ}
    (hw : w₀ < dim M.1) :
    ∑ a' : Fin (dim M.1), hL M x f w₀ a' * ∑ b : Fin (dim M.1), hR M c c a' b * ψ [b.val] =
      ∑ y : Fin q, star (crossingEntry H x y c f) * ∑ b : Fin (dim M.1), hR M y y w₀ b * ψ [b.val] := by
  have key := oppositeSwap_right (crossingEntry H) (crossingEntry H) (wordCube_single cube)
    (fun f c f' c' => crossingEntry_unit_in hH hq f c f' c') ψ nat f x c c hf hx hc hc [w₀]
    (List.Forall₂.cons hw List.Forall₂.nil)
  simp only [sumOver, wordBlock_single, hx, hc, Fin.is_lt, ite_true] at key
  have contract : ∀ a b : Fin q, ∑ x₀ : Fin q, star (crossingEntry H f c b.val x₀.val) *
      crossingEntry H x c a.val x₀.val = if b = a then star (crossingEntry H x b.val c f) else 0 :=
    fun a b => crossingEntry_star_contract_in hH hq ⟨f, hf⟩ ⟨c, hc⟩ b a ⟨x, hx⟩
  simp only [contract, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  exact key

/-- **The opposite strand `A_R` passes the own diagonal block of a vacuum of `A_L`** (Lemmas 14.9 and 14.20,
Theorem 42.1, test 3, the exchanged square): for a letter `M` with the source-1 cube and a state `ψ` on `[M]` natural
for `A_R`, `Σ_{a'} h^R_{yc}(z₀, a') (h^L_{ff} ψ)(a') = Σ_x s_1(f, c; y, x) (h^L_{xx} ψ)(z₀)`. -/
theorem vacuum_oppL (hH : H.IsHadamard) (hq : (q : ℂ) ≠ 0) {M : Letter}
    (cube : LetterCube dim q hL hR M (crossingEntry H) (crossingEntry H)) (ψ : List ℕ → ℂ)
    (nat : IsNaturalState dim q hR [M] ψ) {y f c : ℕ} (hy : y < q) (hf : f < q) (hc : c < q) {z₀ : ℕ}
    (hz : z₀ < dim M.1) :
    ∑ a' : Fin (dim M.1), hR M y c z₀ a' * ∑ b : Fin (dim M.1), hL M f f a' b * ψ [b.val] =
      ∑ x : Fin q, crossingEntry H f c y x * ∑ b : Fin (dim M.1), hL M x x z₀ b * ψ [b.val] := by
  have key := oppositeSwap_left (crossingEntry H) (crossingEntry H) (wordCube_single cube)
    (fun v k v' k' => crossingEntry_unit_out hH hq v k v' k') ψ nat c y f f hc hy hf hf [z₀]
    (List.Forall₂.cons hz List.Forall₂.nil)
  simp only [sumOver, wordBlock_single, hy, hf, Fin.is_lt, ite_true] at key
  have contract : ∀ a b : Fin q, ∑ w : Fin q, star (crossingEntry H a.val w.val y f) *
      crossingEntry H b.val w.val c f = if a = b then crossingEntry H f c y a.val else 0 :=
    fun a b => crossingEntry_star_contract_out hH hq a ⟨c, hc⟩ ⟨y, hy⟩ b ⟨f, hf⟩
  simp only [contract, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at key
  exact key

end Vacuum

section Certificate

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles}

/-- The magic laws of one oriented letter from the magic laws of the listed letters. -/
theorem magicAt_of_magicBlocks {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks ℂ} (hm : MagicBlocks dim letters n h)
    {x : Letter} (hx : x.1 ∈ letters) : MagicAt n (dim x.1) (h x) :=
  ⟨hm.idempotent x hx, hm.selfAdjoint x hx, hm.orthogonal x hx, hm.rowOrthogonal x hx, hm.column x hx, hm.row x hx⟩

/-- The source cube of a letter depends on the crossings at the colours only. -/
theorem letterCube_sigma_congr {dim : ℕ → ℕ} {n : ℕ} {hL hR : Blocks ℂ} {a : Letter}
    {σa σb σa' σb' : ℕ → ℕ → ℕ → ℕ → ℂ} (h : LetterCube dim n hL hR a σa σb)
    (ea : ∀ f c y x, f < n → c < n → y < n → x < n → σa f c y x = σa' f c y x)
    (eb : ∀ f c y x, f < n → c < n → y < n → x < n → σb f c y x = σb' f c y x) :
    LetterCube dim n hL hR a σa' σb' := by
  intro y x k l i j hi hj
  have e := h y x k l i j hi hj
  have ea' : ∀ f c : Fin n, σa f.val c.val y.val x.val = σa' f.val c.val y.val x.val :=
    fun f c => ea _ _ _ _ f.isLt c.isLt y.isLt x.isLt
  have eb' : ∀ v k' : Fin n, σb k.val l.val v.val k'.val = σb' k.val l.val v.val k'.val :=
    fun v k' => eb _ _ _ _ k.isLt l.isLt v.isLt k'.isLt
  simp only [ea', eb'] at e
  exact e

/-- The flat index of a single entry is the entry. -/
theorem flatOf_dims_single (dim : ℕ → ℕ) (a : Letter) (x : ℕ) : flatOf (dimsOf dim [a]) [x] = x := by
  simp [flatOf, dimsOf]

/-- The flat index of the empty list is `0`. -/
theorem flatOf_nil_dims {dim : ℕ → ℕ} : flatOf (dimsOf dim []) [] = 0 := rfl

variable (s lay A R) in
/-- **The squares of one decoder of an even certificate** (Theorem 42.1 test 3): the own square on its input word,
and the opposite square of its shore (`s_1^*(1 ⊗ l) = (l ⊗ 1) p_L^W` for `A_R`, the exchanged one for `A_L`). -/
structure DecoderSquares (D : RoleDecoder) : Prop where
  own : ∀ i j, i < lay.P → j < lay.P → ∀ z, Valid R.dim D.2.2.1 z →
    sumOver R.dim D.2.2.1 (fun z' => (evenAug s lay).mat A D.2.2.2 j (flatOf (dimsOf R.dim D.2.2.1) z') *
      wordBlock lay.P (passR s lay A R D.2.1) D.2.2.1 j i z' z) =
    if i = j then (evenAug s lay).mat A D.2.2.2 i (flatOf (dimsOf R.dim D.2.2.1) z) else 0
  oppR : D.2.1 = true → ∀ x f c, x < lay.P → f < lay.P → c < lay.P → ∀ w, Valid R.dim D.2.2.1 w →
    ∑ y : Fin lay.P, star (crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) x y c f) *
        (evenAug s lay).mat A D.2.2.2 y (flatOf (dimsOf R.dim D.2.2.1) w) =
      sumOver R.dim D.2.2.1 (fun w' => (evenAug s lay).mat A D.2.2.2 c (flatOf (dimsOf R.dim D.2.2.1) w') *
        wordBlock lay.P (passR s lay A R false) D.2.2.1 f x w' w)
  oppL : D.2.1 = false → ∀ y f c, y < lay.P → f < lay.P → c < lay.P → ∀ z, Valid R.dim D.2.2.1 z →
    ∑ x : Fin lay.P, crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x *
        (evenAug s lay).mat A D.2.2.2 x (flatOf (dimsOf R.dim D.2.2.1) z) =
      sumOver R.dim D.2.2.1 (fun z' => (evenAug s lay).mat A D.2.2.2 f (flatOf (dimsOf R.dim D.2.2.1) z') *
        wordBlock lay.P (passR s lay A R true) D.2.2.1 c y z' z)

/-- **The decoder clauses of the laws of the table from the squares of every decoder**, in the form of the
hypotheses `hown`, `hoppR`, `hoppL` of `roleLaws_of_table`. -/
theorem decoderLaws_of_squares (h : ∀ D ∈ R.decoders, DecoderSquares s lay A R D) :
    (∀ D' ∈ R.decoders, ∀ i j, i < lay.P → j < lay.P → ∀ z, Valid R.dim D'.2.2.1 z →
      sumOver R.dim D'.2.2.1 (fun z' => (evenAug s lay).mat A D'.2.2.2 j (flatOf (dimsOf R.dim D'.2.2.1) z') *
        wordBlock lay.P (passR s lay A R D'.2.1) D'.2.2.1 j i z' z) =
      if i = j then (evenAug s lay).mat A D'.2.2.2 i (flatOf (dimsOf R.dim D'.2.2.1) z) else 0) ∧
    (∀ D' ∈ R.decoders, D'.2.1 = true → ∀ x f c, x < lay.P → f < lay.P → c < lay.P →
      ∀ w, Valid R.dim D'.2.2.1 w →
        ∑ y : Fin lay.P, star (crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) x y c f) *
            (evenAug s lay).mat A D'.2.2.2 y (flatOf (dimsOf R.dim D'.2.2.1) w) =
          sumOver R.dim D'.2.2.1 (fun w' => (evenAug s lay).mat A D'.2.2.2 c (flatOf (dimsOf R.dim D'.2.2.1) w') *
            wordBlock lay.P (passR s lay A R false) D'.2.2.1 f x w' w)) ∧
    (∀ D' ∈ R.decoders, D'.2.1 = false → ∀ y f c, y < lay.P → f < lay.P → c < lay.P →
      ∀ z, Valid R.dim D'.2.2.1 z →
        ∑ x : Fin lay.P, crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x *
            (evenAug s lay).mat A D'.2.2.2 x (flatOf (dimsOf R.dim D'.2.2.1) z) =
          sumOver R.dim D'.2.2.1 (fun z' => (evenAug s lay).mat A D'.2.2.2 f (flatOf (dimsOf R.dim D'.2.2.1) z') *
            wordBlock lay.P (passR s lay A R true) D'.2.2.1 c y z' z)) :=
  ⟨fun D hD => (h D hD).own, fun D hD => (h D hD).oppR, fun D hD => (h D hD).oppL⟩

/-- **The squares of the constant decoder of the unit** (Theorem 42.1, test 3: on each shore a decoder of the
unit, with empty input word and every entry of its single column equal to one; Lemma 14.20): on the empty word the own
square holds for every column, and the column of ones has the two opposite squares by the unit flips of the crossing,
`Σ_y conj s_1(x, y; c, f) = [f = x]` and `Σ_x s_1(f, c; y, x) = [c = y]`. -/
theorem decoderSquares_unit (hH : (hadOf lay.P ((evenAug s lay).mat A R.hslot)).IsHadamard) {D : RoleDecoder}
    (hw : D.2.2.1 = []) (hc : ∀ x < lay.P, (evenAug s lay).mat A D.2.2.2 x 0 = 1) : DecoderSquares s lay A R D := by
  have hnil : ∀ z, Valid R.dim D.2.2.1 z → z = [] := fun z hz => by
    rw [hw] at hz
    cases hz
    rfl
  have hq : ∀ x, x < lay.P → ((lay.P : ℕ) : ℂ) ≠ 0 := fun x hx => Nat.cast_ne_zero.2 (by omega)
  refine ⟨fun i j hi hj z hz => ?_, fun _ x f c hx hf hc' w hw' => ?_, fun _ y f c hy hf hc' z hz => ?_⟩
  · obtain rfl := hnil z hz
    rw [hw]
    simp only [sumOver, wordBlock, flatOf_nil_dims]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · obtain rfl := hnil w hw'
    rw [hw]
    simp only [sumOver, wordBlock]
    have e : ∀ y : Fin lay.P, star (crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) x y.val c f) *
        (evenAug s lay).mat A D.2.2.2 y.val (flatOf (dimsOf R.dim []) []) =
        star (crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) x y.val c f) := fun y => by
      rw [flatOf_nil_dims, hc y.val y.isLt, mul_one]
    rw [Finset.sum_congr rfl fun y _ => e y, crossingEntry_sum_output hH (hq x hx) x c f hx hc' hf,
      flatOf_nil_dims, hc c hc']
    simp
  · obtain rfl := hnil z hz
    rw [hw]
    simp only [sumOver, wordBlock]
    have e : ∀ x : Fin lay.P, crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x.val *
        (evenAug s lay).mat A D.2.2.2 x.val (flatOf (dimsOf R.dim []) []) =
        crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c y x.val := fun x => by
      rw [flatOf_nil_dims, hc x.val x.isLt, mul_one]
    rw [Finset.sum_congr rfl fun x _ => e x, crossingEntry_sum_input hH (hq y hy) f c y hf hc' hy,
      flatOf_nil_dims, hc f hf]
    simp

/-- **The squares of the decoder of a diagonal reader** (Theorem 42.1, tests 3–4, and Lemma 14.20): the decoder of the
reader of a current with oriented letter `M` sits on `[M^∨]` and has the rows `c⁻¹ h^M_{xx} ω` of the reader test.
With the magic laws and the mates of `M`, its source-1 cube and the vacuum `ω` natural for the opposite strand, it has
the own square and the opposite square of its shore. -/
theorem decoderSquares_reader (hH : (hadOf lay.P ((evenAug s lay).mat A R.hslot)).IsHadamard)
    {D : RoleDecoder} {M : Letter} (hw : D.2.2.1 = [(M.1, !M.2)])
    (hmagic : MagicAt lay.P (R.dim M.1) (passR s lay A R D.2.1 M))
    (hmate : ∀ sh j i a b, passR s lay A R sh (M.1, !M.2) j i a b = passR s lay A R sh M i j b a)
    (cube : LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) M
      (crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)))
      (crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot))))
    (ω : ℕ → ℂ) (nat : IsNaturalState R.dim lay.P (passR s lay A R (!D.2.1)) [M]
      (fun y => ω (flatOf (dimsOf R.dim [M]) y)))
    (c : ℂ) (row : ∀ x < lay.P, ∀ a < R.dim M.1,
      (evenAug s lay).mat A D.2.2.2 x a = readerRow (R.dim M.1) (passR s lay A R D.2.1 M) ω c x a) :
    DecoderSquares s lay A R D := by
  have hq : ∀ x, x < lay.P → ((lay.P : ℕ) : ℂ) ≠ 0 := fun x hx => Nat.cast_ne_zero.2 (by omega)
  have hone : ∀ {z : List ℕ}, Valid R.dim D.2.2.1 z → ∃ z₀, z = [z₀] ∧ z₀ < R.dim M.1 := fun hz => by
    rw [hw] at hz
    exact valid_one_letter (M := (M.1, !M.2)) hz
  have flat : ∀ z₀, flatOf (dimsOf R.dim D.2.2.1) [z₀] = z₀ := fun z₀ => by
    rw [hw]
    exact flatOf_dims_single _ _ _
  refine ⟨fun i j hi hj z hz => ?_, fun hs x f c' hx hf hc w hw' => ?_, fun hs y f c' hy hf hc z hz => ?_⟩
  · obtain ⟨z₀, rfl, hz₀⟩ := hone hz
    rw [flat, row i hi z₀ hz₀, ← readerRow_own hmagic ω c hi hj hz₀, hw]
    simp only [sumOver, flatOf_dims_single, wordBlock_single, hj, ite_true]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [row j hj t t.isLt, hmate]
  · obtain ⟨w₀, rfl, hw₀⟩ := hone hw'
    rw [hs] at row nat
    simp only [Bool.not_true] at nat
    have key := vacuum_oppR hH (hq x hx) cube _ nat hx hf hc hw₀
    simp only [flatOf_dims_single] at key
    rw [flat, hw]
    simp only [sumOver, flatOf_dims_single, wordBlock_single, hf, ite_true]
    calc _ = c⁻¹ * ∑ y : Fin lay.P, star (crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) x y c' f) *
          ∑ b : Fin (R.dim M.1), passR s lay A R true M y y w₀ b * ω b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [row y y.isLt w₀ hw₀]
          unfold readerRow
          ring
      _ = c⁻¹ * ∑ a' : Fin (R.dim M.1), passR s lay A R false M x f w₀ a' *
          ∑ b : Fin (R.dim M.1), passR s lay A R true M c' c' a' b * ω b := by rw [key]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [row c' hc t t.isLt, hmate]
          unfold readerRow
          ring
  · obtain ⟨z₀, rfl, hz₀⟩ := hone hz
    rw [hs] at row nat
    simp only [Bool.not_false] at nat
    have key := vacuum_oppL hH (hq y hy) cube _ nat hy hf hc hz₀
    simp only [flatOf_dims_single] at key
    rw [flat, hw]
    simp only [sumOver, flatOf_dims_single, wordBlock_single, hc, ite_true]
    calc _ = c⁻¹ * ∑ x : Fin lay.P, crossingEntry (hadOf lay.P ((evenAug s lay).mat A R.hslot)) f c' y x *
          ∑ b : Fin (R.dim M.1), passR s lay A R false M x x z₀ b * ω b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [row x x.isLt z₀ hz₀]
          unfold readerRow
          ring
      _ = c⁻¹ * ∑ a' : Fin (R.dim M.1), passR s lay A R true M y c' z₀ a' *
          ∑ b : Fin (R.dim M.1), passR s lay A R false M f f a' b * ω b := by rw [key]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [row f hf t t.isLt, hmate]
          unfold readerRow
          ring

/-- **The diagonal reader test at the rows of a reader decoder** (Theorem 42.1 test 4): if the decoder of the reader
of a current `m` has the rows `c⁻¹ h^M_{xx} ω` with `c` the nonzero constant of its shore, then
`Σ_b h^M_{xx}(a, b) ω(b) = c · d(x, a)`, the reader clause of `BankLaws`. -/
theorem readerLaw_of_rows {m : BankCur} {k cs : ℕ} (hc : (evenAug s lay).mat A cs 0 0 ≠ 0)
    (row : ∀ x < lay.P, ∀ a < R.dim m.2.1.1, (evenAug s lay).mat A k x a =
      readerRow (R.dim m.2.1.1) (passR s lay A R m.1 m.2.1) (fun b => (evenAug s lay).mat A m.2.2.1 b 0)
        ((evenAug s lay).mat A cs 0 0) x a) :
    ∀ x < lay.P, ∀ a < R.dim m.2.1.1,
      ∑ b ∈ Finset.range (R.dim m.2.1.1),
        wordBlock lay.P (passR s lay A R m.1) (curWord m) x x [a] [b] * (evenAug s lay).mat A m.2.2.1 b 0 =
      (evenAug s lay).mat A cs 0 0 * (evenAug s lay).mat A k x a := by
  intro x hx a ha
  rw [row x hx a ha]
  unfold readerRow
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, ← Fin.sum_univ_eq_sum_range]
  simp only [curWord, wordBlock_single, hx, ite_true]

end Certificate

end SymPlGH.Decision.Even.Exist
