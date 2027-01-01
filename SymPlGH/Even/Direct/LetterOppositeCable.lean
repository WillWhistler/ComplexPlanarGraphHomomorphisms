module

public import SymPlGH.Even.Direct.TransportOppositeSquare
public import SymPlGH.Even.Direct.IslandOppositeCube
public import SymPlGH.Even.Direct.HostCube

/-!
# The cable identity of a letter for the opposite strand, from its source cube

See Section 14. The crossing
coefficients of a Hadamard matrix satisfy two contractions and a conjugation symmetry (`crossingEntry_contract_one`,
`crossingEntry_contract_two`, `crossingEntry_star_symm`). With the unitarity of the crossing at the exit, the cube
of a letter `Σ_(f,c) σa(f, c; y, x) h_(k f) g_(l c) = Σ_(v,k') σb(k, l; v, k') g_(v y) h_(k' x)` is inverted
(`cube_inverse`), and two inversions give the cable identity `OppositeCable` of the letter on the shore L
(`oppositeCable_of_cube_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {q : ℕ} {H : Matrix (Fin q) (Fin q) K}

/-- **First contraction of the crossing**: `Σ_(k,v') s(v', l; k, v) s(f, c; k, v') = [f = v][c = l]`. -/
theorem crossingEntry_contract_one (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (l v f c : Fin q) :
    ∑ k : Fin q, ∑ v' : Fin q, crossingEntry H v'.val l.val k.val v.val * crossingEntry H f.val c.val k.val v'.val =
      if f = v ∧ c = l then 1 else 0 := by
  simp only [crossingEntry, natEntry_fin_fin]
  have pt : ∀ k v' : Fin q, (q : K)⁻¹ * H v l * star (H v' l) * star (H v k) * H v' k *
      ((q : K)⁻¹ * H v' c * star (H f c) * star (H v' k) * H f k) =
      (q : K)⁻¹ * (q : K)⁻¹ * (H v l * star (H f c)) * (star (H v k) * H f k) * (star (H v' l) * H v' c) *
        (H v' k * star (H v' k)) := fun k v' => by ring
  simp only [pt, hadamard_entry_norm' hH, mul_one]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hadamard_rows hH, hadamard_cols hH]
  by_cases hv : v = f <;> by_cases hl : l = c
  · subst hv; subst hl
    simp only [and_self, ite_true]
    rw [hadamard_entry_norm' hH]
    field_simp
  · subst hv; simp [hl, Ne.symm hl]
  · subst hl; simp [hv, Ne.symm hv]
  · simp [hv, hl, Ne.symm hv, Ne.symm hl]

/-- **Second contraction of the crossing**: `Σ_(l,u') s(u, l; i, u') s(f, c; l, u') = [f = u][c = i]`. -/
theorem crossingEntry_contract_two (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (u i f c : Fin q) :
    ∑ l : Fin q, ∑ u' : Fin q, crossingEntry H u.val l.val i.val u'.val * crossingEntry H f.val c.val l.val u'.val =
      if f = u ∧ c = i then 1 else 0 := by
  simp only [crossingEntry, natEntry_fin_fin]
  have pt : ∀ l u' : Fin q, (q : K)⁻¹ * H u' l * star (H u l) * star (H u' i) * H u i *
      ((q : K)⁻¹ * H u' c * star (H f c) * star (H u' l) * H f l) =
      (q : K)⁻¹ * (q : K)⁻¹ * (H u i * star (H f c)) * (star (H u l) * H f l) * (star (H u' i) * H u' c) *
        (H u' l * star (H u' l)) := fun l u' => by ring
  simp only [pt, hadamard_entry_norm' hH, mul_one]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hadamard_rows hH, hadamard_cols hH]
  by_cases hu : u = f <;> by_cases hi : i = c
  · subst hu; subst hi
    simp only [and_self, ite_true]
    rw [hadamard_entry_norm' hH]
    field_simp
  · subst hu; simp [hi, Ne.symm hi]
  · subst hi; simp [hu, Ne.symm hu]
  · simp [hu, hi, Ne.symm hu, Ne.symm hi]

omit [StarRing K] in
/-- The crossing is unchanged when its two arguments of each shore are exchanged
(`crossingEntry_symm`), read with a conjugation: `conj s(f, c; y, x) = s(x, c; y, f)`. -/
theorem crossingEntry_star_symm [StarRing K] (f c y x : Fin q) :
    star (crossingEntry H f.val c.val y.val x.val) = crossingEntry H x.val c.val y.val f.val := by
  simp only [crossingEntry, natEntry_fin_fin, star_mul', star_star, star_inv₀, star_natCast]
  ring

section Cube

/-- Two pairs of finite sums can be exchanged. -/
theorem sum_comm_22_mod {M A B C D : Type} [AddCommMonoid M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

variable {dim : ℕ → ℕ} {hL hR : Blocks K}

/-- The blocks of a letter as matrices on its coordinates. -/
def letterBlockMatrix (dim : ℕ → ℕ) (h : Blocks K) (a : Letter) (k f : ℕ) : Matrix (Fin (dim a.1)) (Fin (dim a.1)) K :=
  Matrix.of fun i m => h a k f i.val m.val

omit [StarRing K] in
/-- The source cube of a letter as an identity of matrices. -/
theorem letterCube_matrix {σa σb : ℕ → ℕ → ℕ → ℕ → K} {a : Letter} (cube : LetterCube dim q hL hR a σa σb)
    (y x k l : Fin q) :
    ∑ f : Fin q, ∑ c : Fin q, σa f.val c.val y.val x.val •
        (letterBlockMatrix dim hL a k.val f.val * letterBlockMatrix dim hR a l.val c.val) =
      ∑ v : Fin q, ∑ k' : Fin q, σb k.val l.val v.val k'.val •
        (letterBlockMatrix dim hR a v.val y.val * letterBlockMatrix dim hL a k'.val x.val) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, letterBlockMatrix, Matrix.of_apply, smul_eq_mul]
  exact cube y x k l i.val j.val i.isLt j.isLt

/-- **The inverse cube** (the crossing at the exit unitary). -/
theorem letterCube_inverse {σa σb : ℕ → ℕ → ℕ → ℕ → K} {a : Letter} (cube : LetterCube dim q hL hR a σa σb)
    (unitB : ∀ v k v' k' : Fin q, ∑ z : Fin q, ∑ w : Fin q, star (σb z.val w.val v.val k.val) * σb z.val w.val v'.val k'.val =
      if v = v' ∧ k = k' then 1 else 0)
    (v y k' x : Fin q) :
    letterBlockMatrix dim hR a v.val y.val * letterBlockMatrix dim hL a k'.val x.val =
      ∑ k : Fin q, ∑ l : Fin q, star (σb k.val l.val v.val k'.val) • ∑ f : Fin q, ∑ c : Fin q, σa f.val c.val y.val x.val •
        (letterBlockMatrix dim hL a k.val f.val * letterBlockMatrix dim hR a l.val c.val) := by
  simp only [letterCube_matrix cube, Finset.smul_sum, smul_smul]
  calc
    _ = ∑ v₂ : Fin q, ∑ k₂ : Fin q, (if v = v₂ ∧ k' = k₂ then (1 : K) else 0) •
          (letterBlockMatrix dim hR a v₂.val y.val * letterBlockMatrix dim hL a k₂.val x.val) := by
      rw [Finset.sum_eq_single v, Finset.sum_eq_single k']
      · simp
      · intro k₂ _ hk; simp [Ne.symm hk]
      · simp
      · intro v₂ _ hv
        exact Finset.sum_eq_zero fun k₂ _ => by simp [Ne.symm hv]
      · simp
    _ = _ := by
      simp only [← unitB v k', Finset.sum_smul]
      rw [sum_comm_22_mod]

end Cube

section Brackets

variable {dim : ℕ → ℕ} {hL hR : Blocks K} {Ha Hb : Matrix (Fin q) (Fin q) K}

omit [StarRing K] in
/-- A Kronecker delta in two indices summed against matrices. -/
theorem sum_delta_two {M : Type} [AddCommMonoid M] [Module K M] (f₀ c₀ : Fin q) (X : Fin q → Fin q → M) :
    ∑ f : Fin q, ∑ c : Fin q, (if f = f₀ ∧ c = c₀ then (1 : K) else 0) • X f c = X f₀ c₀ := by
  rw [Finset.sum_eq_single f₀, Finset.sum_eq_single c₀]
  · simp
  · intro c _ hc; simp [hc]
  · simp
  · intro f _ hf
    exact Finset.sum_eq_zero fun c _ => by simp [hf]
  · simp

/-- **First bracket**: the opposite block moved past the first own block, contracted with the entrance
crossing. -/
theorem bracket_one {a : Letter} (hHa : Ha.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : LetterCube dim q hL hR a (crossingEntry Ha) (crossingEntry Hb))
    (unitB : ∀ v k v' k' : Fin q, ∑ z : Fin q, ∑ w : Fin q,
      star (crossingEntry Hb z.val w.val v.val k.val) * crossingEntry Hb z.val w.val v'.val k'.val =
        if v = v' ∧ k = k' then 1 else 0)
    (l v j b₃ : Fin q) :
    ∑ k : Fin q, ∑ v' : Fin q, crossingEntry Ha v'.val l.val k.val v.val •
        (letterBlockMatrix dim hR a j.val k.val * letterBlockMatrix dim hL a b₃.val v'.val) =
      ∑ k₀ : Fin q, ∑ l₀ : Fin q, star (crossingEntry Hb k₀.val l₀.val j.val b₃.val) •
        (letterBlockMatrix dim hL a k₀.val v.val * letterBlockMatrix dim hR a l₀.val l.val) := by
  simp only [letterCube_inverse cube unitB, Finset.smul_sum, smul_smul]
  rw [sum_comm_22_mod]
  refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun l₀ _ => ?_
  rw [sum_comm_22_mod]
  calc
    _ = ∑ f : Fin q, ∑ c : Fin q, (∑ k : Fin q, ∑ v' : Fin q,
          crossingEntry Ha v'.val l.val k.val v.val * crossingEntry Ha f.val c.val k.val v'.val) •
          (star (crossingEntry Hb k₀.val l₀.val j.val b₃.val) •
            (letterBlockMatrix dim hL a k₀.val f.val * letterBlockMatrix dim hR a l₀.val c.val)) := by
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [smul_smul]
      congr 1
      ring
    _ = _ := by
      simp only [crossingEntry_contract_one hHa hq]
      exact sum_delta_two v l _

/-- **Second bracket**: the opposite block moved past the second own block. -/
theorem bracket_two {a : Letter} (hHa : Ha.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : LetterCube dim q hL hR a (crossingEntry Ha) (crossingEntry Hb))
    (unitB : ∀ v k v' k' : Fin q, ∑ z : Fin q, ∑ w : Fin q,
      star (crossingEntry Hb z.val w.val v.val k.val) * crossingEntry Hb z.val w.val v'.val k'.val =
        if v = v' ∧ k = k' then 1 else 0)
    (u i l₀ a' : Fin q) :
    ∑ l : Fin q, ∑ u' : Fin q, crossingEntry Ha u.val l.val i.val u'.val •
        (letterBlockMatrix dim hR a l₀.val l.val * letterBlockMatrix dim hL a a'.val u'.val) =
      ∑ k₁ : Fin q, ∑ l₁ : Fin q, star (crossingEntry Hb k₁.val l₁.val l₀.val a'.val) •
        (letterBlockMatrix dim hL a k₁.val u.val * letterBlockMatrix dim hR a l₁.val i.val) := by
  simp only [letterCube_inverse cube unitB, Finset.smul_sum, smul_smul]
  rw [sum_comm_22_mod]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun l₁ _ => ?_
  rw [sum_comm_22_mod]
  calc
    _ = ∑ f : Fin q, ∑ c : Fin q, (∑ l : Fin q, ∑ u' : Fin q,
          crossingEntry Ha u.val l.val i.val u'.val * crossingEntry Ha f.val c.val l.val u'.val) •
          (star (crossingEntry Hb k₁.val l₁.val l₀.val a'.val) •
            (letterBlockMatrix dim hL a k₁.val f.val * letterBlockMatrix dim hR a l₁.val c.val)) := by
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [smul_smul]
      congr 1
      ring
    _ = _ := by
      simp only [crossingEntry_contract_two hHa hq]
      exact sum_delta_two u i _

end Brackets

section Main

variable {dim : ℕ → ℕ} {hL hR : Blocks K} {Ha Hb : Matrix (Fin q) (Fin q) K}

/-- In four nested finite sums, the outermost sum can be moved inside the next two. -/
theorem sum_move_two {M A B C D : Type} [AddCommMonoid M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- In four nested finite sums the outermost and the innermost sum can be exchanged. -/
theorem sum_rev_four {M A B C D : Type} [AddCommMonoid M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d := by
  calc
    _ = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ c, ∑ a, f a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **The cable identity of a letter as matrices** (Lemma 14.13, shore L). -/
theorem oppositeCable_matrix {a : Letter} (hHa : Ha.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : LetterCube dim q hL hR a (crossingEntry Ha) (crossingEntry Hb))
    (unitB : ∀ v k v' k' : Fin q, ∑ z : Fin q, ∑ w : Fin q,
      star (crossingEntry Hb z.val w.val v.val k.val) * crossingEntry Hb z.val w.val v'.val k'.val =
        if v = v' ∧ k = k' then 1 else 0)
    (i j u v a' b₃ : Fin q) :
    ∑ k : Fin q, ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q,
        (crossingEntry Ha u.val l.val i.val u'.val * crossingEntry Ha v'.val l.val k.val v.val) •
          (letterBlockMatrix dim hR a j.val k.val * letterBlockMatrix dim hL a b₃.val v'.val *
            letterBlockMatrix dim hL a a'.val u'.val) =
      ∑ k : Fin q, ∑ l : Fin q, ∑ x : Fin q, ∑ x' : Fin q,
        (crossingEntry Hb x.val l.val k.val a'.val * crossingEntry Hb b₃.val l.val j.val x'.val) •
          (letterBlockMatrix dim hL a x'.val v.val * letterBlockMatrix dim hL a x.val u.val *
            letterBlockMatrix dim hR a k.val i.val) := by
  set B := letterBlockMatrix dim hL a
  set G := letterBlockMatrix dim hR a
  calc
    _ = ∑ l : Fin q, ∑ u' : Fin q, crossingEntry Ha u.val l.val i.val u'.val •
          ((∑ k : Fin q, ∑ v' : Fin q, crossingEntry Ha v'.val l.val k.val v.val •
            (G j.val k.val * B b₃.val v'.val)) * B a'.val u'.val) := by
      rw [sum_move_two]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ => ?_
      simp only [Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
    _ = ∑ l : Fin q, ∑ u' : Fin q, crossingEntry Ha u.val l.val i.val u'.val •
          ((∑ k₀ : Fin q, ∑ l₀ : Fin q, star (crossingEntry Hb k₀.val l₀.val j.val b₃.val) •
            (B k₀.val v.val * G l₀.val l.val)) * B a'.val u'.val) := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [bracket_one hHa hq cube unitB l v j b₃]
    _ = ∑ k₀ : Fin q, ∑ l₀ : Fin q, star (crossingEntry Hb k₀.val l₀.val j.val b₃.val) •
          (B k₀.val v.val * ∑ l : Fin q, ∑ u' : Fin q, crossingEntry Ha u.val l.val i.val u'.val •
            (G l₀.val l.val * B a'.val u'.val)) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
        Matrix.mul_assoc]
      rw [sum_comm_22_mod]
      exact Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun l₀ _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun u' _ => by rw [mul_comm]
    _ = ∑ k₀ : Fin q, ∑ l₀ : Fin q, ∑ k₁ : Fin q, ∑ l₁ : Fin q,
          (star (crossingEntry Hb k₀.val l₀.val j.val b₃.val) * star (crossingEntry Hb k₁.val l₁.val l₀.val a'.val)) •
            (B k₀.val v.val * B k₁.val u.val * G l₁.val i.val) := by
      refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun l₀ _ => ?_
      rw [bracket_two hHa hq cube unitB u i l₀ a']
      simp only [Matrix.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, Matrix.mul_assoc]
      rfl
    _ = _ := by
      rw [sum_rev_four]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun x' _ => ?_
      rw [crossingEntry_star_symm, crossingEntry_star_symm, crossingEntry_symm Hb a'.val k.val l.val x.val]
      congr 1
      ring

/-- **The cable identity of a letter on the shore L from its source cube** (Section 14): own blocks `hL`, opposite
blocks `hR`, the crossings of the entrance and the exit of the cube as `Bf`, `Bl`. -/
theorem oppositeCable_of_cube_left {dim : ℕ → ℕ} {hL hR : Blocks K} {Ha Hb : Matrix (Fin q) (Fin q) K} {a : Letter}
    (hHa : Ha.IsHadamard) (hHb : Hb.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : LetterCube dim q hL hR a (crossingEntry Ha) (crossingEntry Hb)) :
    TransportLabel.OppositeCable (q := q) (d := dim a.1) (hL a) (hR a) (fun l y f x => crossingEntry Ha f l y x)
      (fun l y f x => crossingEntry Hb f l y x) := by
  intro i j u v a' b₃ b'' b hi hj hu hv ha' hb₃ hb'' hb
  have e := congrArg (fun A : Matrix (Fin (dim a.1)) (Fin (dim a.1)) K => A ⟨b'', hb''⟩ ⟨b, hb⟩)
    (oppositeCable_matrix (dim := dim) (hL := hL) (hR := hR) hHa hq cube (crossingEntry_unit_out hHb hq)
      ⟨i, hi⟩ ⟨j, hj⟩ ⟨u, hu⟩ ⟨v, hv⟩ ⟨a', ha'⟩ ⟨b₃, hb₃⟩)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, letterBlockMatrix, Matrix.of_apply,
    smul_eq_mul] at e
  simp only [Finset.mul_sum] at e ⊢
  convert e using 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]

end Main

section ShoreR

/-- The conjugate of an indicator is the indicator. -/
theorem star_ite_one_zero_K (p : Prop) [Decidable p] : star (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

/-- **Third contraction of the crossing**: `Σ_(k,v') s(k, V; v', l) s(k, v'; y, x) = [y = V][x = l]`. -/
theorem crossingEntry_contract_three (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (V l y x : Fin q) :
    ∑ k : Fin q, ∑ v' : Fin q, crossingEntry H k.val V.val v'.val l.val * crossingEntry H k.val v'.val y.val x.val =
      if y = V ∧ x = l then 1 else 0 := by
  simp only [crossingEntry, natEntry_fin_fin]
  have pt : ∀ k v' : Fin q, (q : K)⁻¹ * H l V * star (H k V) * star (H l v') * H k v' *
      ((q : K)⁻¹ * H x v' * star (H k v') * star (H x y) * H k y) =
      (q : K)⁻¹ * (q : K)⁻¹ * (H l V * star (H x y)) * (star (H k V) * H k y) * (star (H l v') * H x v') *
        (H k v' * star (H k v')) := fun k v' => by ring
  simp only [pt, hadamard_entry_norm' hH, mul_one]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hadamard_rows hH, hadamard_cols hH]
  by_cases hV : V = y <;> by_cases hl : l = x
  · subst hV; subst hl
    simp only [and_self, ite_true]
    rw [hadamard_entry_norm' hH]
    field_simp
  · subst hV; simp [hl, Ne.symm hl]
  · subst hl; simp [hV, Ne.symm hV]
  · simp [hV, hl, Ne.symm hV, Ne.symm hl]

/-- **Fourth contraction of the crossing**: `Σ_(l,u') s(i, u'; U, l) s(l, u'; y, x) = [y = U][x = i]`. -/
theorem crossingEntry_contract_four (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (i U y x : Fin q) :
    ∑ l : Fin q, ∑ u' : Fin q, crossingEntry H i.val u'.val U.val l.val * crossingEntry H l.val u'.val y.val x.val =
      if y = U ∧ x = i then 1 else 0 := by
  simp only [crossingEntry, natEntry_fin_fin]
  have pt : ∀ l u' : Fin q, (q : K)⁻¹ * H l u' * star (H i u') * star (H l U) * H i U *
      ((q : K)⁻¹ * H x u' * star (H l u') * star (H x y) * H l y) =
      (q : K)⁻¹ * (q : K)⁻¹ * (H i U * star (H x y)) * (star (H l U) * H l y) * (star (H i u') * H x u') *
        (H l u' * star (H l u')) := fun l u' => by ring
  simp only [pt, hadamard_entry_norm' hH, mul_one]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hadamard_rows hH, hadamard_cols hH]
  by_cases hU : U = y <;> by_cases hi : i = x
  · subst hU; subst hi
    simp only [and_self, ite_true]
    rw [hadamard_entry_norm' hH]
    field_simp
  · subst hU; simp [hi, Ne.symm hi]
  · subst hi; simp [hU, Ne.symm hU]
  · simp [hU, hi, Ne.symm hU, Ne.symm hi]

variable {dim : ℕ → ℕ} {hL hR : Blocks K} {Ha Hb : Matrix (Fin q) (Fin q) K}

/-- **The cube inverted with the entrance crossing** (the crossing at the entrance unitary). -/
theorem letterCube_inverse_in {σa σb : ℕ → ℕ → ℕ → ℕ → K} {a : Letter} (cube : LetterCube dim q hL hR a σa σb)
    (unitA : ∀ f c f' c' : Fin q, ∑ y : Fin q, ∑ x : Fin q, star (σa f.val c.val y.val x.val) * σa f'.val c'.val y.val x.val =
      if f = f' ∧ c = c' then 1 else 0)
    (k f l c : Fin q) :
    letterBlockMatrix dim hL a k.val f.val * letterBlockMatrix dim hR a l.val c.val =
      ∑ y : Fin q, ∑ x : Fin q, star (σa f.val c.val y.val x.val) • ∑ v : Fin q, ∑ k' : Fin q, σb k.val l.val v.val k'.val •
        (letterBlockMatrix dim hR a v.val y.val * letterBlockMatrix dim hL a k'.val x.val) := by
  simp only [← letterCube_matrix cube, Finset.smul_sum, smul_smul]
  calc
    _ = ∑ f₂ : Fin q, ∑ c₂ : Fin q, (if f = f₂ ∧ c = c₂ then (1 : K) else 0) •
          (letterBlockMatrix dim hL a k.val f₂.val * letterBlockMatrix dim hR a l.val c₂.val) := by
      rw [Finset.sum_eq_single f, Finset.sum_eq_single c]
      · simp
      · intro c₂ _ hc; simp [Ne.symm hc]
      · simp
      · intro f₂ _ hf
        exact Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm hf]
      · simp
    _ = _ := by
      simp only [← unitA f c, Finset.sum_smul]
      rw [sum_comm_22_mod]

/-- **First bracket on the shore R**. -/
theorem bracketR_one {a : Letter} (hHa : Ha.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : LetterCube dim q hL hR a (crossingEntry Ha) (crossingEntry Hb)) (l V j b₃ : Fin q) :
    ∑ k : Fin q, ∑ v' : Fin q, star (crossingEntry Ha k.val V.val v'.val l.val) •
        (letterBlockMatrix dim hL a j.val k.val * letterBlockMatrix dim hR a b₃.val v'.val) =
      ∑ v : Fin q, ∑ k' : Fin q, crossingEntry Hb j.val b₃.val v.val k'.val •
        (letterBlockMatrix dim hR a v.val V.val * letterBlockMatrix dim hL a k'.val l.val) := by
  simp only [letterCube_inverse_in cube (crossingEntry_unit_in hHa hq), Finset.smul_sum, smul_smul]
  rw [sum_comm_22_mod]
  calc
    _ = ∑ y : Fin q, ∑ x : Fin q, (star (∑ k : Fin q, ∑ v' : Fin q,
          crossingEntry Ha k.val V.val v'.val l.val * crossingEntry Ha k.val v'.val y.val x.val)) •
          ∑ v : Fin q, ∑ k' : Fin q, crossingEntry Hb j.val b₃.val v.val k'.val •
            (letterBlockMatrix dim hR a v.val y.val * letterBlockMatrix dim hL a k'.val x.val) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [star_sum, star_mul']
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun v' _ => ?_
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      ring
    _ = _ := by
      simp only [crossingEntry_contract_three hHa hq, star_ite_one_zero_K]
      exact sum_delta_two V l _

/-- **Second bracket on the shore R**. -/
theorem bracketR_two {a : Letter} (hHa : Ha.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : LetterCube dim q hL hR a (crossingEntry Ha) (crossingEntry Hb)) (U i k' a' : Fin q) :
    ∑ l : Fin q, ∑ u' : Fin q, star (crossingEntry Ha i.val u'.val U.val l.val) •
        (letterBlockMatrix dim hL a k'.val l.val * letterBlockMatrix dim hR a a'.val u'.val) =
      ∑ v₁ : Fin q, ∑ k₁ : Fin q, crossingEntry Hb k'.val a'.val v₁.val k₁.val •
        (letterBlockMatrix dim hR a v₁.val U.val * letterBlockMatrix dim hL a k₁.val i.val) := by
  simp only [letterCube_inverse_in cube (crossingEntry_unit_in hHa hq), Finset.smul_sum, smul_smul]
  rw [sum_comm_22_mod]
  calc
    _ = ∑ y : Fin q, ∑ x : Fin q, (star (∑ l : Fin q, ∑ u' : Fin q,
          crossingEntry Ha i.val u'.val U.val l.val * crossingEntry Ha l.val u'.val y.val x.val)) •
          ∑ v : Fin q, ∑ k₁ : Fin q, crossingEntry Hb k'.val a'.val v.val k₁.val •
            (letterBlockMatrix dim hR a v.val y.val * letterBlockMatrix dim hL a k₁.val x.val) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [star_sum, star_mul']
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k₁ _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      ring
    _ = _ := by
      simp only [crossingEntry_contract_four hHa hq, star_ite_one_zero_K]
      exact sum_delta_two U i _

/-- **The cable identity of a letter as matrices on the shore R** (Lemmas 14.13 and 14.20: the inverse crossing). -/
theorem oppositeCableR_matrix {a : Letter} (hHa : Ha.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : LetterCube dim q hL hR a (crossingEntry Ha) (crossingEntry Hb)) (i j U V a' b₃ : Fin q) :
    ∑ k : Fin q, ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q,
        (star (crossingEntry Ha i.val u'.val U.val l.val) * star (crossingEntry Ha k.val V.val v'.val l.val)) •
          (letterBlockMatrix dim hL a j.val k.val * letterBlockMatrix dim hR a b₃.val v'.val *
            letterBlockMatrix dim hR a a'.val u'.val) =
      ∑ k : Fin q, ∑ l : Fin q, ∑ x : Fin q, ∑ x' : Fin q,
        (star (crossingEntry Hb k.val a'.val x.val l.val) * star (crossingEntry Hb j.val x'.val b₃.val l.val)) •
          (letterBlockMatrix dim hR a x'.val V.val * letterBlockMatrix dim hR a x.val U.val *
            letterBlockMatrix dim hL a k.val i.val) := by
  set B := letterBlockMatrix dim hR a
  set G := letterBlockMatrix dim hL a
  calc
    _ = ∑ l : Fin q, ∑ u' : Fin q, star (crossingEntry Ha i.val u'.val U.val l.val) •
          ((∑ k : Fin q, ∑ v' : Fin q, star (crossingEntry Ha k.val V.val v'.val l.val) •
            (G j.val k.val * B b₃.val v'.val)) * B a'.val u'.val) := by
      rw [sum_move_two]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ => ?_
      simp only [Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
    _ = ∑ l : Fin q, ∑ u' : Fin q, star (crossingEntry Ha i.val u'.val U.val l.val) •
          ((∑ v : Fin q, ∑ k' : Fin q, crossingEntry Hb j.val b₃.val v.val k'.val •
            (B v.val V.val * G k'.val l.val)) * B a'.val u'.val) := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [bracketR_one hHa hq cube l V j b₃]
    _ = ∑ v : Fin q, ∑ k' : Fin q, crossingEntry Hb j.val b₃.val v.val k'.val •
          (B v.val V.val * ∑ l : Fin q, ∑ u' : Fin q, star (crossingEntry Ha i.val u'.val U.val l.val) •
            (G k'.val l.val * B a'.val u'.val)) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
        Matrix.mul_assoc]
      rw [sum_comm_22_mod]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun u' _ => by rw [mul_comm]
    _ = ∑ v : Fin q, ∑ k' : Fin q, ∑ v₁ : Fin q, ∑ k₁ : Fin q,
          (crossingEntry Hb j.val b₃.val v.val k'.val * crossingEntry Hb k'.val a'.val v₁.val k₁.val) •
            (B v.val V.val * B v₁.val U.val * G k₁.val i.val) := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
      rw [bracketR_two hHa hq cube U i k' a']
      simp only [Matrix.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, Matrix.mul_assoc]
      rfl
    _ = _ := by
      rw [sum_rev_four]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun x' _ => ?_
      rw [crossingEntry_star_symm, crossingEntry_star_symm, crossingEntry_symm Hb l.val x'.val b₃.val j.val]
      congr 1
      ring

/-- **The cable identity of a letter on the shore R from its source cube** (Lemmas 14.13 and 14.20): own blocks
`hR`, opposite blocks `hL`, the inverse crossings of the entrance and the exit as `Bf`, `Bl`. -/
theorem oppositeCable_of_cube_right {a : Letter} (hHa : Ha.IsHadamard) (hq : (q : K) ≠ 0)
    (cube : LetterCube dim q hL hR a (crossingEntry Ha) (crossingEntry Hb)) :
    TransportLabel.OppositeCable (q := q) (d := dim a.1) (hR a) (hL a)
      (fun l y f x => star (crossingEntry Ha y x f l)) (fun l y f x => star (crossingEntry Hb y x f l)) := by
  intro i j u v a' b₃ b'' b hi hj hu hv ha' hb₃ hb'' hb
  have e := congrArg (fun A : Matrix (Fin (dim a.1)) (Fin (dim a.1)) K => A ⟨b'', hb''⟩ ⟨b, hb⟩)
    (oppositeCableR_matrix (dim := dim) (hL := hL) (hR := hR) hHa hq cube
      ⟨i, hi⟩ ⟨j, hj⟩ ⟨u, hu⟩ ⟨v, hv⟩ ⟨a', ha'⟩ ⟨b₃, hb₃⟩)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, letterBlockMatrix, Matrix.of_apply,
    smul_eq_mul] at e
  simp only [Finset.mul_sum] at e ⊢
  convert e using 1
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]

end ShoreR

end SymPlGH.Record.Direct
