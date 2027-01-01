module

public import SymPlGH.Decision.Even.Open.Opposite
public import SymPlGH.Even.Direct.HostCube
public import SymPlGH.Even.Direct.Degree.DegreeTwo

/-!
# Opposite squares of replayed decoders

Section 14: if `l : W → A_R` is a decoder with the opposite square and an
H-packet word `X` crosses its stem, then `l' := p^X_R (l ⊗ I_X)` satisfies the opposite square
for the sequential `A_L` passage of `W X`; bent along `X` it is the opposite square of the replayed decoder
`l^X`; the mirror holds for a decoder of `A_L`; with Lemma 14.7 (decoder equations are also closed
under a stem visit).

A strip through a word `X` on the root leg of a decoder `T` of word `w` is read on the contour word
`X^∨ w X` (the curried replay; `StrandTree.strip`). If `X` has the source cube `s_1 → s_1` (the cube (Q) of
an H-packet word, `WordCube`), the replay keeps the opposite square:

* `oppSquareL_strip`: for a decoder of `A_L` with a strip of `A_L`. The cube is applied directly: the
  products `h^X_{f l} j^X_{c k}` summed against `s_1(l, k; ·, ·)` become `j^X_{v ·} h^X_{k' ·}`, then the
  column orthogonality and the row resolution of the passage of `A_R` through `X` remove the outer block.
* `oppSquareR_strip`: for a decoder of `A_R` with a strip of `A_R`. The cube is first inverted
  (`cube_inverted`), by the unitarity of `s_1` as a matrix on pairs of colours (`crossing_cols`,
  `crossing_rows`) and its symmetry `s_1(f, c; y, x) = s_1(x, y; c, f)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix MagicBlocks
open scoped BigOperators

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard)

/-- The crossing `s_1` of the Hadamard matrix `H` as a coefficient function. -/
abbrev sOne (H : Matrix (Fin n) (Fin n) ℂ) : ℕ → ℕ → ℕ → ℕ → ℂ := fun f c y x => crossingEntry H f c y x

include hH in
/-- The rows of the Hadamard matrix are orthogonal with squared norm `n`. -/
theorem had_row' (a b : Fin n) : ∑ c : Fin n, star (H a c) * H b c = if a = b then (n : ℂ) else 0 := by
  rw [show (∑ c : Fin n, star (H a c) * H b c) = ∑ c : Fin n, H b c * star (H a c) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, had_row hH b a]
  by_cases e : a = b
  · subst e; simp
  · simp [e, Ne.symm e]

include hH in
/-- **The crossing is unitary: its columns are orthonormal** (Theorem 14.1: `s_u` is an actual unitary). -/
theorem crossing_cols (y x y' x' : Fin n) :
    ∑ f : Fin n, ∑ c : Fin n, star (crossingEntry H f.val c.val y.val x.val) *
        crossingEntry H f.val c.val y'.val x'.val = if y = y' ∧ x = x' then 1 else 0 := by
  have hn := natCast_ne_zero_of_fin y
  have term : ∀ f c : Fin n, star (crossingEntry H f.val c.val y.val x.val) *
      crossingEntry H f.val c.val y'.val x'.val =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H x y * star (H x' y')) * (star (H x c) * H x' c) *
        (star (H f y) * H f y') := by
    intro f c
    rw [crossingEntry_fin, crossingEntry_fin]
    simp only [star_mul, star_star, star_inv₀, star_natCast]
    linear_combination ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H x y * star (H x' y') * (star (H x c) * H x' c) *
      (star (H f y) * H f y')) * had_unit hH f c
  rw [Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => term f c]
  have split : (∑ f : Fin n, ∑ c : Fin n, ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H x y * star (H x' y')) *
      (star (H x c) * H x' c) * (star (H f y) * H f y')) =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H x y * star (H x' y')) * (∑ c : Fin n, star (H x c) * H x' c) *
        (∑ f : Fin n, star (H f y) * H f y') := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [split, had_row' hH, had_col hH]
  by_cases e₁ : y = y'
  · by_cases e₂ : x = x'
    · subst e₁; subst e₂
      simp only [↓reduceIte, and_self]
      field_simp
      linear_combination had_unit hH x y
    · simp [e₁, e₂]
  · simp [e₁]

include hH in
/-- **The crossing is unitary: its rows are orthonormal.** -/
theorem crossing_rows (f c f' c' : Fin n) :
    ∑ y : Fin n, ∑ x : Fin n, star (crossingEntry H f.val c.val y.val x.val) *
        crossingEntry H f'.val c'.val y.val x.val = if f = f' ∧ c = c' then 1 else 0 := by
  have hn := natCast_ne_zero_of_fin f
  have term : ∀ y x : Fin n, star (crossingEntry H f.val c.val y.val x.val) *
      crossingEntry H f'.val c'.val y.val x.val =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H f c * star (H f' c')) * (star (H f y) * H f' y) *
        (star (H x c) * H x c') := by
    intro y x
    rw [crossingEntry_fin, crossingEntry_fin]
    simp only [star_mul, star_star, star_inv₀, star_natCast]
    linear_combination ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H f c * star (H f' c') * (star (H f y) * H f' y) *
      (star (H x c) * H x c')) * had_unit hH x y
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => term y x]
  have split : (∑ y : Fin n, ∑ x : Fin n, ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H f c * star (H f' c')) *
      (star (H f y) * H f' y) * (star (H x c) * H x c')) =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H f c * star (H f' c')) * (∑ y : Fin n, star (H f y) * H f' y) *
        (∑ x : Fin n, star (H x c) * H x c') := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [split, had_row' hH, had_col hH]
  by_cases e₁ : f = f'
  · by_cases e₂ : c = c'
    · subst e₁; subst e₂
      simp only [↓reduceIte, and_self]
      field_simp
      linear_combination had_unit hH f c
    · simp [e₁, e₂]
  · simp [e₁]

/-- **The value of a strip** through the word `W` with the blocks `h` on a map `T` of word length `m`: at
the colour `p` of the root leg and an assignment `o` of `W^∨ w W`,
`Σ_l h^W_{p l}((o₁)^rev, o₃) T(l, o₂)` (`StrandTree.val` of `StrandTree.strip`). -/
def stripVal (n : ℕ) (h : Blocks ℂ) (W : Word) (m : ℕ) (T : ℕ → List ℕ → ℂ) : ℕ → List ℕ → ℂ :=
  fun p o => ∑ l : Fin n, wordBlock n h W p l.val (o.take W.length).reverse (o.drop (W.length + m)) *
    T l.val ((o.drop W.length).take m)

/-- The strip value at a split index is the sum over the strand colour of the word block times the
    inner value. -/
theorem stripVal_split (n : ℕ) (h : Blocks ℂ) (W : Word) (m : ℕ) (T : ℕ → List ℕ → ℂ) (p : ℕ)
    (o₁ o₂ o₃ : List ℕ) (l₁ : o₁.length = W.length) (l₂ : o₂.length = m) :
    stripVal n h W m T p (o₁ ++ (o₂ ++ o₃)) = ∑ l : Fin n, wordBlock n h W p l.val o₁.reverse o₃ * T l.val o₂ := by
  unfold stripVal
  have e₁ : (o₁ ++ (o₂ ++ o₃)).take W.length = o₁ := by rw [← l₁]; exact List.take_left' rfl
  have e₂ : ((o₁ ++ (o₂ ++ o₃)).drop W.length).take m = o₂ := by
    rw [← l₁, List.drop_left' rfl, ← l₂]; exact List.take_left' rfl
  have e₃ : (o₁ ++ (o₂ ++ o₃)).drop (W.length + m) = o₃ := by
    rw [← List.drop_drop, ← l₁, List.drop_left' rfl, ← l₂]; exact List.drop_left' rfl
  rw [e₁, e₂, e₃]

/-- The sum over the assignments of `W^∨ w W` as three sums, the first over the reversed assignments of
`W`. -/
theorem sumOver_strip {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (W w : Word) (F : List ℕ → M) :
    sumOver dim (WordNode.dualWord W ++ (w ++ W)) F =
      sumOver dim W (fun α => sumOver dim w (fun o₂ => sumOver dim W (fun β => F (α.reverse ++ (o₂ ++ β))))) := by
  rw [sumOver_append_words, sumOver_dualWord]
  congr 1
  funext α
  exact sumOver_append_words dim w W _

/-- The passage of a whole word `W^∨ w W` split into its three parts, the dual part read by the mates. -/
theorem wordBlock_strip {h : Blocks ℂ} {letters : List ℕ}
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    {W : Word} (hW : OnWord letters W) (w : Word) (j i : Fin n) (o'₁ o'₂ o'₃ o₁ o₂ o₃ : List ℕ)
    (m₁ : o'₁.length = W.length) (m₂ : o'₂.length = w.length)
    (l₁ : o₁.length = W.length) (l₂ : o₂.length = w.length) :
    wordBlock n h (WordNode.dualWord W ++ (w ++ W)) j.val i.val (o'₁ ++ (o'₂ ++ o'₃)) (o₁ ++ (o₂ ++ o₃)) =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n, wordBlock n h W i.val k₁.val o₁.reverse o'₁.reverse *
        (wordBlock n h w k₂.val k₁.val o'₂ o₂ * wordBlock n h W j.val k₂.val o'₃ o₃) := by
  have lW : (WordNode.dualWord W).length = W.length := by simp [WordNode.dualWord]
  rw [wordBlock_append n h (w ++ W) j.val (o'₂ ++ o'₃) (o₂ ++ o₃) (WordNode.dualWord W) i.val o'₁ o₁ i.isLt
    (m₁.trans lW.symm) (l₁.trans lW.symm)]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [wordBlock_append n h W j.val o'₃ o₃ w k₁.val o'₂ o₂ k₁.isLt m₂ l₂, Finset.mul_sum]
  have dual := wordBlock_dualWord n h W (fun x hx => mate x (hW x hx)) k₁.val i.val o'₁.reverse o₁.reverse
    k₁.isLt i.isLt (by simp [m₁]) (by simp [l₁])
  rw [List.reverse_reverse, List.reverse_reverse] at dual
  rw [dual]

variable {dim : ℕ → ℕ} {letters : List ℕ}

/-- **The column orthogonality and the row resolution of the passage of a word remove an outer block**:
`Σ_{k₁} Σ_α h^W_{y k₁}(A, α) Σ_β h^W_{v k₁}(α, β) G(β) = [y = v] G(A)`. -/
theorem block_col_row {h : Blocks ℂ} (M : MagicBlocks dim letters n h) {W : Word} (hW : OnWord letters W)
    (y v : Fin n) (G : List ℕ → ℂ) (A : List ℕ) (vA : Valid dim W A) :
    ∑ k₁ : Fin n, sumOver dim W (fun α => wordBlock n h W y.val k₁.val A α *
      sumOver dim W (fun β => wordBlock n h W v.val k₁.val α β * G β)) = if y = v then G A else 0 := by
  have step : ∀ k₁ : Fin n, sumOver dim W (fun α => wordBlock n h W y.val k₁.val A α *
      sumOver dim W (fun β => wordBlock n h W v.val k₁.val α β * G β)) =
      sumOver dim W (fun β => (if y = v then wordBlock n h W y.val k₁.val A β else 0) * G β) := by
    intro k₁
    have inner : ∀ α, wordBlock n h W y.val k₁.val A α * sumOver dim W (fun β => wordBlock n h W v.val k₁.val α β * G β) =
        sumOver dim W (fun β => wordBlock n h W y.val k₁.val A α * wordBlock n h W v.val k₁.val α β * G β) := by
      intro α
      rw [← sumOver_mul_left]
      exact sumOver_congr dim W fun _ _ => by ring
    simp only [inner]
    rw [sumOver_comm]
    refine sumOver_congr dim W fun β vβ => ?_
    have col := M.wordBlock_orthogonal W hW k₁.val y.val v.val k₁.isLt A β vA vβ
    have ey : (y.val = v.val) ↔ (y = v) := ⟨Fin.ext, fun e => e ▸ rfl⟩
    rw [show (sumOver dim W fun α => wordBlock n h W y.val k₁.val A α * wordBlock n h W v.val k₁.val α β * G β) =
      (sumOver dim W fun α => block n h W y.val k₁.val A α * block n h W v.val k₁.val α β) * G β from
        (sumOver_mul_right' dim W (G β) _), col]
    by_cases e : y = v
    · simp [e]
    · have : ¬ y.val = v.val := fun h' => e (Fin.ext h')
      simp [e, this]
  simp only [step]
  by_cases e : y = v
  · simp only [e, ↓reduceIte]
    rw [← sumOver_fin_sum]
    have row : ∀ β, Valid dim W β → ∑ k₁ : Fin n, wordBlock n h W v.val k₁.val A β * G β =
        (if A = β then 1 else 0) * G β := by
      intro β vβ
      rw [← Finset.sum_mul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
      exact M.wordBlock_row W hW v.val v.isLt A β vA vβ
    rw [sumOver_congr dim W row]
    exact MagicBlocks.sumOver_delta dim W A vA G
  · simp only [e, ↓reduceIte, zero_mul, sumOver_zero', Finset.sum_const_zero]

/-- Moving a double sum of coefficients inside the sum over a word. -/
theorem sum_sum_sumOver (dim : ℕ → ℕ) (W : Word) (c : Fin n → Fin n → ℂ) (P : List ℕ → ℂ)
    (Q : Fin n → Fin n → List ℕ → ℂ) :
    ∑ a : Fin n, ∑ b : Fin n, c a b * sumOver dim W (fun α => P α * Q a b α) =
      sumOver dim W (fun α => P α * ∑ a : Fin n, ∑ b : Fin n, c a b * Q a b α) := by
  have e : ∀ α, P α * ∑ a : Fin n, ∑ b : Fin n, c a b * Q a b α =
      ∑ a : Fin n, ∑ b : Fin n, c a b * (P α * Q a b α) := by
    intro α
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e]
  rw [sumOver_fin_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sumOver_fin_sum]
  exact Finset.sum_congr rfl fun b _ => (sumOver_mul_left dim W (c a b) _).symm

include hH in
/-- **The replay of a decoder of `A_L` keeps its opposite square** (Section 14, the mirror for a decoder of
`A_L`): a strip of `A_L` through a word `W` with the source cube `s_1 → s_1`, on a decoder of word `w` with
the opposite square, gives a map with the opposite square on `W^∨ w W`. -/
theorem oppSquareL_strip {hL hR : Blocks ℂ} (MR : MagicBlocks dim letters n hR)
    (mateR : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, hR (x.1, !x.2) j i a b = hR x i j b a)
    {W w : Word} (hW : OnWord letters W) (cube : WordCube dim n hL hR W (sOne H) (sOne H))
    {T : ℕ → List ℕ → ℂ} (hT : OppSquareL n H dim hR w T) :
    OppSquareL n H dim hR (WordNode.dualWord W ++ (w ++ W)) (stripVal n hL W w.length T) := by
  intro y f c hy hf hc o ho
  obtain ⟨o₁, r, rfl, h₁, hr⟩ := valid_append_iff.mp ho
  obtain ⟨o₂, o₃, rfl, h₂, h₃⟩ := valid_append_iff.mp hr
  have lW : (WordNode.dualWord W).length = W.length := by simp [WordNode.dualWord]
  have l₁ : o₁.length = W.length := h₁.length.trans lW
  have l₂ : o₂.length = w.length := h₂.length
  have vA : Valid dim W o₁.reverse := valid_reverse_of_dual h₁
  -- the left side
  have lhs : (∑ x : Fin n, crossingEntry H f c y x.val * stripVal n hL W w.length T x.val (o₁ ++ (o₂ ++ o₃))) =
      ∑ l : Fin n, T l.val o₂ * ∑ x : Fin n, crossingEntry H f c y x.val *
        wordBlock n hL W x.val l.val o₁.reverse o₃ := by
    simp only [stripVal_split n hL W w.length T _ o₁ o₂ o₃ l₁ l₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring
  rw [lhs, sumOver_strip]
  -- the integrand of the right side
  have integrand : ∀ α, Valid dim W α → ∀ o'₂, Valid dim w o'₂ → ∀ β, Valid dim W β →
      stripVal n hL W w.length T f (α.reverse ++ (o'₂ ++ β)) *
        wordBlock n hR (WordNode.dualWord W ++ (w ++ W)) c y (α.reverse ++ (o'₂ ++ β)) (o₁ ++ (o₂ ++ o₃)) =
      ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, (T l.val o'₂ * wordBlock n hR w k₂.val k₁.val o'₂ o₂) *
        (wordBlock n hR W y k₁.val o₁.reverse α *
          (wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃)) := by
    intro α vα o'₂ v₂ β vβ
    have mα : α.reverse.length = W.length := by rw [List.length_reverse]; exact vα.length
    rw [stripVal_split n hL W w.length T f α.reverse o'₂ β mα v₂.length, List.reverse_reverse,
      wordBlock_strip mateR hW w ⟨c, hc⟩ ⟨y, hy⟩ α.reverse o'₂ β o₁ o₂ o₃ mα v₂.length l₁ l₂,
      List.reverse_reverse, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ => by ring
  rw [sumOver_congr dim W fun α vα => sumOver_congr dim w fun o'₂ v₂ =>
    sumOver_congr dim W fun β vβ => integrand α vα o'₂ v₂ β vβ]
  simp only [sumOver_fin_sum]
  -- each term factors; the own decoder part is the opposite square of `T`
  have factor : ∀ l k₁ k₂ : Fin n, (sumOver dim W fun α => sumOver dim w fun o'₂ => sumOver dim W fun β =>
      (T l.val o'₂ * wordBlock n hR w k₂.val k₁.val o'₂ o₂) *
        (wordBlock n hR W y k₁.val o₁.reverse α *
          (wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃))) =
      (∑ x : Fin n, crossingEntry H l.val k₂.val k₁.val x.val * T x.val o₂) *
        sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃)) := by
    intro l k₁ k₂
    rw [hT k₁.val l.val k₂.val k₁.isLt l.isLt k₂.isLt o₂ h₂, ← sumOver_mul_left]
    refine sumOver_congr dim W fun α _ => ?_
    rw [show (sumOver dim w fun o'₂ => sumOver dim W fun β => (T l.val o'₂ * wordBlock n hR w k₂.val k₁.val o'₂ o₂) *
        (wordBlock n hR W y k₁.val o₁.reverse α *
          (wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃))) =
        sumOver dim w (fun o'₂ => (T l.val o'₂ * wordBlock n hR w k₂.val k₁.val o'₂ o₂) *
          (wordBlock n hR W y k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃))) from
      sumOver_congr dim w fun o'₂ _ => by rw [← sumOver_mul_left, ← sumOver_mul_left]]
    rw [sumOver_mul_right']
  simp only [factor]
  -- the coefficient of `T(x)`: the cube, then the column orthogonality and the row resolution
  have key : ∀ x : Fin n, ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, crossingEntry H l.val k₂.val k₁.val x.val *
      sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
        sumOver dim W (fun β => wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃)) =
      ∑ k : Fin n, crossingEntry H f c y k.val * wordBlock n hL W k.val x.val o₁.reverse o₃ := by
    intro x
    rw [Finset.sum_comm]
    have step : ∀ k₁ : Fin n, ∑ l : Fin n, ∑ k₂ : Fin n, crossingEntry H l.val k₂.val k₁.val x.val *
        sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃)) =
        ∑ v : Fin n, ∑ k : Fin n, crossingEntry H f c v.val k.val *
          sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hR W v.val k₁.val α β * wordBlock n hL W k.val x.val β o₃)) := by
      intro k₁
      rw [sum_sum_sumOver, sum_sum_sumOver]
      refine sumOver_congr dim W fun α vα => ?_
      refine congrArg (HMul.hMul _) ?_
      have cb := cube k₁ x ⟨f, hf⟩ ⟨c, hc⟩ α o₃ vα h₃
      simp only [sOne, wmul] at cb
      exact cb
    simp only [step]
    have swap : (∑ k₁ : Fin n, ∑ v : Fin n, ∑ k : Fin n, crossingEntry H f c v.val k.val *
          sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hR W v.val k₁.val α β * wordBlock n hL W k.val x.val β o₃))) =
        ∑ v : Fin n, ∑ k : Fin n, crossingEntry H f c v.val k.val * ∑ k₁ : Fin n,
          sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hR W v.val k₁.val α β * wordBlock n hL W k.val x.val β o₃)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    rw [swap]
    have outer : ∀ v k : Fin n, ∑ k₁ : Fin n,
        sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hR W v.val k₁.val α β * wordBlock n hL W k.val x.val β o₃)) =
        if (⟨y, hy⟩ : Fin n) = v then wordBlock n hL W k.val x.val o₁.reverse o₃ else 0 :=
      fun v k => block_col_row MR hW ⟨y, hy⟩ v (fun β => wordBlock n hL W k.val x.val β o₃) o₁.reverse vA
    simp only [outer, mul_ite, mul_zero]
    rw [Finset.sum_eq_single ⟨y, hy⟩ (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
    simp
  -- collect the coefficient of every `T(x)`
  have expand : (∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      (∑ x : Fin n, crossingEntry H l.val k₂.val k₁.val x.val * T x.val o₂) *
        sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃))) =
      ∑ x : Fin n, T x.val o₂ * ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        crossingEntry H l.val k₂.val k₁.val x.val *
          sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃)) := by
    set S : Fin n → Fin n → Fin n → ℂ := fun l k₁ k₂ =>
      sumOver dim W (fun α => wordBlock n hR W y k₁.val o₁.reverse α *
        sumOver dim W (fun β => wordBlock n hL W f l.val α β * wordBlock n hR W c k₂.val β o₃)) with hS
    set a : Fin n → Fin n → Fin n → Fin n → ℂ := fun l k₁ k₂ x =>
      crossingEntry H l.val k₂.val k₁.val x.val with ha
    calc (∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, (∑ x : Fin n, a l k₁ k₂ x * T x.val o₂) * S l k₁ k₂)
        = ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ x : Fin n, T x.val o₂ * (a l k₁ k₂ x * S l k₁ k₂) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k₁ _ =>
            Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ l : Fin n, ∑ k₁ : Fin n, ∑ x : Fin n, ∑ k₂ : Fin n, T x.val o₂ * (a l k₁ k₂ x * S l k₁ k₂) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ x : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, T x.val o₂ * (a l k₁ k₂ x * S l k₁ k₂) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, T x.val o₂ * (a l k₁ k₂ x * S l k₁ k₂) :=
          Finset.sum_comm
      _ = ∑ x : Fin n, T x.val o₂ * ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, a l k₁ k₂ x * S l k₁ k₂ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finset.mul_sum]
  rw [expand]
  simp only [key]

/-- Moving a weighted pair of summations inside another pair. -/
theorem pair_swap (A : Fin n → Fin n → ℂ) (Y : Fin n → Fin n → Fin n → Fin n → ℂ) :
    ∑ a : Fin n, ∑ b : Fin n, A a b * ∑ c : Fin n, ∑ d : Fin n, Y c d a b =
      ∑ c : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, A a b * Y c d a b := by
  simp only [Finset.mul_sum]
  exact sum_swap_pairs (fun a b c d => A a b * Y c d a b)

/-- Extracting the coefficient of a pair of summations. -/
theorem pair_coeff (A : Fin n → Fin n → Fin n → Fin n → ℂ) (X : Fin n → Fin n → ℂ) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, A a b c d * X c d =
      ∑ c : Fin n, ∑ d : Fin n, (∑ a : Fin n, ∑ b : Fin n, A a b c d) * X c d := by
  rw [sum_swap_pairs]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]

include hH in
/-- **The source cube inverted** (the cube (Q) multiplied by `s_1^*` on both sides, Section 14): with the
unitarity and the symmetry of `s_1`, the products `j^W_{c l} h^W_{f k₂}` summed against
`conj s_1(k₂, l; m, k₁)` over their input colours are the products `h^W_{k' k₁} j^W_{v m}` summed against
`conj s_1(f, c; v, k')`. -/
theorem cube_inverted {hL hR : Blocks ℂ} {W : Word} (cube : WordCube dim n hL hR W (sOne H) (sOne H))
    (m k₁ c f : Fin n) (α B : List ℕ) (vα : Valid dim W α) (vB : Valid dim W B) :
    ∑ k₂ : Fin n, ∑ l : Fin n, star (crossingEntry H k₂.val l.val m.val k₁.val) *
        wmul dim W (wordBlock n hR W c.val l.val) (wordBlock n hL W f.val k₂.val) α B =
      ∑ v : Fin n, ∑ k' : Fin n, star (crossingEntry H f.val c.val v.val k'.val) *
        wmul dim W (wordBlock n hL W k'.val k₁.val) (wordBlock n hR W v.val m.val) α B := by
  set X : Fin n → Fin n → Fin n → Fin n → ℂ := fun z₀ f' w₀ c' =>
    wmul dim W (wordBlock n hL W z₀.val f'.val) (wordBlock n hR W w₀.val c'.val) α B with hX
  -- the products `j h` from the cube and the unitarity of the columns of `s_1`
  have D : ∀ v₀ k₀ y₀ x₀ : Fin n,
      wmul dim W (wordBlock n hR W v₀.val y₀.val) (wordBlock n hL W k₀.val x₀.val) α B =
        ∑ z₀ : Fin n, ∑ w₀ : Fin n, star (crossingEntry H z₀.val w₀.val v₀.val k₀.val) *
          ∑ f' : Fin n, ∑ c' : Fin n, crossingEntry H f'.val c'.val y₀.val x₀.val * X z₀ f' w₀ c' := by
    intro v₀ k₀ y₀ x₀
    have cb : ∀ z₀ w₀ : Fin n, (∑ f' : Fin n, ∑ c' : Fin n, crossingEntry H f'.val c'.val y₀.val x₀.val *
        X z₀ f' w₀ c') = ∑ v : Fin n, ∑ k : Fin n, crossingEntry H z₀.val w₀.val v.val k.val *
          wmul dim W (wordBlock n hR W v.val y₀.val) (wordBlock n hL W k.val x₀.val) α B :=
      fun z₀ w₀ => cube y₀ x₀ z₀ w₀ α B vα vB
    simp only [cb]
    rw [pair_swap (fun z₀ w₀ => star (crossingEntry H z₀.val w₀.val v₀.val k₀.val))
      (fun v k z₀ w₀ => crossingEntry H z₀.val w₀.val v.val k.val *
        wmul dim W (wordBlock n hR W v.val y₀.val) (wordBlock n hL W k.val x₀.val) α B)]
    simp only [← mul_assoc, ← Finset.sum_mul]
    simp only [crossing_cols hH]
    rw [Finset.sum_eq_single v₀ (fun v _ hv => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hv]) (by simp)]
    rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp
  -- the left side through `D`
  simp only [D]
  rw [pair_swap (fun k₂ l => star (crossingEntry H k₂.val l.val m.val k₁.val))
    (fun z₀ w₀ k₂ l => star (crossingEntry H z₀.val w₀.val c.val f.val) *
      ∑ f' : Fin n, ∑ c' : Fin n, crossingEntry H f'.val c'.val l.val k₂.val * X z₀ f' w₀ c')]
  have inner : ∀ z₀ w₀ : Fin n, ∑ k₂ : Fin n, ∑ l : Fin n, star (crossingEntry H k₂.val l.val m.val k₁.val) *
      (star (crossingEntry H z₀.val w₀.val c.val f.val) *
        ∑ f' : Fin n, ∑ c' : Fin n, crossingEntry H f'.val c'.val l.val k₂.val * X z₀ f' w₀ c') =
      star (crossingEntry H z₀.val w₀.val c.val f.val) * X z₀ k₁ w₀ m := by
    intro z₀ w₀
    have expand : ∀ k₂ l : Fin n, star (crossingEntry H k₂.val l.val m.val k₁.val) *
        (star (crossingEntry H z₀.val w₀.val c.val f.val) *
          ∑ f' : Fin n, ∑ c' : Fin n, crossingEntry H f'.val c'.val l.val k₂.val * X z₀ f' w₀ c') =
        ∑ f' : Fin n, ∑ c' : Fin n, (star (crossingEntry H z₀.val w₀.val c.val f.val) *
          (star (crossingEntry H k₁.val m.val l.val k₂.val) * crossingEntry H f'.val c'.val l.val k₂.val)) *
            X z₀ f' w₀ c' := by
      intro k₂ l
      rw [crossingEntry_symm H k₂.val l.val m.val k₁.val]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun c' _ => by ring
    simp only [expand]
    rw [pair_coeff]
    have rows : ∀ f' c' : Fin n, (∑ k₂ : Fin n, ∑ l : Fin n, star (crossingEntry H z₀.val w₀.val c.val f.val) *
        (star (crossingEntry H k₁.val m.val l.val k₂.val) * crossingEntry H f'.val c'.val l.val k₂.val)) =
        star (crossingEntry H z₀.val w₀.val c.val f.val) * (if k₁ = f' ∧ m = c' then 1 else 0) := by
      intro f' c'
      rw [← crossing_rows hH k₁ m f' c', Finset.mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
    simp only [rows]
    rw [Finset.sum_eq_single k₁ (fun f' _ hf' => Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hf']) (by simp)]
    rw [Finset.sum_eq_single m (fun c' _ hc' => by simp [Ne.symm hc']) (by simp)]
    simp
  simp only [inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [crossingEntry_symm H f.val c.val v.val k'.val]

include hH in
/-- **The replay of a decoder of `A_R` keeps its opposite square** (for Lemma 14.8): a strip of `A_R` through a word
`W` with the source cube `s_1 → s_1`, on a decoder of word `w` with the opposite square, gives a map with the
opposite square on `W^∨ w W`. -/
theorem oppSquareR_strip {hL hR : Blocks ℂ} (ML : MagicBlocks dim letters n hL)
    (mateL : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, hL (x.1, !x.2) j i a b = hL x i j b a)
    {W w : Word} (hW : OnWord letters W) (cube : WordCube dim n hL hR W (sOne H) (sOne H))
    {T : ℕ → List ℕ → ℂ} (hT : OppSquareR n H dim hL w T) :
    OppSquareR n H dim hL (WordNode.dualWord W ++ (w ++ W)) (stripVal n hR W w.length T) := by
  intro x f c hx hf hc o ho
  obtain ⟨o₁, r, rfl, h₁, hr⟩ := valid_append_iff.mp ho
  obtain ⟨o₂, o₃, rfl, h₂, h₃⟩ := valid_append_iff.mp hr
  have lW : (WordNode.dualWord W).length = W.length := by simp [WordNode.dualWord]
  have l₁ : o₁.length = W.length := h₁.length.trans lW
  have l₂ : o₂.length = w.length := h₂.length
  have vA : Valid dim W o₁.reverse := valid_reverse_of_dual h₁
  -- the left side
  have lhs : (∑ z : Fin n, star (crossingEntry H x z.val c f) *
      stripVal n hR W w.length T z.val (o₁ ++ (o₂ ++ o₃))) =
      ∑ l : Fin n, T l.val o₂ * ∑ z : Fin n, star (crossingEntry H x z.val c f) *
        wordBlock n hR W z.val l.val o₁.reverse o₃ := by
    simp only [stripVal_split n hR W w.length T _ o₁ o₂ o₃ l₁ l₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => by ring
  rw [lhs, sumOver_strip]
  -- the integrand of the right side
  have integrand : ∀ α, Valid dim W α → ∀ o'₂, Valid dim w o'₂ → ∀ β, Valid dim W β →
      stripVal n hR W w.length T c (α.reverse ++ (o'₂ ++ β)) *
        wordBlock n hL (WordNode.dualWord W ++ (w ++ W)) f x (α.reverse ++ (o'₂ ++ β)) (o₁ ++ (o₂ ++ o₃)) =
      ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, (T l.val o'₂ * wordBlock n hL w k₂.val k₁.val o'₂ o₂) *
        (wordBlock n hL W x k₁.val o₁.reverse α *
          (wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃)) := by
    intro α vα o'₂ v₂ β vβ
    have mα : α.reverse.length = W.length := by rw [List.length_reverse]; exact vα.length
    rw [stripVal_split n hR W w.length T c α.reverse o'₂ β mα v₂.length, List.reverse_reverse,
      wordBlock_strip mateL hW w ⟨f, hf⟩ ⟨x, hx⟩ α.reverse o'₂ β o₁ o₂ o₃ mα v₂.length l₁ l₂,
      List.reverse_reverse, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ => by ring
  rw [sumOver_congr dim W fun α vα => sumOver_congr dim w fun o'₂ v₂ =>
    sumOver_congr dim W fun β vβ => integrand α vα o'₂ v₂ β vβ]
  simp only [sumOver_fin_sum]
  -- each term factors; the decoder part is the opposite square of `T`
  have factor : ∀ l k₁ k₂ : Fin n, (sumOver dim W fun α => sumOver dim w fun o'₂ => sumOver dim W fun β =>
      (T l.val o'₂ * wordBlock n hL w k₂.val k₁.val o'₂ o₂) *
        (wordBlock n hL W x k₁.val o₁.reverse α *
          (wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃))) =
      (∑ z : Fin n, star (crossingEntry H k₁.val z.val l.val k₂.val) * T z.val o₂) *
        sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃)) := by
    intro l k₁ k₂
    rw [hT k₁.val k₂.val l.val k₁.isLt k₂.isLt l.isLt o₂ h₂, ← sumOver_mul_left]
    refine sumOver_congr dim W fun α _ => ?_
    rw [show (sumOver dim w fun o'₂ => sumOver dim W fun β => (T l.val o'₂ * wordBlock n hL w k₂.val k₁.val o'₂ o₂) *
        (wordBlock n hL W x k₁.val o₁.reverse α *
          (wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃))) =
        sumOver dim w (fun o'₂ => (T l.val o'₂ * wordBlock n hL w k₂.val k₁.val o'₂ o₂) *
          (wordBlock n hL W x k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃))) from
      sumOver_congr dim w fun o'₂ _ => by rw [← sumOver_mul_left, ← sumOver_mul_left]]
    rw [sumOver_mul_right']
  simp only [factor]
  -- the coefficient of `T(z)`: the inverted cube, then the column orthogonality and the row resolution
  have key : ∀ z : Fin n, ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      star (crossingEntry H k₁.val z.val l.val k₂.val) *
        sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃)) =
      ∑ v : Fin n, star (crossingEntry H x v.val c f) * wordBlock n hR W v.val z.val o₁.reverse o₃ := by
    intro z
    rw [Finset.sum_comm]
    have step : ∀ k₁ : Fin n, ∑ l : Fin n, ∑ k₂ : Fin n, star (crossingEntry H k₁.val z.val l.val k₂.val) *
        sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃)) =
        ∑ v : Fin n, ∑ k' : Fin n, star (crossingEntry H f c v.val k'.val) *
          sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hL W k'.val k₁.val α β * wordBlock n hR W v.val z.val β o₃)) := by
      intro k₁
      rw [sum_sum_sumOver, sum_sum_sumOver]
      refine sumOver_congr dim W fun α vα => ?_
      refine congrArg (HMul.hMul _) ?_
      have ci := cube_inverted hH cube z k₁ ⟨c, hc⟩ ⟨f, hf⟩ α o₃ vα h₃
      simp only [wmul] at ci
      rw [← ci]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun l _ => ?_)
      rw [crossingEntry_symm H k₂.val l.val z.val k₁.val]
    simp only [step]
    have swap : (∑ k₁ : Fin n, ∑ v : Fin n, ∑ k' : Fin n, star (crossingEntry H f c v.val k'.val) *
          sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hL W k'.val k₁.val α β * wordBlock n hR W v.val z.val β o₃))) =
        ∑ v : Fin n, ∑ k' : Fin n, star (crossingEntry H f c v.val k'.val) * ∑ k₁ : Fin n,
          sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hL W k'.val k₁.val α β * wordBlock n hR W v.val z.val β o₃)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k' _ => by rw [Finset.mul_sum]
    rw [swap]
    have outer : ∀ v k' : Fin n, ∑ k₁ : Fin n,
        sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hL W k'.val k₁.val α β * wordBlock n hR W v.val z.val β o₃)) =
        if (⟨x, hx⟩ : Fin n) = k' then wordBlock n hR W v.val z.val o₁.reverse o₃ else 0 :=
      fun v k' => block_col_row ML hW ⟨x, hx⟩ k' (fun β => wordBlock n hR W v.val z.val β o₃) o₁.reverse vA
    simp only [outer, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [crossingEntry_symm H f c v.val x]
  -- collect the coefficient of every `T(z)`
  have expand : (∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      (∑ z : Fin n, star (crossingEntry H k₁.val z.val l.val k₂.val) * T z.val o₂) *
        sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
          sumOver dim W (fun β => wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃))) =
      ∑ z : Fin n, T z.val o₂ * ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        star (crossingEntry H k₁.val z.val l.val k₂.val) *
          sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
            sumOver dim W (fun β => wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃)) := by
    set S : Fin n → Fin n → Fin n → ℂ := fun l k₁ k₂ =>
      sumOver dim W (fun α => wordBlock n hL W x k₁.val o₁.reverse α *
        sumOver dim W (fun β => wordBlock n hR W c l.val α β * wordBlock n hL W f k₂.val β o₃)) with hS
    set a : Fin n → Fin n → Fin n → Fin n → ℂ := fun l k₁ k₂ z =>
      star (crossingEntry H k₁.val z.val l.val k₂.val) with ha
    calc (∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, (∑ z : Fin n, a l k₁ k₂ z * T z.val o₂) * S l k₁ k₂)
        = ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ z : Fin n, T z.val o₂ * (a l k₁ k₂ z * S l k₁ k₂) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k₁ _ =>
            Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ l : Fin n, ∑ k₁ : Fin n, ∑ z : Fin n, ∑ k₂ : Fin n, T z.val o₂ * (a l k₁ k₂ z * S l k₁ k₂) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ z : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, T z.val o₂ * (a l k₁ k₂ z * S l k₁ k₂) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ z : Fin n, ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, T z.val o₂ * (a l k₁ k₂ z * S l k₁ k₂) :=
          Finset.sum_comm
      _ = ∑ z : Fin n, T z.val o₂ * ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, a l k₁ k₂ z * S l k₁ k₂ := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [Finset.mul_sum]
  rw [expand]
  simp only [key]

end SymPlGH.Decision.Even.Open
