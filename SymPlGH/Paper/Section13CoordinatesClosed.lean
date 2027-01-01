module

public import SymPlGH.Paper.Section13CoordinatesStandard

/-!
# A closed formal diagram has the same value in both senses (Theorem 13.16)

A formal diagram (`Diagram S j k`) is an expression in the generators built by composition and
juxtaposition; `Diagram.eval s` is its value with `s` for the exchange. The claim of the proof of
Theorem 13.16 is that a formal diagram without legs has the same value for every map `s` with
`IsSymmetry S s` (`Diagram.eval_closed`), in particular for the exchange and for the
self-passage.

The proof is the induction of the paper. A vector of standard form is `ν s_ϖ spider g` (`Std`);
every layer, one generator at adjacent places, carries a vector of standard form to one of standard
form, with a number, a permutation and sets that are the same for every `s` (`Std.step`): the
permutation is chosen so that the places of the generator are adjacent places of the product, in
the same order (`exists_adjacent`, `symR_spider`), the generator is moved through `s_ϖ` by (S2)
(`gen_natural`), and the six cases are the rules on `spider`. The induction runs over the
structure of the formal diagram (`Diagram.step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Equiv
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {S : Set I}

/-- The formal diagrams in the generators: expressions built by composition and juxtaposition, with
`j` inputs and `k` outputs. -/
inductive Diagram (S : Set I) : ℕ → ℕ → Type
  | id (n : ℕ) : Diagram S n n
  | gen {j k : ℕ} (g : Gen S j k) : Diagram S j k
  | comp {j k l : ℕ} (f : Diagram S j k) (g : Diagram S k l) : Diagram S j l
  | tensor {j k j' k' : ℕ} (f : Diagram S j k) (g : Diagram S j' k') : Diagram S (j + j') (k + k')

/-- The value of a formal diagram, with `s` for the exchange. -/
def Diagram.eval (s : Mat I 2 2) : {j k : ℕ} → Diagram S j k → Mat I k j
  | _, _, .id n => 1
  | _, _, .gen g => genVal s g
  | _, _, .comp f g => Diagram.eval s g * Diagram.eval s f
  | _, _, .tensor f g => juxt (Diagram.eval s f) (Diagram.eval s g)

section Adjacent

variable {n : ℕ}

/-- The places of a string can be rearranged, keeping standard form, so that two given places become
adjacent in a given order. -/
theorem exists_adjacent (g : Fin n → ℕ ⊕ I) (hg : IsSpider S g) (u v : Fin n) (huv : u ≠ v) :
    ∃ τ : Perm (Fin n), IsSpider S (g ∘ τ) ∧ (τ.symm v).val = (τ.symm u).val + 1 := by
  let rank : ℕ ⊕ I → ℕ := fun x =>
    if x = g u then 0 else if x = g v then 1 else Sum.elim (fun β => 2 * β + 4) (fun _ => 3) x
  have hrank : ∀ x w, rank x = rank w → w.isLeft → x = w := by
    intro x w h hw
    simp only [rank] at h
    rcases x with β | c <;> rcases w with β' | c' <;> split_ifs at h <;> simp_all <;> omega
  let sub : Fin n → ℕ := fun i => if g u = g v then (if i = u then 0 else if i = v then 1 else i.val + 2)
    else (if i = u then n + 2 else if i = v then 0 else i.val + 1)
  let key : Fin n → ℕ ×ₗ ℕ := fun i => toLex (rank (g i), sub i)
  set τ := Tuple.sort key
  have hmono : Monotone (key ∘ τ) := Tuple.monotone_sort key
  have hle : ∀ i j, i ≤ j → key (τ i) ≤ key (τ j) := fun i j h => hmono h
  refine ⟨τ, ⟨fun i j k hij hjk hik hl => ?_, fun i c hi => hg.2 _ c hi⟩, ?_⟩
  · have h1 := Prod.Lex.toLex_le_toLex.mp (hle i j hij)
    have h2 := Prod.Lex.toLex_le_toLex.mp (hle j k hjk)
    have hr : rank (g (τ i)) = rank (g (τ k)) := by simp only [Function.comp_apply] at hik; rw [hik]
    have hrj : rank (g (τ j)) = rank (g (τ i)) := by
      simp only at h1 h2
      rcases h1 with h1 | ⟨h1, -⟩ <;> rcases h2 with h2 | ⟨h2, -⟩ <;> omega
    exact hrank _ _ hrj hl
  · have hsu : ∀ w, sub w = sub u → w = u := by
      intro w h; simp only [sub] at h; split_ifs at h <;> simp_all <;> omega
    have hsv : ∀ w, sub w = sub v → w = v := by
      intro w h; simp only [sub] at h; split_ifs at h <;> simp_all <;> omega
    have huv' : key u < key v := by
      simp only [key]
      rw [Prod.Lex.toLex_lt_toLex]
      by_cases he : g u = g v
      · right; refine ⟨by simp [rank, he], ?_⟩; simp [sub, he, huv.symm]
      · left; simp [rank, he, Ne.symm he]
    have hbetween : ∀ w, key u < key w → key w < key v → False := by
      intro w h1 h2
      simp only [key] at h1 h2
      rw [Prod.Lex.toLex_lt_toLex] at h1 h2
      by_cases he : g u = g v
      · have ru : rank (g u) = 0 := by simp [rank]
        have rv : rank (g v) = 0 := by simp [rank, he]
        simp only [ru, rv] at h1 h2
        rcases h1 with h1 | ⟨h1, h1'⟩
        · omega
        rcases h2 with h2 | ⟨-, h2'⟩
        · omega
        simp only [sub, if_pos he, if_pos rfl, huv.symm, if_false, if_true] at h1' h2'
        split_ifs at h1' h2' <;> omega
      · have ru : rank (g u) = 0 := by simp [rank]
        have rv : rank (g v) = 1 := by simp [rank, Ne.symm he]
        simp only [ru, rv] at h1 h2
        have hw : w ≠ u ∧ w ≠ v := by
          constructor <;> rintro rfl <;> simp_all
        have hsw : sub w = w.val + 1 := by simp [sub, he, hw.1, hw.2]
        have hsu' : sub u = n + 2 := by simp [sub, he]
        have hsv' : sub v = 0 := by simp [sub, he, huv.symm]
        have := w.isLt
        rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> omega
    set pu := τ.symm u
    set pv := τ.symm v
    have hpu : τ pu = u := by simp [pu]
    have hpv : τ pv = v := by simp [pv]
    have hlt : pu < pv := by
      by_contra h
      have := hle pv pu (not_lt.mp h)
      rw [hpu, hpv] at this
      exact absurd huv' (not_lt.mpr this)
    by_contra hne
    have hlt' : pu.val + 1 < pv.val := by
      have : pu.val < pv.val := hlt; omega
    set w := τ ⟨pu.val + 1, by omega⟩
    have hwu : w ≠ u := fun h => by
      have := τ.injective (h.trans hpu.symm); simp [Fin.ext_iff] at this
    have hwv : w ≠ v := fun h => by
      have := τ.injective (h.trans hpv.symm); simp [Fin.ext_iff] at this; omega
    have k1 := hle pu ⟨pu.val + 1, by omega⟩ (by rw [Fin.le_iff_val_le_val]; simp)
    have k2 := hle ⟨pu.val + 1, by omega⟩ pv (by rw [Fin.le_iff_val_le_val]; simp; omega)
    rw [hpu] at k1
    rw [hpv] at k2
    have s1 : key u ≠ key w := fun h => hwu (hsu w (by
      have := congrArg (fun x => (ofLex x).2) h; simpa [key] using this.symm))
    have s2 : key w ≠ key v := fun h => hwv (hsv w (by
      have := congrArg (fun x => (ofLex x).2) h; simpa [key] using this))
    exact hbetween w (lt_of_le_of_ne k1 s1) (lt_of_le_of_ne k2 s2)

end Adjacent

section Std

/-- A vector of standard form `ν s_ϖ spider g`; the data do not depend on `s`. -/
structure Std (S : Set I) (n : ℕ) where
  n0 : ℕ
  ν : ℂ
  ϖ : Fin n0 ≃ Fin n
  g : Fin n0 → ℕ ⊕ I
  isSpider : IsSpider S g

variable {s : Mat I 2 2}

/-- The vector of standard form for the map `s`. -/
def Std.val (hs : IsSymmetry S s) {n : ℕ} (D : Std S n) : Mat I n 0 :=
  D.ν • (symR hs D.ϖ * spider D.g)

/-- Transport along an equation between numbers of places. -/
def Std.cast {n n' : ℕ} (h : n = n') (D : Std S n) : Std S n' :=
  ⟨D.n0, D.ν, D.ϖ.trans (finCongr h), D.g, D.isSpider⟩

theorem Std.cast_val (hs : IsSymmetry S s) {n n' : ℕ} (h : n = n') (D : Std S n) :
    (D.cast h).val hs = castOp h rfl (D.val hs) := by
  subst h
  simp only [Std.cast, Std.val, finCongr_refl, Equiv.trans_refl, castOp_self]
  rfl

/-- Another choice of the permutation: `s_{κ⁻¹ ϖ} spider (g ∘ κ⁻¹) = s_ϖ spider g`. -/
def Std.rechoose {n : ℕ} (D : Std S n) {n0' : ℕ} (κ : Fin D.n0 ≃ Fin n0')
    (hκ : IsSpider S (D.g ∘ κ.symm)) : Std S n :=
  ⟨n0', D.ν, κ.symm.trans D.ϖ, D.g ∘ κ.symm, hκ⟩

theorem Std.rechoose_val (hs : IsSymmetry S s) {n : ℕ} (D : Std S n) {n0' : ℕ}
    (κ : Fin D.n0 ≃ Fin n0') (hκ : IsSpider S (D.g ∘ κ.symm)) :
    (D.rechoose κ hκ).val hs = D.val hs := by
  change D.ν • (symR hs (κ.symm.trans D.ϖ) * spider (D.g ∘ κ.symm)) = D.ν • (symR hs D.ϖ * spider D.g)
  have hback : (D.g ∘ κ.symm) ∘ κ.symm.symm = D.g := by funext i; simp
  rw [symR_trans, Matrix.mul_assoc, symR_spider hs _ κ.symm _ hκ (by rw [hback]; exact D.isSpider),
    hback]

theorem castOp_mul_castOp_vec {k k' j j' : ℕ} (hk : k = k') (hj : j = j') (A : Mat I k j)
    (V : Mat I j 0) : castOp hk hj A * castOp hj rfl V = castOp hk rfl (A * V) := by
  subst hk hj; rfl

theorem lay_zero_zero' {m m' : ℕ} (M : Mat I m' m) :
    lay 0 0 M = castOp (by omega) (by omega) M := by
  simp only [lay]
  rw [juxt_zero_right, juxt_zero_left]
  rfl

/-- One generator at the places after `a` of a vector of standard form whose permutation carries
those places to the places of the generator. -/
theorem Std.step_at {m m' a b p q : ℕ} (G : Gen S m m') (ν : ℂ) (κ : Fin (a + m + b) ≃ Fin (p + m + q))
    (hκ : ∀ i, κ (blk a m b i) = blk p m q i) (g : Fin (a + m + b) → ℕ ⊕ I) (c : ℂ)
    (g'' : Fin (a + m' + b) → ℕ ⊕ I)
    (rule : ∀ (s : Mat I 2 2), IsSymmetry S s → lay a b (genVal s G) * spider g = c • spider g'')
    (s : Mat I 2 2) (hs : IsSymmetry S s) :
    lay p q (genVal s G) * (ν • (symR hs κ * spider g)) =
      (ν * c) • (symR hs (natural m' κ hκ) * spider g'') := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, gen_natural hs G κ hκ, Matrix.mul_assoc, rule s hs,
    Matrix.mul_smul, smul_smul]

/-- Normalising the place of a generator with one input. -/
theorem Std.exists_at_one {p q : ℕ} (D : Std S (p + 1 + q)) :
    ∃ (a b : ℕ) (κ : Fin (a + 1 + b) ≃ Fin (p + 1 + q)) (hκ : ∀ i, κ (blk a 1 b i) = blk p 1 q i)
      (g : Fin (a + 1 + b) → ℕ ⊕ I), IsSpider S g ∧
        ∀ (s : Mat I 2 2) (hs : IsSymmetry S s), D.val hs = D.ν • (symR hs κ * spider g) := by
  set u := D.ϖ.symm (blk p 1 q 0)
  have h : u.val + 1 + (D.n0 - u.val - 1) = D.n0 := by have := u.isLt; omega
  refine ⟨u.val, D.n0 - u.val - 1, (finCongr h).trans D.ϖ, fun i => ?_, D.g ∘ finCongr h,
    D.isSpider.comp_mono _ (fun x y hxy => hxy), fun s hs => ?_⟩
  · rw [Subsingleton.elim i 0, Equiv.trans_apply,
      show finCongr h (blk u.val 1 (D.n0 - u.val - 1) 0) = u from Fin.ext (by simp [blk]),
      Equiv.apply_symm_apply]
  · have := Std.rechoose_val hs D (finCongr h).symm (D.isSpider.comp_mono _ (fun x y hxy => hxy))
    rw [← this]; rfl

/-- Normalising the places of a generator with two inputs: they become adjacent places, in the same
order, of the product. -/
theorem Std.exists_at_two {p q : ℕ} (D : Std S (p + 2 + q)) :
    ∃ (a b : ℕ) (κ : Fin (a + 2 + b) ≃ Fin (p + 2 + q)) (hκ : ∀ i, κ (blk a 2 b i) = blk p 2 q i)
      (g : Fin (a + 2 + b) → ℕ ⊕ I), IsSpider S g ∧
        ∀ (s : Mat I 2 2) (hs : IsSymmetry S s), D.val hs = D.ν • (symR hs κ * spider g) := by
  set u := D.ϖ.symm (blk p 2 q 0)
  set v := D.ϖ.symm (blk p 2 q 1)
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val (D.ϖ.symm.injective h); simp [blk] at this
  obtain ⟨τ, hτ, hadj⟩ := exists_adjacent D.g D.isSpider u v huv
  set D1 := D.rechoose τ.symm (by simpa using hτ)
  set pu := τ.symm u
  have h : pu.val + 2 + (D.n0 - pu.val - 2) = D.n0 := by have := (τ.symm v).isLt; omega
  refine ⟨pu.val, D.n0 - pu.val - 2, (finCongr h).trans D1.ϖ, fun i => ?_, D1.g ∘ finCongr h,
    D1.isSpider.comp_mono _ (fun x y hxy => hxy), fun s hs => ?_⟩
  · simp only [D1, Std.rechoose, Equiv.symm_symm, Equiv.trans_apply]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [show finCongr h (blk pu.val 2 (D.n0 - pu.val - 2) 0) = τ.symm u from Fin.ext (by simp [blk, pu]),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [show finCongr h (blk pu.val 2 (D.n0 - pu.val - 2) 1) = τ.symm v from
          Fin.ext (by simp [blk, pu, hadj]),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have e1 := Std.rechoose_val hs D τ.symm (by simpa using hτ)
    have e2 := Std.rechoose_val hs D1 (finCongr h).symm (D1.isSpider.comp_mono _ (fun x y hxy => hxy))
    rw [← e1, ← e2]; rfl

/-- A label not taken by `g`. -/
def fresh {n : ℕ} (g : Fin n → ℕ ⊕ I) : ℕ :=
  Finset.univ.sup fun i => Sum.elim (fun β => β + 1) (fun _ => 0) (g i)

theorem fresh_ne {n : ℕ} (g : Fin n → ℕ ⊕ I) (i : Fin n) : g i ≠ Sum.inl (fresh g) := by
  intro h
  have := Finset.le_sup (f := fun i => Sum.elim (fun β => β + 1) (fun _ => 0) (g i)) (Finset.mem_univ i)
  simp only [h, Sum.elim_inl] at this
  change fresh g + 1 ≤ fresh g at this
  omega

/-- A new last place with the label `w`. -/
def snocLab {n : ℕ} (g : Fin n → ℕ ⊕ I) (w : ℕ ⊕ I) : Fin (n + 1 + 0) → ℕ ⊕ I :=
  fun k => if h : k.val < n then g ⟨k.val, h⟩ else w

theorem snocLab_skip {n : ℕ} (g : Fin n → ℕ ⊕ I) (w : ℕ ⊕ I) : snocLab g w ∘ skip n 0 = g := by
  funext i
  simp only [Function.comp_apply, snocLab]
  have hi : (skip n 0 i).val = i.val := by rw [skip_val]; simp [i.isLt]
  rw [dif_pos (by rw [hi]; exact i.isLt)]
  congr 1; exact Fin.ext hi

theorem snocLab_pt {n : ℕ} (g : Fin n → ℕ ⊕ I) (w : ℕ ⊕ I) : snocLab g w (pt n 0) = w := by
  simp [snocLab, pt]

theorem isSpider_snocLab {n : ℕ} {g : Fin n → ℕ ⊕ I} (hg : IsSpider S g) {w : ℕ ⊕ I}
    (hw : ∀ i, g i = w → ¬ w.isLeft) (hS : ∀ c, w = Sum.inr c → c ∈ S) : IsSpider S (snocLab g w) := by
  refine ⟨fun i j k hij hjk hik hl => ?_, fun i c hi => ?_⟩
  · have hij' : i.val ≤ j.val := hij
    have hjk' : j.val ≤ k.val := hjk
    simp only [snocLab] at hik hl ⊢
    by_cases hk : k.val < n
    · rw [dif_pos (by omega), dif_pos (by omega)]
      rw [dif_pos (by omega), dif_pos hk] at hik
      rw [dif_pos (by omega)] at hl
      exact hg.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, hk⟩ hij hjk hik hl
    · rw [dif_neg hk] at hik
      by_cases hi : i.val < n
      · rw [dif_pos hi] at hik hl
        exact absurd (hik ▸ hl) (hw _ hik)
      · have hj : ¬ j.val < n := by omega
        rw [dif_neg hi, dif_neg hj]
  · simp only [snocLab] at hi
    split_ifs at hi
    · exact hg.2 _ c hi
    · exact hS c hi

/-- **One layer** (the six cases): one generator at adjacent places carries a vector of standard
form to one of standard form, with data that do not depend on `s`. -/
theorem Std.step {m m' : ℕ} (G : Gen S m m') (p q : ℕ) (D : Std S (p + m + q)) :
    ∃ D' : Std S (p + m' + q), ∀ (s : Mat I 2 2) (hs : IsSymmetry S s),
      lay p q (genVal s G) * D.val hs = D'.val hs := by
  cases G with
  | swap =>
    refine ⟨⟨D.n0, D.ν, D.ϖ.trans (swap (⟨p, by omega⟩ : Fin (p + 2 + q)) ⟨p + 1, by omega⟩), D.g,
      D.isSpider⟩, fun s hs => ?_⟩
    simp only [Std.val, genVal]
    rw [symR_trans, symR_swap hs p q rfl, castOp_self, Matrix.mul_smul, Matrix.mul_assoc]
  | ones =>
    refine ⟨⟨D.n0 + 1 + 0, D.ν * 1, natural (a := D.n0) (b := 0) (m := 0) 1
      (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) (fun i => i.elim0),
      snocLab D.g (Sum.inl (fresh D.g)),
      isSpider_snocLab D.isSpider (fun i hi => absurd hi (fresh_ne _ i)) (fun c hc => by simp at hc)⟩,
      fun s hs => ?_⟩
    refine Std.step_at Gen.ones D.ν (a := D.n0) (b := 0)
      (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) (fun i => i.elim0) D.g 1 _ (fun s hs => ?_) s hs
    rw [one_smul]
    conv_lhs => rw [← snocLab_skip D.g (Sum.inl (fresh D.g))]
    refine lay_ones_spider _ (fun k hk => ?_) (fun c => by rw [snocLab_pt]; simp)
    rw [snocLab_pt] at hk
    by_contra hne
    obtain ⟨i, rfl⟩ := (eq_pt_or_skip k).resolve_left hne
    have := congrFun (snocLab_skip D.g (Sum.inl (fresh D.g))) i
    simp only [Function.comp_apply] at this
    exact fresh_ne D.g i (this ▸ hk)
  | basis c hc =>
    refine ⟨⟨D.n0 + 1 + 0, D.ν * 1, natural (a := D.n0) (b := 0) (m := 0) 1
      (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) (fun i => i.elim0),
      snocLab D.g (Sum.inr c),
      isSpider_snocLab D.isSpider (fun _ _ => by simp) (fun c' hc' => by cases hc'; exact hc)⟩,
      fun s hs => ?_⟩
    refine Std.step_at (Gen.basis c hc) D.ν (a := D.n0) (b := 0)
      (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) (fun i => i.elim0) D.g 1 _ (fun s hs => ?_) s hs
    rw [one_smul]
    conv_lhs => rw [← snocLab_skip D.g (Sum.inr c)]
    exact lay_basis_spider _ (snocLab_pt _ _)
  | cp =>
    obtain ⟨a, b, κ, hκ, g, hg, hD⟩ := D.exists_at_one
    refine ⟨⟨a + 2 + b, D.ν * 1, natural 2 κ hκ, g ∘ collapse a b, hg.comp_mono _ collapse_mono⟩,
      fun s hs => ?_⟩
    rw [hD s hs]
    exact Std.step_at Gen.cp D.ν κ hκ g 1 _ (fun s hs => by rw [one_smul]; exact lay_cp_spider g) s hs
  | onesAdj =>
    obtain ⟨a, b, κ, hκ, g, hg, hD⟩ := D.exists_at_one
    refine ⟨⟨a + 0 + b, D.ν * onesAdjCoef g, natural 0 κ hκ,
      g ∘ skip a b, hg.comp_mono _ skip_mono⟩, fun s hs => ?_⟩
    rw [hD s hs]
    have rule : ∀ (s : Mat I 2 2), IsSymmetry S s →
        lay a b (genVal s (Gen.onesAdj : Gen S 1 0)) * spider g = onesAdjCoef g • spider (g ∘ skip a b) :=
      fun s hs => lay_onesAdj_spider g
    have := Std.step_at Gen.onesAdj D.ν κ hκ g (onesAdjCoef g) (g ∘ skip a b) rule s hs
    exact this
  | basisAdj c hc =>
    obtain ⟨a, b, κ, hκ, g, hg, hD⟩ := D.exists_at_one
    refine ⟨⟨a + 0 + b, D.ν * basisAdjCoef g c,
      natural 0 κ hκ, retag g c, hg.retag hc⟩, fun s hs => ?_⟩
    rw [hD s hs]
    have rule : ∀ (s : Mat I 2 2), IsSymmetry S s →
        lay a b (genVal s (Gen.basisAdj c hc : Gen S 1 0)) * spider g =
          basisAdjCoef g c • spider (retag g c) :=
      fun s hs => lay_basisAdj_spider g c
    have := Std.step_at (Gen.basisAdj c hc) D.ν κ hκ g (basisAdjCoef g c) (retag g c) rule s hs
    exact this
  | cpAdj =>
    obtain ⟨a, b, κ, hκ, g, hg, hD⟩ := D.exists_at_two
    refine ⟨⟨a + 1 + b, D.ν * cpAdjCoef g, natural 1 κ hκ, merge g, hg.merge⟩,
      fun s hs => ?_⟩
    rw [hD s hs]
    have rule : ∀ (s : Mat I 2 2), IsSymmetry S s →
        lay a b (genVal s (Gen.cpAdj : Gen S 2 1)) * spider g = cpAdjCoef g • spider (merge g) :=
      fun s hs => lay_cpAdj_spider g
    have := Std.step_at Gen.cpAdj D.ν κ hκ g (cpAdjCoef g) (merge g) rule s hs
    exact this

/-- **The induction over a formal diagram**: a formal diagram applied at some places of a vector of
standard form gives a vector of standard form, with data that do not depend on `s`. -/
theorem Diagram.step : ∀ {j k : ℕ} (t : Diagram S j k) (p q : ℕ) (D : Std S (p + j + q)),
    ∃ D' : Std S (p + k + q), ∀ (s : Mat I 2 2) (hs : IsSymmetry S s),
      lay p q (t.eval s) * D.val hs = D'.val hs
  | _, _, .id n, p, q, D => ⟨D, fun s hs => by rw [Diagram.eval, lay_one, Matrix.one_mul]⟩
  | _, _, .gen g, p, q, D => Std.step g p q D
  | _, _, .comp f g, p, q, D => by
    obtain ⟨D1, h1⟩ := Diagram.step f p q D
    obtain ⟨D2, h2⟩ := Diagram.step g p q D1
    exact ⟨D2, fun s hs => by rw [Diagram.eval, ← lay_mul, Matrix.mul_assoc, h1, h2]⟩
  | _, _, .tensor (j := j) (k := k) (j' := j') (k' := k') f g, p, q, D => by
    obtain ⟨D1, h1⟩ := Diagram.step g (p + j) q (D.cast (n' := p + j + j' + q) (by omega))
    obtain ⟨D2, h2⟩ := Diagram.step f p (k' + q) (D1.cast (n' := p + j + (k' + q)) (by omega))
    refine ⟨D2.cast (n' := p + (k + k') + q) (by omega), fun s hs => ?_⟩
    have eG : lay p q (juxt (1 : Mat I j j) (g.eval s)) =
        castOp (by omega) (by omega) (lay (p + j) q (g.eval s)) := by
      rw [lay_absorb_left, castOp_castOp]; rfl
    have eF : lay p q (juxt (f.eval s) (1 : Mat I k' k')) =
        castOp (by omega) (by omega) (lay p (k' + q) (f.eval s)) := by
      rw [lay_absorb_right, castOp_castOp]; rfl
    have hsplit : juxt (f.eval s) (g.eval s) =
        juxt (f.eval s) (1 : Mat I k' k') * juxt (1 : Mat I j j) (g.eval s) := by
      rw [juxt_mul, Matrix.mul_one, Matrix.one_mul]
    have hDv : D.val hs = castOp (by omega) rfl ((D.cast (n' := p + j + j' + q) (by omega)).val hs) := by
      rw [Std.cast_val, castOp_castOp]; rfl
    rw [Diagram.eval, hsplit, ← lay_mul, Matrix.mul_assoc, eG, hDv, castOp_mul_castOp_vec, h1,
      eF, show castOp (k' := p + (j + k') + q) (by omega) rfl (D1.val hs) =
          castOp (by omega) rfl ((D1.cast (n' := p + j + (k' + q)) (by omega)).val hs)
        by rw [Std.cast_val, castOp_castOp], castOp_mul_castOp_vec, h2, Std.cast_val]

/-- The empty vector of standard form, the number `1`. -/
def Std.unit : Std S (0 + 0 + 0) := ⟨0, 1, Equiv.refl _, Fin.elim0,
  ⟨fun i => i.elim0, fun i => i.elim0⟩⟩

theorem Std.unit_val (hs : IsSymmetry S s) : (Std.unit : Std S (0 + 0 + 0)).val hs = 1 := by
  show (1 : ℂ) • (symR hs (Equiv.refl (Fin 0)) * spider (Fin.elim0 : Fin 0 → ℕ ⊕ I)) = 1
  rw [symR_refl, Matrix.one_mul, one_smul, spider_zero]

theorem Std.val_zero_places (D : Std S (0 + 0 + 0)) :
    ∃ c : ℂ, ∀ (s : Mat I 2 2) (hs : IsSymmetry S s), D.val hs = c • (1 : Mat I 0 0) := by
  obtain ⟨n0, ν, ϖ, g, hg⟩ := D
  obtain rfl : n0 = 0 := Fin.equiv_iff_eq.mp ⟨ϖ⟩
  have : ϖ = Equiv.refl _ := Equiv.ext fun i => i.elim0
  subst this
  refine ⟨ν, fun s hs => ?_⟩
  simp only [Std.val, symR_refl hs]
  rw [Matrix.one_mul, spider_zero]

/-- **A formal diagram without legs has the same value for every map `s` with `IsSymmetry S s`**,
in particular for the exchange and for a self-passage that fixes the copying tensor. -/
theorem Diagram.eval_closed (t : Diagram S 0 0) {s s' : Mat I 2 2} (hs : IsSymmetry S s)
    (hs' : IsSymmetry S s') : t.eval s = t.eval s' := by
  obtain ⟨D', h⟩ := t.step 0 0 Std.unit
  obtain ⟨c, hc⟩ := D'.val_zero_places
  have e : ∀ (s : Mat I 2 2) (hs : IsSymmetry S s), t.eval s = c • (1 : Mat I 0 0) := by
    intro s hs
    have := h s hs
    rw [Std.unit_val, Matrix.mul_one, lay_zero_zero', castOp_self, hc s hs] at this
    exact this
  rw [e s hs, e s' hs']

end Std

end SymPlGH.Paper.Coordinates
