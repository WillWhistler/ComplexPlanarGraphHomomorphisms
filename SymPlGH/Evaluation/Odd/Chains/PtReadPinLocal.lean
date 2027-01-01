module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLoopClosure
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegUnitR
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Util.SharedFacts

/-!
# Localizing readings at a pin through the passages of the points (Lemma 15.17)

Lemma 15.17 (both ends of a letter carry one position), Lemma 15.17 (the selected pieces on
consecutive words), Lemma 15.17.

The passage of the points through a word is magic: its blocks are orthogonal projections resolving the identity in
both directions. A matrix fixed by the block of a pin `c` returning to itself is killed by the blocks leaving `c`
(`block_off_of_fix`) and by the blocks arriving at `c` from elsewhere (`block_in_off_of_fix`).

Through a reading at the points of a reference (`PtRead`):
* `rd_tensorHom_fix`: two vectors fixed by an actual endomorphism `f` at `t₀`, the first one passed by the points
  from `t₀` back to `t₀` only, are fixed by `f ⊗ f` at `t₀`.
* `rd_passCut_comm`: a map commuting with the position at the right ends of its words commutes, at every point, with
  the cuts of the points arriving at `t₀`.
* `passCut_tensor`: the cut of the points arriving at `t₀` past a juxtaposition factors through the points reached
  past the first word.
* `rd_off_pin_eq_zero`: a map commuting with those cuts, read at a point `t ≠ t₀` between a row arriving at `t₀` and
  a column never reaching `t₀`, reads `0`.
* `rd_whiskerRight_col`, `rd_whiskerLeft_col`, `mul_rd_col`, `rd_mul_row`: columns and rows read through whiskered
  maps and products at `t₀`.

`conj_passCable`: a passage through a pair restricted to a range and carried to a cable stays so after conjugation by
isometries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition

universe u v

section Magic

variable {Z O W : Type*} [Fintype Z] [DecidableEq Z] [Fintype O] [DecidableEq O] [Fintype W]

/-- **What the block of a pin returning to itself fixes, the blocks leaving the pin kill.** -/
theorem block_off_of_fix (P : Matrix (Z × O) (O × Z) ℂ) (magic : CheckerboardBlockProjections P) {c : O}
    {R : Matrix Z W ℂ} (h : passageBlock P c c * R = R) {x : O} (hx : x ≠ c) : passageBlock P x c * R = 0 := by
  rw [← h, ← Matrix.mul_assoc, magic.columnProduct c x c]
  simp [hx]

/-- **What the block of a pin returning to itself fixes, the blocks arriving at the pin from elsewhere kill.** -/
theorem block_in_off_of_fix (P : Matrix (Z × O) (O × Z) ℂ) (magic : CheckerboardBlockProjections P) {c : O}
    {R : Matrix Z W ℂ} (h : passageBlock P c c * R = R) {y : O} (hy : y ≠ c) : passageBlock P c y * R = 0 := by
  rw [← h, ← Matrix.mul_assoc, magic.rowProduct c y c]
  simp [hy]

end Magic

section Conj

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- **A passage through a pair, conjugated by isometries and restricted to a range, against a cable**: if after the
range `R` the passage `P₃` followed by `ι ▷ J` is `ι` beside followed by the cable `H`, then the conjugates by
the isometries `i₂ : J → X₂`, `i₁ : L → X₁` of the passage and of the cable satisfy the same identity with the
conjugated range, where `ι` is precomposed with the adjoint `a₁` of `i₁`. -/
theorem conj_passCable {J L X₁ X₂ Wl : 𝒞} (R : J ⟶ J) (P₃ : J ⊗ L ⟶ L ⊗ J) (H : J ⊗ Wl ⟶ Wl ⊗ J)
    (ι : L ⟶ Wl) (i₂ : J ⟶ X₂) (a₂ : X₂ ⟶ J) (i₁ : L ⟶ X₁) (a₁ : X₁ ⟶ L) (h₂ : i₂ ≫ a₂ = 𝟙 J)
    (h₁ : i₁ ≫ a₁ = 𝟙 L) (hB : (R ▷ L) ≫ P₃ ≫ (ι ▷ J) = (R ▷ L) ≫ (J ◁ ι) ≫ H) :
    ((a₂ ≫ R ≫ i₂) ▷ X₁) ≫ ((a₂ ⊗ₘ a₁) ≫ P₃ ≫ (i₁ ⊗ₘ i₂)) ≫ ((a₁ ≫ ι) ▷ X₂) =
      ((a₂ ≫ R ≫ i₂) ▷ X₁) ≫ (X₂ ◁ (a₁ ≫ ι)) ≫ ((a₂ ⊗ₘ 𝟙 Wl) ≫ H ≫ (𝟙 Wl ⊗ₘ i₂)) := by
  have l1 : ((a₂ ≫ R ≫ i₂) ▷ X₁) ≫ (a₂ ⊗ₘ a₁) = (a₂ ⊗ₘ a₁) ≫ (R ▷ L) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.assoc, h₂, Category.comp_id, Category.id_comp]
  have l2 : (i₁ ⊗ₘ i₂) ≫ ((a₁ ≫ ι) ▷ X₂) = (ι ▷ J) ≫ (Wl ◁ i₂) := by
    rw [← tensorHom_id, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [← Category.assoc, h₁, Category.comp_id, Category.id_comp]
  have l3 : ((a₂ ≫ R ≫ i₂) ▷ X₁) ≫ (X₂ ◁ (a₁ ≫ ι)) ≫ (a₂ ⊗ₘ 𝟙 Wl) = (a₂ ⊗ₘ a₁) ≫ (R ▷ L) ≫ (J ◁ ι) := by
    rw [← tensorHom_id, ← id_tensorHom, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.assoc, h₂, Category.comp_id, Category.id_comp]
  calc ((a₂ ≫ R ≫ i₂) ▷ X₁) ≫ ((a₂ ⊗ₘ a₁) ≫ P₃ ≫ (i₁ ⊗ₘ i₂)) ≫ ((a₁ ≫ ι) ▷ X₂)
      = (a₂ ⊗ₘ a₁) ≫ ((R ▷ L) ≫ P₃ ≫ (ι ▷ J)) ≫ (Wl ◁ i₂) := by
        simp only [Category.assoc]
        rw [reassoc_of% l1, l2]
    _ = (a₂ ⊗ₘ a₁) ≫ ((R ▷ L) ≫ (J ◁ ι) ≫ H) ≫ (Wl ◁ i₂) := by rw [hB]
    _ = ((a₂ ≫ R ≫ i₂) ▷ X₁) ≫ (X₂ ◁ (a₁ ≫ ι)) ≫ ((a₂ ⊗ₘ 𝟙 Wl) ≫ H ≫ (𝟙 Wl ⊗ₘ i₂)) := by
        simp only [Category.assoc, id_tensorHom]
        rw [reassoc_of% l3]

end Conj

namespace PtRead

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

/-- **Two vectors fixed by an actual endomorphism at `t₀` are fixed by its tensor square at `t₀`**, when the points
pass the first vector from `t₀` back to `t₀` only (`hfix`) and that return block is self-adjoint (`hherm`). -/
theorem rd_tensorHom_fix {X : C} (hX : K.wire X) {f : X ⟶ X} (hf : K.act f) (t₀ : K.Pt) (ψ₁ ψ₂ : K.ι X → ℂ)
    (hfix : ∀ s z, ∑ m, K.pass X (z, s) (t₀, m) * ψ₁ m = if s = t₀ then ψ₁ z else 0)
    (hherm : ∀ z V, star (K.pass X (z, t₀) (t₀, V)) = K.pass X (V, t₀) (t₀, z))
    (h₁ : ∀ V, ∑ m, K.rd f (t₀, V) (t₀, m) * ψ₁ m = ψ₁ V)
    (h₂ : ∀ W, ∑ m, K.rd f (t₀, W) (t₀, m) * ψ₂ m = ψ₂ W) (V W : K.ι X) :
    ∑ Y₁, ∑ Y₂, K.rd (f ⊗ₘ f) (t₀, K.pt X X V W) (t₀, K.pt X X Y₁ Y₂) * (ψ₁ Y₁ * ψ₂ Y₂) = ψ₁ V * ψ₂ W := by
  have hr : K.act (f ▷ X) := K.act_whiskerRight hX hf
  have hl : K.act (X ◁ f) := K.act_whiskerLeft hX hf
  have hd : f ⊗ₘ f = (f ▷ X) ≫ (X ◁ f) := tensorHom_def f f
  -- the first factor at `t₀`
  have s1 : ∀ c : K.ι (X ⊗ X), ∑ Y₁, ∑ Y₂, K.rd (f ▷ X) (t₀, c) (t₀, K.pt X X Y₁ Y₂) * (ψ₁ Y₁ * ψ₂ Y₂) =
      ψ₁ (K.tens X X c).1 * ψ₂ (K.tens X X c).2 := by
    intro c
    simp only [K.rd_whiskerRight hX hf, K.tens_pt]
    have e : ∀ Y₁, ∑ Y₂, K.rd f (t₀, (K.tens X X c).1) (t₀, Y₁) *
        (if (K.tens X X c).2 = Y₂ then 1 else 0) * (ψ₁ Y₁ * ψ₂ Y₂) =
        K.rd f (t₀, (K.tens X X c).1) (t₀, Y₁) * ψ₁ Y₁ * ψ₂ (K.tens X X c).2 := by
      intro Y₁
      rw [Finset.sum_eq_single (K.tens X X c).2 (fun b _ hb => by simp [Ne.symm hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [ite_true]
      ring
    rw [Finset.sum_congr rfl fun Y₁ _ => e Y₁, ← Finset.sum_mul, h₁]
  -- the second factor read past the first word
  have s2 : ∀ m₁ m₂, K.rd (X ◁ f) (t₀, K.pt X X V W) (t₀, K.pt X X m₁ m₂) =
      ∑ z, ∑ s, ∑ s', star (K.pass X (z, s) (t₀, V)) * K.rd f (s, W) (s', m₂) * K.pass X (z, s') (t₀, m₁) := by
    intro m₁ m₂
    rw [K.rd_whiskerLeft hX hf]
    simp only [K.tens_pt]
  have e1 : ∀ Y₁ Y₂, K.rd (f ⊗ₘ f) (t₀, K.pt X X V W) (t₀, K.pt X X Y₁ Y₂) * (ψ₁ Y₁ * ψ₂ Y₂) =
      ∑ c, K.rd (X ◁ f) (t₀, K.pt X X V W) (t₀, c) *
        (K.rd (f ▷ X) (t₀, c) (t₀, K.pt X X Y₁ Y₂) * (ψ₁ Y₁ * ψ₂ Y₂)) := by
    intro Y₁ Y₂
    rw [hd, K.rd_comp_pt hr hl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
  have e2 : ∑ Y₁, ∑ Y₂, K.rd (f ⊗ₘ f) (t₀, K.pt X X V W) (t₀, K.pt X X Y₁ Y₂) * (ψ₁ Y₁ * ψ₂ Y₂) =
      ∑ c, K.rd (X ◁ f) (t₀, K.pt X X V W) (t₀, c) * (ψ₁ (K.tens X X c).1 * ψ₂ (K.tens X X c).2) := by
    simp only [e1]
    rw [(Finset.sum_congr rfl fun Y₁ _ => Finset.sum_comm).trans Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← s1 c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y₁ _ => by rw [Finset.mul_sum]
  -- the first vector passed by the points
  have e3 : ∀ m₂, ∑ m₁, K.rd (X ◁ f) (t₀, K.pt X X V W) (t₀, K.pt X X m₁ m₂) * ψ₁ m₁ =
      ∑ z, star (K.pass X (z, t₀) (t₀, V)) * K.rd f (t₀, W) (t₀, m₂) * ψ₁ z := by
    intro m₂
    simp only [s2, Finset.sum_mul]
    have hc : ∀ (F : K.ι X → K.ι X → K.Pt → K.Pt → ℂ), ∑ a, ∑ b, ∑ c, ∑ d, F a b c d =
        ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
      intro F
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [hc (fun m₁ z s s' => star (K.pass X (z, s) (t₀, V)) * K.rd f (s, W) (s', m₂) *
      K.pass X (z, s') (t₀, m₁) * ψ₁ m₁)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h3 : ∀ s s', ∑ m₁, star (K.pass X (z, s) (t₀, V)) * K.rd f (s, W) (s', m₂) *
        K.pass X (z, s') (t₀, m₁) * ψ₁ m₁ = star (K.pass X (z, s) (t₀, V)) * K.rd f (s, W) (s', m₂) *
        (if s' = t₀ then ψ₁ z else 0) := by
      intro s s'
      rw [← hfix s' z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m₁ _ => by ring
    simp only [h3, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single t₀ (fun s _ hs => by rw [K.rd_diag hf (s, W) (t₀, m₂) hs, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
  calc ∑ Y₁, ∑ Y₂, K.rd (f ⊗ₘ f) (t₀, K.pt X X V W) (t₀, K.pt X X Y₁ Y₂) * (ψ₁ Y₁ * ψ₂ Y₂)
      = ∑ m₂, (∑ m₁, K.rd (X ◁ f) (t₀, K.pt X X V W) (t₀, K.pt X X m₁ m₂) * ψ₁ m₁) * ψ₂ m₂ := by
        rw [e2, K.sum_tens X X, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp only [K.tens_pt]
        ring
    _ = ∑ m₂, (∑ z, star (K.pass X (z, t₀) (t₀, V)) * ψ₁ z) * (K.rd f (t₀, W) (t₀, m₂) * ψ₂ m₂) := by
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [e3 m₂, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = ψ₁ V * ψ₂ W := by
        rw [← Finset.mul_sum, h₂]
        have e := hfix t₀ V
        simp only [ite_true] at e
        simp only [hherm]
        rw [e]

/-- Moving the innermost of three sums outward. -/
theorem ptSum3_inner_out {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- Moving the two outer of four sums inward. -/
alias ptSum4_swap := SymPlGH.Shared.ptSum4_swap

/-- **The cut of the points arriving at `t₀` past a juxtaposition** (Lemma 13.19: successive passages): if `A ◁ g` reads
at `t` as the cut past `A ⊗ B` and `g` reads at every point `s` as the cut past `B`, the cut past `A ⊗ B` is the sum
over the points `s` reached past `A` of the cut past `A` arriving at `s` beside the cut past `B` from `s`. -/
theorem passCut_tensor {A B : C} (hA : K.wire A) {g : B ⟶ B} (hg : K.act g) (t₀ t : K.Pt)
    (hgr : ∀ s y y', K.rd g (s, y) (s, y') = K.passCut B t₀ s y y')
    (hAB : ∀ y y', K.rd (A ◁ g) (t, y) (t, y') = K.passCut (A ⊗ B) t₀ t y y') (a a' : K.ι A) (b b' : K.ι B) :
    K.passCut (A ⊗ B) t₀ t (K.pt A B a b) (K.pt A B a' b') =
      ∑ s, K.passCut A s t a a' * K.passCut B t₀ s b b' := by
  rw [← hAB, K.rd_whiskerLeft hA hg]
  simp only [K.tens_pt]
  have e : ∀ z s, ∑ s', star (K.pass A (z, s) (t, a)) * K.rd g (s, b) (s', b') * K.pass A (z, s') (t, a') =
      star (K.pass A (z, s) (t, a)) * K.passCut B t₀ s b b' * K.pass A (z, s) (t, a') := by
    intro z s
    rw [Finset.sum_eq_single s (fun s' _ hs' => by rw [K.rd_diag hg (s, b) (s', b') (Ne.symm hs'), mul_zero,
      zero_mul]) (fun h => absurd (Finset.mem_univ _) h), hgr]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [passCut, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- **A passage read at a point other than `t₀` vanishes between a row arriving at `t₀` and a column whose code part
never reaches `t₀`** (Lemmas 15.16 and 15.17; the positions at the right ends commute with every map): if the cuts of
`A ⊗ L` and `L ⊗ A` arriving at `t₀` factor through the points reached past the first word and `g` commutes with
them, a row functional `ρ₁ ⊗ ρ₂` arriving at `t₀` past `L` and fixed past `A` at `t₀`, against a column `ψ ⊗ φ` with
`φ` reaching `t₀` only from `t₀` and `ψ` never reaching `t₀` from `t`, reads `0`. -/
theorem rd_off_pin_eq_zero {A L : C} {g : A ⊗ L ⟶ L ⊗ A} (hg : K.act g) {pAL : A ⊗ L ⟶ A ⊗ L}
    {pLA : L ⊗ A ⟶ L ⊗ A} (hpAL : K.act pAL) (hpLA : K.act pLA) (hcomm : pAL ≫ g = g ≫ pLA) (t₀ t : K.Pt)
    (hAL : ∀ a w a' w', K.rd pAL (t, K.pt A L a w) (t, K.pt A L a' w') =
      ∑ s, K.passCut A s t a a' * K.passCut L t₀ s w w')
    (hLA : ∀ x v x' v', K.rd pLA (t, K.pt L A x v) (t, K.pt L A x' v') =
      ∑ s, K.passCut L s t x x' * K.passCut A t₀ s v v')
    (ρ₁ : K.ι L → ℂ) (ρ₂ : K.ι A → ℂ) (ψ : K.ι A → ℂ) (φ : K.ι L → ℂ)
    (hρ₁ : ∀ s x', ∑ x, ρ₁ x * K.passCut L s t x x' = if s = t₀ then ρ₁ x' else 0)
    (hρ₂ : ∀ v', ∑ v, ρ₂ v * K.passCut A t₀ t₀ v v' = ρ₂ v')
    (hψ : ∀ a', ∑ a, K.passCut A t₀ t a' a * ψ a = 0)
    (hφ : ∀ s w', ∑ w, K.passCut L t₀ s w' w * φ w = if s = t₀ then φ w' else 0) :
    ∑ x, ∑ v, ∑ a, ∑ w, ρ₁ x * ρ₂ v * K.rd g (t, K.pt L A x v) (t, K.pt A L a w) * (ψ a * φ w) = 0 := by
  -- the row functional is fixed by the cut of `L ⊗ A`
  have hrow : ∀ x' v', ∑ x, ∑ v, ρ₁ x * ρ₂ v * K.rd pLA (t, K.pt L A x v) (t, K.pt L A x' v') = ρ₁ x' * ρ₂ v' := by
    intro x' v'
    have e : ∀ x v, ρ₁ x * ρ₂ v * K.rd pLA (t, K.pt L A x v) (t, K.pt L A x' v') =
        ∑ s, (ρ₁ x * K.passCut L s t x x') * (ρ₂ v * K.passCut A t₀ s v v') := by
      intro x v
      rw [hLA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [e]
    rw [ptSum3_inner_out]
    simp only [← Finset.sum_mul_sum, hρ₁, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hρ₂]
  -- the column is killed by the cut of `A ⊗ L`
  have hcol : ∀ a' w', ∑ a, ∑ w, K.rd pAL (t, K.pt A L a' w') (t, K.pt A L a w) * (ψ a * φ w) = 0 := by
    intro a' w'
    have e : ∀ a w, K.rd pAL (t, K.pt A L a' w') (t, K.pt A L a w) * (ψ a * φ w) =
        ∑ s, (K.passCut A s t a' a * ψ a) * (K.passCut L t₀ s w' w * φ w) := by
      intro a w
      rw [hAL, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    simp only [e]
    rw [ptSum3_inner_out]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.sum_mul_sum, hφ]
    by_cases hs : s = t₀
    · subst hs
      rw [hψ, zero_mul]
    · simp only [hs, ite_false, mul_zero]
  -- the row functional read through `g`
  set G : K.ι (A ⊗ L) → ℂ := fun c => ∑ x, ∑ v, ρ₁ x * ρ₂ v * K.rd g (t, K.pt L A x v) (t, c) with hG
  have key : ∀ col, ∑ x, ∑ v, ρ₁ x * ρ₂ v * K.rd g (t, K.pt L A x v) (t, col) =
      ∑ c, G c * K.rd pAL (t, c) (t, col) := by
    intro col
    have h2 : ∀ r, ∑ c, K.rd pLA (t, r) (t, c) * K.rd g (t, c) (t, col) =
        ∑ c, K.rd g (t, r) (t, c) * K.rd pAL (t, c) (t, col) := by
      intro r
      rw [← K.rd_comp_pt hg hpLA, ← K.rd_comp_pt hpAL hg, hcomm]
    have h1 : ∑ x, ∑ v, ρ₁ x * ρ₂ v * ∑ c, K.rd pLA (t, K.pt L A x v) (t, c) * K.rd g (t, c) (t, col) =
        ∑ x, ∑ v, ρ₁ x * ρ₂ v * K.rd g (t, K.pt L A x v) (t, col) := by
      have e : ∀ x v, ρ₁ x * ρ₂ v * ∑ c, K.rd pLA (t, K.pt L A x v) (t, c) * K.rd g (t, c) (t, col) =
          ∑ c, ρ₁ x * ρ₂ v * K.rd pLA (t, K.pt L A x v) (t, c) * K.rd g (t, c) (t, col) := by
        intro x v
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      simp only [e]
      rw [ptSum3_inner_out]
      simp only [← Finset.sum_mul]
      rw [K.sum_tens L A]
      exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun v' _ => by rw [hrow x' v']
    rw [← h1]
    simp only [h2, hG, Finset.mul_sum, Finset.sum_mul]
    rw [ptSum3_inner_out]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun v _ => by ring
  rw [ptSum4_swap]
  have e3 : ∀ a w, ∑ x, ∑ v, ρ₁ x * ρ₂ v * K.rd g (t, K.pt L A x v) (t, K.pt A L a w) * (ψ a * φ w) =
      ∑ c, G c * (K.rd pAL (t, c) (t, K.pt A L a w) * (ψ a * φ w)) := by
    intro a w
    simp only [← Finset.sum_mul]
    rw [key, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [e3]
  rw [ptSum3_inner_out]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [← Finset.mul_sum]
  have hc : c = K.pt A L (K.tens A L c).1 (K.tens A L c).2 := by simp [pt]
  rw [hc, hcol, mul_zero]

/-- **A column `ψ ⊗ φ` read through `f ▷ Z` at `t₀`, with `ψ` fixed by `f` at `t₀`.** -/
theorem rd_whiskerRight_col {X Z : C} (hZ : K.wire Z) {f : X ⟶ X} (hf : K.act f) (t₀ : K.Pt) (ψ : K.ι X → ℂ)
    (φ : K.ι Z → ℂ) (h : ∀ V, ∑ m, K.rd f (t₀, V) (t₀, m) * ψ m = ψ V) (c : K.ι (X ⊗ Z)) :
    ∑ V, ∑ w, K.rd (f ▷ Z) (t₀, c) (t₀, K.pt X Z V w) * (ψ V * φ w) = ψ (K.tens X Z c).1 * φ (K.tens X Z c).2 := by
  simp only [K.rd_whiskerRight hZ hf, K.tens_pt]
  have e : ∀ V, ∑ w, K.rd f (t₀, (K.tens X Z c).1) (t₀, V) * (if (K.tens X Z c).2 = w then 1 else 0) *
      (ψ V * φ w) = K.rd f (t₀, (K.tens X Z c).1) (t₀, V) * ψ V * φ (K.tens X Z c).2 := by
    intro V
    rw [Finset.sum_eq_single (K.tens X Z c).2 (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true]
    ring
  rw [Finset.sum_congr rfl fun V _ => e V, ← Finset.sum_mul, h]

/-- **A column `ψ ⊗ φ` read through `X ◁ g` at `t₀`**, when the points pass `ψ` from `t₀` back to `t₀` only and
that return block is self-adjoint: `ψ ⊗ g_(t₀) φ`. -/
theorem rd_whiskerLeft_col {X Z Z' : C} (hX : K.wire X) {g : Z ⟶ Z'} (hg : K.act g) (t₀ : K.Pt) (ψ : K.ι X → ℂ)
    (φ : K.ι Z → ℂ) (hfix : ∀ s z, ∑ m, K.pass X (z, s) (t₀, m) * ψ m = if s = t₀ then ψ z else 0)
    (hherm : ∀ z V, star (K.pass X (z, t₀) (t₀, V)) = K.pass X (V, t₀) (t₀, z)) (c : K.ι (X ⊗ Z')) :
    ∑ V, ∑ w, K.rd (X ◁ g) (t₀, c) (t₀, K.pt X Z V w) * (ψ V * φ w) =
      ψ (K.tens X Z' c).1 * ∑ w, K.rd g (t₀, (K.tens X Z' c).2) (t₀, w) * φ w := by
  simp only [K.rd_whiskerLeft hX hg, K.tens_pt, Finset.sum_mul]
  have hc5 : ∀ (F : K.ι X → K.ι Z → K.ι X → K.Pt → K.Pt → ℂ),
      ∑ V, ∑ w, ∑ z, ∑ s, ∑ s', F V w z s s' = ∑ z, ∑ s, ∑ s', ∑ w, ∑ V, F V w z s s' := by
    intro F
    rw [ptSum3_inner_out (fun V w z => ∑ s, ∑ s', F V w z s s')]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ptSum4_swap (fun V w s s' => F V w z s s')]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm
  rw [hc5]
  have e1 : ∀ z s s', ∑ w, ∑ V, star (K.pass X (z, s) (t₀, (K.tens X Z' c).1)) *
      K.rd g (s, (K.tens X Z' c).2) (s', w) * K.pass X (z, s') (t₀, V) * (ψ V * φ w) =
      star (K.pass X (z, s) (t₀, (K.tens X Z' c).1)) * (∑ w, K.rd g (s, (K.tens X Z' c).2) (s', w) * φ w) *
        (if s' = t₀ then ψ z else 0) := by
    intro z s s'
    rw [← hfix s' z]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun V _ => by ring
  simp only [e1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : ∀ z, ∑ s, star (K.pass X (z, s) (t₀, (K.tens X Z' c).1)) *
      (∑ w, K.rd g (s, (K.tens X Z' c).2) (t₀, w) * φ w) * ψ z =
      star (K.pass X (z, t₀) (t₀, (K.tens X Z' c).1)) *
        (∑ w, K.rd g (t₀, (K.tens X Z' c).2) (t₀, w) * φ w) * ψ z := by
    intro z
    rw [Finset.sum_eq_single t₀ (fun s _ hs => by
        rw [Finset.sum_eq_zero fun w _ => by rw [K.rd_diag hg _ _ hs, zero_mul], mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
  simp only [e2, hherm]
  have e3 := hfix t₀ (K.tens X Z' c).1
  simp only [ite_true] at e3
  rw [← e3, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- **A matrix followed by the reading of an actual map, contracted against a column at `t₀`**, reads the column
through the map at `t₀`. -/
theorem mul_rd_col {X Z : C} {f : X ⟶ Z} (hf : K.act f) (t₀ : K.Pt) {Rw : Type} (A : Matrix Rw (K.Pt × K.ι Z) ℂ)
    (r : Rw) (G : K.ι X → ℂ) :
    ∑ x, (A * K.rd f) r (t₀, x) * G x = ∑ m, A r (t₀, m) * ∑ x, K.rd f (t₀, m) (t₀, x) * G x := by
  have e1 : ∑ x, (A * K.rd f) r (t₀, x) * G x = ∑ s, ∑ m, ∑ x, A r (s, m) * K.rd f (s, m) (t₀, x) * G x := by
    simp only [Matrix.mul_apply, K.sum_pair, Finset.sum_mul]
    exact (ptSum3_inner_out (fun s m x => A r (s, m) * K.rd f (s, m) (t₀, x) * G x)).symm
  rw [e1, Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun x _ => by
      rw [K.rd_diag hf (s, m) (t₀, x) hs, mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **The reading of an actual map at `t₀` followed by a matrix, at a row of `t₀`**, passes through the point `t₀`
only. -/
theorem rd_mul_row {X Z : C} {f : X ⟶ Z} (hf : K.act f) (t₀ : K.Pt) {Cl : Type}
    (B : Matrix (K.Pt × K.ι X) Cl ℂ) (a : K.ι Z) (c : Cl) :
    (K.rd f * B) (t₀, a) c = ∑ m, K.rd f (t₀, a) (t₀, m) * B (t₀, m) c := by
  rw [Matrix.mul_apply, K.sum_pair, Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun m _ => by
      rw [K.rd_diag hf (t₀, a) (s, m) (Ne.symm hs), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
