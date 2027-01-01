module

public import SymPlGH.Paper.Section15StepsBundlesCrossCompress
public import SymPlGH.Paper.Section15StepsBundlesCrossUnits
public import SymPlGH.Paper.Section15StepsBundlesPairTriple
public import SymPlGH.Paper.Section15StepsBundlesProductCross
public import SymPlGH.Even.Record.ActionReaderCoaction
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces

/-!
# Lemma 15.68: naturality of an action read through a map of the second wire

Lemma 15.68 ((5d) the labels act on the doubled wire), Lemma 15.57.

The generic algebra of the naturality of the action `υ_J` for the passages of a bundle:

* `passReaderNatural_of_compress`: an action `υ = φ (z ⊗ 1)` of a wire `Z` on a wire `Y`, read through a map
  `z : Z → S` that carries the passage `Λ` of a code through `Z` to a passage `H` through `S`, is natural for the passage
  `P` through `Y` and the line `Λ`, when `φ` is natural for `H` and `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

section Sums

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem sum4_perm (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm

theorem sum4_cycle (f : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  calc _ = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, f a b c d := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

end Sums

section Compress

variable {Y U Z S : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S]

/-- **An action read through a map of its wire is natural** (Lemma 15.68): if `z : Z → S` carries the line `Λ` to the
passage `H` through `S`, `(z ⊗ 1) Λ = H (1 ⊗ z)`, and `φ : S ⊗ Y → Y` is natural for `H` and the passage `P` through
`Y`, then the action `υ = φ (z ⊗ 1)` is natural for `P` and `Λ`. -/
theorem passReaderNatural_of_compress (P : Matrix (Y × U) (U × Y) ℂ) (Λ : Matrix (Z × U) (U × Z) ℂ)
    (z : Matrix S Z ℂ) (H : Matrix (S × U) (U × S) ℂ) (φ : Matrix Y (S × Y) ℂ) (υ : Matrix Y (Z × Y) ℂ)
    (hF : (z ⊗ₖ (1 : Matrix U U ℂ)) * Λ = H * ((1 : Matrix U U ℂ) ⊗ₖ z))
    (hυ : υ = φ * (z ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hN : ∀ (y : Y) (u u' : U) (s : S) (y' : Y), ∑ y'', P (y, u) (u', y'') * φ y'' (s, y') =
      ∑ s', ∑ y'', ∑ u'', φ y (s', y'') * P (y'', u) (u'', y') * H (s', u'') (u', s)) :
    PassReaderNatural P Λ (placeSlice υ) := by
  have hυe : ∀ y x y', υ y (x, y') = ∑ s, φ y (s, y') * z s x := by
    intro y x y'
    rw [hυ, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hb])
      (by simp)]
    simp [Matrix.kroneckerMap_apply]
  have hF' : ∀ s' u'' u' x, ∑ s, H (s', u'') (u', s) * z s x = ∑ x', z s' x' * Λ (x', u'') (u', x) := by
    intro s' u'' u' x
    have e := congrFun (congrFun hF (s', u'')) (u', x)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
    have l : ∀ x', ∑ u₀, (z ⊗ₖ (1 : Matrix U U ℂ)) (s', u'') (x', u₀) * Λ (x', u₀) (u', x) = z s' x' * Λ (x', u'') (u', x) :=
      fun x' => by
        rw [Finset.sum_eq_single u'' (fun b _ hb => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb])
          (by simp)]
        simp [Matrix.kroneckerMap_apply]
    have r : ∑ u₀, ∑ s, H (s', u'') (u₀, s) * ((1 : Matrix U U ℂ) ⊗ₖ z) (u₀, s) (u', x) =
        ∑ s, H (s', u'') (u', s) * z s x := by
      rw [Finset.sum_eq_single u' (fun b _ hb => Finset.sum_eq_zero fun s _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb]) (by simp)]
      simp [Matrix.kroneckerMap_apply]
    rw [r] at e
    rw [← e]
    exact Finset.sum_congr rfl fun x' _ => l x'
  intro a c x
  ext y y'
  simp only [passageBlock, placeSlice, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  calc ∑ y₁, P (y, a) (c, y₁) * υ y₁ (x, y')
      = ∑ s, z s x * ∑ y₁, P (y, a) (c, y₁) * φ y₁ (s, y') := by
        simp only [hυe, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y₁ _ => by ring
    _ = ∑ s, z s x * ∑ s', ∑ y'', ∑ u'', φ y (s', y'') * P (y'', a) (u'', y') * H (s', u'') (c, s) := by
        simp only [hN]
    _ = ∑ s', ∑ y'', ∑ u'', φ y (s', y'') * P (y'', a) (u'', y') * ∑ s, H (s', u'') (c, s) * z s x := by
        simp only [Finset.mul_sum]
        rw [sum4_cycle]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s', ∑ y'', ∑ u'', φ y (s', y'') * P (y'', a) (u'', y') * ∑ x', z s' x' * Λ (x', u'') (c, x) := by
        simp only [hF']
    _ = ∑ u'', ∑ x', Λ (x', u'') (c, x) * ∑ y'', υ y (x', y'') * P (y'', a) (u'', y') := by
        simp only [hυe, Finset.mul_sum, Finset.sum_mul]
        rw [sum4_perm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

end Compress

section AnchorFree

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] {U Lx : Type} [Fintype U] [DecidableEq U] [Fintype Lx] [DecidableEq Lx]

/-- **A map of strings respected by a passage, read on the free module** (Lemma 15.57, the anchor rule read on the
bundles). Let `R`, `R'` be passages of a bimodule `X` (actions `l`, `r`) through `𝒩 ⊗ T` and `𝒩 ⊗ T'`, read on the
free module as `R̲`, `R̲'` (`R (ι ⊗ 𝟙) = freeLA (1 ⊗ ι) R̲`), and `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` a map of right modules with
`R' (1 ⊗ f) = (f ⊗ 1) R`. If `f (𝟙 ⊗ t) = ∑_b r_{𝒩⊗T'}(d_b) (𝟙 ⊗ φ_b t)`, then
`∑_b (1 ⊗ r(d_b) ι) R̲' (1 ⊗ φ_b) = ∑_b (φ_b ⊗ l(d_b) ι) R̲`. -/
theorem anchor_free (P : F.Carrier Y) (P' : F.Carrier Y')
    {l r : (F.Tup sort → ℂ) → Matrix U U ℂ} (hl : IsLeftActionOf sort l)
    (hcomm : ∀ η η', l η * r η' = r η' * l η)
    (Rin : Matrix ((F.Tup sort × Y) × U) (U × (F.Tup sort × Y)) ℂ)
    (Rout : Matrix ((F.Tup sort × Y') × U) (U × (F.Tup sort × Y')) ℂ)
    (hRr : ∀ η, Rout * ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P' η) =
      ((1 : Matrix (F.Tup sort × Y') (F.Tup sort × Y') ℂ) ⊗ₖ r η) * Rout)
    (hBh : (balanceWith sort (adjRight F sort P') l)ᴴ = balanceWith sort (adjRight F sort P') l)
    (ins : Matrix U Lx ℂ) (Rb : Matrix (Y × Lx) (Lx × Y) ℂ) (Rb' : Matrix (Y' × Lx) (Lx × Y') ℂ)
    (hkey : Rin * (ins ⊗ₖ unitIns (F := F) sort Y) = freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ ins) * Rb)
    (hkey' : Rout * (ins ⊗ₖ unitIns (F := F) sort Y') =
      freeLA sort Y' P' l * ((1 : Matrix Y' Y' ℂ) ⊗ₖ ins) * Rb')
    (f : Matrix (F.Tup sort × Y') (F.Tup sort × Y) ℂ)
    (hanch : Rout * ((1 : Matrix U U ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix U U ℂ)) * Rin)
    (hfr : ∀ η, f * adjRight F sort P η = adjRight F sort P' η * f)
    {ι : Type} [Fintype ι] (dd : ι → F.Tup sort → ℂ) (φ : ι → Matrix Y' Y ℂ)
    (hw : f * unitIns (F := F) sort Y = ∑ b, adjRight F sort P' (dd b) * unitIns (F := F) sort Y' * φ b) :
    ∑ b, ((1 : Matrix Y' Y' ℂ) ⊗ₖ (r (dd b) * ins)) * Rb' * ((1 : Matrix Lx Lx ℂ) ⊗ₖ φ b) =
      ∑ b, (φ b ⊗ₖ (l (dd b) * ins)) * Rb := by
  have hrA' : IsRightActionOf sort (adjRight F sort P') := isRightActionOf_adjRight (sort := sort) P'
  -- the passage of `f`, through the anchor rule
  have h1 : Rout * (ins ⊗ₖ (f * unitIns (F := F) sort Y)) =
      freeLA sort Y' P' l * ∑ b, (φ b ⊗ₖ (l (dd b) * ins)) * Rb := by
    have e0 : ins ⊗ₖ (f * unitIns (F := F) sort Y) =
        ((1 : Matrix U U ℂ) ⊗ₖ f) * (ins ⊗ₖ unitIns (F := F) sort Y) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    have e1 : (f ⊗ₖ (1 : Matrix U U ℂ)) * freeLA sort Y P l =
        ∑ b, freeLA sort Y' P' l * (φ b ⊗ₖ l (dd b)) := by
      unfold freeLA
      rw [← Matrix.mul_assoc, balanceWith_mapL_free sort l f hfr, Matrix.mul_assoc, ← mul_kronecker_mul,
        Matrix.one_mul, hw, ← sum_kron_const, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have e : (adjRight F sort P' (dd b) * unitIns (F := F) sort Y' * φ b) ⊗ₖ (1 : Matrix U U ℂ) =
          (adjRight F sort P' (dd b) ⊗ₖ (1 : Matrix U U ℂ)) * (unitIns (F := F) sort Y' ⊗ₖ (1 : Matrix U U ℂ)) *
            (φ b ⊗ₖ (1 : Matrix U U ℂ)) := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, balanceWith_balance hrA' hl (dd b), Matrix.mul_assoc _ (_ ⊗ₖ l (dd b)),
        show ((1 : Matrix (F.Tup sort × Y') (F.Tup sort × Y') ℂ) ⊗ₖ l (dd b)) *
            (unitIns (F := F) sort Y' ⊗ₖ (1 : Matrix U U ℂ)) =
          (unitIns (F := F) sort Y' ⊗ₖ (1 : Matrix U U ℂ)) * ((1 : Matrix Y' Y' ℂ) ⊗ₖ l (dd b)) by
            rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.mul_one]]
      simp only [Matrix.mul_assoc]
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [e0, ← Matrix.mul_assoc, hanch, Matrix.mul_assoc, hkey, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1,
      Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (φ b ⊗ₖ l (dd b)), ← mul_kronecker_mul, Matrix.mul_one]
  -- the free form of `f` on the units
  have h2 : Rout * (ins ⊗ₖ (f * unitIns (F := F) sort Y)) = freeLA sort Y' P' l *
      ∑ b, ((1 : Matrix Y' Y' ℂ) ⊗ₖ (r (dd b) * ins)) * Rb' * ((1 : Matrix Lx Lx ℂ) ⊗ₖ φ b) := by
    rw [hw, ← const_kron_sum, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : ins ⊗ₖ (adjRight F sort P' (dd b) * unitIns (F := F) sort Y' * φ b) =
        ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P' (dd b)) * (ins ⊗ₖ unitIns (F := F) sort Y') *
          ((1 : Matrix Lx Lx ℂ) ⊗ₖ φ b) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have eF : ((1 : Matrix (F.Tup sort × Y') (F.Tup sort × Y') ℂ) ⊗ₖ r (dd b)) * freeLA sort Y' P' l =
        freeLA sort Y' P' l * ((1 : Matrix Y' Y' ℂ) ⊗ₖ r (dd b)) := by
      unfold freeLA
      rw [← Matrix.mul_assoc, balanceWith_commute_right (fun η => (hcomm η (dd b)).symm), Matrix.mul_assoc,
        Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_one]
    rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRr, Matrix.mul_assoc _ Rout, hkey', ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, eF]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((1 : Matrix Y' Y' ℂ) ⊗ₖ r (dd b)), ← mul_kronecker_mul, Matrix.one_mul]
  have hF := freeLA_iso sort Y' P' hl hBh
  have key := h2.symm.trans h1
  have := congrArg (fun Zm => (freeLA sort Y' P' l)ᴴ * Zm) key
  simp only [← Matrix.mul_assoc, hF, Matrix.one_mul] at this
  simpa only [Matrix.mul_assoc] using this

end AnchorFree

section SecondNumbers

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure

variable {F : CodeFamily Bool} {n : ℕ} (σ : Fin n → Bool) {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **A map of strings read at the second numbers**: the lists of `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` renumbered to the second
numbers of `𝒩 ⊗ 𝒩`, the further list beside it, `β Γ'^* (f ⊗ 1) Γ β^*`. -/
def secondNumbersMap (P : F.Carrier Y) (P' : F.Carrier Y') (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    Matrix (F.Tup (CodeFamily.appendSort σ σ) × Y') (F.Tup (CodeFamily.appendSort σ σ) × Y) ℂ :=
  renumW (blockBraid F σ σ) Y' * (longOut F σ σ P')ᴴ * (f ⊗ₖ (1 : Matrix (F.Tup σ) (F.Tup σ) ℂ)) *
    longOut F σ σ P * (renumW (blockBraid F σ σ) Y)ᴴ

theorem longOut_mul_unitIns_eq_ones (P : F.Carrier Y) :
    longOut F σ σ P * unitIns (F := F) (CodeFamily.appendSort σ σ) Y =
      pairOnesIns (F := F) σ (F.Tup σ × Y) * unitIns (F := F) σ Y := by
  rw [longOut_mul_unitIns]
  ext ⟨u, r⟩ y
  simp only [Matrix.of_apply, Matrix.mul_apply, pairOnesIns, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The adjoint of a map read at the second numbers, on the units, in the free module through the tail points**:
`(β Γ'^* (f ⊗ 1) Γ β^*)^* (𝟙 ⊗ ·) = ∑_b r(𝟙 ⊗ e_b) (𝟙 ⊗ ·) (e_b-component of c f^* (𝟙 ⊗ ·))`. -/
theorem secondNumbersMap_adj_unitIns
    (hm : ∀ z x y : F.Tup σ, F.frameMul σ z (x, y) = if x = z ∧ y = z then 1 else 0)
    (hβ : ListIso (blockBraid F σ σ)) (P : F.Carrier Y) (P' : F.Carrier Y')
    (f : Matrix (F.Tup σ × Y') (F.Tup σ × Y) ℂ) :
    (secondNumbersMap σ P P' f)ᴴ * unitIns (F := F) (CodeFamily.appendSort σ σ) Y' =
      ∑ b, adjRight F (CodeFamily.appendSort σ σ) P (tailVec F σ σ (Pi.single b 1)) *
        unitIns (F := F) (CodeFamily.appendSort σ σ) Y *
        ((pointInsR (F := F) σ Y b)ᴴ * (F.framePassage P σ * fᴴ * unitIns (F := F) σ Y')) := by
  have h := tail_free_decomposition σ hm P
  unfold secondNumbersMap
  have hk : (f ⊗ₖ (1 : Matrix (F.Tup σ) (F.Tup σ) ℂ))ᴴ = fᴴ ⊗ₖ (1 : Matrix (F.Tup σ) (F.Tup σ) ℂ) := by
    rw [conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hk]
  simp only [Matrix.mul_assoc]
  rw [renumW_adj_unitIns hβ, longOut_mul_unitIns_eq_ones, ← Matrix.mul_assoc (fᴴ ⊗ₖ _),
    kron_one_mul_pairOnesIns]
  simp only [← Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.sum_mul]

end SecondNumbers

section Blocks

variable {Y U W : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

/-- **An intertwiner of two passages intertwines their blocks**: `P (1 ⊗ φ) = (φ ⊗ 1) N` gives
`P_{a,c} φ = φ N_{a,c}`. -/
theorem blocks_of_intertwine (Pm : Matrix (Y × U) (U × Y) ℂ) (Nm : Matrix (W × U) (U × W) ℂ) (φ : Matrix Y W ℂ)
    (h : Pm * ((1 : Matrix U U ℂ) ⊗ₖ φ) = (φ ⊗ₖ (1 : Matrix U U ℂ)) * Nm) (a c : U) :
    passageBlock Pm a c * φ = φ * passageBlock Nm a c := by
  ext y w
  have e := congrFun (congrFun h (y, a)) (c, w)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at e
  simp only [passageBlock, Matrix.mul_apply]
  rw [Finset.sum_comm] at e
  simpa using e

/-- **The adjoint of an intertwiner of unitary passages intertwines them back**: `N (1 ⊗ Φ) = (Φ ⊗ 1) P` with
`P P^* = 1` and `N^* N = 1` give `P (1 ⊗ Φ^*) = (Φ^* ⊗ 1) N`. -/
theorem intertwine_adjoint (Pm : Matrix (Y × U) (U × Y) ℂ) (Nm : Matrix (W × U) (U × W) ℂ) (Φ : Matrix W Y ℂ)
    (h : Nm * ((1 : Matrix U U ℂ) ⊗ₖ Φ) = (Φ ⊗ₖ (1 : Matrix U U ℂ)) * Pm) (hP : Pm * Pmᴴ = 1)
    (hN : Nmᴴ * Nm = 1) :
    Pm * ((1 : Matrix U U ℂ) ⊗ₖ Φᴴ) = (Φᴴ ⊗ₖ (1 : Matrix U U ℂ)) * Nm := by
  have h' := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_kronecker, Matrix.conjTranspose_one] at h'
  calc Pm * ((1 : Matrix U U ℂ) ⊗ₖ Φᴴ) = Pm * ((1 : Matrix U U ℂ) ⊗ₖ Φᴴ) * (Nmᴴ * Nm) := by rw [hN, Matrix.mul_one]
    _ = Pm * (((1 : Matrix U U ℂ) ⊗ₖ Φᴴ) * Nmᴴ) * Nm := by simp only [Matrix.mul_assoc]
    _ = Pm * (Pmᴴ * (Φᴴ ⊗ₖ (1 : Matrix U U ℂ))) * Nm := by rw [h']
    _ = (Φᴴ ⊗ₖ (1 : Matrix U U ℂ)) * Nm := by rw [← Matrix.mul_assoc Pm, hP, Matrix.one_mul]

variable {Z S : Type} [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]

/-- **`passReaderNatural_of_compress` in the form of blocks**: the naturality of `φ` as an intertwiner of the blocks of
`P` with those of the passage through `S` then `Y`. -/
theorem passReaderNatural_of_compress_blocks (P : Matrix (Y × U) (U × Y) ℂ) (Λ : Matrix (Z × U) (U × Z) ℂ)
    (z : Matrix S Z ℂ) (H : Matrix (S × U) (U × S) ℂ) (φ : Matrix Y (S × Y) ℂ) (υ : Matrix Y (Z × Y) ℂ)
    (hF : (z ⊗ₖ (1 : Matrix U U ℂ)) * Λ = H * ((1 : Matrix U U ℂ) ⊗ₖ z))
    (hυ : υ = φ * (z ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hN : ∀ a c, passageBlock P a c * φ = φ * passageBlock (throughTwo H P) a c) :
    PassReaderNatural P Λ (placeSlice υ) := by
  refine passReaderNatural_of_compress P Λ z H φ υ hF hυ ?_
  intro y u u' s y'
  have e := congrFun (congrFun (hN u u') y) (s, y')
  rw [passageBlock_throughTwo] at e
  simp only [Matrix.mul_apply, passageBlock, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.mul_sum] at e
  rw [e]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun m _ => ?_
  ring

end Blocks

section ThroughTwo

variable {T O X : Type} [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X]

theorem submatrix_gram {A A' B B' : Type} [Fintype A] [Fintype A'] (Mm : Matrix A B ℂ) (e : A' ≃ A) (g : B' → B) :
    (Mm.submatrix e g)ᴴ * Mm.submatrix e g = (Mmᴴ * Mm).submatrix g g := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun a => star (Mm a (g i)) * Mm a (g j))

/-- **The passage through two wires in turn is an isometry** when both passages are. -/
theorem throughTwo_adj_mul (cT : Matrix (T × X) (X × T) ℂ) (cO : Matrix (O × X) (X × O) ℂ) (hT : cTᴴ * cT = 1)
    (hO : cOᴴ * cO = 1) : (throughTwo cT cO)ᴴ * throughTwo cT cO = 1 := by
  unfold throughTwo
  rw [submatrix_gram, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (((1 : Matrix T T ℂ) ⊗ₖ cO)ᴴ),
    conjTranspose_kronecker, Matrix.conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hO,
    Matrix.one_kronecker_one, Matrix.one_mul, submatrix_gram, conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← mul_kronecker_mul, hT, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  exact Matrix.submatrix_id_id _

end ThroughTwo

section Zeta

variable {S Y G U : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U]

/-- **The passage of a further wire `G` through `Y`, beside `S`**: `(S ⊗ G) ⊗ Y → (S ⊗ Y) ⊗ G`, `1_S ⊗ c`. -/
def besideOf (c : Matrix (Y × G) (G × Y) ℂ) : Matrix ((S × Y) × G) ((S × G) × Y) ℂ :=
  Matrix.of fun p r => if p.1.1 = r.1.1 then c (p.1.2, p.2) (r.1.2, r.2) else 0

/-- **The passage of `G` through `Y` beside `S` is natural for the passages through `S`, `Y`, `G`** when the
passages through `Y` and `G` satisfy the Yang–Baxter relation with `c`, on the blocks. -/
theorem besideOf_natural (cS : Matrix (S × U) (U × S) ℂ) (cY : Matrix (Y × U) (U × Y) ℂ)
    (τ' : Matrix (G × U) (U × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (hYB : ∀ a k, (∑ m, passageBlock cY m k ⊗ₖ passageBlock τ' a m) * c =
      c * ∑ m, passageBlock τ' m k ⊗ₖ passageBlock cY a m) (a c₀ : U) :
    passageBlock (throughTwo (throughTwo cS cY) τ') a c₀ * besideOf c =
      besideOf c * passageBlock (throughTwo (throughTwo cS τ') cY) a c₀ := by
  ext ⟨⟨s, y⟩, g⟩ ⟨⟨s₂, g₂⟩, y₂⟩
  have e : ∀ k, ∑ y₁, ∑ g₁, ∑ m, cY (y, m) (k, y₁) * τ' (g, a) (m, g₁) * c (y₁, g₁) (g₂, y₂) =
      ∑ g₁, ∑ y₁, ∑ m, c (y, g) (g₁, y₁) * (τ' (g₁, m) (k, g₂) * cY (y₁, a) (m, y₂)) := by
    intro k
    have h := congrFun (congrFun (hYB a k) (y, g)) (g₂, y₂)
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, passageBlock, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    convert h using 3
    rw [Finset.sum_comm]
  simp only [passageBlock_throughTwo, Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, besideOf,
    Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, passageBlock, mul_ite, ite_mul,
    mul_zero, zero_mul]
  rw [Finset.sum_eq_single s₂ (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single s (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  conv_lhs => rw [sum4_cycle, sum4_cycle, sum4_cycle]
  conv_rhs => rw [sum4_cycle, sum4_cycle, sum4_cycle]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc _ = cS (s, k) (c₀, s₂) * ∑ y₁, ∑ g₁, ∑ m, cY (y, m) (k, y₁) * τ' (g, a) (m, g₁) * c (y₁, g₁) (g₂, y₂) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = cS (s, k) (c₀, s₂) * ∑ g₁, ∑ y₁, ∑ m, c (y, g) (g₁, y₁) * (τ' (g₁, m) (k, g₂) * cY (y₁, a) (m, y₂)) := by
        rw [e k]
    _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Zeta

section YangBaxter

variable {Y U G : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]

/-- `τ ⊗ 1 : G ⊗ U ⊗ Y → U ⊗ G ⊗ Y`. -/
def ybM1 (τ : Matrix (U × G) (G × U) ℂ) : Matrix (U × (G × Y)) (G × (U × Y)) ℂ :=
  (τ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc U G Y).symm (Equiv.prodAssoc G U Y).symm

/-- `1 ⊗ c : U ⊗ G ⊗ Y → U ⊗ Y ⊗ G`. -/
def ybM2 (c : Matrix (Y × G) (G × Y) ℂ) : Matrix ((U × Y) × G) (U × (G × Y)) ℂ :=
  ((1 : Matrix U U ℂ) ⊗ₖ c).submatrix (Equiv.prodAssoc U Y G) id

/-- `c ⊗ 1 : G ⊗ Y ⊗ U → Y ⊗ G ⊗ U`. -/
def ybN2 (c : Matrix (Y × G) (G × Y) ℂ) : Matrix ((Y × G) × U) (G × (Y × U)) ℂ :=
  (c ⊗ₖ (1 : Matrix U U ℂ)).submatrix id (Equiv.prodAssoc G Y U).symm

/-- `1 ⊗ τ : Y ⊗ G ⊗ U → Y ⊗ U ⊗ G`. -/
def ybN3 (τ : Matrix (U × G) (G × U) ℂ) : Matrix ((Y × U) × G) ((Y × G) × U) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ τ).submatrix (Equiv.prodAssoc Y U G) (Equiv.prodAssoc Y G U)

theorem ybM1_unitary (τ : Matrix (U × G) (G × U) ℂ) (hτ : τ * τᴴ = 1) : ybM1 (Y := Y) τ * (ybM1 τ)ᴴ = 1 := by
  rw [ybM1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← mul_kronecker_mul, hτ, Matrix.mul_one, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

theorem ybN3_unitary (τ : Matrix (U × G) (G × U) ℂ) (hτ : τᴴ * τ = 1) : (ybN3 (Y := Y) τ)ᴴ * ybN3 τ = 1 := by
  rw [ybN3, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← mul_kronecker_mul, hτ, Matrix.mul_one, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

theorem yb_lhs_eq (R : Matrix (Y × U) (U × Y) ℂ) (τ : Matrix (U × G) (G × U) ℂ) (c : Matrix (Y × G) (G × Y) ℂ) :
    throughTwo R τᴴ * ((1 : Matrix U U ℂ) ⊗ₖ c) = (ybN3 τ)ᴴ * (R ⊗ₖ (1 : Matrix G G ℂ)) * ybM2 c := by
  ext ⟨⟨y, g⟩, u⟩ ⟨u₀, g₀, y₀⟩
  simp only [throughTwo, ybN3, ybM2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, star_mul', star_ite, star_one, star_zero, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul,
    Finset.mul_sum]
  simp only [@eq_comm _ y]

theorem yb_rhs_eq (R : Matrix (Y × U) (U × Y) ℂ) (τ : Matrix (U × G) (G × U) ℂ) (c : Matrix (Y × G) (G × Y) ℂ) :
    (c ⊗ₖ (1 : Matrix U U ℂ)) * throughTwo τᴴ R = ybN2 c * ((1 : Matrix G G ℂ) ⊗ₖ R) * (ybM1 τ)ᴴ := by
  ext ⟨⟨y, g⟩, u⟩ ⟨u₀, g₀, y₀⟩
  simp only [throughTwo, ybN2, ybM1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, id, star_mul', star_ite, star_one, star_zero, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The Yang–Baxter relation of a passage `R` through `Y`, a list `G` passing `U` by `τ` and `Y` by `c`, with the
list carried back**: from `(R ⊗ 1)(1 ⊗ c)(τ ⊗ 1) = (1 ⊗ τ)(c ⊗ 1)(1 ⊗ R)` and `τ` unitary,
`H_Y (1 ⊗ c) = (c ⊗ 1) H'`, `H_Y = (1 ⊗ τ^*)(R ⊗ 1)`, `H' = (1 ⊗ R)(τ^* ⊗ 1)`. -/
theorem yb_tauAdj (R : Matrix (Y × U) (U × Y) ℂ) (τ : Matrix (U × G) (G × U) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (hτ : τ * τᴴ = 1) (hτ' : τᴴ * τ = 1)
    (h : (R ⊗ₖ (1 : Matrix G G ℂ)) * (ybM2 c * ybM1 τ) = (ybN3 τ * ybN2 c) * ((1 : Matrix G G ℂ) ⊗ₖ R)) :
    throughTwo R τᴴ * ((1 : Matrix U U ℂ) ⊗ₖ c) = (c ⊗ₖ (1 : Matrix U U ℂ)) * throughTwo τᴴ R := by
  rw [yb_lhs_eq, yb_rhs_eq]
  calc (ybN3 τ)ᴴ * (R ⊗ₖ (1 : Matrix G G ℂ)) * ybM2 c
      = (ybN3 τ)ᴴ * ((R ⊗ₖ (1 : Matrix G G ℂ)) * (ybM2 c * ybM1 τ)) * (ybM1 (Y := Y) τ)ᴴ := by
        simp only [Matrix.mul_assoc]; rw [ybM1_unitary τ hτ, Matrix.mul_one]
    _ = ybN2 c * ((1 : Matrix G G ℂ) ⊗ₖ R) * (ybM1 τ)ᴴ := by
        rw [h]; simp only [← Matrix.mul_assoc]; rw [ybN3_unitary τ hτ', Matrix.one_mul]

end YangBaxter

end SymPlGH.Paper.Section15Steps
