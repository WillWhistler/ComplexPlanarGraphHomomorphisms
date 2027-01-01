module

public import SymPlGH.Paper.Section13StepsFamilyRuleStandard

/-!
# Several label wires: a closed formal diagram has the same value in both senses (Lemma 13.17)

A formal diagram of a family (`DiagramK S j k`) is an expression in the generators `GenK` built by
composition and juxtaposition; `DiagramK.eval s` is its value with `s` for the exchange. The claim of
the proof of Lemma 13.17: a formal diagram without legs has the same value for every map `s` with
`IsSymmetryK κ S s` (`DiagramK.eval_closed`), in particular for the exchange and for the passages.

The proof is the induction of the paper. A vector of standard form is `ν s_ϖ spiderK τ g` (`StdK`),
the sets of its factors carrying kinds `τ`; every layer carries a vector of standard form to one of
standard form, with a number, a permutation, sets and kinds that are the same for every `s`
(`StdK.step`). The vector `1_k` opens a new set of the kind `k`; the adjoint of `1_k` closes a set,
with the number of labels of the kind `k` if the set has that kind and zero otherwise; `cp^*` unites
two sets of one kind and gives zero for two sets of different kinds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open Equiv SymPlGH.Paper.Coordinates
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {σ : Type} [DecidableEq σ] [Fintype σ] {κ : I → σ}
  {S : Set I}

/-- **The formal diagrams of a family**: expressions in the generators, built by composition and
juxtaposition. -/
inductive DiagramK (κ : I → σ) (S : Set I) : ℕ → ℕ → Type
  | id (n : ℕ) : DiagramK κ S n n
  | gen {j k : ℕ} (g : GenK κ S j k) : DiagramK κ S j k
  | comp {j k l : ℕ} (f : DiagramK κ S j k) (g : DiagramK κ S k l) : DiagramK κ S j l
  | tensor {j k j' k' : ℕ} (f : DiagramK κ S j k) (g : DiagramK κ S j' k') : DiagramK κ S (j + j') (k + k')

/-- The value of a formal diagram, with `s` for the exchange. -/
def DiagramK.eval (s : Mat I 2 2) : {j k : ℕ} → DiagramK κ S j k → Mat I k j
  | _, _, .id n => 1
  | _, _, .gen g => genValK s g
  | _, _, .comp f g => DiagramK.eval s g * DiagramK.eval s f
  | _, _, .tensor f g => juxt (DiagramK.eval s f) (DiagramK.eval s g)

section Std

/-- A vector of standard form `ν s_ϖ spiderK τ g`; the data do not depend on `s`. -/
@[nolint unusedArguments]
structure StdK (κ : I → σ) (S : Set I) (n : ℕ) where
  n0 : ℕ
  ν : ℂ
  ϖ : Fin n0 ≃ Fin n
  g : Fin n0 → ℕ ⊕ I
  τ : ℕ → σ
  isSpider : IsSpider S g

variable {s : Mat I 2 2}

/-- The vector of standard form for the map `s`. -/
def StdK.val (hs : IsSymmetryK κ S s) {n : ℕ} (D : StdK κ S n) : Mat I n 0 :=
  D.ν • (symR hs.toSym D.ϖ * spiderK κ D.τ D.g)

/-- Transport along an equation between numbers of places. -/
def StdK.cast {n n' : ℕ} (h : n = n') (D : StdK κ S n) : StdK κ S n' :=
  ⟨D.n0, D.ν, D.ϖ.trans (finCongr h), D.g, D.τ, D.isSpider⟩

theorem StdK.cast_val (hs : IsSymmetryK κ S s) {n n' : ℕ} (h : n = n') (D : StdK κ S n) :
    (D.cast h).val hs = castOp h rfl (D.val hs) := by
  subst h
  simp only [StdK.cast, StdK.val, finCongr_refl, Equiv.trans_refl, castOp_self]
  rfl

/-- Another choice of the permutation. -/
def StdK.rechoose {n : ℕ} (D : StdK κ S n) {n0' : ℕ} (ϰ : Fin D.n0 ≃ Fin n0')
    (hϰ : IsSpider S (D.g ∘ ϰ.symm)) : StdK κ S n :=
  ⟨n0', D.ν, ϰ.symm.trans D.ϖ, D.g ∘ ϰ.symm, D.τ, hϰ⟩

theorem StdK.rechoose_val (hs : IsSymmetryK κ S s) {n : ℕ} (D : StdK κ S n) {n0' : ℕ}
    (ϰ : Fin D.n0 ≃ Fin n0') (hϰ : IsSpider S (D.g ∘ ϰ.symm)) :
    (D.rechoose ϰ hϰ).val hs = D.val hs := by
  change D.ν • (symR hs.toSym (ϰ.symm.trans D.ϖ) * spiderK κ D.τ (D.g ∘ ϰ.symm)) =
    D.ν • (symR hs.toSym D.ϖ * spiderK κ D.τ D.g)
  have hback : (D.g ∘ ϰ.symm) ∘ ϰ.symm.symm = D.g := by funext i; simp
  rw [symR_trans, Matrix.mul_assoc,
    symR_spiderK D.τ hs _ ϰ.symm _ hϰ (by rw [hback]; exact D.isSpider), hback]

/-- One generator at the places after `a` of a vector of standard form whose permutation carries
those places to the places of the generator. -/
theorem StdK.step_at {m m' a b p q : ℕ} (G : GenK κ S m m') (ν : ℂ)
    (ϰ : Fin (a + m + b) ≃ Fin (p + m + q))
    (hϰ : ∀ i, ϰ (blk a m b i) = blk p m q i) (τ : ℕ → σ) (g : Fin (a + m + b) → ℕ ⊕ I) (c : ℂ)
    (τ'' : ℕ → σ) (g'' : Fin (a + m' + b) → ℕ ⊕ I)
    (rule : ∀ (s : Mat I 2 2), IsSymmetryK κ S s →
      lay a b (genValK s G) * spiderK κ τ g = c • spiderK κ τ'' g'')
    (s : Mat I 2 2) (hs : IsSymmetryK κ S s) :
    lay p q (genValK s G) * (ν • (symR hs.toSym ϰ * spiderK κ τ g)) =
      (ν * c) • (symR hs.toSym (natural m' ϰ hϰ) * spiderK κ τ'' g'') := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, genK_natural hs G ϰ hϰ, Matrix.mul_assoc, rule s hs,
    Matrix.mul_smul, smul_smul]

/-- Normalising the place of a generator with one input. -/
theorem StdK.exists_at_one {p q : ℕ} (D : StdK κ S (p + 1 + q)) :
    ∃ (a b : ℕ) (ϰ : Fin (a + 1 + b) ≃ Fin (p + 1 + q)) (hϰ : ∀ i, ϰ (blk a 1 b i) = blk p 1 q i)
      (g : Fin (a + 1 + b) → ℕ ⊕ I), IsSpider S g ∧
        ∀ (s : Mat I 2 2) (hs : IsSymmetryK κ S s),
          D.val hs = D.ν • (symR hs.toSym ϰ * spiderK κ D.τ g) := by
  set u := D.ϖ.symm (blk p 1 q 0)
  have h : u.val + 1 + (D.n0 - u.val - 1) = D.n0 := by have := u.isLt; omega
  refine ⟨u.val, D.n0 - u.val - 1, (finCongr h).trans D.ϖ, fun i => ?_, D.g ∘ finCongr h,
    D.isSpider.comp_mono _ (fun x y hxy => hxy), fun s hs => ?_⟩
  · rw [Subsingleton.elim i 0, Equiv.trans_apply,
      show finCongr h (blk u.val 1 (D.n0 - u.val - 1) 0) = u from Fin.ext (by simp [blk]),
      Equiv.apply_symm_apply]
  · have := StdK.rechoose_val hs D (finCongr h).symm (D.isSpider.comp_mono _ (fun x y hxy => hxy))
    rw [← this]; rfl

/-- Normalising the places of a generator with two inputs. -/
theorem StdK.exists_at_two {p q : ℕ} (D : StdK κ S (p + 2 + q)) :
    ∃ (a b : ℕ) (ϰ : Fin (a + 2 + b) ≃ Fin (p + 2 + q)) (hϰ : ∀ i, ϰ (blk a 2 b i) = blk p 2 q i)
      (g : Fin (a + 2 + b) → ℕ ⊕ I), IsSpider S g ∧
        ∀ (s : Mat I 2 2) (hs : IsSymmetryK κ S s),
          D.val hs = D.ν • (symR hs.toSym ϰ * spiderK κ D.τ g) := by
  set u := D.ϖ.symm (blk p 2 q 0)
  set v := D.ϖ.symm (blk p 2 q 1)
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val (D.ϖ.symm.injective h); simp [blk] at this
  obtain ⟨θ, hθ, hadj⟩ := exists_adjacent D.g D.isSpider u v huv
  set D1 := D.rechoose θ.symm (by simpa using hθ)
  set pu := θ.symm u
  have h : pu.val + 2 + (D.n0 - pu.val - 2) = D.n0 := by have := (θ.symm v).isLt; omega
  refine ⟨pu.val, D.n0 - pu.val - 2, (finCongr h).trans D1.ϖ, fun i => ?_, D1.g ∘ finCongr h,
    D1.isSpider.comp_mono _ (fun x y hxy => hxy), fun s hs => ?_⟩
  · simp only [D1, StdK.rechoose, Equiv.symm_symm, Equiv.trans_apply]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [show finCongr h (blk pu.val 2 (D.n0 - pu.val - 2) 0) = θ.symm u from Fin.ext (by simp [blk, pu]),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [show finCongr h (blk pu.val 2 (D.n0 - pu.val - 2) 1) = θ.symm v from
          Fin.ext (by simp [blk, pu, hadj]),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have e1 := StdK.rechoose_val hs D θ.symm (by simpa using hθ)
    have e2 := StdK.rechoose_val hs D1 (finCongr h).symm (D1.isSpider.comp_mono _ (fun x y hxy => hxy))
    rw [← e1, ← e2]; rfl

/-- Kinds of fibres that do not occur do not matter. -/
theorem spiderK_update {n : ℕ} (τ : ℕ → σ) (g : Fin n → ℕ ⊕ I) (j0 : ℕ)
    (hj0 : ∀ i, g i ≠ Sum.inl j0) (k : σ) :
    spiderK κ (Function.update τ j0 k) g = spiderK κ τ g := by
  refine Matrix.ext fun y u => ?_
  simp only [spiderK, Matrix.of_apply]
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  constructor
  · intro H i j hi
    have := H i j hi
    rwa [Function.update_of_ne (fun h => hj0 i (by rw [hi, h]))] at this
  · intro H i j hi
    rw [Function.update_of_ne (fun h => hj0 i (by rw [hi, h]))]
    exact H i j hi

/-- **One layer** (the cases of the proof): one generator at adjacent places carries a vector of
standard form to one of standard form, with data that do not depend on `s`. -/
theorem StdK.step {m m' : ℕ} (G : GenK κ S m m') (p q : ℕ) (D : StdK κ S (p + m + q)) :
    ∃ D' : StdK κ S (p + m' + q), ∀ (s : Mat I 2 2) (hs : IsSymmetryK κ S s),
      lay p q (genValK s G) * D.val hs = D'.val hs := by
  cases G with
  | swap =>
    refine ⟨⟨D.n0, D.ν, D.ϖ.trans (swap (⟨p, by omega⟩ : Fin (p + 2 + q)) ⟨p + 1, by omega⟩), D.g,
      D.τ, D.isSpider⟩, fun s hs => ?_⟩
    simp only [StdK.val, genValK]
    rw [symR_trans, symR_swap hs.toSym p q rfl, castOp_self, Matrix.mul_smul, Matrix.mul_assoc]
  | ones k =>
    set j0 := fresh D.g
    refine ⟨⟨D.n0 + 1 + 0, D.ν * 1, natural (a := D.n0) (b := 0) (m := 0) 1
      (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) (fun i => i.elim0),
      snocLab D.g (Sum.inl j0), Function.update D.τ j0 k,
      isSpider_snocLab D.isSpider (fun i hi => absurd hi (fresh_ne _ i)) (fun c hc => by simp at hc)⟩,
      fun s hs => ?_⟩
    have hD : D.val hs = D.ν • (symR hs.toSym (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) *
        spiderK κ (Function.update D.τ j0 k) D.g) := by
      rw [spiderK_update D.τ D.g j0 (fun i => fresh_ne D.g i) k]; rfl
    rw [hD]
    refine StdK.step_at (GenK.ones k) D.ν (a := D.n0) (b := 0)
      (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) (fun i => i.elim0) _ D.g 1 _ _
      (fun s hs => ?_) s hs
    rw [one_smul]
    conv_lhs => rw [← snocLab_skip D.g (Sum.inl j0)]
    refine lay_onesK_spiderK _ _ (fun k' hk => ?_) (snocLab_pt _ _) (Function.update_self _ _ _)
    rw [snocLab_pt] at hk
    by_contra hne
    obtain ⟨i, rfl⟩ := (eq_pt_or_skip k').resolve_left hne
    have := congrFun (snocLab_skip D.g (Sum.inl j0)) i
    simp only [Function.comp_apply] at this
    exact fresh_ne D.g i (this ▸ hk)
  | basis c hc =>
    refine ⟨⟨D.n0 + 1 + 0, D.ν * 1, natural (a := D.n0) (b := 0) (m := 0) 1
      (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) (fun i => i.elim0),
      snocLab D.g (Sum.inr c), D.τ,
      isSpider_snocLab D.isSpider (fun _ _ => by simp) (fun c' hc' => by cases hc'; exact hc)⟩,
      fun s hs => ?_⟩
    refine StdK.step_at (GenK.basis c hc) D.ν (a := D.n0) (b := 0)
      (D.ϖ : Fin (D.n0 + 0 + 0) ≃ Fin (p + 0 + q)) (fun i => i.elim0) D.τ D.g 1 _ _
      (fun s hs => ?_) s hs
    rw [one_smul]
    conv_lhs => rw [← snocLab_skip D.g (Sum.inr c)]
    exact lay_basis_spiderK _ _ (snocLab_pt _ _)
  | cp =>
    obtain ⟨a, b, ϰ, hϰ, g, hg, hD⟩ := D.exists_at_one
    refine ⟨⟨a + 2 + b, D.ν * 1, natural 2 ϰ hϰ, g ∘ collapse a b, D.τ, hg.comp_mono _ collapse_mono⟩,
      fun s hs => ?_⟩
    rw [hD s hs]
    exact StdK.step_at GenK.cp D.ν ϰ hϰ D.τ g 1 _ _
      (fun s hs => by rw [one_smul]; exact lay_cp_spiderK D.τ g) s hs
  | onesAdj k =>
    obtain ⟨a, b, ϰ, hϰ, g, hg, hD⟩ := D.exists_at_one
    refine ⟨⟨a + 0 + b, D.ν * onesKAdjCoef (κ := κ) D.τ g k, natural 0 ϰ hϰ,
      g ∘ skip a b, D.τ, hg.comp_mono _ skip_mono⟩, fun s hs => ?_⟩
    rw [hD s hs]
    have rule : ∀ (s : Mat I 2 2), IsSymmetryK κ S s →
        lay a b (genValK s (GenK.onesAdj k : GenK κ S 1 0)) * spiderK κ D.τ g =
          onesKAdjCoef (κ := κ) D.τ g k • spiderK κ D.τ (g ∘ skip a b) :=
      fun s hs => lay_onesKAdj_spiderK D.τ g k
    have := StdK.step_at (GenK.onesAdj k) D.ν ϰ hϰ D.τ g (onesKAdjCoef (κ := κ) D.τ g k) D.τ
      (g ∘ skip a b) rule s hs
    exact this
  | basisAdj c hc =>
    obtain ⟨a, b, ϰ, hϰ, g, hg, hD⟩ := D.exists_at_one
    refine ⟨⟨a + 0 + b, D.ν * basisAdjCoefK (κ := κ) D.τ g c,
      natural 0 ϰ hϰ, retag g c, D.τ, hg.retag hc⟩, fun s hs => ?_⟩
    rw [hD s hs]
    have rule : ∀ (s : Mat I 2 2), IsSymmetryK κ S s →
        lay a b (genValK s (GenK.basisAdj c hc : GenK κ S 1 0)) * spiderK κ D.τ g =
          basisAdjCoefK (κ := κ) D.τ g c • spiderK κ D.τ (retag g c) :=
      fun s hs => lay_basisAdj_spiderK D.τ g c
    have := StdK.step_at (GenK.basisAdj c hc) D.ν ϰ hϰ D.τ g (basisAdjCoefK (κ := κ) D.τ g c) D.τ
      (retag g c) rule s hs
    exact this
  | cpAdj =>
    obtain ⟨a, b, ϰ, hϰ, g, hg, hD⟩ := D.exists_at_two
    refine ⟨⟨a + 1 + b, D.ν * cpAdjCoefK (κ := κ) D.τ g, natural 1 ϰ hϰ, merge g, D.τ, hg.merge⟩,
      fun s hs => ?_⟩
    rw [hD s hs]
    have rule : ∀ (s : Mat I 2 2), IsSymmetryK κ S s →
        lay a b (genValK s (GenK.cpAdj : GenK κ S 2 1)) * spiderK κ D.τ g =
          cpAdjCoefK (κ := κ) D.τ g • spiderK κ D.τ (merge g) :=
      fun s hs => lay_cpAdj_spiderK D.τ g
    have := StdK.step_at GenK.cpAdj D.ν ϰ hϰ D.τ g (cpAdjCoefK (κ := κ) D.τ g) D.τ (merge g) rule s hs
    exact this

/-- **The induction over a formal diagram.** -/
theorem DiagramK.step : ∀ {j k : ℕ} (t : DiagramK κ S j k) (p q : ℕ) (D : StdK κ S (p + j + q)),
    ∃ D' : StdK κ S (p + k + q), ∀ (s : Mat I 2 2) (hs : IsSymmetryK κ S s),
      lay p q (t.eval s) * D.val hs = D'.val hs
  | _, _, .id n, p, q, D => ⟨D, fun s hs => by rw [DiagramK.eval, lay_one, Matrix.one_mul]⟩
  | _, _, .gen g, p, q, D => StdK.step g p q D
  | _, _, .comp f g, p, q, D => by
    obtain ⟨D1, h1⟩ := DiagramK.step f p q D
    obtain ⟨D2, h2⟩ := DiagramK.step g p q D1
    exact ⟨D2, fun s hs => by rw [DiagramK.eval, ← lay_mul, Matrix.mul_assoc, h1, h2]⟩
  | _, _, .tensor (j := j) (k := k) (j' := j') (k' := k') f g, p, q, D => by
    obtain ⟨D1, h1⟩ := DiagramK.step g (p + j) q (D.cast (n' := p + j + j' + q) (by omega))
    obtain ⟨D2, h2⟩ := DiagramK.step f p (k' + q) (D1.cast (n' := p + j + (k' + q)) (by omega))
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
      rw [StdK.cast_val, castOp_castOp]; rfl
    rw [DiagramK.eval, hsplit, ← lay_mul, Matrix.mul_assoc, eG, hDv, castOp_mul_castOp_vec, h1,
      eF, show castOp (k' := p + (j + k') + q) (by omega) rfl (D1.val hs) =
          castOp (by omega) rfl ((D1.cast (n' := p + j + (k' + q)) (by omega)).val hs)
        by rw [StdK.cast_val, castOp_castOp], castOp_mul_castOp_vec, h2, StdK.cast_val]

variable (κ) in
/-- The empty vector of standard form, the number `1`. -/
def StdK.unit (τ : ℕ → σ) : StdK κ S (0 + 0 + 0) := ⟨0, 1, Equiv.refl _, Fin.elim0, τ,
  ⟨fun i => i.elim0, fun i => i.elim0⟩⟩

theorem StdK.unit_val (τ : ℕ → σ) (hs : IsSymmetryK κ S s) :
    (StdK.unit κ τ : StdK κ S (0 + 0 + 0)).val hs = 1 := by
  show (1 : ℂ) • (symR hs.toSym (Equiv.refl (Fin 0)) * spiderK κ τ (Fin.elim0 : Fin 0 → ℕ ⊕ I)) = 1
  rw [symR_refl, Matrix.one_mul, one_smul, spiderK_zero]

theorem StdK.val_zero_places (D : StdK κ S (0 + 0 + 0)) :
    ∃ c : ℂ, ∀ (s : Mat I 2 2) (hs : IsSymmetryK κ S s), D.val hs = c • (1 : Mat I 0 0) := by
  obtain ⟨n0, ν, ϖ, g, τ, hg⟩ := D
  obtain rfl : n0 = 0 := Fin.equiv_iff_eq.mp ⟨ϖ⟩
  have : ϖ = Equiv.refl _ := Equiv.ext fun i => i.elim0
  subst this
  refine ⟨ν, fun s hs => ?_⟩
  simp only [StdK.val, symR_refl hs.toSym]
  rw [Matrix.one_mul, spiderK_zero]

/-- **A formal diagram of a family without legs has the same value for every map `s` with
`IsSymmetryK κ S s`**, in particular for the exchange and for the passages of a family. -/
theorem DiagramK.eval_closed [Nonempty σ] (t : DiagramK κ S 0 0) {s s' : Mat I 2 2}
    (hs : IsSymmetryK κ S s) (hs' : IsSymmetryK κ S s') : t.eval s = t.eval s' := by
  obtain ⟨D', h⟩ := t.step 0 0 (StdK.unit κ fun _ => Classical.arbitrary σ)
  obtain ⟨c, hc⟩ := D'.val_zero_places
  have e : ∀ (s : Mat I 2 2) (hs : IsSymmetryK κ S s), t.eval s = c • (1 : Mat I 0 0) := by
    intro s hs
    have := h s hs
    rw [StdK.unit_val, Matrix.mul_one, lay_zero_zero', castOp_self, hc s hs] at this
    exact this
  rw [e s hs, e s' hs']

end Std

end SymPlGH.Paper.StepsFamilyRule
