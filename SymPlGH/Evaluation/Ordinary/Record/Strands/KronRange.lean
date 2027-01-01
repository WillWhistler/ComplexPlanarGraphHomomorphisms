module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths

/-!
# The range of the Kronecker embedding of a word at fixed outer labels

Lemmas 17.27 and 17.16 (`J` unitary onto the relative tensor product).

The Kronecker embedding of the fibre of a word at outer labels `(a, c)` is an isometry
(`kronAt_gram`); its range is spanned by the coordinate tuples fitting a label path from `a` to `c`
(`kronAt_mul_conjTranspose`): the relative tensor product exhausts the fitting tuples, because `J` is
unitary in both directions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Odd.Record
open Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- A Kronecker coordinate of a letter sits at `(a, b)` iff it is the coordinate of a fibre vector at
`(a, b)`. -/
theorem exists_totEquiv_iff (x : Fin n) (a b : J₀) (t : Fin (pdim Φ σ x)) :
    (∃ i : Φ.Idx (.letter (σ x)) a b, t = totEquiv Φ σ x ⟨(a, b), i⟩) ↔ coordLabels Φ σ x t = (a, b) := by
  constructor
  · rintro ⟨i, rfl⟩; exact coordLabels_totEquiv Φ σ x a b i
  · intro h
    obtain ⟨⟨⟨p1, p2⟩, i⟩, rfl⟩ : ∃ u, totEquiv Φ σ x u = t := ⟨_, Equiv.apply_symm_apply _ _⟩
    rw [coordLabels_totEquiv] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨i, rfl⟩

open Classical in
/-- **The letter columns at `(a, b)` resolve the coordinates of the letter at `(a, b)`.** -/
theorem letterCol_mul_star (x : Fin n) (a b : J₀) (t t' : Fin (pdim Φ σ x)) :
    ∑ i, letterCol Φ σ x a b t i * star (letterCol Φ σ x a b t' i) =
      if t = t' ∧ coordLabels Φ σ x t = (a, b) then 1 else 0 := by
  simp only [letterCol]
  by_cases h : t = t' ∧ coordLabels Φ σ x t = (a, b)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    obtain ⟨rfl, hl⟩ := h
    obtain ⟨i, rfl⟩ := (exists_totEquiv_iff Φ σ x a b _).mpr hl
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have : ¬ totEquiv Φ σ x ⟨(a, b), i⟩ = totEquiv Φ σ x ⟨(a, b), j⟩ := by
        intro e
        exact hj (eq_of_heq (Sigma.mk.inj ((totEquiv Φ σ x).injective e)).2).symm
      simp [this]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : t = totEquiv Φ σ x ⟨(a, b), i⟩
    · by_cases h2 : t' = totEquiv Φ σ x ⟨(a, b), i⟩
      · exact absurd ⟨h1.trans h2.symm, (exists_totEquiv_iff Φ σ x a b t).mp ⟨i, h1⟩⟩ h
      · simp [h2]
    · simp [h1]

/-- A coordinate tuple of `x :: v` fits a path from `a` to `c` iff its first coordinate sits at
`(a, b)` and the rest fits a path from `b` to `c`, for some `b`. -/
theorem exists_fit_cons_iff (x : Fin n) (v : List (Fin n)) (a c : J₀) (s : WordIdx (pdim Φ σ) (x :: v)) :
    (∃ p : Path J₀ (x :: v), p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ (x :: v) p s) ↔
      ∃ b, coordLabels Φ σ x s.1 = (a, b) ∧
        ∃ p' : Path J₀ v, p' 0 = b ∧ p' (Fin.last _) = c ∧ LabelsFit Φ σ v p' s.2 := by
  constructor
  · rintro ⟨p, h0, hl, h1, h2⟩
    refine ⟨p (Fin.succ 0), by rw [h1, h0], fun i => p i.succ, rfl, ?_, h2⟩
    rw [← hl]; rfl
  · rintro ⟨b, hb, p', h0, hl, hf⟩
    refine ⟨Fin.cons a p', rfl, ?_, ?_, ?_⟩
    · show (Fin.cons a p' : Fin (v.length + 1 + 1) → J₀) (Fin.last (v.length + 1)) = c
      rw [← Fin.succ_last, Fin.cons_succ, hl]
    · show coordLabels Φ σ x s.1 = (a, (Fin.cons a p' : Fin (v.length + 1 + 1) → J₀) (Fin.succ 0))
      rw [Fin.cons_succ, h0, hb]
    · have e : (fun i : Fin (v.length + 1) => (Fin.cons a p' : Fin (v.length + 1 + 1) → J₀) i.succ) = p' :=
        funext fun i => Fin.cons_succ _ _ _
      exact e ▸ hf

open Classical in
/-- **The range of the Kronecker embedding at outer labels** is spanned by the coordinate tuples
fitting a path between them. -/
theorem kronAt_mul_conjTranspose : ∀ (w : List (Fin n)) (a c : J₀),
    kronAt Φ σ w a c * (kronAt Φ σ w a c)ᴴ =
      Matrix.diagonal fun s => if ∃ p : Path J₀ w, p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s
        then 1 else 0
  | [], a, c => by
    ext s s'
    have hs : s = s' := Subsingleton.elim _ _
    subst hs
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    simp only [Matrix.conjTranspose_apply, kronAt_nil, star_one, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hcard := Φ.unit_dim a c
    by_cases hac : a = c
    · subst hac
      have hp : ∃ p : Path J₀ ([] : List (Fin n)), p 0 = a ∧ p (Fin.last _) = a ∧ LabelsFit Φ σ [] p s :=
        ⟨fun _ => a, rfl, rfl, trivial⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      simp only [ofList] at hcard ⊢
      rw [hcard]; simp
    · have hp : ¬ ∃ p : Path J₀ ([] : List (Fin n)), p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ [] p s := by
        rintro ⟨p, h0, hl, -⟩
        exact hac (h0.symm.trans hl)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      simp only [ofList] at hcard ⊢
      rw [hcard]; simp [hac]
  | x :: v, a, c => by
    rw [kronAt_cons, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (Φ.J _ _ a c), (Φ.j_unitary _ _ a c).1, Matrix.one_mul]
    ext s s'
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, kronRel, Fintype.sum_prod_type]
    have hv := kronAt_mul_conjTranspose v
    have e : ∀ b : J₀, (∑ i : Φ.Idx (.letter (σ x)) a b, ∑ j : Φ.Idx (ofList σ v) b c,
        letterCol Φ σ x a b s.1 i * kron Φ σ v s.2 ⟨(b, c), j⟩ *
          star (letterCol Φ σ x a b s'.1 i * kron Φ σ v s'.2 ⟨(b, c), j⟩)) =
        (if s.1 = s'.1 ∧ coordLabels Φ σ x s.1 = (a, b) then 1 else 0) *
          (kronAt Φ σ v b c * (kronAt Φ σ v b c)ᴴ) s.2 s'.2 := by
      intro b
      rw [← letterCol_mul_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.conjTranspose_apply, kronAt, star_mul]
      ring
    simp only [e, hv, Matrix.diagonal_apply]
    obtain ⟨s1, s2⟩ := s
    obtain ⟨s1', s2'⟩ := s'
    simp only [Prod.mk.injEq]
    by_cases hb : ∃ b, coordLabels Φ σ x s1 = (a, b)
    · obtain ⟨b, hb⟩ := hb
      rw [Finset.sum_eq_single b]
      · have hiff := exists_fit_cons_iff Φ σ x v a c (s1, s2)
        by_cases h1 : s1 = s1'
        · by_cases h2 : s2 = s2'
          · subst h1 h2
            simp only [hb, and_self, ite_true, one_mul]
            congr 1
            apply propext
            rw [hiff]
            constructor
            · intro h; exact ⟨b, hb, h⟩
            · rintro ⟨b', hb', h⟩
              have : b' = b := ((Prod.mk.inj (hb'.symm.trans hb)).2)
              exact this ▸ h
          · simp [h2]
        · simp [h1]
      · intro b' _ hb'
        have : ¬ coordLabels Φ σ x s1 = (a, b') := fun h => hb' (Prod.mk.inj (h.symm.trans hb)).2
        simp [this]
      · intro hb'; exact absurd (Finset.mem_univ b) hb'
    · have hz : ∀ b, ¬ coordLabels Φ σ x s1 = (a, b) := fun b h => hb ⟨b, h⟩
      simp only [hz, and_false, ite_false, zero_mul, Finset.sum_const_zero]
      symm
      rw [ite_eq_right_iff]
      intro _
      rw [ite_eq_right_iff]
      intro hp
      obtain ⟨b, hb', -⟩ := (exists_fit_cons_iff Φ σ x v a c (s1, s2)).mp hp
      exact absurd hb' (hz b)

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
