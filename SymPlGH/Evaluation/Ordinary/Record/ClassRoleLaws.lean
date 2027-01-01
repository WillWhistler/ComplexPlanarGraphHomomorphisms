module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueGroups

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# The role laws of the presented role matrices

See Section 17. When the class
coordinates are orthonormal (`ClassCoords.Orthonormal`: the class vectors of every sort letter are
orthonormal and every line vector is a unit vector), the product vectors of a word are orthonormal
in their classes (`wv_inner`). The presented matrix of a role, `Σ |law(cs)⟩⟨wv(input, cs)|`
(`presentedRole`), sends the product vector of its input to its law, so any coupon values equal to
the presented matrices satisfy the role laws (`roleLaws_of_presented`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement
open scoped Matrix BigOperators

variable {N : ℕ} {W : Type}
  {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := ℂ) dim n)

/-- **Orthonormal class coordinates**: the class vectors of every sort letter are orthonormal and
every line vector is a unit vector. -/
structure ClassCoords.Orthonormal : Prop where
  even : ∀ C D, ∑ i, star (cc.sort .even C i) * cc.sort .even D i = if C = D then 1 else 0
  odd : ∀ o C D, ∑ i, star (cc.sort (.odd o) C i) * cc.sort (.odd o) D i = if C = D then 1 else 0
  line : ∀ ℓ, ∑ i, star (cc.line ℓ i) * cc.line ℓ i = 1

variable {cc}

/-- **The product vectors of a word are orthonormal in their classes.** -/
theorem wv_inner (hon : cc.Orthonormal) : ∀ (w : List (CompiledLetter N)) (cs cs' : List (Fin n)),
    cs.length = sortCount w → cs'.length = sortCount w →
    ∑ i, star (wv cc w cs i) * wv cc w cs' i = if cs = cs' then 1 else 0
  | [], cs, cs', h, h' => by
    have e : cs = [] := List.length_eq_zero_iff.mp (by simpa [sortCount] using h)
    have e' : cs' = [] := List.length_eq_zero_iff.mp (by simpa [sortCount] using h')
    subst e e'
    change ∑ _x : Unit, star (1 : ℂ) * 1 = if ([] : List (Fin n)) = [] then 1 else 0
    simp
  | a :: w, cs, cs', h, h' => by
    have factor : ∑ i, star (wv cc (a :: w) cs i) * wv cc (a :: w) cs' i =
        (∑ i₁, star (letterVec cc a cs i₁) * letterVec cc a cs' i₁) *
          ∑ j, star (wv cc w (restClasses a cs) j) * wv cc w (restClasses a cs') j := by
      change ∑ i : Fin (dim (ρ.letter a)) × WordIdx dim (w.map ρ.letter),
          star (wordVec cc (a :: w) (ρ.letter a :: w.map ρ.letter) cs i) *
            wordVec cc (a :: w) (ρ.letter a :: w.map ρ.letter) cs' i = _
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wordVec_cons, wordVec_cons, star_mul']
      ring
    rw [factor]
    cases a with
    | line r d =>
      have ih := wv_inner hon w cs cs' (by simpa [sortCount] using h) (by simpa [sortCount] using h')
      simp only [letterVec, restClasses] at ih ⊢
      erw [hon.line (r, d)]
      rw [one_mul, ih]
    | even =>
      obtain ⟨C, c, rfl⟩ : ∃ C c, cs = C :: c := by
        cases cs with
        | nil => simp [sortCount] at h
        | cons C c => exact ⟨C, c, rfl⟩
      obtain ⟨C', c', rfl⟩ : ∃ C c, cs' = C :: c := by
        cases cs' with
        | nil => simp [sortCount] at h'
        | cons C c => exact ⟨C, c, rfl⟩
      have ih := wv_inner hon w c c' (by simpa [sortCount] using h) (by simpa [sortCount] using h')
      simp only [letterVec, restClasses, List.tail_cons] at ih ⊢
      rw [hon.even, ih]
      by_cases hC : C = C' <;> by_cases hc : c = c' <;> simp [hC, hc]
    | odd o =>
      obtain ⟨C, c, rfl⟩ : ∃ C c, cs = C :: c := by
        cases cs with
        | nil => simp [sortCount] at h
        | cons C c => exact ⟨C, c, rfl⟩
      obtain ⟨C', c', rfl⟩ : ∃ C c, cs' = C :: c := by
        cases cs' with
        | nil => simp [sortCount] at h'
        | cons C c => exact ⟨C, c, rfl⟩
      have ih := wv_inner hon w c c' (by simpa [sortCount] using h) (by simpa [sortCount] using h')
      simp only [letterVec, restClasses, List.tail_cons] at ih ⊢
      rw [hon.odd, ih]
      by_cases hC : C = C' <;> by_cases hc : c = c' <;> simp [hC, hc]

/-- The ket-bra sum `Σ_i |out i⟩⟨inn i|`. -/
def ketBra {ι α β : Type} [Fintype ι] (out : ι → α → ℂ) (inn : ι → β → ℂ) : Matrix α β ℂ :=
  fun a b => ∑ i, out i a * star (inn i b)

/-- For an orthonormal input family, the sum of ket-bras `ketBra out inn` sends `inn j` to `out j`. -/
theorem ketBra_mulVec {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] (out : ι → α → ℂ) (inn : ι → β → ℂ)
    (orth : ∀ i j, ∑ b, star (inn i b) * inn j b = if i = j then 1 else 0) (j : ι) :
    ketBra out inn *ᵥ inn j = out j := by
  funext a
  simp only [Matrix.mulVec, dotProduct, ketBra, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

variable (cc) (U : Fin n → Fin n → ℂ) (wt : LineLetter N → Fin n → ℂ)

open CompiledLetter in
/-- **The presented matrix of a role**: the sum over the classes of the input of the law of the
role against the product vector of the input. -/
def presentedRole : (k : CompiledRole N W) →
    Matrix (WordIdx dim ((CompiledRole.output ρ.words k).map ρ.letter))
      (WordIdx dim ((CompiledRole.input k).map ρ.letter)) ℂ
  | .root => ketBra (ι := Unit) (fun _ => ∑ C, wv cc [even] [C]) (fun _ _ => 1)
  | .copy => ketBra (fun C : Fin n => wv cc [even, even] [C, C]) (fun C => wv cc [even] [C])
  | .counit => ketBra (fun (_ : Fin n) _ => 1) (fun C => wv cc [even] [C])
  | .split o => ketBra (fun C : Fin n => wv cc [odd o, even] [C, C]) (fun C => wv cc [odd o] [C])
  | .cup o => ketBra (fun C : Fin n => wv cc [odd o, odd (!o)] [C, C]) (fun C => wv cc [even] [C])
  | .edge o => ketBra (fun C : Fin n => ∑ D, U D C • wv cc [odd o] [D]) (fun C => wv cc [odd o] [C])
  | .cap o => ketBra (fun (p : Fin n × Fin n) _ => if p.1 = p.2 then 1 else 0)
      (fun p => wv cc [odd o, odd (!o)] [p.1, p.2])
  | .evenField r => ketBra (fun C : Fin n => wt (r, false) C • wv cc [even] [C])
      (fun C => wv cc [line r false, even] [C])
  | .oddField r o => ketBra (fun C : Fin n => wt (r, !o) C • wv cc [odd o] [C])
      (fun C => wv cc [line r (!o), even] [C])
  | .oddLeaf r o => ketBra (fun (C : Fin n) _ => wt (r, o) C) (fun C => wv cc [line r o, odd o] [C])
  | .exch ℓ o => ketBra (fun C : Fin n => wv cc [odd o, ofLine ℓ] [C])
      (fun C => wv cc [ofLine ℓ, odd o] [C])
  | .swap ℓ ℓ' => ketBra (ι := Unit) (fun _ => wv cc [ofLine ℓ', ofLine ℓ] [])
      (fun _ => wv cc [ofLine ℓ, ofLine ℓ'] [])
  | .block w => ketBra (fun C : Fin n => wv cc ((ρ.words w).map ofLine ++ [even]) [C])
      (fun C => wv cc [even] [C])

variable {cc}

/-- For orthonormal class coordinates, the class vectors of a word with one sort letter are
    orthonormal. -/
theorem wv_orth₁ (hon : cc.Orthonormal) (w : List (CompiledLetter N)) (hw : sortCount w = 1)
    (C D : Fin n) : ∑ i, star (wv cc w [C] i) * wv cc w [D] i = if C = D then 1 else 0 := by
  rw [wv_inner hon w [C] [D] (by simp [hw]) (by simp [hw])]
  simp

/-- For orthonormal class coordinates, the class vector of a word with no sort letter has norm one. -/
theorem wv_orth₀ (hon : cc.Orthonormal) (w : List (CompiledLetter N)) (hw : sortCount w = 0)
    (u v : Unit) : ∑ i, star (wv cc w [] i) * wv cc w [] i = if u = v then 1 else 0 := by
  rw [wv_inner hon w [] [] (by simp [hw]) (by simp [hw])]
  simp

open CompiledLetter in
/-- **The role laws of the presented role matrices** (for Theorem 17.23): coupon values equal to the
presented matrices of orthonormal class coordinates satisfy the role laws. -/
theorem roleLaws_of_presented (hon : cc.Orthonormal)
    (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) ℂ)
    (hmat : ∀ k, roleValue mat k = presentedRole cc U wt k) :
    RoleLaws cc mat U wt where
  root := by
    rw [hmat]
    exact ketBra_mulVec (ι := Unit) _ (fun _ _ => (1 : ℂ)) (fun _ _ => by simp; rfl) ()
  copy C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [even] rfl) C
  counit C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [even] rfl) C
  split o C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [odd o] rfl) C
  cup o C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [even] rfl) C
  edge o C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [odd o] rfl) C
  cap o C D := by
    rw [hmat]
    refine ketBra_mulVec (ι := Fin n × Fin n) _ (fun p => wv cc [odd o, odd (!o)] [p.1, p.2])
      (fun p q => ?_) (C, D)
    rw [wv_inner hon _ _ _ rfl rfl]
    simp [Prod.ext_iff]
  evenField r C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [line r false, even] rfl) C
  oddField r o C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [line r (!o), even] rfl) C
  oddLeaf r o C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [line r o, odd o] rfl) C
  exch ℓ o C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [ofLine ℓ, odd o] rfl) C
  swap ℓ ℓ' := by
    rw [hmat]
    exact ketBra_mulVec (ι := Unit) _ _ (wv_orth₀ hon [ofLine ℓ, ofLine ℓ'] rfl) ()
  block w C := by
    rw [hmat]
    exact ketBra_mulVec _ _ (wv_orth₁ hon [even] rfl) C

end SymPlGH.Evaluation.Ordinary.TypedRecord
