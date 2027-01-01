module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.WordGraded
public import SymPlGH.Algebra.Super.FactorAlgebra

/-!
# The graded embedding of a site into the operators of a word

See Lemmas 15.21 and 10.8.

The graded embedding `embedAt w p` of the operators of the site at position `p` into the operators of
the spin space of the word `w` is a graded unital `*`-algebra embedding (`embedAt_mul`, `embedAt_add`,
`embedAt_smul`, `embedAt_conjTranspose`, `embedAt_isHom`, `embedAt_grading`, `embedAt_injective`),
and embeddings at different positions supercommute (`embedAt_comm`). On `t :: w` the embedding at
the first position is `x ⊗ 1` (`embedAt_cons_zero`) and at the later positions it is the twist
`1 ⊗ Y₀ + Γ_t ⊗ Y₁` of the embedding into `w` (`embedAt_cons_succ`, `twistUp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped Kronecker
open GradedDensity (SpinIdx tot)
open Structure ShiftClock
open Algebra.Super (IsHom evenPart oddPart gradingOp)

variable {S : SiteAlphabet}

/-- The parity of the spin basis vectors of a word, as a function on index tuples. -/
abbrev wpar (w : List (Fin S.types)) : SpinIdx S w → ZMod 2 := tot

/-- The grading operator of a word. -/
abbrev wgr (w : List (Fin S.types)) : Matrix (SpinIdx S w) (SpinIdx S w) ℂ := gradingOp (wpar w)

/-! ### Kronecker products of homogeneous matrices -/

/-- The Kronecker product of homogeneous matrices is homogeneous of the summed degree. -/
theorem isHom_kron {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {pa : α → ZMod 2} {pb : β → ZMod 2} {ea eb : ZMod 2} {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : IsHom pa ea A) (hB : IsHom pb eb B) :
    IsHom (fun ab : α × β => pa ab.1 + pb ab.2) (ea + eb) (A ⊗ₖ B) := by
  intro a b h
  rw [kronecker_apply] at h
  have h1 := hA _ _ (left_ne_zero_of_mul h)
  have h2 := hB _ _ (right_ne_zero_of_mul h)
  simp only
  linear_combination h1 + h2

/-- The parity powers are even. -/
theorem gradPow_isHom (t : Fin S.types) (e : ZMod 2) : IsHom (sitePar S t) 0 (gradPow t e) := by
  intro a b h
  rw [gradPow, diagonal_apply] at h
  split_ifs at h with hab
  · subst hab; rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · exact absurd rfl h

/-- The grading power at exponent one squares to the identity. -/
theorem gradPow_one_mul_self (t : Fin S.types) : gradPow t 1 * gradPow t 1 = 1 := by
  rw [gradPow_mul, show (1 : ZMod 2) + 1 = 0 by decide, gradPow_zero]

/-- The grading power at exponent one is the grading operator. -/
theorem gradPow_one_eq (t : Fin S.types) : gradPow t 1 = gradingOp (sitePar S t) := by
  rw [gradPow, gradingOp]
  congr 1; funext a; rw [one_mul]; rfl

/-- The parity powers are self-adjoint. -/
theorem gradPow_herm (t : Fin S.types) (e : ZMod 2) : (gradPow t e)ᴴ = gradPow t e := by
  rw [gradPow, diagonal_conjTranspose]
  congr 1; funext a; exact Algebra.Super.star_sgn _

/-- The word grading of `t :: w` is the site grading tensored with the word grading of `w`. -/
theorem wgr_cons (t : Fin S.types) (w : List (Fin S.types)) :
    wgr (t :: w) = gradPow t 1 ⊗ₖ wgr w := by
  rw [wgr, gradingOp, wgr, gradingOp, gradPow, diagonal_kronecker_diagonal]
  congr 1; funext a
  rw [one_mul, ← Algebra.Super.sgn_add]
  rfl

/-! ### Parts of products -/

/-- Even and odd parts of a product: the even part is `even·even + odd·odd` and the odd part is
    `even·odd + odd·even`. -/
theorem evenPart_mul {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}
    (Y Z : Matrix n n ℂ) :
    evenPart par (Y * Z) = evenPart par Y * evenPart par Z + oddPart par Y * oddPart par Z ∧
      oddPart par (Y * Z) = evenPart par Y * oddPart par Z + oddPart par Y * evenPart par Z := by
  have h00 : IsHom par 0 (evenPart par Y * evenPart par Z) := by
    simpa using (Algebra.Super.isHom_evenPart Y).mul (Algebra.Super.isHom_evenPart Z)
  have h11 : IsHom par 0 (oddPart par Y * oddPart par Z) := by
    have := (Algebra.Super.isHom_oddPart (par := par) Y).mul (Algebra.Super.isHom_oddPart Z)
    rwa [show (1 : ZMod 2) + 1 = 0 by decide] at this
  have h01 : IsHom par 1 (evenPart par Y * oddPart par Z) := by
    simpa using (Algebra.Super.isHom_evenPart Y).mul (Algebra.Super.isHom_oddPart Z)
  have h10 : IsHom par 1 (oddPart par Y * evenPart par Z) := by
    simpa using (Algebra.Super.isHom_oddPart Y).mul (Algebra.Super.isHom_evenPart Z)
  have e : evenPart par Y * evenPart par Z + oddPart par Y * oddPart par Z +
      (evenPart par Y * oddPart par Z + oddPart par Y * evenPart par Z) =
      evenPart par (Y * Z) + oddPart par (Y * Z) := by
    rw [Algebra.Super.evenPart_add_oddPart]
    conv_rhs => rw [← Algebra.Super.evenPart_add_oddPart (par := par) Y,
      ← Algebra.Super.evenPart_add_oddPart (par := par) Z]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  have := Algebra.Super.isHom_unique (h00.add h11) (h01.add h10)
    (Algebra.Super.isHom_evenPart _) (Algebra.Super.isHom_oddPart _) e
  exact ⟨this.1.symm, this.2.symm⟩

/-! ### The twist to a longer word -/

/-- The twist `Y ↦ 1 ⊗ Y₀ + Γ_t ⊗ Y₁` from the operators of `w` to those of `t :: w`. -/
def twistUp (t : Fin S.types) {w : List (Fin S.types)} (Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    Matrix (SpinIdx S (t :: w)) (SpinIdx S (t :: w)) ℂ :=
  (1 : SiteMat S t) ⊗ₖ evenPart (wpar w) Y + gradPow t 1 ⊗ₖ oddPart (wpar w) Y

variable (t : Fin S.types) {w : List (Fin S.types)}

/-- For a homogeneous `Y`, the twisted lift is the parity power tensored with `Y`. -/
theorem twistUp_hom {e : ZMod 2} {Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ} (hY : IsHom (wpar w) e Y) :
    twistUp t Y = gradPow t e ⊗ₖ Y := by
  rw [twistUp, hY.evenPart_eq, hY.oddPart_eq]
  rcases Algebra.Super.zmod2_cases e with rfl | rfl
  · simp [gradPow_zero]
  · simp [show (1 : ZMod 2) ≠ 0 by decide]

/-- The twisted lift is additive. -/
theorem twistUp_add (Y Z : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    twistUp t (Y + Z) = twistUp t Y + twistUp t Z := by
  simp only [twistUp, Algebra.Super.evenPart_add, Algebra.Super.oddPart_add, kronecker_add]
  abel

/-- The twisted lift is homogeneous. -/
theorem twistUp_smul (c : ℂ) (Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    twistUp t (c • Y) = c • twistUp t Y := by
  simp only [twistUp, Algebra.Super.evenPart_smul, Algebra.Super.oddPart_smul, kronecker_smul,
    smul_add]

/-- The twisted lift is multiplicative. -/
theorem twistUp_mul (Y Z : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    twistUp t (Y * Z) = twistUp t Y * twistUp t Z := by
  obtain ⟨he, ho⟩ := evenPart_mul (par := wpar w) Y Z
  simp only [twistUp, he, ho, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, gradPow_one_mul_self, kronecker_add]
  abel

/-- The twisted lift of the identity is the identity. -/
theorem twistUp_one : twistUp t (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) = 1 := by
  rw [twistUp_hom t Algebra.Super.isHom_one, gradPow_zero, one_kronecker_one]

/-- The twisted lift commutes with conjugate transpose. -/
theorem twistUp_conjTranspose (Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    (twistUp t Y)ᴴ = twistUp t Yᴴ := by
  have he : (evenPart (wpar w) Y)ᴴ = evenPart (wpar w) Yᴴ := by
    rw [evenPart, evenPart, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
      conjTranspose_mul, Algebra.Super.gradingOp_herm, Matrix.mul_assoc]
    simp
  have ho : (oddPart (wpar w) Y)ᴴ = oddPart (wpar w) Yᴴ := by
    rw [oddPart, oddPart, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_mul, Algebra.Super.gradingOp_herm, Matrix.mul_assoc]
    simp
  rw [twistUp, twistUp, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, gradPow_herm, he, ho]

/-- The twisted lift of a homogeneous matrix is homogeneous of the same degree. -/
theorem twistUp_isHom {e : ZMod 2} {Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ}
    (hY : IsHom (wpar w) e Y) : IsHom (wpar (t :: w)) e (twistUp t Y) := by
  rw [twistUp_hom t hY]
  have := isHom_kron (gradPow_isHom t e) hY
  rwa [zero_add] at this

/-- The twisted lift is injective. -/
theorem twistUp_injective [Nonempty (Fin (S.spin t))] {Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ}
    (h : twistUp t Y = 0) : Y = 0 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Fin (S.spin t)))
  ext b c
  have e := congrFun (congrFun h (a, b)) (a, c)
  simp only [twistUp, Matrix.add_apply, kronecker_apply, one_apply_eq, one_mul, gradPow,
    diagonal_apply_eq, Matrix.zero_apply] at e
  rw [← Algebra.Super.evenPart_add_oddPart (par := wpar w) Y, Matrix.add_apply, Matrix.zero_apply]
  rw [Algebra.Super.evenPart_apply, Algebra.Super.oddPart_apply] at e ⊢
  rcases Algebra.Super.zmod2_cases (wpar w b + wpar w c) with h0 | h1
  · simp [h0] at e ⊢; exact e
  · simp [h1] at e ⊢
    rcases Algebra.Super.zmod2_cases (S.parity t a.val) with h | h
    · simp [h, Algebra.Super.sgn_zero] at e; exact e
    · simp [h, Algebra.Super.sgn_one] at e; exact e

/-! ### The embedding at the first and the later positions -/

/-- The graded embedding at the first site of `t :: w` is `x ⊗ₖ 1`. -/
theorem embedAt_cons_zero (x : SiteMat S t) :
    embedAt (t :: w) 0 x = x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) := by
  unfold embedAt
  change embedH (t :: w) 0 0 (natMat (evenPart (sitePar S t) x)) +
      embedH (t :: w) 0 1 (natMat (oddPart (sitePar S t) x)) = _
  rw [embedH_cons_zero, embedH_cons_zero, ← add_kronecker, Algebra.Super.evenPart_add_oddPart]

/-- The graded embedding at slot `p` of a homogeneous site matrix is homogeneous of the same
    degree. -/
theorem embedH_isHom : ∀ (w : List (Fin S.types)) (p : Fin w.length) (e d : ZMod 2)
    (x : SiteMat S w[p]), IsHom (sitePar S w[p]) d x →
      IsHom (wpar w) d (embedH w p e (natMat x))
  | [], p, _, _, _, _ => Fin.elim0 p
  | t :: w, p, e, d, x, hx => by
    induction p using Fin.cases with
    | zero =>
      have e1 : embedH (t :: w) 0 e (natMat x) = (x : SiteMat S t) ⊗ₖ
          (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) := embedH_cons_zero t w e x
      change IsHom (wpar (t :: w)) d (embedH (t :: w) 0 e (natMat x))
      rw [e1]
      have := isHom_kron (pa := sitePar S t) hx (Algebra.Super.isHom_one (par := wpar w))
      rw [add_zero] at this
      exact this
    | succ p =>
      change IsHom (wpar (t :: w)) d (embedH (t :: w) (p + 1) e (natMat (x : SiteMat S w[p])))
      rw [embedH_cons_succ]
      have := isHom_kron (gradPow_isHom t e) (embedH_isHom w p e d x hx)
      rw [zero_add] at this
      exact this

/-- The graded embedding at a later site of `t :: w` is the twisted lift of the embedding into `w`. -/
theorem embedAt_cons_succ (p : Fin w.length) (y : SiteMat S w[p]) :
    embedAt (t :: w) p.succ y = twistUp t (embedAt w p y) := by
  have h0 := embedH_isHom w p 0 0 _ (Algebra.Super.isHom_evenPart (par := sitePar S w[p]) y)
  have h1 := embedH_isHom w p 1 1 _ (Algebra.Super.isHom_oddPart (par := sitePar S w[p]) y)
  unfold embedAt
  change embedH (t :: w) (p + 1) 0 (natMat (evenPart (sitePar S w[p]) y)) +
      embedH (t :: w) (p + 1) 1 (natMat (oddPart (sitePar S w[p]) y)) = _
  rw [embedH_cons_succ, embedH_cons_succ, twistUp_add, twistUp_hom t h0, twistUp_hom t h1]

/-! ### The embedding is a graded `*`-algebra embedding -/

section Zero

variable {w : List (Fin S.types)}

/-- Embedding at the first slot is additive. -/
theorem embedAt_zero_add (x y : SiteMat S t) :
    embedAt (t :: w) 0 (x + y) = embedAt (t :: w) 0 x + embedAt (t :: w) 0 y := by
  rw [embedAt_cons_zero t (x + y), embedAt_cons_zero t x, embedAt_cons_zero t y, add_kronecker]

/-- Embedding at the first slot commutes with scalar multiplication. -/
theorem embedAt_zero_smul (c : ℂ) (x : SiteMat S t) :
    embedAt (t :: w) 0 (c • x) = c • embedAt (t :: w) 0 x := by
  rw [embedAt_cons_zero t (c • x), embedAt_cons_zero t x, smul_kronecker]

/-- Embedding at the first slot is multiplicative. -/
theorem embedAt_zero_mul (x y : SiteMat S t) :
    embedAt (t :: w) 0 (x * y) = embedAt (t :: w) 0 x * embedAt (t :: w) 0 y := by
  rw [embedAt_cons_zero t (x * y), embedAt_cons_zero t x, embedAt_cons_zero t y,
    ← mul_kronecker_mul, Matrix.one_mul]

/-- Embedding at the first slot commutes with conjugate transpose. -/
theorem embedAt_zero_conjTranspose (x : SiteMat S t) :
    (embedAt (t :: w) 0 x)ᴴ = embedAt (t :: w) 0 xᴴ := by
  rw [embedAt_cons_zero t x]
  erw [embedAt_cons_zero t xᴴ]
  rw [conjTranspose_kronecker, conjTranspose_one]

/-- Embedding at the first slot preserves homogeneity and degree. -/
theorem embedAt_zero_isHom {d : ZMod 2} {x : SiteMat S t} (hx : IsHom (sitePar S t) d x) :
    IsHom (wpar (t :: w)) d (embedAt (t :: w) 0 x) := by
  rw [embedAt_cons_zero t x]
  have := isHom_kron (pa := sitePar S t) hx (Algebra.Super.isHom_one (par := wpar w))
  rw [add_zero] at this
  exact this

/-- Conjugating an embedding at the first slot by the word grading is the embedding of the
    site-graded conjugate. -/
theorem embedAt_zero_grading (x : SiteMat S t) :
    wgr (t :: w) * embedAt (t :: w) 0 x * wgr (t :: w) =
      embedAt (t :: w) 0 (gradingOp (sitePar S t) * x * gradingOp (sitePar S t)) := by
  rw [embedAt_cons_zero t x, embedAt_cons_zero t (gradingOp (sitePar S t) * x *
      gradingOp (sitePar S t)), wgr_cons, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Algebra.Super.gradingOp_mul_self, gradPow_one_eq]

/-- Embedding at the first slot is injective. -/
theorem embedAt_zero_injective [Nonempty (SpinIdx S w)] {x : SiteMat S t}
    (hx : embedAt (t :: w) 0 x = 0) : x = 0 := by
  rw [embedAt_cons_zero t x] at hx
  obtain ⟨b0⟩ := (inferInstance : Nonempty (SpinIdx S w))
  ext a b
  have := congrFun (congrFun hx (a, b0)) (b, b0)
  simpa [kronecker_apply] using this

/-- The parity power supercommutes with homogeneous site matrices. -/
theorem gradPow_comm {d : ZMod 2} {x : SiteMat S t} (hx : IsHom (sitePar S t) d x) (e : ZMod 2) :
    gradPow t e * x = Algebra.Super.sgn (e * d) • (x * gradPow t e) := by
  refine Matrix.ext fun a b => ?_
  rw [gradPow, diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases h : x a b = 0
  · simp [h]
  · have hab := hx a b h
    have : S.parity t a.val = d + S.parity t b.val := by
      change sitePar S t a + sitePar S t b = d at hab
      change sitePar S t a = d + sitePar S t b
      have h2 : (2 : ZMod 2) = 0 := by decide
      linear_combination hab - sitePar S t b * h2
    rw [this, mul_add, Algebra.Super.sgn_add]
    ring

end Zero

/-- The graded embedding is additive. -/
theorem embedAt_add : ∀ (w : List (Fin S.types)) (p : Fin w.length) (x y : SiteMat S w[p]),
    embedAt w p (x + y) = embedAt w p x + embedAt w p y
  | [], p => Fin.elim0 p
  | t :: w, p => by
    induction p using Fin.cases with
    | zero => exact fun x y => embedAt_zero_add t x y
    | succ p =>
      intro x y
      rw [embedAt_cons_succ, embedAt_cons_succ, embedAt_cons_succ, embedAt_add w p, twistUp_add]

/-- The graded embedding is homogeneous. -/
theorem embedAt_smul : ∀ (w : List (Fin S.types)) (p : Fin w.length) (c : ℂ) (x : SiteMat S w[p]),
    embedAt w p (c • x) = c • embedAt w p x
  | [], p => Fin.elim0 p
  | t :: w, p => by
    induction p using Fin.cases with
    | zero => exact fun c x => embedAt_zero_smul t c x
    | succ p =>
      intro c x
      rw [embedAt_cons_succ, embedAt_cons_succ, embedAt_smul w p, twistUp_smul]

/-- The graded embedding is multiplicative. -/
theorem embedAt_mul : ∀ (w : List (Fin S.types)) (p : Fin w.length) (x y : SiteMat S w[p]),
    embedAt w p (x * y) = embedAt w p x * embedAt w p y
  | [], p => Fin.elim0 p
  | t :: w, p => by
    induction p using Fin.cases with
    | zero => exact fun x y => embedAt_zero_mul t x y
    | succ p =>
      intro x y
      rw [embedAt_cons_succ, embedAt_cons_succ, embedAt_cons_succ, embedAt_mul w p, twistUp_mul]

/-- The graded embedding commutes with adjoints. -/
theorem embedAt_conjTranspose : ∀ (w : List (Fin S.types)) (p : Fin w.length) (x : SiteMat S w[p]),
    (embedAt w p x)ᴴ = embedAt w p xᴴ
  | [], p => Fin.elim0 p
  | t :: w, p => by
    induction p using Fin.cases with
    | zero => exact fun x => embedAt_zero_conjTranspose t x
    | succ p =>
      intro x
      rw [embedAt_cons_succ, embedAt_cons_succ, twistUp_conjTranspose, embedAt_conjTranspose w p]

/-- The graded embedding preserves degree. -/
theorem embedAt_isHom' : ∀ (w : List (Fin S.types)) (p : Fin w.length) {d : ZMod 2}
    {x : SiteMat S w[p]}, IsHom (sitePar S w[p]) d x → IsHom (wpar w) d (embedAt w p x) := by
  intro w
  induction w with
  | nil => intro p; exact Fin.elim0 p
  | cons t w ih =>
    intro p
    induction p using Fin.cases with
    | zero => exact fun hx => embedAt_zero_isHom t hx
    | succ p =>
      intro d x hx
      rw [embedAt_cons_succ]
      exact twistUp_isHom t (ih p hx)

/-- Conjugating a twisted lift by the word grading is the twisted lift of the graded conjugate. -/
theorem twistUp_grading {w : List (Fin S.types)} {Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ} :
    wgr (t :: w) * twistUp t Y * wgr (t :: w) = twistUp t (wgr w * Y * wgr w) := by
  have hom : ∀ (e : ZMod 2) (Z : Matrix (SpinIdx S w) (SpinIdx S w) ℂ), IsHom (wpar w) e Z →
      wgr (t :: w) * twistUp t Z * wgr (t :: w) = twistUp t (wgr w * Z * wgr w) := by
    intro e Z hZ
    have hZ' : IsHom (wpar w) e (wgr w * Z * wgr w) := by
      rw [hZ.conj]; exact hZ.smul _
    rw [twistUp_hom t hZ, twistUp_hom t hZ', wgr_cons, ← mul_kronecker_mul, ← mul_kronecker_mul,
      gradPow_mul, gradPow_mul, show (1 : ZMod 2) + e + 1 = e by
        rw [add_comm, ← add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, zero_add]]
  conv_lhs => rw [← Algebra.Super.evenPart_add_oddPart (par := wpar w) Y]
  rw [twistUp_add, Matrix.mul_add, Matrix.add_mul, hom 0 _ (Algebra.Super.isHom_evenPart Y),
    hom 1 _ (Algebra.Super.isHom_oddPart Y), ← twistUp_add, ← Matrix.add_mul, ← Matrix.mul_add,
    Algebra.Super.evenPart_add_oddPart]

variable {t} in
/-- Homogeneous matrices embedded at the first slot and at a later slot graded-commute. -/
theorem embedAt_comm_zero_succ (t : Fin S.types) {w : List (Fin S.types)} (q : Fin w.length) {d e : ZMod 2}
    {x : SiteMat S t} {y : SiteMat S w[q]} (hx : IsHom (sitePar S t) d x)
    (hy : IsHom (sitePar S w[q]) e y) :
    embedAt (t :: w) 0 x * embedAt (t :: w) q.succ y =
      Algebra.Super.sgn (d * e) • (embedAt (t :: w) q.succ y * embedAt (t :: w) 0 x) := by
  rw [embedAt_cons_zero t x, embedAt_cons_succ, twistUp_hom t (embedAt_isHom' w q hy),
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    gradPow_comm t hx e, smul_kronecker, smul_smul, mul_comm e d, Algebra.Super.sgn_mul_self,
    one_smul]


/-- The graded embedding intertwines the grading operators. -/
theorem embedAt_grading : ∀ (w : List (Fin S.types)) (p : Fin w.length) (x : SiteMat S w[p]),
    wgr w * embedAt w p x * wgr w =
      embedAt w p (gradingOp (sitePar S w[p]) * x * gradingOp (sitePar S w[p]))
  | [], p => Fin.elim0 p
  | t :: w, p => by
    induction p using Fin.cases with
    | zero => exact fun x => embedAt_zero_grading t x
    | succ p =>
      intro x
      rw [embedAt_cons_succ, embedAt_cons_succ, twistUp_grading, embedAt_grading w p]
      rfl

/-- The graded embedding into a nonempty word is injective. -/
theorem embedAt_injective : ∀ (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (p : Fin w.length)
    (x : SiteMat S w[p]), embedAt w p x = 0 → x = 0
  | [], _, p => Fin.elim0 p
  | t :: w, hne, p => by
    obtain ⟨⟨a0, b0⟩⟩ := hne
    have : Nonempty (SpinIdx S w) := ⟨b0⟩
    have : Nonempty (Fin (S.spin t)) := ⟨a0⟩
    induction p using Fin.cases with
    | zero => exact fun x hx => embedAt_zero_injective t hx
    | succ p =>
      intro x hx
      rw [embedAt_cons_succ] at hx
      exact embedAt_injective w p x (twistUp_injective t hx)

/-- Embeddings at distinct sites supercommute Lemma 15.21. -/
theorem embedAt_comm : ∀ (w : List (Fin S.types)) (p q : Fin w.length), p ≠ q → ∀ (d e : ZMod 2)
    (x : SiteMat S w[p]) (y : SiteMat S w[q]), IsHom (sitePar S w[p]) d x →
    IsHom (sitePar S w[q]) e y →
    embedAt w p x * embedAt w q y = Algebra.Super.sgn (d * e) • (embedAt w q y * embedAt w p x)
  | [], p => Fin.elim0 p
  | t :: w, p => by
    induction p using Fin.cases with
    | zero =>
      intro q hpq
      induction q using Fin.cases with
      | zero => exact absurd rfl hpq
      | succ q => exact fun d e x y hx hy => embedAt_comm_zero_succ t q hx hy
    | succ p =>
      intro q hpq
      induction q using Fin.cases with
      | zero =>
        intro d e x y hx hy
        rw [embedAt_comm_zero_succ t p hy hx, smul_smul, mul_comm e d, Algebra.Super.sgn_mul_self,
          one_smul]
      | succ q =>
        intro d e x y hx hy
        have hpq' : p ≠ q := fun h => hpq (by rw [h])
        rw [embedAt_cons_succ, embedAt_cons_succ, ← twistUp_mul, embedAt_comm w p q hpq' d e x y hx hy,
          twistUp_smul, twistUp_mul]

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
