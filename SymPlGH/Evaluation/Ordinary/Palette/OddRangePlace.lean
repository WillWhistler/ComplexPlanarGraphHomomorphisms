module

public import SymPlGH.Evaluation.Ordinary.Palette.Tildes
public import SymPlGH.Evaluation.Ordinary.ProbeOddBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closed operator of Lemma 17.7 is a plane diagram of the library

Lemmas 17.7 and 17.9. Let `M_y(x)` be the blocks of the passage of a pair `E` over one strand, read from
the cabled four-cycle (`pairCrossM`), `j` the presenting isometry of the odd strand and
`N_(yx) = Σ_(p,q) conj j(p, y) j(q, x) M_(p₂)(q₂) M_(p₁)(q₁)` the blocks of the odd passage
(`StrandFamily.odd`). The operator `H = Σ_(y,x) M_y(x) N_(yx) N_(yx)* M_y(x)` on `E` is the reading
of a plane diagram built from the four-cycle, the split tilde `j split j*` and the nested cup and
cap:

* the passage of `E` over a tensor word is the passage over the first word followed by the passage
  over the second (`crossT`, `crossT_apply`, `crossT_rep`); over the word `pair ⊗ strand` its blocks
  are `M_(c')(c) M_(p₂)(q₂) M_(p₁)(q₁)` (`cross3_apply`);
* `Z = (s* ⊗ 1)(passage of E over pair ⊗ strand)(1 ⊗ s)`, with `s` the split tilde, is
  `(j ⊗ 1) [G] (1 ⊗ j*)` with `G_(yx) = M_y(x) N_(yx)` (`oddZ_eq`);
* the nested partial trace of `Z Z*` over the pair is `Σ_(y,x) G_(yx) G_(yx)* = H`
  (`trL_apply`, `trL_oddZ`), since `j` is an isometry.

Every piece is a multiple of the reading of a diagram of the library alphabet, so `H` is
(`oddRange_rep`). The diagram is plane: it is composed in series and in parallel, with adjoints
and the coherence maps, from placed rectangles only, and the trace closes the pair with the nested
cup and cap.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames PlanarHom SymPlGH
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Cross

variable {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]

/-- **The passage of `E` over a tensor word**: the passage `A` over the first word, then the
passage `B` over the second. -/
def crossT (A : Matrix (γ × ε) (ε × α) ℂ) (B : Matrix (δ × ε) (ε × β) ℂ) :
    Matrix ((γ × δ) × ε) (ε × (α × β)) ℂ :=
  (ofEquiv (Equiv.prodAssoc γ δ ε))ᴴ * (((1 : Matrix γ γ ℂ) ⊗ₖ B) *
    (ofEquiv (Equiv.prodAssoc γ ε β) * ((A ⊗ₖ (1 : Matrix β β ℂ)) *
      (ofEquiv (Equiv.prodAssoc ε α β))ᴴ)))

/-- The entries of the crossing of two passages. -/
theorem crossT_apply (A : Matrix (γ × ε) (ε × α) ℂ) (B : Matrix (δ × ε) (ε × β) ℂ)
    (y₁ : γ) (y₂ : δ) (e' e : ε) (x₁ : α) (x₂ : β) :
    crossT A B ((y₁, y₂), e') (e, (x₁, x₂)) = ∑ m, A (y₁, m) (e, x₁) * B (y₂, e') (m, x₂) := by
  simp only [crossT, ofEquiv_adj, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ofEquiv_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Equiv.symm_symm, Prod.mk.injEq, ite_and, ite_mul, mul_ite, zero_mul, mul_zero, mul_one, one_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

end Cross

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- The passage over a tensor word is represented when the two passages are. -/
theorem crossT_rep {Wα Wβ Wγ Wδ Wε : Word Unit}
    {A : Matrix (Index (fun _ : Unit => n) Wγ × Index (fun _ : Unit => n) Wε)
      (Index (fun _ : Unit => n) Wε × Index (fun _ : Unit => n) Wα) ℂ}
    {B : Matrix (Index (fun _ : Unit => n) Wδ × Index (fun _ : Unit => n) Wε)
      (Index (fun _ : Unit => n) Wε × Index (fun _ : Unit => n) Wβ) ℂ}
    (hA : LibRep Lib (X := .tensor Wε Wα) (Y := .tensor Wγ Wε) A)
    (hB : LibRep Lib (X := .tensor Wε Wβ) (Y := .tensor Wδ Wε) B) :
    LibRep Lib (X := .tensor Wε (.tensor Wα Wβ)) (Y := .tensor (.tensor Wγ Wδ) Wε) (crossT A B) :=
  ((((LibRep.assoc Wε Wα Wβ).adj.comp (hA.kron (LibRep.one Wβ))).comp
    (LibRep.assoc Wγ Wε Wβ)).comp ((LibRep.one Wγ).kron hB)).comp (LibRep.assoc Wγ Wδ Wε).adj


section Kron

variable {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]

/-- Entrywise formula for `(A ⊗ₖ 1) * X`. -/
theorem kron_one_mul_apply (A : Matrix α β ℂ) (X : Matrix (β × ε) δ ℂ) (a : α) (f : ε) (d : δ) :
    ((A ⊗ₖ (1 : Matrix ε ε ℂ)) * X) (a, f) d = ∑ b, A a b * X (b, f) d := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Entrywise formula for `X * (1 ⊗ₖ B)`. -/
theorem mul_one_kron_apply (X : Matrix δ (ε × β) ℂ) (B : Matrix β α ℂ) (d : δ) (e : ε) (a : α) :
    (X * ((1 : Matrix ε ε ℂ) ⊗ₖ B)) d (e, a) = ∑ b, X d (e, b) * B b a := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Entrywise formula for `X * (B ⊗ₖ 1)`. -/
theorem mul_kron_one_apply (X : Matrix δ (β × ε) ℂ) (B : Matrix β α ℂ) (d : δ) (a : α) (e : ε) :
    (X * (B ⊗ₖ (1 : Matrix ε ε ℂ))) d (a, e) = ∑ b, X d (b, e) * B b a := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end Kron

section Odd

variable (D : TriangleData n) (φ : Fin n → ℂ)

/-- The passage of the pair `E` over the pair word, from two passages over one strand. -/
def cross2 : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  crossT (pairCrossM D) (pairCrossM D)

/-- The passage of the pair `E` over the word `pair ⊗ strand`. -/
def cross3 :
    Matrix (((Fin n × Fin n) × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) ℂ :=
  crossT (cross2 D) (pairCrossM D)

/-- **The odd passage closed by the split tilde**: `Z = (s* ⊗ 1)(c_(E, pair ⊗ strand))(1 ⊗ s)`
from `E ⊗ pair` to `pair ⊗ E`. -/
def oddZ : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  ((splitTilde D φ)ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
    (cross3 D * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ splitTilde D φ))

/-- **The nested partial trace over the left pair**: the pair output closed onto the pair input by
the nested cup and cap. -/
def trL (W : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
    ((capTilde (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ W) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)) *
            ((nestedCupDual (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
              (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit))ᴴ)))))

/-- The entries of the left partial trace. -/
theorem trL_apply (W : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ)
    (f g : Fin n × Fin n) : trL W f g = ∑ p, W (p, f) (p, g) := by
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨g₁, g₂⟩ := g
  simp only [trL, capTilde, nestedCupDual, ofEquiv_adj, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ofEquiv_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.symm_symm, Prod.mk.injEq, ite_and, ite_mul, mul_ite, zero_mul,
    mul_zero, mul_one, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.coe_uniqueProd, Finset.univ_unique,
    Finset.sum_singleton, Equiv.uniqueProd_symm_apply]
  exact Finset.sum_comm

/-- The entries of the split tilde through the odd embedding. -/
theorem splitTilde_entry (k : (Fin n × Fin n) × Fin n) (q : Fin n × Fin n) :
    splitTilde D φ k q = oddIso D φ k.1 k.2 * star (oddIso D φ q k.2) := by
  obtain ⟨⟨a, b⟩, c⟩ := k
  simp only [splitTilde, classCopy, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_and, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- A sum over `(Fin n × Fin n) × Fin n` splits as a double sum. -/
theorem sum_split3 (F : (Fin n × Fin n) × Fin n → ℂ) : ∑ k, F k = ∑ p, ∑ c, F (p, c) :=
  Fintype.sum_prod_type _

variable {D} (S : StrandFamily (Fin n × Fin n) n)
  (hM : ∀ y x a b, S.M y x a b = pairCrossM D (y, a) (b, x))
include hM

/-- Entrywise formula for the triple crossing as a product of a host entry and a pair entry. -/
theorem cross3_apply (k : (Fin n × Fin n) × Fin n) (f e : Fin n × Fin n) (l : (Fin n × Fin n) × Fin n) :
    cross3 D (k, f) (e, l) = (S.M k.2 l.2 * S.pwb k.1 l.1) f e := by
  obtain ⟨⟨p₁, p₂⟩, c'⟩ := k
  obtain ⟨⟨q₁, q₂⟩, c⟩ := l
  simp only [cross3, cross2, crossT_apply, StrandFamily.pwb, Matrix.mul_apply, hM, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  ring

/-- **`Z = (j ⊗ 1) [G] (1 ⊗ j*)` with `G_(yx) = M_y(x) N_(yx)`.** -/
theorem oddZ_apply (p' f e q' : Fin n × Fin n) :
    oddZ D φ (p', f) (e, q') = ∑ y, ∑ x, oddIso D φ p' y * star (oddIso D φ q' x) *
      (S.M y x * S.odd (oddIso D φ) y x) f e := by
  set J := oddIso D φ
  rw [oddZ, kron_one_mul_apply]
  simp only [mul_one_kron_apply, Matrix.conjTranspose_apply, Finset.mul_sum, sum_split3,
    splitTilde_entry, cross3_apply S hM, StrandFamily.odd, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  -- left: Σ_p Σ_c' Σ_q Σ_c ; right: Σ_y Σ_x Σ_p Σ_q
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum3_rot]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [star_mul', star_star]
  ring

variable (D) in
/-- The block matrix of `G_(yx) = M_y(x) N_(yx)` from `E ⊗ strand` to `strand ⊗ E`. -/
def oddG : Matrix (Fin n × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ :=
  Matrix.of fun a b => (S.M a.1 b.2 * S.odd (oddIso D φ) a.1 b.2) a.2 b.1

/-- The closed odd operator as a product through the odd embedding and `oddG`. -/
theorem oddZ_eq : oddZ D φ = (oddIso D φ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
    (oddG D φ S * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (oddIso D φ)ᴴ)) := by
  ext ⟨p', f⟩ ⟨e, q'⟩
  rw [kron_one_mul_apply, oddZ_apply φ S hM]
  simp only [mul_one_kron_apply, oddG, Matrix.of_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

omit hM in
/-- The nested trace of a conjugate by an isometry `j ⊗ 1` is the trace over the strand. -/
theorem trL_conj {J : Matrix (Fin n × Fin n) (Fin n) ℂ} (hJ : Jᴴ * J = 1)
    (Y : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ) (f g : Fin n × Fin n) :
    trL ((J ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (Y * (J ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))ᴴ)) f g = ∑ y, Y (y, f) (y, g) := by
  rw [trL_apply, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [kron_one_mul_apply, mul_kron_one_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  have hiso : ∀ b b', ∑ p, J p b * (Y (b, f) (b', g) * star (J p b')) =
      if b' = b then Y (b, f) (b', g) else 0 := by
    intro b b'
    have h := congrFun (congrFun hJ b') b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    calc ∑ p, J p b * (Y (b, f) (b', g) * star (J p b'))
        = (∑ p, star (J p b') * J p b) * Y (b, f) (b', g) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by rw [h]; split_ifs <;> simp
  rw [Finset.sum_comm]
  simp only [fun b => Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun p b' => J p b * (Y (b, f) (b', g) * star (J p b'))), hiso, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_eq']

/-- **The nested trace of `Z Z*` over the pair is the closed operator of Lemma 17.7**,
`Σ_(y,x) M_y(x) N_(yx) N_(yx)* M_y(x)`. -/
theorem trL_oddZ (hφ : ∑ b, star (φ b) * φ b = 1) :
    trL (oddZ D φ * (oddZ D φ)ᴴ) =
      ∑ y, ∑ x, S.M y x * (S.odd (oddIso D φ) y x * (S.odd (oddIso D φ) y x)ᴴ) * S.M y x := by
  set Jl := oddIso D φ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  set Jr := (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (oddIso D φ)ᴴ
  have hJ := oddIso_isometry D hφ
  have hJr : Jr * Jrᴴ = 1 := by
    simp only [Jr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJ,
      Matrix.one_kronecker_one]
  have e : oddZ D φ * (oddZ D φ)ᴴ = Jl * ((oddG D φ S * (oddG D φ S)ᴴ) * Jlᴴ) := by
    rw [oddZ_eq φ S hM]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jr, hJr, Matrix.one_mul]
  have hG : ∀ y x, S.M y x * (S.odd (oddIso D φ) y x * (S.odd (oddIso D φ) y x)ᴴ) * S.M y x =
      (S.M y x * S.odd (oddIso D φ) y x) * (S.M y x * S.odd (oddIso D φ) y x)ᴴ := fun y x => by
    rw [Matrix.conjTranspose_mul, S.M_herm]; simp only [Matrix.mul_assoc]
  simp only [hG]
  ext f g
  rw [e, trL_conj hJ]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, oddG, Matrix.of_apply, sum_split3,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_comm

end Odd

section Rep

variable {D : TriangleData n} (ok : StructOK D Lib)
include ok

/-- The double crossing is represented in the library. -/
theorem cross2_rep :
    LibRep Lib (X := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))
      (Y := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))
      (cross2 D) :=
  crossT_rep (pairCrossM_rep ok) (pairCrossM_rep ok)

/-- The triple crossing is represented in the library. -/
theorem cross3_rep :
    LibRep Lib
      (X := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.tensor (.letter ()) (.letter ())) (.letter ())))
      (Y := .tensor (.tensor (.tensor (.letter ()) (.letter ())) (.letter ())) (.tensor (.letter ()) (.letter ())))
      (cross3 D) :=
  crossT_rep (cross2_rep ok) (pairCrossM_rep ok)

/-- If the split tilde is represented, so is the closed odd operator. -/
theorem oddZ_rep {φ : Fin n → ℂ}
    (hS : LibRep Lib (X := .tensor (.letter ()) (.letter ()))
      (Y := .tensor (.tensor (.letter ()) (.letter ())) (.letter ())) (splitTilde D φ)) :
    LibRep Lib (X := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))
      (Y := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))
      (oddZ D φ) :=
  (((LibRep.one (.tensor (.letter ()) (.letter ()))).kron hS).comp (cross3_rep ok)).comp
    (hS.adj.kron (LibRep.one (.tensor (.letter ()) (.letter ()))))

omit ok in
/-- The left partial trace of a represented map is represented. -/
theorem trL_rep (ok : StructOK D Lib)
    {W : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ}
    (hW : LibRep Lib (X := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))
      (Y := .tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ()))) W) :
    LibRep Lib (X := .tensor (.letter ()) (.letter ())) (Y := .tensor (.letter ()) (.letter ())) (trL W) :=
  ((((((LibRep.unitL (.tensor (.letter ()) (.letter ()))).adj.comp
    ((nestedCupDual_rep ok).kron (LibRep.one (.tensor (.letter ()) (.letter ()))))).comp
    (LibRep.assoc _ _ _)).comp ((LibRep.one (.tensor (.letter ()) (.letter ()))).kron hW)).comp
    (LibRep.assoc _ _ _).adj).comp ((capTilde_rep ok).kron (LibRep.one (.tensor (.letter ()) (.letter ()))))).comp
    (LibRep.unitL (.tensor (.letter ()) (.letter ())))

/-- **The closed operator of Lemma 17.7 is represented** (a multiple of the reading of a plane
diagram of the library alphabet), when the split tilde is. -/
theorem oddRange_rep {φ : Fin n → ℂ} (hφ : ∑ b, star (φ b) * φ b = 1)
    (hS : LibRep Lib (X := .tensor (.letter ()) (.letter ()))
      (Y := .tensor (.tensor (.letter ()) (.letter ())) (.letter ())) (splitTilde D φ))
    (S : StrandFamily (Fin n × Fin n) n) (hM : ∀ y x a b, S.M y x a b = pairCrossM D (y, a) (b, x)) :
    LibRep Lib (X := .tensor (.letter ()) (.letter ())) (Y := .tensor (.letter ()) (.letter ()))
      (∑ y, ∑ x, S.M y x * (S.odd (oddIso D φ) y x * (S.odd (oddIso D φ) y x)ᴴ) * S.M y x) := by
  rw [← trL_oddZ φ S hM hφ]
  exact trL_rep ok ((oddZ_rep ok hS).adj.comp (oddZ_rep ok hS))

end Rep

end SymPlGH.Evaluation.Ordinary.Palette
