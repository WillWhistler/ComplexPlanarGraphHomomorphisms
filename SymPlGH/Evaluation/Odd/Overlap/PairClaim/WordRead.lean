module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordFactor
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.ComplexReading
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteFrames
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WordAlgebra
public import SymPlGH.Evaluation.Odd.Overlap.Labelled.BlockModulus

/-!
# Reading word tensors as operators on the spin space of the word

Theorem 15.22 (the density on the product of the sites of the block
is an actual rank-one projection).

The complex coordinates of a vector of a word `w` (one matrix unit per site) are read as an operator
on the spin space of `w` by the graded identification `opOf` (the coordinate at the matrix unit of
`a`, `b` with the sign `(-1)^{τ(a,b)}`), with inverse `vecOfC`; the Hilbert–Schmidt form is the
coordinate dot product (`dot_vecOfC`). The tensor product of site vectors is read as the ordered
product of their graded embeddings (`opOf_pureVec`), and the tensor product of site maps
(`kronAll`) acts on it site by site (`kronAll_mulVec_pureVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot unitOf rowsOf colsOf tauI)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure ShiftClock
open Algebra.Super (IsHom evenPart oddPart gradingOp)

variable {S : SiteAlphabet}

/-! ### The graded identification -/

/-- The operator of a vector of a word under the graded identification. -/
def opOf {w : List (Fin S.types)} (v : WordSiteIdx S w → ℂ) : Matrix (SpinIdx S w) (SpinIdx S w) ℂ :=
  fun a b => Algebra.Super.sgn (tauI a b) * v (unitOf a b)

/-- The vector of an operator under the graded identification. -/
def vecOfC {w : List (Fin S.types)} (X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    WordSiteIdx S w → ℂ :=
  fun y => Algebra.Super.sgn (tauI (rowsOf y) (colsOf y)) * X (rowsOf y) (colsOf y)

/-- The square of a sign is one. -/
theorem sgn_mul_self' (e : ZMod 2) : Algebra.Super.sgn e * Algebra.Super.sgn e = 1 :=
  Algebra.Super.sgn_mul_self e

/-- The operator of the vectorization of `X` is `X`. -/
theorem opOf_vecOfC {w : List (Fin S.types)} (X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    opOf (vecOfC X) = X := by
  ext a b
  simp only [opOf, vecOfC, GradedDensity.rowsOf_unitOf, GradedDensity.colsOf_unitOf, ← mul_assoc,
    sgn_mul_self', one_mul]

/-- The vectorization of the operator of `v` is `v`. -/
theorem vecOfC_opOf {w : List (Fin S.types)} (v : WordSiteIdx S w → ℂ) : vecOfC (opOf v) = v := by
  funext y
  simp only [vecOfC, opOf, ← mul_assoc, sgn_mul_self', one_mul, GradedDensity.unitOf_rowsOf_colsOf]

/-- Reading as an operator is additive. -/
theorem opOf_add {w : List (Fin S.types)} (v u : WordSiteIdx S w → ℂ) :
    opOf (v + u) = opOf v + opOf u := by
  ext a b; simp [opOf, mul_add]

/-- Reading as an operator is homogeneous. -/
theorem opOf_smul {w : List (Fin S.types)} (c : ℂ) (v : WordSiteIdx S w → ℂ) :
    opOf (c • v) = c • opOf v := by
  ext a b; simp [opOf]; ring

/-- Vectorization of operators is additive. -/
theorem vecOfC_add {w : List (Fin S.types)} (X Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    vecOfC (X + Y) = vecOfC X + vecOfC Y := by
  funext y; simp [vecOfC, mul_add]

/-- Vectorization of operators is homogeneous. -/
theorem vecOfC_smul {w : List (Fin S.types)} (c : ℂ) (X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    vecOfC (c • X) = c • vecOfC X := by
  funext y; simp [vecOfC]; ring

/-- The graded identification as a linear equivalence. -/
def opEquiv (w : List (Fin S.types)) :
    (WordSiteIdx S w → ℂ) ≃ₗ[ℂ] Matrix (SpinIdx S w) (SpinIdx S w) ℂ where
  toFun := opOf
  invFun := vecOfC
  map_add' := opOf_add
  map_smul' := opOf_smul
  left_inv := vecOfC_opOf
  right_inv := opOf_vecOfC

/-- A sum over the indices of a word splits as a double sum over spin indices. -/
theorem sum_wordSiteIdx {w : List (Fin S.types)} (f : WordSiteIdx S w → ℂ) :
    ∑ y, f y = ∑ a : SpinIdx S w, ∑ b : SpinIdx S w, f (unitOf a b) :=
  SymPlGH.Evaluation.Odd.Overlap.LabelledProd.sum_unitOf ..

/-- Each parity sign is real. -/
alias star_sgn' := SymPlGH.Algebra.Super.star_sgn

/-- **The coordinate dot product is the Hilbert–Schmidt form.** -/
theorem dot_vecOfC {w : List (Fin S.types)} (X Y : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    star (vecOfC X) ⬝ᵥ vecOfC Y = (Xᴴ * Y).trace := by
  rw [dotProduct, sum_wordSiteIdx, trace]
  simp only [diag, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.star_apply, vecOfC, GradedDensity.rowsOf_unitOf, GradedDensity.colsOf_unitOf,
    star_mul', star_sgn']
  rw [mul_mul_mul_comm, sgn_mul_self', one_mul]

/-! ### Tensor products of site vectors -/

/-- The operator at the first site of a family of site operators on `t :: w`. -/
def headOf {t : Fin S.types} {w : List (Fin S.types)}
    (x : (p : Fin (t :: w).length) → SiteMat S (t :: w)[p]) : SiteMat S t := x 0

/-- The operators at the later sites. -/
def tailOf {t : Fin S.types} {w : List (Fin S.types)}
    (x : (p : Fin (t :: w).length) → SiteMat S (t :: w)[p]) : (p : Fin w.length) → SiteMat S w[p] :=
  fun p => x p.succ

/-- The tensor product of operators of the sites of a word, as a vector of the word. -/
def pureVec : (w : List (Fin S.types)) → ((p : Fin w.length) → SiteMat S w[p]) →
    WordSiteIdx S w → ℂ
  | [], _ => fun _ => 1
  | _ :: w, x => fun y => headOf x y.1.1 y.1.2 * pureVec w (tailOf x) y.2

/-- Recursion for the parity exponent `tauI` over the first letter. -/
theorem tauI_cons (t : Fin S.types) {w : List (Fin S.types)} (a b : SpinIdx S (t :: w)) :
    tauI a b = S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2 := rfl

/-- A site matrix tensored with the identity, times a twisted lift, splits into even and odd parts. -/
theorem kron_twistUp (t : Fin S.types) {w : List (Fin S.types)} (x : SiteMat S t)
    (U : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    (x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)) * twistUp t U =
      x ⊗ₖ evenPart (wpar w) U + (x * gradPow t 1) ⊗ₖ oddPart (wpar w) U := by
  rw [twistUp, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- The operator of a tensor of a site matrix `x` with a vector `u` on `w` is `x ⊗ₖ 1` times the
    twisted lift of the operator of `u`. -/
theorem opOf_cons (t : Fin S.types) {w : List (Fin S.types)} (x : SiteMat S t)
    (u : WordSiteIdx S w → ℂ) :
    opOf (w := t :: w) (fun y => x y.1.1 y.1.2 * u y.2) =
      (x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)) * twistUp t (opOf u) := by
  rw [kron_twistUp]
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [Matrix.add_apply, kronecker_apply, Algebra.Super.evenPart_apply,
    Algebra.Super.oddPart_apply, gradPow, mul_diagonal, opOf, tauI_cons, Algebra.Super.sgn_add]
  split_ifs with hc
  · have h0 : tot a2 + tot b2 = 0 := hc
    simp only [GradedDensity.unitOf, h0, mul_zero, Algebra.Super.sgn_zero, one_mul, add_zero]
    ring
  · have h1 : tot a2 + tot b2 = 1 := (Algebra.Super.zmod2_cases _).resolve_left hc
    simp only [GradedDensity.unitOf, h1, mul_one, one_mul]
    ring

/-- Embedding the first site matrix at slot zero is the Kronecker product with the identity. -/
theorem embedAt_head {t : Fin S.types} {w : List (Fin S.types)}
    (x : (p : Fin (t :: w).length) → SiteMat S (t :: w)[p]) :
    embedAt (t :: w) 0 (x 0) = headOf x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :=
  embedAt_cons_zero t (headOf x)

/-- **The tensor product of site operators is the ordered product of their graded embeddings.** -/
theorem opOf_pureVec : ∀ (w : List (Fin S.types)) (x : (p : Fin w.length) → SiteMat S w[p]),
    opOf (pureVec w x) = (List.ofFn fun p => embedAt w p (x p)).prod
  | [], x => by
    ext a b
    simp [opOf, pureVec, GradedDensity.tauI, Algebra.Super.sgn_zero]
  | t :: w, x => by
    have h0 : opOf (pureVec (t :: w) x) =
        (headOf x ⊗ₖ (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ)) *
          twistUp t (opOf (pureVec w (tailOf x))) :=
      opOf_cons t (headOf x) (pureVec w (tailOf x))
    rw [h0, opOf_pureVec w, List.ofFn_succ, List.prod_cons, ← list_prod_twistUp, List.map_ofFn,
      embedAt_head]
    congr 3
    funext p
    exact (embedAt_cons_succ t p (x p.succ)).symm

/-! ### Tensor products of site maps -/

/-- The map at the first site of a family of site maps on `t :: w`. -/
def headQ {t : Fin S.types} {w : List (Fin S.types)}
    (Q : (p : Fin (t :: w).length) → Matrix (WordSiteIdx S [(t :: w)[p]]) (WordSiteIdx S [(t :: w)[p]]) ℂ) :
    Matrix (WordSiteIdx S [t]) (WordSiteIdx S [t]) ℂ := Q 0

/-- The maps at the later sites. -/
def tailQ {t : Fin S.types} {w : List (Fin S.types)}
    (Q : (p : Fin (t :: w).length) → Matrix (WordSiteIdx S [(t :: w)[p]]) (WordSiteIdx S [(t :: w)[p]]) ℂ) :
    (p : Fin w.length) → Matrix (WordSiteIdx S [w[p]]) (WordSiteIdx S [w[p]]) ℂ :=
  fun p => Q p.succ

/-- The tensor product of maps of the sites of a word. -/
def kronAll : (w : List (Fin S.types)) →
    ((p : Fin w.length) → Matrix (WordSiteIdx S [w[p]]) (WordSiteIdx S [w[p]]) ℂ) →
    Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ
  | [], _ => 1
  | _ :: w, Q => siteKron (headQ Q) (kronAll w (tailQ Q))

/-- The Kronecker product of site maps acts sitewise on pure vectors. -/
theorem kronAll_mulVec_pureVec : ∀ (w : List (Fin S.types))
    (Q : (p : Fin w.length) → Matrix (WordSiteIdx S [w[p]]) (WordSiteIdx S [w[p]]) ℂ)
    (x : (p : Fin w.length) → SiteMat S w[p]),
    kronAll w Q *ᵥ pureVec w x = pureVec w fun p => actOn (Q p) (x p)
  | [], Q, x => by
    funext y; simp [kronAll, pureVec, mulVec, dotProduct]
  | t :: w, Q, x => by
    funext y
    have ih := kronAll_mulVec_pureVec w (tailQ Q) (tailOf x)
    have e1 : (kronAll (t :: w) Q *ᵥ pureVec (t :: w) x) y =
        ∑ z1 : SiteIdx S t, ∑ z2 : WordSiteIdx S w,
          headQ Q (y.1, ()) (z1, ()) * kronAll w (tailQ Q) y.2 z2 *
            (headOf x z1.1 z1.2 * pureVec w (tailOf x) z2) := by
      rw [mulVec, dotProduct]
      exact Fintype.sum_prod_type _
    have e2 : (pureVec (t :: w) fun p => actOn (Q p) (x p)) y =
        actOn (headQ Q) (headOf x) y.1.1 y.1.2 * (kronAll w (tailQ Q) *ᵥ pureVec w (tailOf x)) y.2 := by
      rw [ih]; rfl
    rw [e1, e2, actOn, Matrix.of_apply, sum_word1, mulVec, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun z2 _ => ?_
    ring

/-- The Kronecker product of actual site maps is actual. -/
theorem kronAll_mem {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) : ∀ (w : List (Fin S.types))
    (Q : (p : Fin w.length) → Matrix (WordSiteIdx S [w[p]]) (WordSiteIdx S [w[p]]) ℂ),
    (∀ p : Fin w.length, Set.Mem (CActual C [w[p]] [w[p]]) (Q p)) → kronAll w Q ∈ CActual C w w
  | [], _, _ => CActual.one_mem C []
  | t :: w, Q, hQ => by
    have h0 : headQ Q ∈ CActual C [t] [t] := hQ 0
    exact CActual.kron_mem C h0 (kronAll_mem C w (tailQ Q) fun p => hQ p.succ)

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
