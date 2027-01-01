module

public import SymPlGH.Decision.Compile.Bal.Read
public import SymPlGH.Decision.Compile.Bal.FlatE
public import SymPlGH.Decision.Spaces.Pair.BalFlat

/-!
# Letters over a reference with numbered coordinates

Section 43: finitely many letters, each a finite Hilbert bimodule over the
reference `K` with its special dagger Frobenius normalization. A `BalData` is a reference with
letters `A g` (`g : ℕ`) whose coordinates are numbered by `Fin (dim g)`. Words in these letters
have letter lists (`wflatU`): the empty word, which stands for the reference, contributes the unit
code `0`, and the letter `g` the code `g + 1`. The coordinates of a word are numbered in row-major
order (`BalData.bnum`), the reference contributing `Fin k`. The flat matrices of the balancing
projections and of the actions on the first and the last letter depend only on the letter list
(`flatP_eq`, `flatL_eq`, `flatR_eq`): the associator of the balanced products is a permutation of
the coordinates that keeps their numbers (`flatP_assoc`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile
open scoped Kronecker

/-- **Letters over a reference with numbered coordinates.** -/
structure BalData where
  /-- The reference. -/
  K : Type
  [ring : Ring K]
  [alg : Algebra ℂ K]
  [star : StarRing K]
  /-- Its special dagger Frobenius normalization. -/
  F : RefFrobenius K
  /-- The letters. -/
  A : ℕ → BimCat F
  /-- The dimensions of the letters. -/
  dim : ℕ → ℕ
  /-- The numbering of the coordinates of the letters. -/
  enum : ∀ g, (A g).bim.ι ≃ Fin (dim g)

attribute [instance] BalData.ring BalData.alg BalData.star

/-- The letter list of a word: `0` for the empty word (the reference), `g + 1` for the letter
`g`. -/
def wflatU : Word ℕ → List ℕ
  | .empty => [0]
  | .letter g => [g + 1]
  | .tensor U V => wflatU U ++ wflatU V

/-- The letter list of the empty word is `[0]`, the reference. -/
@[simp] theorem wflatU_empty : wflatU .empty = [0] := rfl
/-- The letter list of the letter `g` is `[g + 1]`. -/
@[simp] theorem wflatU_letter (g : ℕ) : wflatU (.letter g) = [g + 1] := rfl
/-- The letter list of a tensor of words is the concatenation of the letter lists. -/
@[simp] theorem wflatU_tensor (U V : Word ℕ) : wflatU (.tensor U V) = wflatU U ++ wflatU V := rfl

/-- Every word has a nonempty letter list. -/
theorem wflatU_ne_nil : ∀ W : Word ℕ, wflatU W ≠ []
  | .empty => by simp
  | .letter _ => by simp
  | .tensor U _ => by simp [wflatU_ne_nil U]

/-- The word of a single code. -/
def leafW : ℕ → Word ℕ
  | 0 => .empty
  | g + 1 => .letter g

/-- The right-nested word of a nonempty letter list. -/
def canonW : List ℕ → Word ℕ
  | [] => .empty
  | [c] => leafW c
  | c :: d :: l => .tensor (leafW c) (canonW (d :: l))

/-- The leaf word of `c` has letter list `[c]`. -/
theorem wflatU_leafW : ∀ c, wflatU (leafW c) = [c]
  | 0 => rfl
  | _ + 1 => rfl

/-- For a nonempty list `l`, the canonical word of `l` has letter list `l`. -/
theorem wflatU_canonW : ∀ l : List ℕ, l ≠ [] → wflatU (canonW l) = l
  | [], h => absurd rfl h
  | [c], _ => wflatU_leafW c
  | c :: d :: l, _ => by
    simp only [canonW, wflatU_tensor, wflatU_leafW, wflatU_canonW (d :: l) (by simp)]
    rfl

/-- The canonical word of `c :: l`, for nonempty `l`, is the tensor of the leaf of `c` with the
    canonical word of `l`. -/
theorem canonW_cons {c : ℕ} {l : List ℕ} (hl : l ≠ []) :
    canonW (c :: l) = .tensor (leafW c) (canonW l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => rfl

namespace BalData

variable (D : BalData)

/-- The sizes of the codes: `k` for the unit code. -/
def dimU : ℕ → ℕ
  | 0 => D.F.k
  | g + 1 => D.dim g

/-- The letter of code zero is the reference, of dimension `k`. -/
@[simp] theorem dimU_zero : D.dimU 0 = D.F.k := rfl
/-- Letter `g + 1` has the dimension of the `g`-th listed letter. -/
@[simp] theorem dimU_succ (g : ℕ) : D.dimU (g + 1) = D.dim g := rfl

/-- The coordinates of a word. -/
abbrev ix (W : Word ℕ) : Type := BalObj.balIx D.A W

/-- **Row-major numbering** of the coordinates of a word. -/
def bnum : (W : Word ℕ) → D.ix W ≃ Fin (szL D.dimU (wflatU W))
  | .empty => show Fin D.F.k ≃ _ from finCongr (by simp [szL])
  | .letter g => (D.enum g).trans (finCongr (by simp [szL]))
  | .tensor U V => ((bnum U).prodCongr (bnum V)).trans
      (finProdFinEquiv.trans (finCongr (szL_append _ _).symm))

/-- The numbering of the coordinates of a tensor of words is lexicographic: the pair `(x, y)` gets
    `bnum V y + size(V) · bnum U x`. -/
theorem bnum_tensor (U V : Word ℕ) (x : D.ix U) (y : D.ix V) :
    (D.bnum (.tensor U V) (x, y) : ℕ) = D.bnum V y + szL D.dimU (wflatU V) * D.bnum U x := rfl

/-- The flat reading of a map of the balanced word category. -/
def bread {X Y : BalObj D.A} (f : X ⟶ Y) : FM :=
  matE (D.bnum Y.word) (D.bnum X.word) (BalObj.bflat f)

/-- The flat reading of maps is additive. -/
theorem bflat_add {X Y : BalObj D.A} (f g : X ⟶ Y) :
    BalObj.bflat (f + g) = BalObj.bflat f + BalObj.bflat g := by
  change BalObj.bQ Y * (mat (BalObj.hom f) + mat (BalObj.hom g)) * (BalObj.bQ X)ᴴ = _
  rw [Matrix.mul_add, Matrix.add_mul]; rfl

/-- The flat reading of maps commutes with scalar multiplication. -/
theorem bflat_smul {X Y : BalObj D.A} (c : ℂ) (f : X ⟶ Y) :
    BalObj.bflat (c • f) = c • BalObj.bflat f := by
  change BalObj.bQ Y * (c • mat (BalObj.hom f)) * (BalObj.bQ X)ᴴ = _
  rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- The Kronecker product of two matrices, numbered by the coordinates of the tensor words, is the
    flat Kronecker product of the numbered matrices. -/
theorem matE_bnum_kron {U V U' V' : Word ℕ} (M : Matrix (D.ix U') (D.ix U) ℂ)
    (N : Matrix (D.ix V') (D.ix V) ℂ) :
    matE (D.bnum (.tensor U' V')) (D.bnum (.tensor U V)) (M ⊗ₖ N) =
      fkron (szL D.dimU (wflatU U')) (szL D.dimU (wflatU U)) (szL D.dimU (wflatU V'))
        (szL D.dimU (wflatU V)) (matE (D.bnum U') (D.bnum U) M) (matE (D.bnum V') (D.bnum V) N) :=
  matE_kron _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (szL_append _ _) (szL_append _ _) _ _

/-- The flat matrix of the balancing projections of a word. -/
def flatP (W : Word ℕ) : FM := matE (D.bnum W) (D.bnum W) (BalObj.bP D.A W)

/-- The flat matrix of the action of the `i`-th basis element on the first letter. -/
def flatL (W : Word ℕ) (i : ℕ) : FM :=
  if h : i < D.F.k then matE (D.bnum W) (D.bnum W) (BalObj.bL D.A W (D.F.b ⟨i, h⟩)) else 0

/-- The flat matrix of the action of the `i`-th basis element on the last letter. -/
def flatR (W : Word ℕ) (i : ℕ) : FM :=
  if h : i < D.F.k then matE (D.bnum W) (D.bnum W) (BalObj.bR D.A W (op (D.F.b ⟨i, h⟩))) else 0

/-- The flat projection of a letter list. -/
def fP (l : List ℕ) : FM := D.flatP (canonW l)
/-- The flat left action on the first letter of a list. -/
def fL (l : List ℕ) (i : ℕ) : FM := D.flatL (canonW l) i
/-- The flat right action on the last letter of a list. -/
def fR (l : List ℕ) (i : ℕ) : FM := D.flatR (canonW l) i

/-- The flat left action on a tensor word is the Kronecker product of the left action on the first
    factor with the identity. -/
theorem flatL_tensor (U V : Word ℕ) (i : ℕ) :
    D.flatL (.tensor U V) i = fkron (szL D.dimU (wflatU U)) (szL D.dimU (wflatU U))
      (szL D.dimU (wflatU V)) (szL D.dimU (wflatU V)) (D.flatL U i) (fid (szL D.dimU (wflatU V))) := by
  unfold flatL
  split_ifs with h
  · rw [← matE_one (D.bnum V)]
    exact D.matE_bnum_kron _ _
  · exact (fkron_zero_left _ _ _ _ _).symm

/-- The right action of the reference on a tensor of words is the identity on the first word
    tensored with the right action on the second. -/
theorem flatR_tensor (U V : Word ℕ) (i : ℕ) :
    D.flatR (.tensor U V) i = fkron (szL D.dimU (wflatU U)) (szL D.dimU (wflatU U))
      (szL D.dimU (wflatU V)) (szL D.dimU (wflatU V)) (fid (szL D.dimU (wflatU U))) (D.flatR V i) := by
  unfold flatR
  split_ifs with h
  · rw [← matE_one (D.bnum U)]
    exact D.matE_bnum_kron _ _
  · exact (fkron_zero_right _ _ _ _ _).symm

/-- The left action on the concatenation of two nonempty letter lists is the left action on the
    first tensored with the identity on the second. -/
theorem fL_append : ∀ (l₁ l₂ : List ℕ), l₁ ≠ [] → l₂ ≠ [] → ∀ i,
    D.fL (l₁ ++ l₂) i = fkron (szL D.dimU l₁) (szL D.dimU l₁) (szL D.dimU l₂) (szL D.dimU l₂)
      (D.fL l₁ i) (fid (szL D.dimU l₂))
  | [], _, h, _, _ => absurd rfl h
  | [c], l₂, _, h₂, i => by
    simp only [List.singleton_append, fL, canonW_cons h₂, flatL_tensor, wflatU_leafW,
      wflatU_canonW l₂ h₂]
    rfl
  | c :: d :: l, l₂, _, h₂, i => by
    have ih := fL_append (d :: l) l₂ (by simp) h₂ i
    have e : c :: d :: l ++ l₂ = c :: (d :: l ++ l₂) := rfl
    simp only [fL] at ih ⊢
    rw [e, canonW_cons (by simp), canonW_cons (l := d :: l) (by simp), flatL_tensor, flatL_tensor,
      wflatU_canonW _ (by simp), wflatU_canonW _ (by simp), wflatU_leafW]
    rw [szL_append, ← fkron_fid, fkron_assoc]
    simp only [szL_cons, szL_nil, Nat.mul_one]

/-- The right action on the concatenation of two nonempty letter lists is the identity on the first
    tensored with the right action on the second. -/
theorem fR_append : ∀ (l₁ l₂ : List ℕ), l₁ ≠ [] → l₂ ≠ [] → ∀ i,
    D.fR (l₁ ++ l₂) i = fkron (szL D.dimU l₁) (szL D.dimU l₁) (szL D.dimU l₂) (szL D.dimU l₂)
      (fid (szL D.dimU l₁)) (D.fR l₂ i)
  | [], _, h, _, _ => absurd rfl h
  | [c], l₂, _, h₂, i => by
    simp only [List.singleton_append, fR, canonW_cons h₂, flatR_tensor, wflatU_leafW,
      wflatU_canonW l₂ h₂]
  | c :: d :: l, l₂, _, h₂, i => by
    have ih := fR_append (d :: l) l₂ (by simp) h₂ i
    have e : c :: d :: l ++ l₂ = c :: (d :: l ++ l₂) := rfl
    simp only [fR] at ih ⊢
    rw [e, canonW_cons (by simp), flatR_tensor, wflatU_canonW _ (by simp), wflatU_leafW, ih,
      szL_append (d :: l) l₂, fkron_assoc, fkron_fid]
    simp only [szL_cons, szL_nil, Nat.mul_one]

/-- The left action on a word is the left action on its letter list. -/
theorem flatL_eq : ∀ (W : Word ℕ) (i : ℕ), D.flatL W i = D.fL (wflatU W) i
  | .empty, _ => rfl
  | .letter _, _ => rfl
  | .tensor U V, i => by
    rw [flatL_tensor, flatL_eq U i, wflatU_tensor,
      fL_append D _ _ (wflatU_ne_nil U) (wflatU_ne_nil V)]

/-- The right action on a word is the right action on its letter list. -/
theorem flatR_eq : ∀ (W : Word ℕ) (i : ℕ), D.flatR W i = D.fR (wflatU W) i
  | .empty, _ => rfl
  | .letter _, _ => rfl
  | .tensor U V, i => by
    rw [flatR_tensor, flatR_eq V i, wflatU_tensor,
      fR_append D _ _ (wflatU_ne_nil U) (wflatU_ne_nil V)]

end BalData

end SymPlGH.Decision.Compile.Bal
