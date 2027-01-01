module

public import SymPlGH.Evaluation.Odd.Record.CombChain
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombFold
public import SymPlGH.Evaluation.Odd.Record.VerificationLinear
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.NeutralWord

/-!
# The chain of the elements of the prefixes of a word

Lemma 15.24 (on a neutral list `C_I = D_I H_I D_I` is used, and the whole supported end algebras are kept at
intermediate cuts).

The words of a comb are the prefixes `pfx a k` of a letter function `a`, each obtained from the previous one by adding
one letter at the end, with the class map `clsPfx cl a k` of a class function `cl`. The elements of a prefix are its
opened maps from the unit (`St`); open-end elements are left-linear, right-linear for the transported right action
on their value (the value `x` is encoded by `r ↦ x r`, the end met by the contraction of the tensor), and fixed by the
neutral projection, with no left module law on the value (`IsOE`).
Tensor products and products of elements (`sTen`, `sMul`) are linear. With the corner projection `D_{k+1}` of the
prefix of length `k + 1` and a family of letter elements `xs`, the projected tensor with the member `g` of the next
letter, `Y ↦ D_{k+1} (Y ⊗ x_g) D_{k+1}`, is a linear map from the elements of `pfx a k` to those of `pfx a (k + 1)`
(`projTen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open scoped BigOperators

namespace CombExt

/-! ## Prefixes of a letter function -/

variable {α : Type}

/-- **The prefixes of a letter function**, each obtained from the previous one by adding one letter at the end. -/
def pfx (a : ℕ → α) : ℕ → List α
  | 0 => []
  | k + 1 => pfx a k ++ [a k]

/-- The prefix of length `k` has length `k`. -/
theorem length_pfx (a : ℕ → α) : ∀ k, (pfx a k).length = k
  | 0 => rfl
  | k + 1 => by simp [pfx, length_pfx a k]

/-- The entry `i` of a prefix of `a` is `a i`. -/
theorem getElem_pfx (a : ℕ → α) : ∀ k i (hi : i < (pfx a k).length), (pfx a k)[i] = a i
  | 0, i, hi => by simp [pfx] at hi
  | k + 1, i, hi => by
    simp only [pfx]
    have hl := length_pfx a k
    by_cases h : i < k
    · rw [List.getElem_append_left (by rw [hl]; exact h)]
      exact getElem_pfx a k i (by rw [hl]; exact h)
    · have hik : i = k := by simp [pfx, hl] at hi; omega
      subst hik
      rw [List.getElem_append_right (by rw [hl])]
      simp [hl]

/-- The class map of a prefix. -/
def clsPfx {C : Type} (cl : ℕ → C) (a : ℕ → α) (k : ℕ) : Fin (pfx a k).length → C := fun i => cl i.val

/-- If the classes determine the letters, so do the prefix classes on the prefix. -/
theorem clsPfx_refines {C : Type} (cl : ℕ → C) (a : ℕ → α) (hcl : ∀ i j, cl i = cl j → a i = a j) (k : ℕ) :
    ∀ i j, clsPfx cl a k i = clsPfx cl a k j → (pfx a k).get i = (pfx a k).get j := by
  intro i j h
  rw [List.get_eq_getElem, List.get_eq_getElem, getElem_pfx, getElem_pfx]
  exact hcl _ _ h

end CombExt

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ## Elements of a word -/

variable (laws) in
/-- The elements of a word: its opened maps from the unit. -/
abbrev St (K : List (Fin V.pieces)) := R.OMap [] (R.jflat V.base K)

/-- **An open-end element**: a left-linear opened map from the unit, right-linear for the transported right action
on its value, and fixed by the neutral projection. Its value need not commute with the left action, so both end
supports stay free; the tensor of opened maps (`otensor`) contracts the input column of its first factor, which this
encoding puts at the right end of the value. -/
def IsOE (K : List (Fin V.pieces)) (x : V.St laws K) : Prop :=
  R.LeftLinear x ∧ R.OLin laws x ∧ ocomp laws (projWord laws V.proj K) x = x

/-- **The tensor product of two elements.** -/
def sTen {K K' : List (Fin V.pieces)} (x : V.St laws K) (y : V.St laws K') : V.St laws (K ++ K') :=
  ocast R rfl (jflat_append V.base K K').symm (otensor laws x y)

/-- **The product of two elements** in the neutral algebra of the word. -/
def sMul (K : List (Fin V.pieces)) (x y : V.St laws K) : V.St laws K :=
  ocomp laws (V.wordMul0 K) (V.sTen x y)

/-- **The action of an element** at the unit. -/
abbrev sAct (K : List (Fin V.pieces)) (x : V.St laws K) :
    Matrix (R.Reg × WordIdx R.letterDim (K.map V.base)) (R.Reg × WordIdx R.letterDim (K.map V.base)) L.K :=
  atUnit (R.regAlgebra laws) (RecordDatum.act laws V.pass K x)

/-- The state tensor is additive in the left factor. -/
theorem sTen_add_left {K K' : List (Fin V.pieces)} (x x' : V.St laws K) (y : V.St laws K') :
    V.sTen (x + x') y = V.sTen x y + V.sTen x' y := by
  rw [sTen, otensor_add_left, ocast_add]
  rfl

/-- The state tensor is homogeneous in the left factor. -/
theorem sTen_smul_left {K K' : List (Fin V.pieces)} (c : L.K) (x : V.St laws K) (y : V.St laws K') :
    V.sTen (c • x) y = c • V.sTen x y := by
  rw [sTen, otensor_smul_left, ocast_smul]
  rfl

/-- The state tensor is additive in the right factor. -/
theorem sTen_add_right {K K' : List (Fin V.pieces)} (x : V.St laws K) (y y' : V.St laws K') :
    V.sTen x (y + y') = V.sTen x y + V.sTen x y' := by
  rw [sTen, otensor_add_right, ocast_add]
  rfl

/-- The state tensor is homogeneous in the right factor. -/
theorem sTen_smul_right {K K' : List (Fin V.pieces)} (c : L.K) (x : V.St laws K) (y : V.St laws K') :
    V.sTen x (c • y) = c • V.sTen x y := by
  rw [sTen, otensor_smul_right, ocast_smul]
  rfl

/-- The state product is additive in the left factor. -/
theorem sMul_add_left (K : List (Fin V.pieces)) (x x' y : V.St laws K) :
    V.sMul K (x + x') y = V.sMul K x y + V.sMul K x' y := by
  rw [sMul, sTen_add_left, ocomp_add_right]
  rfl

/-- The state product is homogeneous in the left factor. -/
theorem sMul_smul_left (K : List (Fin V.pieces)) (c : L.K) (x y : V.St laws K) :
    V.sMul K (c • x) y = c • V.sMul K x y := by
  rw [sMul, sTen_smul_left, ocomp_smul_right]
  rfl

/-- The state product is additive in the right factor. -/
theorem sMul_add_right (K : List (Fin V.pieces)) (x y y' : V.St laws K) :
    V.sMul K x (y + y') = V.sMul K x y + V.sMul K x y' := by
  rw [sMul, sTen_add_right, ocomp_add_right]
  rfl

/-- The state product is homogeneous in the right factor. -/
theorem sMul_smul_right (K : List (Fin V.pieces)) (c : L.K) (x y : V.St laws K) :
    V.sMul K x (c • y) = c • V.sMul K x y := by
  rw [sMul, sTen_smul_right, ocomp_smul_right]
  rfl

/-! ## The chain of a word -/

/-- **The projected tensor with a letter element**: `Y ↦ D (Y ⊗ x) D` from the elements of `K` to those of `K ++ [b]`. -/
def projTen {K : List (Fin V.pieces)} {b : Fin V.pieces} (D : V.St laws (K ++ [b])) (x : V.St laws [b]) :
    V.St laws K →ₗ[L.K] V.St laws (K ++ [b]) where
  toFun Y := V.sMul (K ++ [b]) (V.sMul (K ++ [b]) D (V.sTen Y x)) D
  map_add' Y Y' := by rw [sTen_add_left, sMul_add_right, sMul_add_left]
  map_smul' c Y := by rw [sTen_smul_left, sMul_smul_right, sMul_smul_left]; rfl

/-- The projected tensor of `D`, `x` and `Y` is the product of `D`, the tensor of `Y` and `x`, and
    `D`. -/
theorem projTen_apply {K : List (Fin V.pieces)} {b : Fin V.pieces} (D : V.St laws (K ++ [b])) (x : V.St laws [b])
    (Y : V.St laws K) : V.projTen D x Y = V.sMul (K ++ [b]) (V.sMul (K ++ [b]) D (V.sTen Y x)) D := rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record
