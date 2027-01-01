module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatAmb
public import SymPlGH.Decision.Compile.Bal.OddCol.ColInputs

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letters of the shape with outer letters as realized ranges

See Section 44. The letters of the balanced word category with outer
letters (`extA`) at a realization of the symmetric ranges of a unit projection `e` of `T_c` are named by ranges of the
natural category (`natLetter`): the letters of the shape by their moved and widened ranges, the first two outer letters
(the realized carriers) by ranges with unitary isomorphisms of their realizations with them, the other outer letters by
ranges realizing them. The realizations of the names are unitarily isomorphic to the letters (`natLetterIso`), so the
realized ranges of the natural category read on the words of the names form a word functor into the balanced word
category with outer letters (`natExtΦ`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F) (Ob : List (natRanges Od))

/-- The outer letters: the two carriers, then the realized other outer letters. -/
abbrev natOuter : List (BimCat F) := [Oc false, Oc true] ++ Ob.map (natReal Od G₀).obj

/-- **The name of a letter of the shape with outer letters**: the moved and widened ranges of the letters of the shape,
the ranges `Wc` of the carriers, the other outer ranges `Ob`, and the moved and widened numbered object beyond. -/
def natLetter (n : ℕ) : natRanges Od :=
  if n < (bimDims (tcSymReal Od G₀ e) R D z).length then widen (symMove e (numW R D z n))
  else if n - (bimDims (tcSymReal Od G₀ e) R D z).length = 0 then Wc false
  else if n - (bimDims (tcSymReal Od G₀ e) R D z).length = 1 then Wc true
  else if h : n - (bimDims (tcSymReal Od G₀ e) R D z).length - 2 < Ob.length then
    Ob[n - (bimDims (tcSymReal Od G₀ e) R D z).length - 2]
  else widen (symMove e (numW R D z n))

local notation "nT" => List.length (bimDims (tcSymReal Od G₀ e) R D z)

/-- Below the number of shape letters, the extended letters are the realized symmetric letters. -/
theorem extA_natOuter_lt {n : ℕ} (h : n < nT) :
    extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) n = (natReal Od G₀).obj (widen (symMove e (numW R D z n))) :=
  extA_lt _ h

/-- The extended data at position `nT + b` is the carrier object `Oc b`. -/
theorem extA_natOuter_car (b : Bool) :
    extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) (nT + (if b then 1 else 0)) = Oc b := by
  rw [extA_outer _ (by cases b <;> simp)]
  cases b <;> rfl

/-- The outer letters after the carriers are the realized listed objects. -/
theorem extA_natOuter_ob {m : ℕ} (hm : m < Ob.length) :
    extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) (nT + (m + 2)) = (natReal Od G₀).obj Ob[m] := by
  rw [extA_outer _ (by simp; omega)]
  simp [natOuter]

/-- Past the outer letters, the extended letters are again the realized symmetric letters. -/
theorem extA_natOuter_ge {n : ℕ} (h : nT + (2 + Ob.length) ≤ n) :
    extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) n =
      (natReal Od G₀).obj (widen (symMove e (numW R D z n))) := by
  unfold extA
  rw [ite_eq_right (by omega), List.getD_eq_default _ _ (by simp; omega)]
  rfl

variable (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b)

/-- **The realized names are the letters**, up to the unitary isomorphisms of the carriers. -/
def natLetterIso (n : ℕ) :
    (natReal Od G₀).obj (natLetter Od G₀ e R D z Wc Ob n) ≅ extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) n :=
  if h₁ : n < nT then
    eqToIso (by rw [extA_natOuter_lt Od G₀ e R D z Oc Ob h₁]; simp only [natLetter, h₁, ↓reduceIte])
  else if h₂ : n - nT = 0 then
    eqToIso (by simp only [natLetter, h₁, h₂, ↓reduceIte]) ≪≫ cv false ≪≫
      eqToIso (by
        rw [show n = nT + (if false then 1 else 0) by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
          extA_natOuter_car])
  else if h₃ : n - nT = 1 then
    eqToIso (by simp only [natLetter, h₁, h₃, one_ne_zero, ↓reduceIte]) ≪≫ cv true ≪≫
      eqToIso (by
        rw [show n = nT + (if true then 1 else 0) by simp only [↓reduceIte]; omega, extA_natOuter_car])
  else if h₄ : n - nT - 2 < Ob.length then
    eqToIso (by
      have e₁ : extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob) n = (natReal Od G₀).obj Ob[n - nT - 2] := by
        rw [← extA_natOuter_ob Od G₀ e R D z Oc Ob h₄]
        congr 1
        omega
      rw [e₁]
      simp only [natLetter, h₁, h₂, h₃, h₄, ↓reduceIte, ↓reduceDIte])
  else
    eqToIso (by
      rw [extA_natOuter_ge Od G₀ e R D z Oc Ob (by omega)]
      simp only [natLetter, h₁, h₂, h₃, h₄, ↓reduceIte, ↓reduceDIte])

/-- **The realized names are unitarily the letters.** -/
theorem natLetterIso_unitary (hcv : ∀ b, adj (cv b).hom = (cv b).inv) (n : ℕ) :
    adj (natLetterIso Od G₀ e R D z Wc Oc Ob cv n).hom = (natLetterIso Od G₀ e R D z Wc Oc Ob cv n).inv := by
  unfold natLetterIso
  split_ifs <;>
    simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, BimWordRealization.adj_comp,
      adj_eqToHom_bim, hcv, Category.assoc]

/-- **The word functor of the realized ranges of the natural category** into the balanced word category on the
letters of the shape with outer letters, read on the names of the letters. -/
def natExtΦ (hcv : ∀ b, adj (cv b).hom = (cv b).inv) :
    WordFunctor (natRangesDagger Od) (BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob)))
      (natLetter Od G₀ e R D z Wc Ob) (cLet id (extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc Ob))) :=
  natΦ (natReal Od G₀) (natLetter Od G₀ e R D z Wc Ob) (natLetterIso Od G₀ e R D z Wc Oc Ob cv)
    (natLetterIso_unitary Od G₀ e R D z Wc Oc Ob cv hcv)

/-- The codes of the letters of the shape are below the size of its letters. -/
theorem lcode_lt_bimDims (x : Bool ⊕ κ) :
    lcode (bimE (tcSymReal Od G₀ e) R D z) x < nT := by
  have hl : nT = 2 + Fintype.card κ := by simp [bimDims]
  rcases x with a | l
  · have := Bool.toNat_le a
    simp only [lcode]
    omega
  · have h := ((bimE (tcSymReal Od G₀ e) R D z) l).isLt
    simp only [lcode]
    omega

/-- **The name of a letter of the shape** is its moved and widened range. -/
theorem natLetter_lcode (x : Bool ⊕ κ) :
    natLetter Od G₀ e R D z Wc Ob (lcode (bimE (tcSymReal Od G₀ e) R D z) x) = widen (symMove e (gl R D x)) := by
  simp only [natLetter, lcode_lt_bimDims Od G₀ e R D z x, ↓reduceIte]
  rw [numW_bimE]

end SymPlGH.Decision.Compile.Bal.OddCol
