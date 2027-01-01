module

public import SymPlGH.Evaluation.Odd.Record.ElemGenCoords
public import SymPlGH.Evaluation.Odd.Record.ElemExchange
public import SymPlGH.Evaluation.Odd.Record.RouteSwaps

/-!
# The monomials of a comb as projected tensor products

See Section 15.

A generalized monomial `μ` of the chain of the prefixes of a letter function (a list of letter members, `none` for the
unit of the letter) is the corner projection of the tensor product of its letter elements nested to the left
(`monoL_eq_proj`): the unit of a letter is expanded over its members by `ue` (`mLetter`), and the projected tensors
absorb the inner corner projections (`AbsorbLaw`).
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
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace CombExt

variable {α : Type}

/-- **The letters at the positions `j, …, j + m - 1`** of a letter function. -/
def sfx (a : ℕ → α) (j : ℕ) : ℕ → List α
  | 0 => []
  | m + 1 => sfx a j m ++ [a (j + m)]

/-- The prefix of length `j + m` is the prefix of length `j` followed by the segment of length `m`
from `j`. -/
theorem pfx_add (a : ℕ → α) (j : ℕ) : ∀ m, pfx a (j + m) = pfx a j ++ sfx a j m
  | 0 => (List.append_nil _).symm
  | m + 1 => by
    show pfx a (j + m) ++ [a (j + m)] = pfx a j ++ (sfx a j m ++ [a (j + m)])
    rw [pfx_add a j m, List.append_assoc]

/-- A segment of length `m + 2` starts with the two entries at `j` and `j + 1`. -/
theorem sfx_two (a : ℕ → α) (j : ℕ) : ∀ m, sfx a j (m + 2) = [a j, a (j + 1)] ++ sfx a (j + 2) m
  | 0 => rfl
  | m + 1 => by
    show sfx a j (m + 2) ++ [a (j + (m + 2))] = [a j, a (j + 1)] ++ (sfx a (j + 2) m ++ [a (j + 2 + m)])
    rw [sfx_two a j m, show j + (m + 2) = j + 2 + m by omega, List.append_assoc]

/-- The segment of length `m` has length `m`. -/
theorem length_sfx (a : ℕ → α) (j : ℕ) : ∀ m, (sfx a j m).length = m
  | 0 => rfl
  | m + 1 => by rw [sfx, List.length_append, length_sfx a j m, List.length_singleton]

end CombExt

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)
variable (xs : (b : Fin W.pieces) → ℕ → W.St laws [b]) (ue : Fin W.pieces → List L.K)

/-- **The letter element of an entry of a monomial**: the member, or the unit of the letter expanded over the members
by `ue`. -/
def mLetter (b : Fin W.pieces) : Option ℕ → W.St laws [b]
  | some g => xs b g
  | none => ∑ g ∈ Finset.range (ue b).length, (ue b).getD g 0 • xs b g

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerShared R laws)
variable (ue : Fin W.pieces → List L.K)

/-- The unit expansions along a letter function, indexed by the levels of the chain. -/
def ueAt (a : ℕ → Fin W.pieces) : ℕ → List L.K
  | 0 => []
  | k + 1 => ue (a k)

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)
variable (xs : (b : Fin W.pieces) → ℕ → W.St laws [b]) (ue : Fin W.pieces → List L.K)

/-- **The tensor product of the letter elements of a monomial, nested to the left**, from an element `E₀` of the empty
prefix. -/
def ltenM (a : ℕ → Fin W.pieces) (μ : List (Option ℕ)) (E₀ : W.St laws (pfx a 0)) : ∀ j, W.St laws (pfx a j)
  | 0 => E₀
  | j + 1 => W.sTen (ltenM a μ E₀ j) (W.mLetter xs ue (a j) (μ.getD j none))

variable {W xs ue}

/-- Every moved letter is an opened element. -/
theorem isOE_mLetter (hxs : ∀ b g, W.IsOE [b] (xs b g)) (b : Fin W.pieces) :
    ∀ y, W.IsOE [b] (W.mLetter xs ue b y)
  | some g => hxs b g
  | none => by
    show W.IsOE [b] (∑ g ∈ Finset.range (ue b).length, (ue b).getD g 0 • xs b g)
    induction (Finset.range (ue b).length) using Finset.induction_on with
    | empty => simpa using W.isOE_zero [b]
    | insert g s hg ih =>
      rw [Finset.sum_insert hg]
      exact W.isOE_add (W.isOE_smul _ (hxs b g)) ih

/-- Every left tensor is an opened element. -/
theorem isOE_ltenM (hxs : ∀ b g, W.IsOE [b] (xs b g)) (a : ℕ → Fin W.pieces) (μ : List (Option ℕ))
    {E₀ : W.St laws (pfx a 0)} (hE₀ : W.IsOE (pfx a 0) E₀) : ∀ j, W.IsOE (pfx a j) (W.ltenM xs ue a μ E₀ j)
  | 0 => hE₀
  | j + 1 => W.isOE_sTen _ _ _ _ (isOE_ltenM hxs a μ hE₀ j) (isOE_mLetter hxs _ _)

variable {a : ℕ → Fin W.pieces} {Dc : ∀ k, W.St laws (pfx a k)}

/-- **One letter of a monomial** is the corner projection of the tensor product with its letter element. -/
theorem Tu_eq_cornerL (k : ℕ) (y : Option ℕ) (Y : W.St laws (pfx a k)) :
    CChain.Tu (W.elemT a Dc xs) (W.ueAt ue a) k y Y = W.cornerL (Dc (k + 1)) (W.sTen Y (W.mLetter xs ue (a k) y)) := by
  cases y with
  | some g => rfl
  | none =>
    show ∑ g ∈ Finset.range (ue (a k)).length, (ue (a k)).getD g 0 • W.cornerL (Dc (k + 1)) (W.sTen Y (xs (a k) g)) =
      W.cornerL (Dc (k + 1)) (W.sTen Y (∑ g ∈ Finset.range (ue (a k)).length, (ue (a k)).getD g 0 • xs (a k) g))
    let F : W.St laws [a k] →ₗ[L.K] W.St laws (pfx a (k + 1)) :=
      (W.cornerL (Dc (k + 1))).comp (W.sTenL Y : W.St laws [a k] →ₗ[L.K] W.St laws (pfx a (k + 1)))
    have h := map_sum F (fun g => (ue (a k)).getD g 0 • xs (a k) g) (Finset.range (ue (a k)).length)
    simp only [map_smul] at h
    exact h.symm

/-- **The absorption of the inner projection by a letter of a monomial.** -/
theorem cornerL_sTen_absorb (Λ : W.AbsorbLaw a Dc xs) (k : ℕ) (y : Option ℕ) (Y : W.St laws (pfx a k))
    (hY : W.IsOE (pfx a k) Y) :
    W.cornerL (Dc (k + 1)) (W.sTen (W.cornerL (Dc k) Y) (W.mLetter xs ue (a k) y)) =
      W.cornerL (Dc (k + 1)) (W.sTen Y (W.mLetter xs ue (a k) y)) := by
  rw [← Tu_eq_cornerL, ← Tu_eq_cornerL]
  cases y with
  | some g => exact Λ.absorb k g Y hY
  | none =>
    show ∑ g ∈ Finset.range (ue (a k)).length, (ue (a k)).getD g 0 • W.elemT a Dc xs k g (W.cornerL (Dc k) Y) =
      ∑ g ∈ Finset.range (ue (a k)).length, (ue (a k)).getD g 0 • W.elemT a Dc xs k g Y
    exact Finset.sum_congr rfl fun g _ => by rw [cornerL_apply, Λ.absorb k g Y hY]

/-- **A monomial of the chain of the prefixes is the corner projection of the tensor product of its letter elements**
nested to the left (Lemma 15.24). -/
theorem monoL_eq_proj (Λ : W.AbsorbLaw a Dc xs) (hD₀ : W.IsOE (pfx a 0) (Dc 0)) (μ : List (Option ℕ)) :
    ∀ j, CChain.monoL (W.elemT a Dc xs) (W.elemOne a Dc) (W.ueAt ue a) μ (j + 1) =
      W.cornerL (Dc (j + 1)) (W.ltenM xs ue a μ (Dc 0) (j + 1))
  | 0 => Tu_eq_cornerL 0 _ _
  | j + 1 => by
    show CChain.Tu (W.elemT a Dc xs) (W.ueAt ue a) (j + 1) (μ.getD (j + 1) none)
      (CChain.monoL (W.elemT a Dc xs) (W.elemOne a Dc) (W.ueAt ue a) μ (j + 1)) = _
    rw [monoL_eq_proj Λ hD₀ μ j, Tu_eq_cornerL,
      cornerL_sTen_absorb Λ _ _ _ (isOE_ltenM Λ.isOE_xs a μ hD₀ (j + 1))]
    rfl

/-! ## The suffix of a monomial -/

/-- Tensoring with the empty word projection on the right is heterogeneously the identity. -/
theorem sTen_unitNil_right {K : List (Fin W.pieces)} (x : W.St laws K) (hx : R.LeftLinear x) :
    HEq (W.sTen x (projWord laws W.proj [])) x := by
  show HEq (ocast R rfl (jflat_append W.base K []).symm (otensor laws x (projWord laws W.proj []))) x
  rw [show otensor laws x (projWord laws W.proj []) =
      ocast R (List.append_nil _).symm (List.append_nil _).symm x from otensor_oid_nil laws x hx]
  exact (heq_ocast _ _ _).trans (heq_ocast _ _ _)

/-- Tensoring with the empty word projection on the left is heterogeneously the identity. -/
theorem sTen_unitNil_left {K : List (Fin W.pieces)} (y : W.St laws K) (hy : R.LeftLinear y) :
    HEq (W.sTen (projWord laws W.proj []) y) y := by
  show HEq (ocast R rfl (jflat_append W.base [] K).symm (otensor laws (projWord laws W.proj []) y)) y
  rw [show otensor laws (projWord laws W.proj []) y = y from oid_nil_otensor laws y hy]
  exact heq_ocast _ _ _

variable (W xs ue) in
/-- **The tensor product of the letter elements of the positions `j, …, j + m - 1` of a monomial**, nested to the left
from the unit of the empty word. -/
def rtenS (a : ℕ → Fin W.pieces) (μ : List (Option ℕ)) (j : ℕ) : ∀ m, W.St laws (CombExt.sfx a j m)
  | 0 => projWord laws W.proj []
  | m + 1 => W.sTen (rtenS a μ j m) (W.mLetter xs ue (a (j + m)) (μ.getD (j + m) none))

/-- Every right tensor is an opened element. -/
theorem isOE_rtenS (hxs : ∀ b g, W.IsOE [b] (xs b g)) (a : ℕ → Fin W.pieces) (μ : List (Option ℕ)) (j : ℕ) :
    ∀ m, W.IsOE (CombExt.sfx a j m) (W.rtenS xs ue a μ j m)
  | 0 => ⟨(W.obimod_projWord0 []).1, (W.obimod_projWord0 []).2.2, W.projWord_idem' []⟩
  | m + 1 => W.isOE_sTen _ _ _ _ (isOE_rtenS hxs a μ j m) (isOE_mLetter hxs _ _)

/-- **The left-nested tensor of a monomial splits at the position `j`** into the prefix and the suffix. -/
theorem ltenM_split (hxs : ∀ b g, W.IsOE [b] (xs b g)) (a : ℕ → Fin W.pieces) (μ : List (Option ℕ))
    {E₀ : W.St laws (pfx a 0)} (hE₀ : W.IsOE (pfx a 0) E₀) (j : ℕ) :
    ∀ m, HEq (W.ltenM xs ue a μ E₀ (j + m)) (W.sTen (W.ltenM xs ue a μ E₀ j) (W.rtenS xs ue a μ j m))
  | 0 => (W.sTen_unitNil_right _ (isOE_ltenM hxs a μ hE₀ j).1).symm
  | m + 1 => by
    have ih := ltenM_split hxs a μ hE₀ j m
    show HEq (W.sTen (W.ltenM xs ue a μ E₀ (j + m)) (W.mLetter xs ue (a (j + m)) (μ.getD (j + m) none)))
      (W.sTen (W.ltenM xs ue a μ E₀ j)
        (W.sTen (W.rtenS xs ue a μ j m) (W.mLetter xs ue (a (j + m)) (μ.getD (j + m) none))))
    refine (W.heq_sTen (CombExt.pfx_add a j m) rfl ih HEq.rfl).trans ?_
    rw [W.sTen_assoc]
    exact W.castW_heq _ _

/-- **The suffix from the position `j` with at least two letters** is the tensor of the two first letters with the
rest. -/
theorem rtenS_two (hxs : ∀ b g, W.IsOE [b] (xs b g)) (a : ℕ → Fin W.pieces) (μ : List (Option ℕ)) (j : ℕ) :
    ∀ m, HEq (W.rtenS xs ue a μ j (m + 2))
      (W.sTen (W.sTen (W.mLetter xs ue (a j) (μ.getD j none)) (W.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
        (W.rtenS xs ue a μ (j + 2) m))
  | 0 => by
    show HEq (W.sTen (W.sTen (projWord laws W.proj []) (W.mLetter xs ue (a j) (μ.getD j none)))
      (W.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
      (W.sTen (W.sTen (W.mLetter xs ue (a j) (μ.getD j none)) (W.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
        (projWord laws W.proj []))
    refine (W.heq_sTen (List.nil_append _) rfl (W.sTen_unitNil_left _ (isOE_mLetter hxs _ _).1) HEq.rfl).trans ?_
    exact (W.sTen_unitNil_right _ (W.isOE_sTen _ _ _ _ (isOE_mLetter hxs _ _) (isOE_mLetter hxs _ _)).1).symm
  | m + 1 => by
    have ih := rtenS_two hxs a μ j m
    have hidx : j + (m + 2) = j + 2 + m := by omega
    show HEq (W.sTen (W.rtenS xs ue a μ j (m + 2)) (W.mLetter xs ue (a (j + (m + 2))) (μ.getD (j + (m + 2)) none)))
      (W.sTen (W.sTen (W.mLetter xs ue (a j) (μ.getD j none)) (W.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
        (W.sTen (W.rtenS xs ue a μ (j + 2) m) (W.mLetter xs ue (a (j + 2 + m)) (μ.getD (j + 2 + m) none))))
    rw [hidx]
    refine (W.heq_sTen (CombExt.sfx_two a j m) rfl ih HEq.rfl).trans ?_
    rw [W.sTen_assoc]
    exact W.castW_heq _ _

end VerificationData

end SymPlGH.Evaluation.Odd.Record
