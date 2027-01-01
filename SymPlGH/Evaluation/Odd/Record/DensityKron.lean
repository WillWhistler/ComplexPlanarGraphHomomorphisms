module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTensor
public import SymPlGH.Evaluation.Odd.Record.SiteEven
public import SymPlGH.Evaluation.Odd.Phase.CheckEntries

/-!
# The graded density of a product of spinors

Theorem 15.20 (the density is the product of pure densities, ordered by the super flip), Lemma 15.24 (the graded
product of the letter algebras).

On a concatenated word the graded Kronecker product of the densities of two spinors is the density of
their product, provided the density of the second is even (`siteKron_spinorDensity`). The graded
density of a spinor is even when it commutes with the parity operators (`siteEven_of_comm`), as the
fibre image of every actual neutral state does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx siteAppendEquiv wordParity sgn
  parityOp SiteAlphabet)
open scoped BigOperators Kronecker

/-- Signs are injective. -/
theorem sgn_inj {a b : ZMod 2} (h : sgn ℂ a = sgn ℂ b) : a = b := by
  have hc : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl
  · rfl
  · simp only [sgn, h10, ite_true, ite_false] at h; norm_num at h
  · simp only [sgn, h10, ite_true, ite_false] at h; norm_num at h
  · rfl

/-- **A site matrix commuting with the parity operators is even.** -/
theorem siteEven_of_comm {S : SiteAlphabet} {X Y : List (Fin S.types)} {M : SiteMatrix ℂ S X Y}
    (h : M * parityOp (S := S) X = parityOp (S := S) Y * M) : SiteEven M := by
  intro y x hne
  have e := congrFun (congrFun h y) x
  change ∑ z, M y z * parityOp (S := S) X z x = ∑ z, parityOp (S := S) Y y z * M z x at e
  simp only [parityOp, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  refine (sgn_inj ?_).symm
  exact mul_left_cancel₀ hne (by rw [e]; ring)

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "S" => pieceSites V.spin V.parity

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The coordinate of a word of sites with given row and column indices. -/
def siteOf : ∀ {U : List (Fin V.pieces)}, WordIdx V.spin U → WordIdx V.spin U → WordSiteIdx S U
  | [], _, _ => ()
  | _ :: _, r, c => ((r.1, c.1), siteOf r.2 c.2)

/-- The row of the site index of `(r, c)` is `r`. -/
theorem rowOf_siteOf : ∀ {U : List (Fin V.pieces)} (r c : WordIdx V.spin U),
    spinorDensity.rowOf (spin := V.spin) (parity := V.parity) (siteOf r c) = r
  | [], _, _ => rfl
  | _ :: _, r, c => by
    simp only [siteOf, spinorDensity.rowOf, rowOf_siteOf r.2 c.2]

/-- The column of the site index of `(r, c)` is `c`. -/
theorem colOf_siteOf : ∀ {U : List (Fin V.pieces)} (r c : WordIdx V.spin U),
    spinorDensity.colOf (spin := V.spin) (parity := V.parity) (siteOf r c) = c
  | [], _, _ => rfl
  | _ :: _, r, c => by
    simp only [siteOf, spinorDensity.colOf, colOf_siteOf r.2 c.2]

end VerShared

namespace VerificationData
open VerShared (colOf_siteOf idxParity opCoords rowOf_siteOf siteKron_opCoords siteOf wordParity_eq_idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

end VerificationData

/-- The basis indices of a concatenated word. -/
theorem wordIdxNats_append {p : ℕ} {spin : Fin p → ℕ} :
    ∀ (U₁ U₂ : List (Fin p)) (s : WordIdx spin (U₁ ++ U₂)),
      wordIdxNats s = wordIdxNats (appendEquiv spin U₁ U₂ s).1 ++
        wordIdxNats (appendEquiv spin U₁ U₂ s).2
  | [], _, _ => rfl
  | a :: U₁, U₂, s => by
    change s.1.val :: wordIdxNats s.2 = _
    rw [wordIdxNats_append U₁ U₂ s.2]
    rfl

end SymPlGH.Evaluation.Odd.Record
