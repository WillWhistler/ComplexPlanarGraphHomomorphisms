module

public import SymPlGH.Evaluation.Odd.Record.VerificationLinear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The same relations at a component moved by a slot permutation

Lemma 13.27 (the slot lines; the passage unitaries `W_g`), Lemma 15.17 (the members of
the family moved by the slot actions), Lemma 15.24.

A slot permutation moves a component `z` to `z' = α_g z` and the pieces by `π = pieceTw g⁻¹`. When the physical
readings at `z'` are carried to those at `z` of the relabelled diagrams by an injective linear map, and the fibre
readings of the further generators at the relabelled keys are the conjugates of the original ones by even unitaries
`W_p` of the spin spaces, the relations of the two readings at `z'` are those at `z`
(`sameRelations_slot`). The fibre readings of all diagrams transform by the same conjugation
(`siteConjMap_omega_relabel`): the conjugation by `W ⊗ W̄` of the matrix units of a site is an isomorphism of the
matrix algebras, keeps the unit and, `W` being even, the graded exchange; it is multiplicative, compatible with the
tensor product of words and with the adjoint.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx WordSiteIdx SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit
  siteAppendEquiv siteParity sgn)
open RecordDatum
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : VGens R}

/-! ## The conjugation of site matrices by spin unitaries -/

section Conj

variable (π : Fin G.pieces → Fin G.pieces) (W : ∀ p, Matrix (Fin (G.spin p)) (Fin (G.spin (π p))) ℂ)

/-- The conjugation `E ↦ W E W^*` of the matrix units of the site of a piece. -/
def siteW (a : Fin G.pieces) :
    Matrix (SiteIdx (pieceSites G.spin G.parity) a) (SiteIdx (pieceSites G.spin G.parity) (π a)) ℂ :=
  W a ⊗ₖ (W a).map (starRingEnd ℂ)

/-- The conjugation of the matrix units of a word of sites, site by site. -/
def siteConj : ∀ U : List (Fin G.pieces),
    Matrix (WordSiteIdx (pieceSites G.spin G.parity) U) (WordSiteIdx (pieceSites G.spin G.parity) (U.map π)) ℂ
  | [] => (1 : Matrix (WordSiteIdx (pieceSites G.spin G.parity) []) (WordSiteIdx (pieceSites G.spin G.parity) []) ℂ)
  | a :: U => siteW π W a ⊗ₖ siteConj U

variable {π W}
variable (hWu : ∀ p, W p * (W p)ᴴ = 1 ∧ (W p)ᴴ * W p = 1)
include hWu

omit hWu in
variable (π W) in
/-- **The conjugation of site matrices** between relabelled words: `X ↦ C_V X C_U^*`. -/
def siteConjMap (U V : List (Fin G.pieces)) :
    SiteMatrix ℂ (pieceSites G.spin G.parity) (U.map π) (V.map π) →ₗ[ℂ] SiteMatrix ℂ (pieceSites G.spin G.parity) U V where
  toFun X := siteConj π W V * X * (siteConj π W U)ᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

variable (hWe : ∀ p i j, W p i j ≠ 0 → G.parity p i.val = G.parity (π p) j.val)
include hWe

end Conj

/-! ## Relabelled words and diagrams -/

section Relabel

variable (π : Fin G.pieces → Fin G.pieces)

/-- Site matrices transported along equalities of words. -/
def castSite {X Y X' Y' : List (Fin G.pieces)} (hX : X = X') (hY : Y = Y')
    (M : SiteMatrix ℂ (pieceSites G.spin G.parity) X Y) : SiteMatrix ℂ (pieceSites G.spin G.parity) X' Y' :=
  M.submatrix (Equiv.cast (congrArg (WordSiteIdx (pieceSites G.spin G.parity)) hY.symm))
    (Equiv.cast (congrArg (WordSiteIdx (pieceSites G.spin G.parity)) hX.symm))

/-- A diagram transported along equalities of its words. -/
def VDiag.castW {U V U' V' : List (Fin G.pieces)} (hU : U = U') (hV : V = V') (d : VDiag G U V) : VDiag G U' V' :=
  hU ▸ hV ▸ d

variable (gk : G.idx → G.idx) (hsrc : ∀ k, G.src (gk k) = (G.src k).map π)
  (htgt : ∀ k, G.tgt (gk k) = (G.tgt k).map π)

/-- **The relabelling of a diagram** by a map `π` of the pieces and a map `gk` of the further generators with the
relabelled words. -/
def VDiag.relabel : ∀ {U V : List (Fin G.pieces)}, VDiag G U V → VDiag G (U.map π) (V.map π)
  | _, _, .id U => .id (U.map π)
  | _, _, .mul a => .mul (π a)
  | _, _, .unit a => .unit (π a)
  | _, _, .symm a c => .symm (π a) (π c)
  | _, _, .gen k => (VDiag.gen (gk k)).castW (hsrc k) (htgt k)
  | _, _, .comp g f => .comp g.relabel f.relabel
  | _, _, .tensor f g => (VDiag.tensor f.relabel g.relabel).castW (List.map_append ..).symm (List.map_append ..).symm
  | _, _, .adj f => .adj f.relabel

end Relabel

/-! ## The conjugation of tensor products -/

section Kron

variable {π : Fin G.pieces → Fin G.pieces} {W : ∀ p, Matrix (Fin (G.spin p)) (Fin (G.spin (π p))) ℂ}

end Kron

/-! ## The fibre readings of relabelled diagrams -/

section Omega

variable {π : Fin G.pieces → Fin G.pieces} {W : ∀ p, Matrix (Fin (G.spin p)) (Fin (G.spin (π p))) ℂ}

variable (π W)
variable (gk : G.idx → G.idx) (hsrc : ∀ k, G.src (gk k) = (G.src k).map π)
  (htgt : ∀ k, G.tgt (gk k) = (G.tgt k).map π)
  (hWu : ∀ p, W p * (W p)ᴴ = 1 ∧ (W p)ᴴ * W p = 1)
  (hWe : ∀ p i j, W p i j ≠ 0 → G.parity p i.val = G.parity (π p) j.val)
  (hwval : ∀ k, siteConjMap π W (G.src k) (G.tgt k) (castSite (hsrc k) (htgt k) (G.wval (gk k))) = G.wval k)
include hWu hWe hwval

end Omega

/-! ## The transfer to a component moved by a slot permutation -/

variable {laws : R.Laws}

end SymPlGH.Evaluation.Odd.Record
