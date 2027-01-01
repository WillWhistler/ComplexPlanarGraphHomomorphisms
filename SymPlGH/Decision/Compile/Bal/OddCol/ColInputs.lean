module

public import SymPlGH.Decision.Compile.Bal.OddCol.ColTable
public import SymPlGH.Decision.Compile.Bal.OddCol.ColSupply
public import SymPlGH.Decision.Compile.Bal.OddCol.ExtBal

@[expose] public section

attribute [local simp] Function.swap

/-!
# The column part of the supply of the sorted odd branch from its inputs

Section 43 with Section 44. At a realization of the
letters of a shape with outer letters whose first two are the realized carriers `W`, `Wᵛ` of the inputs of the odd
column supply (`extData`, `ofOuter`), the column table of the inputs at a table of columns (`colTabOf`) passes the
column checks of the completion of a skeleton of the odd branch, and the header and the further identities of the
column part hold (`colSupply_inputs`): the balanced data read the letters of the shape and the outer letters
(`extFacts_extData`), the codes of the carriers are the outer codes after the shape, and the encodings of the sorts
are those of the inputs.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Run SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Spaces.Words

universe u u' u₀ v v' v₀

/-- The adjoint of the identification between equal bimodules is the identification in the opposite
    direction. -/
theorem adj_eqToHom_bim {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {X Y : BimCat F}
    (h : X = Y) : adj (eqToHom h) = eqToHom h.symm := by
  subst h
  apply mat_injective
  simp [mat_adj, mat_id]

section Outer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0) (O : List (BimCat F))

/-- **The letters of the shape and the outer letters as balanced data.** -/
abbrev extData : BalData := balDataOf (extA G R D z O) (extDims G R D z O) (ext_hcard hz O)

variable {G R D hz O}

/-- **The balanced data read the letters of the shape and the outer letters of a grading part** whose outer sizes are
those of the outer letters. -/
theorem extFacts_extData {g : GPart} (hO : g.outer.map (·.1) = O.map fun M => Fintype.card M.bim.ι) :
    ExtFacts G R D hz (extData G R D hz O) g where
  kdim := rfl
  dim g' := by
    show (extDims G R D z O).getD g' 0 = _
    rw [extDims, hO]
  lact c hc i := extBal_fL hz O hc i
  ract c hc i := extBal_fR hz O hc i

variable {Cw : Type u'} [Category.{v'} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  (Dc : ChainData dw act) (Gw : BimFunctor dw F)

/-- The two outer letters after the letters of the shape are the realized carrier letters. -/
theorem ofOuter_eq (hO2 : 2 ≤ O.length) (h0 : O[0] = Gw.obj (Dc.letter false))
    (h1 : O[1] = Gw.obj (Dc.letter true)) (b : Bool) :
    extA G R D z O ((bimDims G R D z).length + (if b then 1 else 0)) = Gw.obj (Dc.letter b) := by
  cases b
  · exact (extA_outer O (m := 0) (by omega)).trans h0
  · exact (extA_outer O (m := 1) (by omega)).trans h1

/-- **The carriers among the outer letters**: the first two outer letters are the realized carriers. -/
def ofOuter (hO2 : 2 ≤ O.length) (h0 : O[0] = Gw.obj (Dc.letter false)) (h1 : O[1] = Gw.obj (Dc.letter true)) :
    CarrierLetters (extData G R D hz O) Dc Gw where
  gC b := (bimDims G R D z).length + (if b then 1 else 0)
  ι b := eqToIso (ofOuter_eq Dc Gw hO2 h0 h1 b)
  ι_unitary b := adj_eqToHom_bim (ofOuter_eq Dc Gw hO2 h0 h1 b)

/-- When the first two outer objects are the two letters of the cyclic datum, the literal code of
    letter `b` in the outer reading is the length of `bimDims` plus one, plus one more for `b =
    true`. -/
theorem ofOuter_cL (hO2 : 2 ≤ O.length) (h0 : O[0] = Gw.obj (Dc.letter false))
    (h1 : O[1] = Gw.obj (Dc.letter true)) (b : Bool) :
    (ofOuter (G := G) (R := R) (D := D) (hz := hz) Dc Gw hO2 h0 h1).cL b =
      (bimDims G R D z).length + (if b then 1 else 0) + 1 := rfl

end Outer

/-! ### The column part -/

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0) {O : List (BimCat F)}
  {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {d₀ : MonoidalDagger C₀} {G₀ : BimFunctor d₀ F}
  {x : OddInts} {c : SheetCode} {w : PrimCert} {Od : OddDetectorData d₀}
  (I : OddColumnInputs x c w Od G₀) (RT : I.RealTable)

/-- **The column table of the inputs at the realization with outer letters.** -/
def colTabOf (hO2 : 2 ≤ O.length) (h0 : O[0] = I.Gw.obj (I.D.letter false))
    (h1 : O[1] = I.Gw.obj (I.D.letter true)) (hk : 0 < F.k) :
    FlatTab (extData G R D hz O).flatCat (etaV (extData G R D hz O).F) I.cc
      (ofOuter (G := G) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 h0 h1).cL I.iota :=
  (ofOuter (G := G) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 h0 h1).flatTab RT hk

variable {R D hz} {prm : PairInts} {bnd : SkelInts → ℕ}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} {s₀ : Shape} {A₀ : ℕ → FM}

/-- **The column part of the supply of the sorted odd branch from its inputs** (Sections 43 and 44):
at a skeleton whose declared slots are those of the odd branch at the cyclic datum and the encodings of the
sorts of the inputs, a grading part whose outer sizes are those of outer letters beginning with the realized carriers,
and slots `gtl` of the grading part after `N₀` holding the outer actions, the completion by the appended slots of the
column table of the inputs (with any slots `mid` after them) and its further identities followed by any identities
passes the column checks, and the header and the further identities of the column part hold. -/
theorem colSupply_inputs (hF : SkelFacts G R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀) (hk : 0 < F.k)
    {g : GPart} (hO : g.outer.map (·.1) = O.map fun M => Fintype.card M.bim.ι) (hO2 : 2 ≤ O.length)
    (h0 : O[0] = I.Gw.obj (I.D.letter false)) (h1 : O[1] = I.Gw.obj (I.D.letter true)) {N₀ : ℕ}
    {mid : List DSlot}
    (hN : s₀.mats.length + ((colTabOf (G := G) R D hz I RT hO2 h0 h1 hk).colTl s₀.kdim (s₀.trL A₀) ++ mid).length ≤ N₀)
    {gtl : List DSlot} (hout : OuterSlots (extData G R D hz O) (bimDims G R D z).length g N₀ gtl)
    (gex : List (List MTok × List MTok)) :
    ColPass I.cc (s₀.extend ((colTabOf (G := G) R D hz I RT hO2 h0 h1 hk).tlAt s₀ A₀ N₀ mid gtl)
        ((colTabOf (G := G) R D hz I RT hO2 h0 h1 hk).exAt s₀ g ++ gex)).fillUniv g
        ((colTabOf (G := G) R D hz I RT hO2 h0 h1 hk).layAt s₀ g) ∧
      ∀ e ∈ (colTabOf (G := G) R D hz I RT hO2 h0 h1 hk).exAt s₀ g,
        (s₀.extend ((colTabOf (G := G) R D hz I RT hO2 h0 h1 hk).tlAt s₀ A₀ N₀ mid gtl)
          ((colTabOf (G := G) R D hz I RT hO2 h0 h1 hk).exAt s₀ g ++ gex)).fillUniv.IdOK
          (s₀.extendA A₀ ((colTabOf (G := G) R D hz I RT hO2 h0 h1 hk).tlAt s₀ A₀ N₀ mid gtl)) e := by
  have hlen : g.outer.length = O.length := by
    have := congrArg List.length hO
    simpa using this
  have hc_l : ∀ b, (ofOuter (G := G) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 h0 h1).cL b ≠ 0 ∧
      (ofOuter (G := G) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 h0 h1).cL b ≤
        (bimDims G R D z).length + g.outer.length := by
    intro b
    rw [ofOuter_cL, hlen]
    cases b <;> simp <;> omega
  refine colSupply hF hk (extFacts_extData hO) hc_l (colTabOf (G := G) R D hz I RT hO2 h0 h1 hk) ?_ I.iota_boxed
    I.iota_iso hN hout gex
  intro a ha c hc
  rcases CarrierLetters.col_mem RT _ ha with rfl | ⟨r, _, rfl⟩
  · exact absurd hc (List.not_mem_nil)
  · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hc
    exact hc_l b

end Supply

end SymPlGH.Decision.Compile.Bal.OddCol
