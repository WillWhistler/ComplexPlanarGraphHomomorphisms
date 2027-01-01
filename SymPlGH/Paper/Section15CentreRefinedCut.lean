module

public import SymPlGH.Paper.Section15CellRefinedTransfer
public import SymPlGH.Evaluation.Odd.Fine.CentreRefinedCut
public import SymPlGH.Paper.Section15CornerBelow
public import SymPlGH.Evaluation.Odd.Fine.HostStandard

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut at a reference refined by the numbered centre (Lemma 15.17(b), step 15.p.4)

A reference refining the reference of the fine cut, with a column chain from it, carries the fine cut once the
fine strands are realized at a corner of the refined reference. This file builds the refined cut from such data.

* `carried_unit_gram`, `FineCut.carriedStrands_flatStandard`: a realization keeps the Gram of a state, so the host
  of the carried fine strands is standard when the refined letters have as many coordinates as the fine ones;
* `Refinement`: a refined reference with its chain, a minimal passing corner, the opened letters there and
  a realization of the fine strands under which the structure maps of the fine cut are realizable;
* `Refinement.cut`: **the cut at the refined reference** (`CentreRefinedCut`), with the carried strands,
  crossings and vacuum, and any family of states of the host as the copies of the centre;
* `Refinement.cut_closedScalar`: at that cut the closed arrows natural for both strands are scalars.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

/-! ### A realization keeps the Gram of a state -/

section Gram

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} {A' : L → BimCat F'}
  {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}
  (B : WordBridge A A' R R')

/-- **A realization keeps the Gram of a state**: if a realizable state `u` has the Gram `g` times the identity, so
has its realization. -/
theorem carried_unit_gram {Z : BalObj A} {u : 𝟙_ (BalObj A) ⟶ Z} (hu : B.Nat u) {g : ℂ}
    (h : (mat (BalObj.hom u))ᴴ * mat (BalObj.hom u) = g • 1) :
    (mat (BalObj.hom (B.map u hu)))ᴴ * mat (BalObj.hom (B.map u hu)) = g • 1 := by
  have e : u ≫ (BalObj.monoidalDagger A).adjoint u = g • 𝟙 _ := by
    apply BimCat.mat_injective
    change mat (BalObj.hom (u ≫ (BalObj.monoidalDagger A).adjoint u)) = g • (1 : Matrix _ _ ℂ)
    rw [bal_mat_comp, bal_mat_adjoint, h]
  have e' : B.map u hu ≫ (BalObj.monoidalDagger A').adjoint (B.map u hu) = g • 𝟙 _ := by
    rw [← B.map_adjoint hu (B.nat_adjoint hu), B.fold_comp,
      B.map_eq _ (B.nat_smul g (B.nat_id _)) e, B.map_smul g (B.nat_id _), B.map_id]
  have e'' := congrArg (fun f => mat (BalObj.hom f)) e'
  simp only [bal_mat_comp, bal_mat_adjoint] at e''
  exact e''

end Gram

/-! ### The refined cut -/

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}

namespace FineCut

section Standard

variable {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ}
  {r' : ℕ} {V' : Matrix Y (Fin r') ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV' : CornerData (regularAlg m laws) V'} {hp' : V' * V'ᴴ ∈ regularAlg m laws}
  {Dl : Bool → OpenedLetterData laws std hV' hp'} {hk' : 0 < (cornerRefFrobenius hV').k}
  {c : FineCut d} {B : c.Bridge Dl hk'}

/-- **The host of the carried fine strands is standard** when the refined letters have as many coordinates as the
fine strand letters: the units are carried with their Grams `|Y|`, and the opened letters are free over the
corner. -/
theorem carriedStrands_flatStandard (hB : c.Realizable B)
    (hY : ∀ p, Fintype.card (Dl p).Y = Fintype.card (d.strandLetters c.R c.hV c.hp c.pass p).Y) :
    (FineCut.carriedStrands hB).host.FlatStandard := by
  have gR := OpenedLetterData.unit_gram_ones (d.strandLetters c.R c.hV c.hp c.pass) true rfl
  have gL := OpenedLetterData.unit_gram_ones (d.strandLetters c.R c.hV c.hp c.pass) false rfl
  refine CutStrands.flatStandard (FineCut.carriedStrands hB) (Fintype.card (Dl true).Y) (Fintype.card (Dl false).Y)
    ?_ ?_ ?_ ?_
  · rw [hY true]
    exact carried_unit_gram B hB.unitR gR
  · rw [hY false]
    exact carried_unit_gram B hB.unitL gL
  · exact (Dl true).card_letter
  · exact (Dl false).trace_letter_left

end Standard

end FineCut

variable (c : FineCut d)

/-- **A refinement of the fine cut**: a reference `(m', η')` with a column chain from the reference of `c`, a corner
`V'` of positive dimension minimal among the projections passing the passages of two opened letters at it, and a
realization of the words of the fine strands in the words of these letters, under which the structure maps of the
fine cut are realizable, the host of the carried strands being standard. -/
structure Refinement (c : FineCut d) where
  k' : ℕ
  m' : Matrix (Fin k') (Fin k' × Fin k') ℂ
  η' : Matrix (Fin k') Unit ℂ
  chain : RefChain c.R m' η'
  r' : ℕ
  V' : Matrix (Fin k') (Fin r') ℂ
  hV : CornerData (regularAlg m' chain.laws) V'
  hp : V' * V'ᴴ ∈ regularAlg m' chain.laws
  hk : 0 < (cornerRefFrobenius hV).k
  Dl : Bool → OpenedLetterData chain.laws chain.std hV hp
  B : c.Bridge Dl hk
  hB : c.Realizable B
  hmin : ∀ z, PassingProj m' η' chain.laws (fun j => (Dl j).c) z →
    z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0
  hstd : (FineCut.carriedStrands hB).host.FlatStandard

namespace Refinement

variable {c} (I : Refinement c)

/-- **The cut at a refinement of the fine cut** (Lemma 15.17(b), step 15.p.4): the carried strands, crossings and
vacuum of the fine cut at the refined corner, with the given states of the host as the copies of the centre. -/
def cut (nc : ℕ) (copy : Fin nc → (𝟙_ (BalObj (openedLetters I.Dl)) ⟶ (FineCut.carriedStrands I.hB).hostObj)) :
    CentreRefinedCut c.R where
  k' := I.k'
  m' := I.m'
  η' := I.η'
  chain := I.chain
  r' := I.r'
  V' := I.V'
  hV := I.hV
  hp := I.hp
  hk := I.hk
  L := Bool
  Dl := I.Dl
  Ks := FineCut.carriedStrands I.hB
  Cr := (FineCut.carriedCrossings I.hB I.hmin).toCutCrossingsCore
  W := FineCut.carriedVacuum I.hB I.hmin
  hostLaws := (FineCut.carriedCrossings I.hB I.hmin).toCutCrossingsCore.hostFrobeniusLaws
  hostStd := I.hstd
  nc := nc
  copy := copy

variable (nc : ℕ) (copy : Fin nc → (𝟙_ (BalObj (openedLetters I.Dl)) ⟶ (FineCut.carriedStrands I.hB).hostObj))

theorem cut_Ks : (I.cut nc copy).Ks = FineCut.carriedStrands I.hB := rfl

theorem cut_Cr : (I.cut nc copy).Cr = (FineCut.carriedCrossings I.hB I.hmin).toCutCrossingsCore := rfl

theorem cut_W : (I.cut nc copy).W = FineCut.carriedVacuum I.hB I.hmin := rfl

theorem cut_copy : (I.cut nc copy).copy = copy := rfl

/-- **The closed arrows natural for both strands are scalars** at the refined cut (the minimality of the corner). -/
theorem cut_closedScalar :
    ∀ z : 𝟙_ (BalObj (openedLetters (I.cut nc copy).Dl)) ⟶ 𝟙_ (BalObj (openedLetters (I.cut nc copy).Dl)),
      (∀ p, ((I.cut nc copy).Cr.Xs p).Natural z) → ∃ a : ℂ, z = a • 𝟙 _ :=
  (FineCut.carriedCrossings I.hB I.hmin).scalar

end Refinement

end SymPlGH.Paper.Section15
