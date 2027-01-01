module

public import SymPlGH.Evaluation.Odd.Record.WordUnitAt
public import SymPlGH.Evaluation.Odd.Record.RouteTransfer

/-!
# The monomials of a comb at a member, and the cut of the member

Lemma 15.24 (a list of generator states is joined using the corner tables; the chain of the prefixes),
Lemma 15.17 (on `H_Y = Y Y^v` both supports are the cut of the member).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.CompPasses`: **the cut of the member passes the ranges of the letter algebras** (Lemma 15.17); then it
  commutes with the value of every open-end element (`PhaseComp.comp_comm_isOE`) and passes an open-end element on the
  left of a tensor product (`PhaseComp.sTen_ocut_right`), so a corner projection ignores the cut of its argument
  (`PhaseComp.cornerL_ocut`).
* `PhaseAction.mLetter`, `PhaseAction.ltenM`, `PhaseAction.rtenS`: the letter element of an entry of a monomial (the
  member, or the unit of the letter expanded over the members), the tensor product of the letter elements of a
  monomial nested to the left, and the tensor of the letter elements of a window of positions.
* `PhaseComp.monoL_eq_proj`: **a monomial of the chain of the prefixes is the corner projection of the tensor product of
  its letter elements** nested to the left, when the projected tensors absorb the inner corner projections
  (`PhaseComp.AbsorbLaw`).
* `PhaseAction.ltenM_split`, `PhaseAction.rtenS_two`: the nested tensor of a monomial splits at a position into the
  prefix and the window, and a window of at least two letters into the pair and the rest.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The cut of the member passes the open-end elements -/

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

variable (C : PhaseComp A) in
/-- **The cut of the member passes the ranges of the letter algebras** (Lemma 15.17: on `H_Y = Y Y^v` both supports are
the cut of the member): on the range of the neutral projection of every word, the left cut by the member agrees with
the right cut transported through the passage of the word. -/
def CompPasses : Prop :=
  ∀ U : List (Fin V.pieces), RecordDatum.PassesOn (R.leftMul C.comp) (wordPassage (R.refPassage laws) (A.nw U))
    (atUnit (R.regAlgebra laws) (A.projWord U))

variable {C : PhaseComp A}

/-- **The cut of the member commutes with the value of an open-end element** (Lemma 15.17): `e x = x e`, as the
commutation of its matrix with the left multiplication by `e`. -/
theorem comp_comm_isOE (hA : A.Laws) (hpass : C.CompPasses) {U : List (Fin V.pieces)} {x : A.St U}
    (hx : A.IsOE U x) :
    (R.leftMul C.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (A.nw U)) (WordIdx R.letterDim (A.nw U)) L.K)) *
        atUnit (R.regAlgebra laws) x =
      atUnit (R.regAlgebra laws) x *
        (R.leftMul C.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (A.nw [])) (WordIdx R.letterDim (A.nw [])) L.K)) := by
  have hcen : R.leftMul C.comp = R.rightMul C.comp := C.comp_central
  have hfix : atUnit (R.regAlgebra laws) (A.projWord U) * atUnit (R.regAlgebra laws) x =
      atUnit (R.regAlgebra laws) x :=
    (atUnit_compNode _ (A.projWord U) x).symm.trans (congrArg (atUnit (R.regAlgebra laws)) hx.2.2)
  -- the right action of the cut on the reference line is the left multiplication by the cut
  have htriv0 : passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) C.comp =
      R.leftMul C.comp ⊗ₖ (1 : Matrix Unit Unit L.K) := by
    ext ⟨s, u⟩ ⟨t, u'⟩
    cases u
    cases u'
    rw [RightLinVec.passRightAct_trivial laws, ← hcen]
    simp [Matrix.kroneckerMap_apply]
  have htriv : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (A.nw [])) C.comp =
      R.leftMul C.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (A.nw [])) (WordIdx R.letterDim (A.nw [])) L.K) := by
    rw [A.nw_nil]
    exact htriv0
  -- on the range of the neutral projection the right action of the cut is the left multiplication by the cut
  have hQ : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (A.nw U)) C.comp *
        atUnit (R.regAlgebra laws) (A.projWord U) =
      (R.leftMul C.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (A.nw U)) (WordIdx R.letterDim (A.nw U)) L.K)) *
        atUnit (R.regAlgebra laws) (A.projWord U) := by
    have hPo := (hA.obimod_projWord U).2.2 C.comp
    have hp := hpass U
    unfold RecordDatum.PassesOn at hp
    have hr : rightMulR (R.regAlgebra laws) C.comp = R.leftMul C.comp := hcen.symm
    rw [← hPo]
    unfold passRightAct
    rw [hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hp, Matrix.mul_assoc, Matrix.mul_assoc,
      RefPassage.cinv_c, Matrix.mul_one]
  calc (R.leftMul C.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (A.nw U)) (WordIdx R.letterDim (A.nw U)) L.K)) *
        atUnit (R.regAlgebra laws) x
      = (R.leftMul C.comp ⊗ₖ (1 : Matrix (WordIdx R.letterDim (A.nw U)) (WordIdx R.letterDim (A.nw U)) L.K)) *
          atUnit (R.regAlgebra laws) (A.projWord U) * atUnit (R.regAlgebra laws) x := by rw [Matrix.mul_assoc, hfix]
    _ = passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (A.nw U)) C.comp *
          atUnit (R.regAlgebra laws) x := by rw [← hQ, Matrix.mul_assoc, hfix]
    _ = atUnit (R.regAlgebra laws) x *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (A.nw [])) C.comp :=
        (hx.2.1 C.comp).symm
    _ = _ := by rw [htriv]

/-- **The cut passes an open-end element on the left of a tensor product**: `x ⊗ e y = e (x ⊗ y)`. -/
theorem sTen_ocut_right (hA : A.Laws) (hpass : C.CompPasses) {K K' : List (Fin V.pieces)} {x : A.St K}
    (hx : A.IsOE K x) (y : A.St K') : A.sTen x (ocut R C.comp y) = ocut R C.comp (A.sTen x y) := by
  unfold PhaseAction.sTen
  rw [otensor_ocut_right_of laws C.comp_central (PhaseWire.passes_nw_nil _) x y (comp_comm_isOE hA hpass hx),
    ocut_ocast]

/-- The cut of the left factor of a tensor product is the cut of the tensor product. -/
theorem sTen_ocut_left {K K' : List (Fin V.pieces)} (x : A.St K) (y : A.St K') :
    A.sTen (ocut R C.comp x) y = ocut R C.comp (A.sTen x y) := by
  unfold PhaseAction.sTen
  rw [otensor_ocut_left laws C.comp_central, ocut_ocast]

/-- The state product with a cut on the left is the cut of the state product. -/
theorem sMul_ocut_left (K : List (Fin V.pieces)) (x y : A.St K) :
    C.sMul K (ocut R C.comp x) y = ocut R C.comp (C.sMul K x y) := by
  have hb := C.actual_bimodule _ (NMor.wordMul C K).2
  unfold sMul
  rw [sTen_ocut_left, ocomp_ocut_right laws C.comp_central _ _ hb.1 hb.2.1]

/-- When the component passes, the state product with a cut on the right is the cut of the state
product. -/
theorem sMul_ocut_right (hA : A.Laws) (hpass : C.CompPasses) (K : List (Fin V.pieces)) {x : A.St K}
    (hx : A.IsOE K x) (y : A.St K) : C.sMul K x (ocut R C.comp y) = ocut R C.comp (C.sMul K x y) := by
  have hb := C.actual_bimodule _ (NMor.wordMul C K).2
  unfold sMul
  rw [sTen_ocut_right hA hpass hx, ocomp_ocut_right laws C.comp_central _ _ hb.1 hb.2.1]

/-- **A corner projection by an open-end element ignores the cut of its argument.** -/
theorem cornerL_ocut (hA : A.Laws) (hpass : C.CompPasses) (K : List (Fin V.pieces)) {D : A.St K}
    (hD : A.IsOE K D) (Y : A.St K) : C.cornerL D (ocut R C.comp Y) = C.cornerL D Y := by
  rw [cornerL_apply, cornerL_apply, sMul_ocut_right hA hpass K hD, sMul_ocut_left, sMul, ocut_ocomp,
    C.actual_cut _ _ _ (NMor.wordMul C K).2]

/-- Cutting twice by the component is cutting once. -/
theorem ocut_ocut_comp {u v : List (Fin R.letters)} (f : R.OMap u v) :
    ocut R C.comp (ocut R C.comp f) = ocut R C.comp f := by
  rw [ocut_ocut laws, C.comp_idem]

end PhaseComp

/-! ## The letter elements of a monomial -/

namespace PhaseAction

variable {V : VerShared R laws} (A : PhaseAction V)
variable (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (ue : Fin V.pieces → List L.K)

/-- **The letter element of an entry of a monomial**: the member, or the unit of the letter expanded over the members
by `ue`. -/
def mLetter (b : Fin V.pieces) : Option ℕ → A.St [b]
  | some g => xs b g
  | none => ∑ g ∈ Finset.range (ue b).length, (ue b).getD g 0 • xs b g

/-- **The tensor product of the letter elements of a monomial, nested to the left**, from an element `E₀` of the empty
prefix. -/
def ltenM (a : ℕ → Fin V.pieces) (μ : List (Option ℕ)) (E₀ : A.St (pfx a 0)) : ∀ j, A.St (pfx a j)
  | 0 => E₀
  | j + 1 => A.sTen (ltenM a μ E₀ j) (A.mLetter xs ue (a j) (μ.getD j none))

/-- **The tensor product of the letter elements of the positions `j, …, j + m - 1` of a monomial**, nested to the left
from the neutral projection of the empty word. -/
def rtenS (a : ℕ → Fin V.pieces) (μ : List (Option ℕ)) (j : ℕ) : ∀ m, A.St (CombExt.sfx a j m)
  | 0 => A.projWord []
  | m + 1 => A.sTen (rtenS a μ j m) (A.mLetter xs ue (a (j + m)) (μ.getD (j + m) none))

variable {A xs ue}

/-- Every moved letter is an opened element. -/
theorem isOE_mLetter (hxs : ∀ b g, A.IsOE [b] (xs b g)) (b : Fin V.pieces) :
    ∀ y, A.IsOE [b] (A.mLetter xs ue b y)
  | some g => hxs b g
  | none => isOE_sum _ _ _ fun g _ => hxs b g

/-- Every left tensor is an opened element. -/
theorem isOE_ltenM (hA : A.Laws) (hxs : ∀ b g, A.IsOE [b] (xs b g)) (a : ℕ → Fin V.pieces)
    (μ : List (Option ℕ)) {E₀ : A.St (pfx a 0)} (hE₀ : A.IsOE (pfx a 0) E₀) :
    ∀ j, A.IsOE (pfx a j) (A.ltenM xs ue a μ E₀ j)
  | 0 => hE₀
  | j + 1 => isOE_sTen hA (isOE_ltenM hA hxs a μ hE₀ j) (isOE_mLetter hxs _ _)

/-- The word projection of the empty word is an opened element. -/
theorem isOE_projWord_nil (hA : A.Laws) : A.IsOE [] (A.projWord []) :=
  ⟨(hA.obimod_projWord []).1, (hA.obimod_projWord []).2.2, hA.projWord_idem []⟩

/-- Every right tensor is an opened element. -/
theorem isOE_rtenS (hA : A.Laws) (hxs : ∀ b g, A.IsOE [b] (xs b g)) (a : ℕ → Fin V.pieces)
    (μ : List (Option ℕ)) (j : ℕ) : ∀ m, A.IsOE (CombExt.sfx a j m) (A.rtenS xs ue a μ j m)
  | 0 => isOE_projWord_nil hA
  | m + 1 => isOE_sTen hA (isOE_rtenS hA hxs a μ j m) (isOE_mLetter hxs _ _)

/-- The neutral projection of the empty word on the right of a left-linear element is neutral. -/
theorem sTen_projNil_right (hA : A.Laws) {K : List (Fin V.pieces)} (x : A.St K) (hx : R.LeftLinear x) :
    HEq (A.sTen x (A.projWord [])) x := by
  have e : A.sTen x (A.projWord []) =
      ocast R (by rw [A.nw_nil]; rfl) (A.nw_append K []).symm (otensor laws x (A.projWord [])) := rfl
  rw [e, hA.projWord_nil, otensor_ocast_right, otensor_oid_nil laws x hx, ocast_ocast, ocast_ocast]
  exact heq_ocast _ _ _

/-- The neutral projection of the empty word on the left of a left-linear element is neutral. -/
theorem sTen_projNil_left (hA : A.Laws) {K : List (Fin V.pieces)} (y : A.St K) (hy : R.LeftLinear y) :
    HEq (A.sTen (A.projWord []) y) y := by
  have e : A.sTen (A.projWord []) y =
      ocast R (by rw [A.nw_nil]; rfl) (A.nw_append [] K).symm (otensor laws (A.projWord []) y) := rfl
  rw [e, hA.projWord_nil, otensor_ocast_left, oid_nil_otensor laws y hy, ocast_ocast]
  exact heq_ocast _ _ _

/-- **The left-nested tensor of a monomial splits at the position `j`** into the prefix and the window. -/
theorem ltenM_split (hA : A.Laws) (hxs : ∀ b g, A.IsOE [b] (xs b g)) (a : ℕ → Fin V.pieces) (μ : List (Option ℕ))
    {E₀ : A.St (pfx a 0)} (hE₀ : A.IsOE (pfx a 0) E₀) (j : ℕ) :
    ∀ m, HEq (A.ltenM xs ue a μ E₀ (j + m)) (A.sTen (A.ltenM xs ue a μ E₀ j) (A.rtenS xs ue a μ j m))
  | 0 => (sTen_projNil_right hA _ (isOE_ltenM hA hxs a μ hE₀ j).1).symm
  | m + 1 => by
    have ih := ltenM_split hA hxs a μ hE₀ j m
    show HEq (A.sTen (A.ltenM xs ue a μ E₀ (j + m)) (A.mLetter xs ue (a (j + m)) (μ.getD (j + m) none)))
      (A.sTen (A.ltenM xs ue a μ E₀ j)
        (A.sTen (A.rtenS xs ue a μ j m) (A.mLetter xs ue (a (j + m)) (μ.getD (j + m) none))))
    refine (A.heq_sTen (CombExt.pfx_add a j m) rfl ih HEq.rfl).trans ?_
    rw [sTen_assoc]
    exact A.castW_heq _ _

/-- **The window from the position `j` with at least two letters** is the tensor of the two first letters with the
rest. -/
theorem rtenS_two (hA : A.Laws) (hxs : ∀ b g, A.IsOE [b] (xs b g)) (a : ℕ → Fin V.pieces) (μ : List (Option ℕ))
    (j : ℕ) : ∀ m, HEq (A.rtenS xs ue a μ j (m + 2))
      (A.sTen (A.sTen (A.mLetter xs ue (a j) (μ.getD j none)) (A.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
        (A.rtenS xs ue a μ (j + 2) m))
  | 0 => by
    show HEq (A.sTen (A.sTen (A.projWord []) (A.mLetter xs ue (a j) (μ.getD j none)))
      (A.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
      (A.sTen (A.sTen (A.mLetter xs ue (a j) (μ.getD j none)) (A.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
        (A.projWord []))
    refine (A.heq_sTen (List.nil_append _) rfl (sTen_projNil_left hA _ (isOE_mLetter hxs _ _).1) HEq.rfl).trans ?_
    exact (sTen_projNil_right hA _ (isOE_sTen hA (isOE_mLetter hxs _ _) (isOE_mLetter hxs _ _)).1).symm
  | m + 1 => by
    have ih := rtenS_two hA hxs a μ j m
    have hidx : j + (m + 2) = j + 2 + m := by omega
    show HEq (A.sTen (A.rtenS xs ue a μ j (m + 2)) (A.mLetter xs ue (a (j + (m + 2))) (μ.getD (j + (m + 2)) none)))
      (A.sTen (A.sTen (A.mLetter xs ue (a j) (μ.getD j none)) (A.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
        (A.sTen (A.rtenS xs ue a μ (j + 2) m) (A.mLetter xs ue (a (j + 2 + m)) (μ.getD (j + 2 + m) none))))
    rw [hidx]
    refine (A.heq_sTen (CombExt.sfx_two a j m) rfl ih HEq.rfl).trans ?_
    rw [sTen_assoc]
    exact A.castW_heq _ _

end PhaseAction

/-! ## The monomials of the chain of the prefixes -/

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}
  {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {ue : Fin V.pieces → List L.K}
  {a : ℕ → Fin V.pieces} {Dc : ∀ k, A.St (pfx a k)}

/-- **One letter of a monomial** is the corner projection of the tensor product with its letter element. -/
theorem Tu_eq_cornerL (k : ℕ) (y : Option ℕ) (Y : A.St (pfx a k)) :
    CChain.Tu (C.elemT a Dc xs) (V.ueAt ue a) k y Y =
      C.cornerL (Dc (k + 1)) (A.sTen Y (A.mLetter xs ue (a k) y)) := by
  cases y with
  | some g => rfl
  | none =>
    show ∑ g ∈ Finset.range (ue (a k)).length, (ue (a k)).getD g 0 • C.cornerL (Dc (k + 1)) (A.sTen Y (xs (a k) g)) =
      C.cornerL (Dc (k + 1)) (A.sTen Y (∑ g ∈ Finset.range (ue (a k)).length, (ue (a k)).getD g 0 • xs (a k) g))
    let F : A.St [a k] →ₗ[L.K] A.St (pfx a (k + 1)) :=
      (C.cornerL (Dc (k + 1))).comp (sTenL A Y : A.St [a k] →ₗ[L.K] A.St (pfx a k ++ [a k]))
    have h := map_sum F (fun g => (ue (a k)).getD g 0 • xs (a k) g) (Finset.range (ue (a k)).length)
    simp only [map_smul] at h
    exact h.symm

/-- **The absorption of the inner projection by a letter of a monomial.** -/
theorem cornerL_sTen_absorb (Λ : C.AbsorbLaw a Dc xs) (k : ℕ) (y : Option ℕ) (Y : A.St (pfx a k))
    (hY : A.IsOE (pfx a k) Y) :
    C.cornerL (Dc (k + 1)) (A.sTen (C.cornerL (Dc k) Y) (A.mLetter xs ue (a k) y)) =
      C.cornerL (Dc (k + 1)) (A.sTen Y (A.mLetter xs ue (a k) y)) := by
  rw [← Tu_eq_cornerL, ← Tu_eq_cornerL]
  cases y with
  | some g => exact Λ.absorb k g Y hY
  | none =>
    show ∑ g ∈ Finset.range (ue (a k)).length, (ue (a k)).getD g 0 • C.elemT a Dc xs k g (C.cornerL (Dc k) Y) =
      ∑ g ∈ Finset.range (ue (a k)).length, (ue (a k)).getD g 0 • C.elemT a Dc xs k g Y
    exact Finset.sum_congr rfl fun g _ => by rw [cornerL_apply, Λ.absorb k g Y hY]

/-- **A monomial of the chain of the prefixes is the corner projection of the tensor product of its letter elements**
nested to the left (Lemma 15.24). -/
theorem monoL_eq_proj (hA : A.Laws) (Λ : C.AbsorbLaw a Dc xs) (hD₀ : A.IsOE (pfx a 0) (Dc 0))
    (μ : List (Option ℕ)) :
    ∀ j, CChain.monoL (C.elemT a Dc xs) (elemOne a Dc) (V.ueAt ue a) μ (j + 1) =
      C.cornerL (Dc (j + 1)) (A.ltenM xs ue a μ (Dc 0) (j + 1))
  | 0 => Tu_eq_cornerL 0 _ _
  | j + 1 => by
    show CChain.Tu (C.elemT a Dc xs) (V.ueAt ue a) (j + 1) (μ.getD (j + 1) none)
      (CChain.monoL (C.elemT a Dc xs) (elemOne a Dc) (V.ueAt ue a) μ (j + 1)) = _
    rw [monoL_eq_proj hA Λ hD₀ μ j, Tu_eq_cornerL,
      cornerL_sTen_absorb Λ _ _ _ (PhaseAction.isOE_ltenM hA Λ.isOE_xs a μ hD₀ (j + 1))]
    rfl

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
