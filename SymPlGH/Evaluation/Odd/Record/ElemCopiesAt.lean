module

public import SymPlGH.Evaluation.Odd.Record.ElemCopies
public import SymPlGH.Evaluation.Odd.Record.ElemTensorAt
public import SymPlGH.Evaluation.Odd.Record.ElemHistAt

/-!
# Generator copies joined along the chain of the prefixes, at a member

See Section 15.

At a member `C` of the phase calculation over an abstract action, along the chain of the prefixes of a letter function,
the chain of a monomial of letter members is the corner projection of the product of the letter elements nested to
the left (`PhaseComp.chainT_eq_proj`), when the letter elements are open-end and the projected tensor absorbs the
corner of its input (`PhaseComp.AbsorbLaw`); so the element obtained by joining a copy of a generator, whose state is
the combination `β` of products of letter elements, is the corner projection of the tensor product with the generator
state (`PhaseComp.copyElem_eq_proj`), and so is the element after joining a list of copies
(`PhaseComp.copiesElem_eq_proj`).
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

namespace PhaseComp

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
  {A : PhaseAction V} (C : PhaseComp A)

/-- **The corner projection `y ↦ D y D`** at the member, as a linear map. -/
def cornerL {K : List (Fin V.pieces)} (D : A.St K) : A.St K →ₗ[L.K] A.St K where
  toFun y := C.sMul K (C.sMul K D y) D
  map_add' y y' := by rw [sMul_add_right, sMul_add_left]
  map_smul' c y := by rw [sMul_smul_right, sMul_smul_left]; rfl

/-- The left corner of `y` at `D`, at a member, is the product `D y D`. -/
theorem cornerL_apply {K : List (Fin V.pieces)} (D y : A.St K) : C.cornerL D y = C.sMul K (C.sMul K D y) D :=
  rfl

variable (A) in
/-- The tensor product with a fixed left factor as a linear map. -/
def sTenL {K K' : List (Fin V.pieces)} (x : A.St K) : A.St K' →ₗ[L.K] A.St (K ++ K') where
  toFun y := A.sTen x y
  map_add' y y' := PhaseAction.sTen_add_right x y y'
  map_smul' c y := PhaseAction.sTen_smul_right c x y

/-- The left state tensor is the state tensor, at a member. -/
theorem sTenL_apply {K K' : List (Fin V.pieces)} (x : A.St K) (y : A.St K') : sTenL A x y = A.sTen x y :=
  rfl

variable (a : ℕ → Fin V.pieces) (Dc : ∀ k, A.St (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b])

/-- **The laws of the joins of generator copies** at the member (Lemma 15.24): the letter elements are
open-end, and the projected tensor with a letter member absorbs the corner of its input
(`D_{k+1} ((D_k Y D_k) ⊗ x) D_{k+1} = D_{k+1} (Y ⊗ x) D_{k+1}` for open-end `Y`). -/
structure AbsorbLaw : Prop where
  isOE_xs : ∀ b g, A.IsOE [b] (xs b g)
  absorb : ∀ k g (Y : A.St (pfx a k)), A.IsOE (pfx a k) Y →
    C.elemT a Dc xs k g (C.sMul (pfx a k) (C.sMul (pfx a k) (Dc k) Y) (Dc k)) = C.elemT a Dc xs k g Y

variable {C a Dc xs}

/-- **The chain of a monomial is the corner projection of the product nested to the left** (Section 15). -/
theorem chainT_eq_proj (hA : A.Laws) (Λ : C.AbsorbLaw a Dc xs) (p : ℕ) (h : List ℕ) (E : A.St (pfx a p))
    (hE : A.IsOE (pfx a p) E) :
    ∀ j, CChain.chainT (C.elemT a Dc xs) p h (j + 1) E = C.cornerL (Dc (p + (j + 1))) (A.lten xs a p h (j + 1) E)
  | 0 => rfl
  | j + 1 => by
    show C.elemT a Dc xs (p + (j + 1)) (h.getD (j + 1) 0) (CChain.chainT (C.elemT a Dc xs) p h (j + 1) E) = _
    rw [chainT_eq_proj hA Λ p h E hE j, cornerL_apply,
      Λ.absorb _ _ _ (PhaseAction.isOE_lten A xs a hA Λ.isOE_xs p h E hE (j + 1))]
    rfl

/-- **The element of a joined copy** (Section 15): when the state `G` of a generator on the word `b :: w` is the
combination with the coefficients `β` of the products of the letter elements over the multi-indices, and the letters
`p, …, p + |w|` of `a` are `b :: w`, joining the copy to an open-end element `E` of the prefix of length `p` gives the
corner projection of the tensor product of `E` with `G`. -/
theorem copyElem_eq_proj (hA : A.Laws) (Λ : C.AbsorbLaw a Dc xs) (d p : ℕ) (β : List L.K) (b : Fin V.pieces)
    (w : List (Fin V.pieces)) (G : A.St (b :: w))
    (hG : G = ((CChain.idxs d (w.length + 1)).map fun h => β.getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum)
    (hab : ∀ i (hi : i < w.length + 1), a (p + i) = (b :: w)[i]) (E : A.St (pfx a p))
    (hE : A.IsOE (pfx a p) E) :
    CChain.copyElem d (C.elemT a Dc xs) p β E (w.length + 1) 0 =
      C.cornerL (Dc (p + (w.length + 1))) (A.castW (V.pfx_add_eq a p b w hab).symm (A.sTen E G)) := by
  rw [CChain.copyElem_eq_sum, hG, ← sTenL_apply, map_list_sum, List.map_map, map_list_sum, List.map_map,
    map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun h hh => ?_
  simp only [Function.comp_apply, Nat.mul_zero, Nat.add_zero, map_smul]
  rw [chainT_eq_proj hA Λ p h E hE w.length, sTenL_apply, ← A.lten_eq_sTen_rten xs a p h E b w hab,
    PhaseAction.castW_castW]
  rfl

/-- **The chain of a monomial absorbs the corner of its input** (Section 15). -/
theorem chainT_cornerL (Λ : C.AbsorbLaw a Dc xs) (p : ℕ) (h : List ℕ) (Y : A.St (pfx a p))
    (hY : A.IsOE (pfx a p) Y) :
    ∀ j, CChain.chainT (C.elemT a Dc xs) p h (j + 1) (C.cornerL (Dc p) Y) =
      CChain.chainT (C.elemT a Dc xs) p h (j + 1) Y
  | 0 => Λ.absorb p _ Y hY
  | j + 1 => congrArg (C.elemT a Dc xs (p + (j + 1)) (h.getD (j + 1) 0)) (chainT_cornerL Λ p h Y hY j)

/-- **Joining a copy absorbs the corner of its input.** -/
theorem copyElem_cornerL (Λ : C.AbsorbLaw a Dc xs) (d p : ℕ) (β : List L.K) (Y : A.St (pfx a p))
    (hY : A.IsOE (pfx a p) Y) (j : ℕ) :
    CChain.copyElem d (C.elemT a Dc xs) p β (C.cornerL (Dc p) Y) (j + 1) 0 =
      CChain.copyElem d (C.elemT a Dc xs) p β Y (j + 1) 0 := by
  rw [CChain.copyElem_eq_sum, CChain.copyElem_eq_sum]
  exact congrArg List.sum (List.map_congr_left fun h _ => by rw [chainT_cornerL Λ p h Y hY j])

variable (A a) in
/-- **The tensor products of `E₀` with the states of the copies** `0, …, i - 1`, nested to the left, on the prefix
reached after the copies (the copy `i` on the word `bs i :: ws i`). -/
def copiesTen (bs : ℕ → Fin V.pieces) (ws : ℕ → List (Fin V.pieces)) (G : (i : ℕ) → A.St (bs i :: ws i)) (p₀ : ℕ)
    (E₀ : A.St (pfx a p₀)) (hab : ∀ i t (ht : t < (ws i).length + 1),
      a (CChain.lvl (fun i => (ws i).length + 1) p₀ i + t) = (bs i :: ws i)[t]) :
    ∀ i, A.St (pfx a (CChain.lvl (fun i => (ws i).length + 1) p₀ i))
  | 0 => E₀
  | i + 1 => A.castW (V.pfx_add_eq a _ (bs i) (ws i) (hab i)).symm (A.sTen (copiesTen bs ws G p₀ E₀ hab i) (G i))

/-- **The element after joining generator copies** (Lemma 15.24, joining generator states in their given order): when
the state of every copy is the combination `β i` of products of letter elements, the copies sit at consecutive letters
of `a`, `E₀` and the copy states are open-end, the element of the chain after the copies `0, …, i` is the corner
projection of the tensor product of `E₀` with the copy states. -/
theorem copiesElem_eq_proj (hA : A.Laws) (Λ : C.AbsorbLaw a Dc xs) (d : ℕ) (bs : ℕ → Fin V.pieces)
    (ws : ℕ → List (Fin V.pieces)) (G : (i : ℕ) → A.St (bs i :: ws i)) (p₀ : ℕ) (E₀ : A.St (pfx a p₀))
    (β : ℕ → List L.K)
    (hG : ∀ i, G i = ((CChain.idxs d ((ws i).length + 1)).map fun h =>
      (β i).getD (CChain.codeOf d h) 0 • A.rten1 xs (bs i) (ws i) h).sum)
    (hab : ∀ i t (ht : t < (ws i).length + 1),
      a (CChain.lvl (fun i => (ws i).length + 1) p₀ i + t) = (bs i :: ws i)[t])
    (hE₀ : A.IsOE (pfx a p₀) E₀) (hGo : ∀ i, A.IsOE (bs i :: ws i) (G i)) :
    ∀ i, CChain.copiesElem d (C.elemT a Dc xs) (fun i => (ws i).length + 1) β p₀ E₀ (i + 1) =
      C.cornerL (Dc (CChain.lvl (fun i => (ws i).length + 1) p₀ (i + 1)))
        (copiesTen A a bs ws G p₀ E₀ hab (i + 1)) := by
  have hP : ∀ i, A.IsOE _ (copiesTen A a bs ws G p₀ E₀ hab i) := by
    intro i
    induction i with
    | zero => exact hE₀
    | succ i ih => exact PhaseAction.isOE_castW A _ (PhaseAction.isOE_sTen hA ih (hGo i))
  intro i
  induction i with
  | zero =>
    exact copyElem_eq_proj hA Λ d _ (β 0) (bs 0) (ws 0) (G 0) (hG 0) (hab 0) E₀ hE₀
  | succ i ih =>
    show CChain.copyElem d (C.elemT a Dc xs) _ (β (i + 1))
      (CChain.copiesElem d (C.elemT a Dc xs) (fun i => (ws i).length + 1) β p₀ E₀ (i + 1))
        ((ws (i + 1)).length + 1) 0 = _
    rw [ih, copyElem_cornerL Λ d _ (β (i + 1)) _ (hP (i + 1)) (ws (i + 1)).length]
    exact copyElem_eq_proj hA Λ d _ (β (i + 1)) (bs (i + 1)) (ws (i + 1)) (G (i + 1)) (hG (i + 1)) (hab (i + 1)) _
      (hP (i + 1))

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
