module

public import SymPlGH.Evaluation.Odd.Record.ElemTensor
public import SymPlGH.Evaluation.Odd.Record.ElemOpenEnd

/-!
# Generator copies joined along the chain of the prefixes

See Section 15.

Along the chain of the prefixes of a letter function, the chain of a monomial of letter members is the corner
projection of the product of the letter elements nested to the left (`chainT_eq_proj`), when the letter elements are
open-end and the projected tensor absorbs the corner of its input (`AbsorbLaw`); so the element obtained by joining a copy of a generator, whose state is
the combination `β` of products of letter elements, is the corner projection of the tensor product with the generator
state (`copyElem_eq_proj`).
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

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)

/-- **The corner projection `y ↦ D y D`** as a linear map. -/
def cornerL {K : List (Fin W.pieces)} (D : W.St laws K) : W.St laws K →ₗ[L.K] W.St laws K where
  toFun y := W.sMul K (W.sMul K D y) D
  map_add' y y' := by rw [sMul_add_right, sMul_add_left]
  map_smul' c y := by rw [sMul_smul_right, sMul_smul_left]; rfl

/-- The left corner of `y` at `D` is the product `D y D`. -/
theorem cornerL_apply {K : List (Fin W.pieces)} (D y : W.St laws K) : W.cornerL D y = W.sMul K (W.sMul K D y) D :=
  rfl

/-- The tensor product with a fixed left factor as a linear map. -/
def sTenL {K K' : List (Fin W.pieces)} (x : W.St laws K) : W.St laws K' →ₗ[L.K] W.St laws (K ++ K') where
  toFun y := W.sTen x y
  map_add' y y' := sTen_add_right W x y y'
  map_smul' c y := sTen_smul_right W c x y

/-- The left state tensor is the state tensor. -/
theorem sTenL_apply {K K' : List (Fin W.pieces)} (x : W.St laws K) (y : W.St laws K') : W.sTenL x y = W.sTen x y :=
  rfl

variable (a : ℕ → Fin W.pieces) (Dc : ∀ k, W.St laws (pfx a k)) (xs : (b : Fin W.pieces) → ℕ → W.St laws [b])

/-- **The laws of the joins of generator copies** (Lemma 15.24): the letter elements are open-end, and the
projected tensor with a letter member absorbs the corner of its input
(`D_{k+1} ((D_k Y D_k) ⊗ x) D_{k+1} = D_{k+1} (Y ⊗ x) D_{k+1}` for open-end `Y`). -/
structure AbsorbLaw : Prop where
  isOE_xs : ∀ b g, W.IsOE [b] (xs b g)
  absorb : ∀ k g (Y : W.St laws (pfx a k)), W.IsOE (pfx a k) Y →
    W.elemT a Dc xs k g (W.sMul (pfx a k) (W.sMul (pfx a k) (Dc k) Y) (Dc k)) = W.elemT a Dc xs k g Y

variable {W a Dc xs}

/-- The left tensor of open-end elements is an open-end element. -/
theorem isOE_lten (Λ : W.AbsorbLaw a Dc xs) (p : ℕ) (h : List ℕ) (E : W.St laws (pfx a p)) (hE : W.IsOE (pfx a p) E) :
    ∀ j, W.IsOE (pfx a (p + j)) (W.lten xs a p h j E)
  | 0 => hE
  | j + 1 => W.isOE_sTen _ _ _ _ (isOE_lten Λ p h E hE j) (Λ.isOE_xs _ _)

/-- **The chain of a monomial is the corner projection of the product nested to the left** (Section 15). -/
theorem chainT_eq_proj (Λ : W.AbsorbLaw a Dc xs) (p : ℕ) (h : List ℕ) (E : W.St laws (pfx a p))
    (hE : W.IsOE (pfx a p) E) :
    ∀ j, CChain.chainT (W.elemT a Dc xs) p h (j + 1) E =
      W.cornerL (Dc (p + (j + 1))) (W.lten xs a p h (j + 1) E)
  | 0 => rfl
  | j + 1 => by
    show W.elemT a Dc xs (p + (j + 1)) (h.getD (j + 1) 0) (CChain.chainT (W.elemT a Dc xs) p h (j + 1) E) = _
    rw [chainT_eq_proj Λ p h E hE j, cornerL_apply, Λ.absorb _ _ _ (isOE_lten Λ p h E hE (j + 1))]
    rfl

/-- **The element of a joined copy** (Section 15): when the state `G` of a generator on the word `b :: w` is the
combination with the coefficients `β` of the products of the letter elements over the multi-indices, and the letters
`p, …, p + |w|` of `a` are `b :: w`, joining the copy to an open-end element `E` of the prefix of length `p` gives the
corner projection of the tensor product of `E` with `G`. -/
theorem copyElem_eq_proj (Λ : W.AbsorbLaw a Dc xs) (d p : ℕ) (β : List L.K) (b : Fin W.pieces)
    (w : List (Fin W.pieces)) (G : W.St laws (b :: w))
    (hG : G = ((CChain.idxs d (w.length + 1)).map fun h => β.getD (CChain.codeOf d h) 0 • W.rten1 xs b w h).sum)
    (hab : ∀ i (hi : i < w.length + 1), a (p + i) = (b :: w)[i]) (E : W.St laws (pfx a p))
    (hE : W.IsOE (pfx a p) E) :
    CChain.copyElem d (W.elemT a Dc xs) p β E (w.length + 1) 0 =
      W.cornerL (Dc (p + (w.length + 1))) (W.castW (W.pfx_add_eq a p b w hab).symm (W.sTen E G)) := by
  rw [CChain.copyElem_eq_sum, hG, ← sTenL_apply, map_list_sum, List.map_map, map_list_sum, List.map_map,
    map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun h hh => ?_
  simp only [Function.comp_apply, Nat.mul_zero, Nat.add_zero, map_smul]
  rw [chainT_eq_proj Λ p h E hE w.length, sTenL_apply, ← W.lten_eq_sTen_rten xs a p h E b w hab, castW_castW]
  rfl

/-- Open-end elements are invariant under casting the word. -/
theorem isOE_castW {K K' : List (Fin W.pieces)} (h : K = K') {y : W.St laws K} (hy : W.IsOE K y) :
    W.IsOE K' (W.castW h y) := by
  subst h
  exact hy

/-- **The chain of a monomial absorbs the corner of its input** (Section 15). -/
theorem chainT_cornerL (Λ : W.AbsorbLaw a Dc xs) (p : ℕ) (h : List ℕ) (Y : W.St laws (pfx a p))
    (hY : W.IsOE (pfx a p) Y) :
    ∀ j, CChain.chainT (W.elemT a Dc xs) p h (j + 1) (W.cornerL (Dc p) Y) =
      CChain.chainT (W.elemT a Dc xs) p h (j + 1) Y
  | 0 => Λ.absorb p _ Y hY
  | j + 1 => congrArg (W.elemT a Dc xs (p + (j + 1)) (h.getD (j + 1) 0)) (chainT_cornerL Λ p h Y hY j)

/-- **Joining a copy absorbs the corner of its input.** -/
theorem copyElem_cornerL (Λ : W.AbsorbLaw a Dc xs) (d p : ℕ) (β : List L.K) (Y : W.St laws (pfx a p))
    (hY : W.IsOE (pfx a p) Y) (j : ℕ) :
    CChain.copyElem d (W.elemT a Dc xs) p β (W.cornerL (Dc p) Y) (j + 1) 0 =
      CChain.copyElem d (W.elemT a Dc xs) p β Y (j + 1) 0 := by
  rw [CChain.copyElem_eq_sum, CChain.copyElem_eq_sum]
  exact congrArg List.sum (List.map_congr_left fun h _ => by rw [chainT_cornerL Λ p h Y hY j])

variable (bs : ℕ → Fin W.pieces) (ws : ℕ → List (Fin W.pieces)) (G : (i : ℕ) → W.St laws (bs i :: ws i))
  (p₀ : ℕ) (E₀ : W.St laws (pfx a p₀))

/-- **The tensor products of `E₀` with the states of the copies** `0, …, i - 1`, nested to the left, on the prefix
reached after the copies (the copy `i` on the word `bs i :: ws i`). -/
def copiesTen (hab : ∀ i t (ht : t < (ws i).length + 1),
    a (CChain.lvl (fun i => (ws i).length + 1) p₀ i + t) = (bs i :: ws i)[t]) :
    ∀ i, W.St laws (pfx a (CChain.lvl (fun i => (ws i).length + 1) p₀ i))
  | 0 => E₀
  | i + 1 => W.castW (W.pfx_add_eq a _ (bs i) (ws i) (hab i)).symm (W.sTen (copiesTen hab i) (G i))

/-- **The element after joining generator copies** (Lemma 15.24, joining generator states in their given order): when
the state of every copy is the combination `β i` of products of letter elements, the copies sit at consecutive letters
of `a`, `E₀` and the copy states are open-end, the element of the chain after the copies `0, …, i` is the corner
projection of the tensor product of `E₀` with the copy states. -/
theorem copiesElem_eq_proj (Λ : W.AbsorbLaw a Dc xs) (d : ℕ) (β : ℕ → List L.K)
    (hG : ∀ i, G i = ((CChain.idxs d ((ws i).length + 1)).map fun h =>
      (β i).getD (CChain.codeOf d h) 0 • W.rten1 xs (bs i) (ws i) h).sum)
    (hab : ∀ i t (ht : t < (ws i).length + 1),
      a (CChain.lvl (fun i => (ws i).length + 1) p₀ i + t) = (bs i :: ws i)[t])
    (hE₀ : W.IsOE (pfx a p₀) E₀) (hGo : ∀ i, W.IsOE (bs i :: ws i) (G i)) :
    ∀ i, CChain.copiesElem d (W.elemT a Dc xs) (fun i => (ws i).length + 1) β p₀ E₀ (i + 1) =
      W.cornerL (Dc (CChain.lvl (fun i => (ws i).length + 1) p₀ (i + 1))) (W.copiesTen bs ws G p₀ E₀ hab (i + 1)) := by
  have hP : ∀ i, W.IsOE _ (W.copiesTen bs ws G p₀ E₀ hab i) := by
    intro i
    induction i with
    | zero => exact hE₀
    | succ i ih => exact isOE_castW _ (W.isOE_sTen _ _ _ _ ih (hGo i))
  intro i
  induction i with
  | zero =>
    exact copyElem_eq_proj Λ d _ (β 0) (bs 0) (ws 0) (G 0) (hG 0) (hab 0) E₀ hE₀
  | succ i ih =>
    show CChain.copyElem d (W.elemT a Dc xs) _ (β (i + 1))
      (CChain.copiesElem d (W.elemT a Dc xs) (fun i => (ws i).length + 1) β p₀ E₀ (i + 1)) ((ws (i + 1)).length + 1) 0 = _
    rw [ih, copyElem_cornerL Λ d _ (β (i + 1)) _ (hP (i + 1)) (ws (i + 1)).length]
    exact copyElem_eq_proj Λ d _ (β (i + 1)) (bs (i + 1)) (ws (i + 1)) (G (i + 1)) (hG (i + 1)) (hab (i + 1)) _
      (hP (i + 1))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
