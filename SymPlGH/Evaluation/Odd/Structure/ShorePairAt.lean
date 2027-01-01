module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSquaresLeft
public import SymPlGH.Evaluation.Odd.Structure.ShoreSquaresRight
public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorSource
public import SymPlGH.Evaluation.Odd.Structure.WireSupportAt
public import SymPlGH.Evaluation.Odd.Structure.AlgebraSuppR
public import SymPlGH.Evaluation.Odd.Structure.ShorePairOuter
public import SymPlGH.Evaluation.Odd.Chains.ShoreTransport

/-!
# The two shores of a support pair on one wire (Lemma 15.16)

Lemma 15.16 (one wire `W` is used, with the same seed and duality at both shores; the same steps on the other
shore, and the source identification of `W` with `F(V_(R,-1))`), Theorem 44.3.

At the two shores `P : ShorePair` of a support pair over a code family, on a joint opening, at a component passing the
carriers of both shores, at the right position of a slot `i` of sort `e true` (the left shore) and at the left
position of a slot `i'` of sort `e false` (the mirror shore):

* `ShorePair.trace_wire_cell`, `trace_wire_cell_right`: **the two rank statements of the wire at a cell**
  `c = (l, r)` with the constant `|S| |T| / q`, read from the traces of the blocks of the two outer codes at their
  copied points (`OuterOpening.trace_wire_cell_at`);
* `ShorePair.pairPre`: **the inputs at the support pair** (Lemma 15.16): the packages and the squares of the left shore
  on `W = F(V_(L,1))` and of the mirror shore on `W' = F(V_(R,-1))`, the mirror shore read on `W` along the source
  identification `u = q^(-1/2) F(H) : W' → W`, with the left positions `z^L_l` and the right positions `z^R_r` of the
  slots (`Chains.BimCat.pairPreT`);
* `ShorePair.pairPre_wireSupport`: **the full support of its wire** (Lemma 15.16);
* `ShorePair.exists_chainData_pair`: **the one-shore chains at the support pair** in the word category of its
  letters, with the full support of the wires, from the actuality of the inputs among the supported actual maps over a
  base `act₀` with whole finite type (`Chains.BimCat.exists_chainData_pairPreT`);
* `ShorePair.shore_fullR`, `ShorePair.rightPosS_NR`: Lemma 15.16, for `N' = F(A_R)` in the form of
  `LeftPosFull` and `RightPosCentral`: every left position is full in `N'` (the fullness of the position of the mirror
  shore at each left slot), every right position commutes with `N'`.

At the matrices `M : ShoreMatrices`, on a joint old opening, `ShoreMatrices.pairPre`, `pairPre_wireSupport`,
`exists_chainData_pair`, `shore_fullR`, `rightPosS_NR` are these at the two shores `M.toPair`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted

namespace ShorePair

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (P : ShorePair F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)

/-- **The right support on the wire at a cell** (Lemma 15.16): `Tr_W(l(z_c) r(k)) = (|S| |T| / q) τ(k)` for every `k`
of the corner. -/
theorem trace_wire_cell (pL1 : CPass O.res V P.L.W)
    (c : Fin (F.slotCount O.sort (e false)) × Fin (F.slotCount O.sort (e true))) (k : cornerAlg hV) :
    ((carrierData O.res P.L.W hV hp pL1).letter.bim.left (P.cellPos O hV c) *
      (carrierData O.res P.L.W hV hp pL1).letter.bim.right (MulOpposite.op k)).trace =
      ((P.left.S.card : ℂ) * P.mirror.S.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ k :=
  O.trace_wire_cell_at hV hp P.L.W pL1 (pt true) (pt false) (F.slotAt O.sort (e true) c.2)
    (F.slotAt O.sort (e false) c.1) (F.sort_slotAt (e true) c.2) (F.sort_slotAt (e false) c.1) _
    P.trace_W_cellBlocks k

/-- **The left support of the wire at a cell** (Theorem 44.3): `Tr_W(l(k) r(z_c)) = (|S| |T| / q) τ(k)`. -/
theorem trace_wire_cell_right (pL1 : CPass O.res V P.L.W)
    (c : Fin (F.slotCount O.sort (e false)) × Fin (F.slotCount O.sort (e true))) (k : cornerAlg hV) :
    ((carrierData O.res P.L.W hV hp pL1).letter.bim.left k *
      (carrierData O.res P.L.W hV hp pL1).letter.bim.right (MulOpposite.op (P.cellPos O hV c))).trace =
      ((P.left.S.card : ℂ) * P.mirror.S.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ k :=
  O.trace_wire_cell_right_at hV hp P.L.W pL1 (pt true) (pt false) (F.slotAt O.sort (e true) c.2)
    (F.slotAt O.sort (e false) c.1) (F.sort_slotAt (e true) c.2) (F.sort_slotAt (e false) c.1) _ (by simp)
    P.trace_W_cellReaders k

variable (pDL : CPass O.res V P.L.D) (pDR : CPass O.res V P.R.D) (pAL : CPass O.res V P.L.N)
  (pAR : CPass O.res V P.L.A) (pL1 : CPass O.res V P.L.W) (pLv : CPass O.res V P.L.Wv)
  (pR1 : CPass O.res V P.R.W) (pRv : CPass O.res V P.R.Wv)
  (i i' : Fin (O.n + 2)) (hi : O.sort i = e true) (hi' : O.sort i' = e false)

/-- **The inputs at the support pair** (Lemma 15.16): the packages and the squares of
the left shore on `W = F(V_(L,1))` at the right position of the slot `i` and of the mirror shore on `W' = F(V_(R,-1))`
at the left position of the slot `i'`, the mirror shore read on `W` along the source identification
`u = q^(-1/2) F(H) : W' → W`, with the left positions `z^L_l` and the right positions `z^R_r` of the slots. -/
abbrev pairPre : ReadWords.SupportPairPre (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) BimCat.allMaps :=
  BimCat.pairPreT (P.shorePkgsL O hV hp i pDL pAR pL1 pLv pAL hi) (P.shoreSquaresL O hV hp i pDL pAR pL1 pLv pAL hi)
    (P.shorePkgsR O hV hp i' pDR pAL pR1 pRv pAR hi') (P.shoreSquaresR O hV hp i' pDR pAL pR1 pRv pAR hi')
    (P.srcWire O hV hp pR1 pL1) (P.srcWire_iso O hV hp pR1 pL1) (P.srcWire_coiso O hV hp pR1 pL1)
    (P.shoreSeedR_srcWire O hV hp pR1 pL1) (P.leftPosS_comp O hV) (P.rightPosS_comp O hV) (P.sum_leftPosS O hV)
    (P.sum_rightPosS O hV)

/-- **The full support of the wire at the support pair** (Lemma 15.16; Theorem 44.3): `z_c Y e ≠ 0` for
`Y ∈ {W, Wᵛ}`, every cell `c = (l, r)` and every nonzero self-adjoint idempotent `e` of the unit, from the two rank
statements of the wire with the constant `|S| |T| / q`. -/
theorem pairPre_wireSupport : (P.pairPre O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv i i' hi hi').WireSupport :=
  BimCat.pairPreT_wireSupport (P.shorePkgsL O hV hp i pDL pAR pL1 pLv pAL hi)
    (P.shoreSquaresL O hV hp i pDL pAR pL1 pLv pAL hi) (P.shorePkgsR O hV hp i' pDR pAL pR1 pRv pAR hi')
    (P.shoreSquaresR O hV hp i' pDR pAL pR1 pRv pAR hi') (P.srcWire O hV hp pR1 pL1)
    (P.srcWire_iso O hV hp pR1 pL1) (P.srcWire_coiso O hV hp pR1 pL1) (P.shoreSeedR_srcWire O hV hp pR1 pL1)
    (P.leftPosS_comp O hV) (P.rightPosS_comp O hV) (P.sum_leftPosS O hV) (P.sum_rightPosS O hV)
    (P.cellPos O hV) (P.cellPos_central O hV) (P.leftPosS_comp_rightPosS O hV)
    (fun _ => (P.left.S.card : ℂ) * P.mirror.S.card * (q : ℂ)⁻¹) (fun _ => P.cellScale_ne)
    (fun c k => P.trace_wire_cell O hV hp pL1 c k) (fun c k => P.trace_wire_cell_right O hV hp pL1 c k)

/-- **Every left position is full in `N' = F(A_R)`** (Lemma 15.16, `LeftPosFull`): every left position is full in `N'`,
with the constant `h_L`
(the fullness of the position of the mirror shore at each left slot). -/
theorem shore_fullR : P.LeftPosFull O hV hp pAR := fun x =>
  ⟨P.R.classCount, P.R.shore_full O hV hp (F.slotAt O.sort (e false) x) pAR (F.sort_slotAt (e false) x)⟩

/-- **Every right position commutes with `N'`** (Lemma 15.16, `RightPosCentral`): every right position commutes with
`N'` (the own code of the left
shore passes `A_R` literally at its point). -/
theorem rightPosS_NR : P.RightPosCentral O hV hp pAR := fun o => P.R.otherPosS_N O hV hp pAR o

end ShorePair

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pAR : CPass O.res V M.AR)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)
  (i i' : Fin (O.n + 2)) (hi : O.sort i = true) (hi' : O.sort i' = false)

/-- **The inputs at the support pair** (Lemma 15.16): the packages and the squares of
the left shore on `W = F(V_(L,1))` at the right position of the slot `i` and of the mirror shore on `W' = F(V_(R,-1))`
at the left position of the slot `i'`, the mirror shore read on `W` along the source identification
`u = q^(-1/2) F(H) : W' → W`, with the left positions `z^L_l` and the right positions `z^R_r` of the slots. -/
abbrev pairPre : ReadWords.SupportPairPre (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) BimCat.allMaps :=
  M.toPair.pairPre O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv i i' hi hi'

/-- **The full support of the wire at the support pair** (Lemma 15.16; Theorem 44.3; the input `support` of
`exists_chainData_pairPreT`): `z_c Y e ≠ 0` for `Y ∈ {W, Wᵛ}`, every cell `c = (l, r)` and every nonzero self-adjoint
idempotent `e` of the unit, from the two rank statements of the wire with the constant `|S| |T| / q`. -/
theorem pairPre_wireSupport : (M.pairPre O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv i i' hi hi').WireSupport :=
  M.toPair.pairPre_wireSupport O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv i i' hi hi'

/-- **Every left position is full in `N' = F(A_R)`** (Lemma 15.16, `LeftPosFull`): every left position is full in `N'`,
with the constant `h_L`
(the fullness of the position of the mirror shore at each left slot). -/
theorem shore_fullR : M.LeftPosFull O hV hp pAR :=
  M.toPair.shore_fullR O hV hp pAR

/-- **Every right position commutes with `N'`** (Lemma 15.16, `RightPosCentral`): every right position commutes with
`N'` (`O_R` passes `A_R`
literally at its point). -/
theorem rightPosS_NR : M.RightPosCentral O hV hp pAR :=
  M.toPair.rightPosS_NR O hV hp pAR

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
