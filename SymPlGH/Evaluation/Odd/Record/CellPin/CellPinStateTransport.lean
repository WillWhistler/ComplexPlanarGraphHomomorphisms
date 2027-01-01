module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinChain
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinStateAt
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The transported cut caps of the pins beside the copy word are the chain of the cut coevaluations (Section 15)

Lemma 15.17 (the pins of the points of positive rank in a word of `V` and `Vᵛ`; in the proof, the
passage of `X^c` through this object uses its passage through `A` and then through `T`), Section 15.

At the cell of a support pair (`RNatCell`), with `T` the transport to the openings of the base words:

* `copyTransportE_comp_eqToHom`, `copyTransport_comp_eqToHom`: a map followed by the identification of equal words
  transports to the transport of the map with the coordinates cast;
* `pinRegroup_heq`: the coordinates `pinRegroupEquiv` of `(V Vᵛ)^n` and `copyPinListEquiv` of the word of the cut
  caps of `n` position pairs agree;
* `copyTransport_pinStateAt_apply`: **the transported cut caps of the pins at a list of position pairs, on the word of
  the pins, are the chain of the cut coevaluations** `midPinChain (wireCut 1)`;
* `rtensor_mul_beside_apply`, `mul_submatrix_eq_one`: entries of a right tensor rule beside a type with one element;
  a matrix after a matrix equal to `1` read on equivalent coordinates;
* `copyTransport_pinStateAt_cellPinX`: **the transported state `λ⁻¹ ≫ (pinStateAt ▷ X)` beside the copy word `X` of
  the rule, read on the coordinates `cellPinUEquiv` and `cellPinKappa` of the rule, is the chain of the cut
  coevaluations beside the identity, after the transported identity of `X`**; `copyTransport_pinStateAt_cellPinX_one`:
  the chain beside the identity when the identity of `X` transports to `1`.
* `copyTransport_pinStateAt_cellPinX_fun`, `copyTransport_pinStateAt_ofFn`: the same read by any function equal to
  the entries of the list, and at `List.ofFn f`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

/-- Pairs with heterogeneously equal second components are heterogeneously equal. -/
theorem SymPlGH.Evaluation.Odd.Record.heq_prod_mk_right {α β β' : Type} (a : α) {b : β} {b' : β'}
    (h : HEq b b') : HEq (a, b) (a, b') := by
  cases h
  rfl

/-- The entries of the right tensor rule of a state after a matrix read beside a type with one element `u`. -/
theorem SymPlGH.Evaluation.Odd.Record.rtensor_mul_beside_apply {X A Xc Uu : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [Fintype Xc] [DecidableEq Xc] [Fintype Uu] [DecidableEq Uu]
    (Ts : Matrix (X × A) (X × Uu) ℂ) (Tid : Matrix (X × Xc) (X × Xc) ℂ) (u : Uu) (hu : ∀ a b : Uu, a = b)
    (t : X) (a : A) (x : Xc) (t₀ : X) (x₀ : Xc) :
    (SymPlGH.Evaluation.Odd.Fine.rtensorMat Ts Xc *
        Tid.submatrix (fun r : X × (Uu × Xc) => (r.1, r.2.2)) (fun r => (r.1, r.2.2)))
        (t, (a, x)) (t₀, (u, x₀)) = ∑ t₁, Ts (t, a) (t₁, u) * Tid (t₁, x) (t₀, x₀) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun b _ hb => absurd (hu b u) hb) (by simp)]
  simp only [SymPlGH.Evaluation.Odd.Fine.rtensorMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.GW Notation.PPY_cellPin



/-- **A map followed by the identification of equal words transports to the transport of the map, the coordinates
of the target cast.** -/
theorem copyTransportE_comp_eqToHom {u v v' : FEWY} (φ : u ⟶ v) (e : v = v') :
    copyTransportE Y (φ ≫ eqToHom e) = (copyTransportE Y φ).submatrix
      (Prod.map id (Equiv.cast (congrArg (fun w => Fine.wordTy (YB) ((FBWY) w)) e).symm)) id := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  ext ⟨a, x⟩ b
  simp

set_option maxHeartbeats 2000000
/-- **A map of words over the alphabet of all the shores followed by the identification of equal words transports to
the transport of the map, the coordinates of the target cast.** -/
theorem copyTransport_comp_eqToHom {U W W' : Detectors.Alpha.AWords (FObjY)} (g : U ⟶ W) (e : W = W') :
    copyTransport Y (g ≫ eqToHom e) = (copyTransport Y g).submatrix
      (Prod.map id (Equiv.cast (congrArg (fun w => FYw[w]) e).symm)) id := by
  subst e
  have h : g ≫ eqToHom (rfl : W = W) = g := Category.comp_id g
  rw [h]
  kernel_refl

set_option maxHeartbeats 4000000 in
/-- **The coordinates of `(V Vᵛ)^n` letter by letter and the coordinates of the word of the cut caps of `n` position
pairs agree.** -/
theorem pinRegroup_heq (cs : List PPY) (w : powTy (Fin q × Fin q) cs.length) :
    HEq ((pinRegroupEquiv Y cs.length).symm ((pinWordEquiv Y cs.length).symm w)) ((copyPinListEquiv Y cs).symm w) := by
  induction cs with
  | nil => exact HEq.rfl
  | cons c cs ih =>
    obtain ⟨⟨y, y'⟩, w⟩ := w
    show HEq (y, (y', (pinRegroupEquiv Y cs.length).symm ((pinWordEquiv Y cs.length).symm w)))
      (y, (y', (copyPinListEquiv Y cs).symm w))
    exact heq_prod_mk_right y (heq_prod_mk_right y' (ih w))

set_option maxHeartbeats 4000000
/-- **The transported cut caps of the pins at a list of position pairs, beside an identification of words, are the
chain of the cut coevaluations** at every coordinate heterogeneously equal to the coordinates of the pins. -/
theorem copyTransport_copyPinState_eqToHom_apply (cs : List PPY) {U' : Detectors.Alpha.AWords (FObjY)}
    (e : copyPinWord Y cs = U') (t t₀ : Fin Y.O.k) (x : FYw[U']) (w : powTy (Fin q × Fin q) cs.length)
    (hx : HEq x ((copyPinListEquiv Y cs).symm w)) :
    copyTransport Y (copyPinState Y cs ≫ eqToHom e) (t, x) (t₀, ()) =
      midPinChain (Y.M.wireCut Y.O 1) cs.length (fun i => cs.get i) (t, w) t₀ := by
  subst e
  have h2 := (copyTransport_copyPinState Y cs).trans (copyTransportE_comp_eqToHom Y _ _)
  kernel_exact (congrFun (congrFun (copyTransport_comp_eqToHom Y (copyPinState Y cs) rfl) (t, x)) (t₀, ())).trans
    ((congrFun (congrFun h2 (t, x)) (t₀, ())).trans ((congrArg
      (fun v => copyTransportE Y ((FExtY).pinCaps (copyCuts Y cs)) (t, v) (t₀, ()))
      (eq_of_heq ((cast_heq _ _).trans hx))).trans (congrFun (congrFun (copyTransportE_pinCaps_chain Y cs) (t, w)) t₀)))

set_option maxHeartbeats 200000
/-- **The transported cut caps of the pins at a list of position pairs, on the word of the pins, are the chain of the
cut coevaluations of the left shore at the pairs** (Section 15). -/
theorem copyTransport_pinStateAt_apply (cs : List PPY) (t t₀ : Fin Y.O.k)
    (w : powTy (Fin q × Fin q) cs.length) :
    copyTransport Y (pinStateAt Y cs rfl) (t, (pinCopyEquiv Y cs.length).symm ((pinWordEquiv Y cs.length).symm w))
        (t₀, ()) =
      midPinChain (Y.M.wireCut Y.O 1) cs.length (fun i => cs.get i) (t, w) t₀ := by
  unfold pinStateAt
  kernel_exact copyTransport_copyPinState_eqToHom_apply Y cs (copyPinWord_eq Y cs rfl) t t₀
    ((pinCopyEquiv Y cs.length).symm ((pinWordEquiv Y cs.length).symm w)) w
    ((cast_heq _ _).trans (pinRegroup_heq Y cs w))

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2 Notation.V0

set_option maxHeartbeats 1600000 in
/-- **The transported cut caps of the pins beside the copy word of the rule** (Section 15): read on
the coordinates `cellPinUEquiv` of `U` and `cellPinKappa` of `X`, `T(λ⁻¹ ≫ (pinStateAt cs ▷ X))` is the chain of the
cut coevaluations at the pairs of `cs` beside the identity, after the transported identity of `X`. -/
theorem copyTransport_pinStateAt_cellPinX (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c)))
    (cs : List PPY) {p : ℕ} (h : cs.length = p) :
    (copyTransport Y ((λ_ (cellPinX Y N Sw' c V)).inv ≫ (pinStateAt Y cs h ▷ cellPinX Y N Sw' c V))).submatrix
        (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) =
      ((midPinChain (Y.M.wireCut Y.O 1) p (fun i => cs.get (Fin.cast h.symm i))).submatrix
          (Prod.map id (pinWordEquiv Y p)) id ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ)).submatrix
          (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id *
        (copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)
          (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) := by
  subst h
  have hb := copyTransport_state_beside Y (pinStateAt Y cs rfl) (cellPinX Y N Sw' c V)
  ext ⟨t, ⟨w, τ⟩, v⟩ ⟨t₀, τ₀, v₀⟩
  have e := congrFun (congrFun hb (t, ((pinCopyEquiv Y cs.length).symm w,
    (cellPinKappa Y N Sw Sw' c V hr).symm (τ, v)))) (t₀, ((), (cellPinKappa Y N Sw Sw' c V hr).symm (τ₀, v₀)))
  have hs : ∀ t₁, copyTransport Y (pinStateAt Y cs rfl) (t, (pinCopyEquiv Y cs.length).symm w) (t₁, ()) =
      midPinChain (Y.M.wireCut Y.O 1) cs.length (fun i => cs.get i) (t, pinWordEquiv Y cs.length w) t₁ := fun t₁ => by
    exact (congrArg (fun z => copyTransport Y (pinStateAt Y cs rfl) (t, (pinCopyEquiv Y cs.length).symm z) (t₁, ()))
      (Equiv.symm_apply_apply (pinWordEquiv Y cs.length) w)).symm.trans
      (copyTransport_pinStateAt_apply Y cs t t₁ (pinWordEquiv Y cs.length w))
  have e' := e.trans ((rtensor_mul_beside_apply (copyTransport Y (pinStateAt Y cs rfl))
    (copyTransport Y (𝟙 (cellPinX Y N Sw' c V))) () (fun _ _ => rfl) t ((pinCopyEquiv Y cs.length).symm w)
    ((cellPinKappa Y N Sw Sw' c V hr).symm (τ, v)) t₀ ((cellPinKappa Y N Sw Sw' c V hr).symm (τ₀, v₀))).trans
    (Finset.sum_congr rfl fun t₁ _ => congrArg₂ (· * ·) (hs t₁) rfl))
  refine Eq.trans ?_ (chain_kron_mul_apply (midPinChain (Y.M.wireCut Y.O 1) cs.length (fun i => cs.get i))
    (pinWordEquiv Y cs.length) ((copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix
      (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm))
    t w τ v t₀ τ₀ v₀).symm
  kernel_exact e'

/-- **The transported cut caps of the pins at a list of position pairs read by any function equal to its entries.** -/
theorem copyTransport_pinStateAt_cellPinX_fun (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c)))
    (cs : List PPY) {p : ℕ} (h : cs.length = p) (g : Fin p → PPY) (hg : (fun i => cs.get (Fin.cast h.symm i)) = g) :
    (copyTransport Y ((λ_ (cellPinX Y N Sw' c V)).inv ≫ (pinStateAt Y cs h ▷ cellPinX Y N Sw' c V))).submatrix
        (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) =
      ((midPinChain (Y.M.wireCut Y.O 1) p g).submatrix
          (Prod.map id (pinWordEquiv Y p)) id ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ)).submatrix
          (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id *
        (copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)
          (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) := by
  subst hg
  exact copyTransport_pinStateAt_cellPinX Y N Sw Sw' c V hr cs h

/-- **The transported cut caps of the pins at the positions of a function on `p` pairs**, in order. -/
theorem copyTransport_pinStateAt_ofFn (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : Detectors.Alpha.AWords (LObjY))
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw' (newPairs Y N c)))
    {p : ℕ} (f : Fin p → PPY) :
    (copyTransport Y ((λ_ (cellPinX Y N Sw' c V)).inv ≫
        (pinStateAt Y (List.ofFn f) (List.length_ofFn) ▷ cellPinX Y N Sw' c V))).submatrix
        (Prod.map id (cellPinUEquiv Y N Sw Sw' p c V hr).symm) (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) =
      ((midPinChain (Y.M.wireCut Y.O 1) p f).submatrix
          (Prod.map id (pinWordEquiv Y p)) id ⊗ₖ (1 : Matrix ((TAY) × Wv V) ((TAY) × Wv V) ℂ)).submatrix
          (fun r => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id *
        (copyTransport Y (𝟙 (cellPinX Y N Sw' c V))).submatrix (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm)
          (Prod.map id (cellPinKappa Y N Sw Sw' c V hr).symm) := by
  kernel_exact copyTransport_pinStateAt_cellPinX_fun Y N Sw Sw' c V hr (List.ofFn f) List.length_ofFn f
    (funext fun i => List.get_ofFn f _)

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
