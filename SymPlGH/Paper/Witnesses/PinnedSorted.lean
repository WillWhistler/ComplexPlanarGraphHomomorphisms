module

public import SymPlGH.Paper.Witnesses.PinnedOrdinary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The evaluation formula with pins, sorted mode

The formula of Theorem 4.1, in sorted mode. Fix the passing data of
`sorted_formula_of_transport`: the sorted lift `D` at a power `k`, a
presentation `G` of `D` and a multiplicative map `J` with `J(B) = A`. Every
original colour `x` of a shore has a chosen copy `ι x` in the lift, and
`φ_x = θ_{ι x} / J(w_x)`. On each shore choose for every original colour
`x` one colour `p x` of the lift of word zero with the core label of `ι x`.

For a bipartite multigraph with a left end `srcL ε` and a right end `dstR ε`
for every edge, and consistent pins on both shores, the value of `A` over
the colourings agreeing with the pins is the scalar `J(λ)/λ` per edge, the
local factor of the shore at every free vertex and the phase ratio
`(φ_{x_v} / θ_{p x_v})^{deg v}` at every pinned vertex (`sortedPinFactor`),
the value of the zero sheet over the colourings agreeing with the pins
`p x_v`, and one pinned Ising sum per bit (`pinned_sorted_formula_of_transport`).
-/

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Structure.SortedLift SymPlGH.Assembly SymPlGH.Paper.Formula
open scoped BigOperators

/-! ### Vertices on two shores -/

section Shores

variable {Vl Vr : Type}

/-- The colour type of a vertex on two shores: `X` on the left, `Y` on the
right. -/
abbrev SideColours (X Y : Type) : Vl ⊕ Vr → Type := Sum.elim (fun _ => X) (fun _ => Y)

instance SideColours.fintype {X Y : Type} [Fintype X] [Fintype Y] :
    ∀ v, Fintype (SideColours (Vl := Vl) (Vr := Vr) X Y v)
  | .inl _ => inferInstanceAs (Fintype X)
  | .inr _ => inferInstanceAs (Fintype Y)

instance SideColours.decidableEq {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    ∀ v, DecidableEq (SideColours (Vl := Vl) (Vr := Vr) X Y v)
  | .inl _ => inferInstanceAs (DecidableEq X)
  | .inr _ => inferInstanceAs (DecidableEq Y)

/-- A function on the colours of both shores from one function per shore. -/
def sideRec {X Y T : Type} (f : X → T) (g : Y → T) : ∀ v, SideColours (Vl := Vl) (Vr := Vr) X Y v →
    T
  | .inl _ => f
  | .inr _ => g

/-- The pins of both shores as one pin function on the vertices. -/
def sidePins {X Y : Type} [DecidableEq Vl] [DecidableEq Vr] (pinsL : List (Vl × X))
    (pinsR : List (Vr × Y)) : ∀ v, Option (SideColours (Vl := Vl) (Vr := Vr) X Y v)
  | .inl a => pinOfList pinsL a
  | .inr b => pinOfList pinsR b

/-- The bipartite multigraph with left ends `srcL` and right ends `dstR`. -/
def sideGraph {E : Type} (srcL : E → Vl) (dstR : E → Vr) : MultiGraph (Vl ⊕ Vr) E where
  src ε := .inl (srcL ε)
  dst ε := .inr (dstR ε)

/-- The pins of the lift on both shores, read through maps `p₁`, `p₂` from the
original colours. -/
def sidePinsVia {Z₁ Z₂ Y₁ Y₂ : Type} [DecidableEq Vl] [DecidableEq Vr] (pinsL : List (Vl × Z₁))
    (pinsR : List (Vr × Z₂)) (p₁ : Z₁ → Y₁) (p₂ : Z₂ → Y₂) :
    ∀ v, Option (SideColours (Vl := Vl) (Vr := Vr) Y₁ Y₂ v)
  | .inl a => (pinOfList pinsL a).map p₁
  | .inr b => (pinOfList pinsR b).map p₂

variable [Fintype Vl] [Fintype Vr] [DecidableEq Vl] [DecidableEq Vr]

/-- A double sum over the colourings of two shores agreeing with consistent
pins is a sum over the pinned colour types of the vertices of both shores. -/
theorem sum_agree_sides {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {pinsL : List (Vl × X)} {pinsR : List (Vr × Y)} (cL : PinsConsistent pinsL)
    (cR : PinsConsistent pinsR) (f : (Vl → X) → (Vr → Y) → ℂ) :
    (∑ σL : Vl → X, ∑ σR : Vr → Y,
        if (∀ p ∈ pinsL, σL p.1 = p.2) ∧ (∀ p ∈ pinsR, σR p.1 = p.2) then f σL σR else 0) =
      ∑ σ : (∀ v, PinTy (SideColours X Y) (sidePins pinsL pinsR) v),
        f (fun a => (σ (.inl a)).1) (fun b => (σ (.inr b)).1) := by
  classical
  have split : ∀ σL : Vl → X, (∑ σR : Vr → Y,
      if (∀ p ∈ pinsL, σL p.1 = p.2) ∧ (∀ p ∈ pinsR, σR p.1 = p.2) then f σL σR else 0) =
      if ∀ p ∈ pinsL, σL p.1 = p.2 then
        ∑ τ : (∀ b, PinTy (fun _ => Y) (pinOfList pinsR) b), f σL (fun b => (τ b).1) else 0 := by
    intro σL
    split_ifs with hL
    · refine Eq.trans ?_ (sum_agree_eq_sum_pinTy cR (f σL))
      exact Finset.sum_congr rfl fun σR _ => if_congr (and_iff_right hL) rfl rfl
    · exact Finset.sum_eq_zero fun σR _ => ite_eq_right_iff.mpr fun h => absurd h.1 hL
  refine ((Finset.sum_congr rfl fun σL _ => split σL).trans
    (sum_agree_eq_sum_pinTy cL (fun σL => ∑ τ : (∀ b, PinTy (fun _ => Y) (pinOfList pinsR) b),
      f σL (fun b => (τ b).1)))).trans ?_
  refine (Fintype.sum_prod_type' (fun (τL : ∀ a, PinTy (fun _ => X) (pinOfList pinsL) a)
    (τR : ∀ b, PinTy (fun _ => Y) (pinOfList pinsR) b) =>
      f (fun a => (τL a).1) (fun b => (τR b).1))).symm.trans ?_
  exact (Fintype.sum_equiv (Equiv.sumPiEquivProdPi
    (fun v => PinTy (SideColours X Y) (sidePins pinsL pinsR) v)) _ _ fun σ => rfl).symm

/-- The value of the zero sheet over the colourings of both shores agreeing
with pins given through maps into the colours of word zero, as a sum over
the pinned colour types. -/
theorem sum_pinTy_sides {Y₁ Y₂ Z₁ Z₂ Ax : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
    [DecidableEq Y₂] [Fintype Ax] (w₁ : Y₁ → Ax → Bool) (w₂ : Y₂ → Ax → Bool)
    (pinsL : List (Vl × Z₁)) (pinsR : List (Vr × Z₂)) (p₁ : Z₁ → {y // w₁ y = fun _ => false})
    (p₂ : Z₂ → {y // w₂ y = fun _ => false})
    (F : (Vl → {y // w₁ y = fun _ => false}) → (Vr → {y // w₂ y = fun _ => false}) → ℂ)
    [∀ σ₁ : Vl → {y // w₁ y = fun _ => false},
      Decidable (∀ a z, pinOfList pinsL a = some z → σ₁ a = p₁ z)]
    [∀ σ₂ : Vr → {y // w₂ y = fun _ => false},
      Decidable (∀ b z, pinOfList pinsR b = some z → σ₂ b = p₂ z)] :
    (∑ σ : (∀ v, {y : PinTy (SideColours Y₁ Y₂)
          (sidePinsVia pinsL pinsR (fun z => (p₁ z).1) (fun z => (p₂ z).1)) v //
          sideRec w₁ w₂ v y.1 = fun _ => false}),
        F (fun a => ⟨(σ (.inl a)).1.1, (σ (.inl a)).2⟩)
            (fun b => ⟨(σ (.inr b)).1.1, (σ (.inr b)).2⟩)) =
      ∑ σ₁ : Vl → {y // w₁ y = fun _ => false}, ∑ σ₂ : Vr → {y // w₂ y = fun _ => false},
        if (∀ a z, pinOfList pinsL a = some z → σ₁ a = p₁ z) ∧
            (∀ b z, pinOfList pinsR b = some z → σ₂ b = p₂ z) then F σ₁ σ₂ else 0 := by
  classical
  let T₂ := ∀ b, {y : PinTy (fun _ => Y₂) (fun b => (pinOfList pinsR b).map fun z => (p₂ z).1) b //
    w₂ y.1 = fun _ => false}
  have split : ∀ σ₁ : Vl → {y // w₁ y = fun _ => false}, (∑ σ₂ : Vr → {y // w₂ y = fun _ => false},
      if (∀ a z, pinOfList pinsL a = some z → σ₁ a = p₁ z) ∧
          (∀ b z, pinOfList pinsR b = some z → σ₂ b = p₂ z) then F σ₁ σ₂ else 0) =
      if ∀ a z, pinOfList pinsL a = some z → σ₁ a = p₁ z then
        ∑ τ : T₂, F σ₁ (fun b => ⟨(τ b).1.1, (τ b).2⟩) else 0 := by
    intro σ₁
    split_ifs with h₁
    · refine Eq.trans ?_ (sum_pinTy_subtype (fun y => w₂ y = fun _ => false) (pinOfList pinsR) p₂
        (F σ₁)).symm
      exact Finset.sum_congr rfl fun σ₂ _ => if_congr (and_iff_right h₁) rfl rfl
    · exact Finset.sum_eq_zero fun σ₂ _ => ite_eq_right_iff.mpr fun h => absurd h.1 h₁
  have outer := sum_pinTy_subtype (fun y => w₁ y = fun _ => false) (pinOfList pinsL) p₁
    (fun σ₁ => ∑ τ : T₂, F σ₁ (fun b => ⟨(τ b).1.1, (τ b).2⟩))
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun σ₁ _ => split σ₁).trans outer.symm).symm
  refine Eq.trans ?_ (Fintype.sum_prod_type' (fun (τ₁ : ∀ a, {y : PinTy (fun _ => Y₁)
      (fun a => (pinOfList pinsL a).map fun z => (p₁ z).1) a // w₁ y.1 = fun _ => false})
      (τ : T₂) => F (fun a => ⟨(τ₁ a).1.1, (τ₁ a).2⟩) (fun b => ⟨(τ b).1.1, (τ b).2⟩)))
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi (fun v => {y : PinTy (SideColours Y₁ Y₂)
          (sidePinsVia pinsL pinsR (fun z => (p₁ z).1) (fun z => (p₂ z).1)) v //
          sideRec w₁ w₂ v y.1 = fun _ => false})) _ _ fun σ => rfl

end Shores


/-! ### The formula -/

section Formula

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- The local factor of a vertex in sorted mode with pins, for a shore with
local factor `R`, colour phases `φ` and pinned lift colours `p` of phases
`θ_{p x}`: `R(d)` at a free vertex, `(φ_x / θ_{p x})^d` at a vertex pinned
to `x`. -/
def sidePinFactor {X : Type} (R : ℕ → ℂ) (φ : X → ℂ) (θp : X → ℂ) (pin : Option X) (d : ℕ) : ℂ :=
  match pin with
  | none => R d
  | some x => (φ x / θp x) ^ d

/-- **The formula of Theorem 4.1 with pins, sorted mode.** At the passing data of
`sorted_formula_of_transport`, with colours `pL x`, `pR y` of word zero of
the lift carrying the core labels of the copies `ιL x`, `ιR y`, the value of
`A` over the colourings of a bipartite multigraph agreeing with consistent
pins on both shores, for any character families `bL`, `bR` satisfying the
moment laws of the two shores, is the scalar `J(λ)/λ` per edge, the local factor
`sidePinFactor` of its shore per vertex, the value of the zero sheet over
the colourings agreeing with the pins `pL x_v`, `pR y_v`, and one pinned
Ising sum per bit. -/
theorem pinned_sorted_formula_of_character {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ)
    (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k) (G : GridPresentation (I.lift k).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (A : Fin l → Fin r → ℂ)
    (hA : ∀ x y, IsPurified π (I.rows.A x y) ∧ transport π γ (I.rows.A x y) = A x y)
    (pL : Fin l → {i // G.leftWord i = fun _ => false})
    (hpL : ∀ x, G.leftCore (pL x).1 =
      G.leftCore (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x))
    (pR : Fin r → {j // G.rightWord j = fun _ => false})
    (hpR : ∀ y, G.rightCore (pR y).1 =
      G.rightCore (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y))
    {Vl Vr E : Type} [Fintype Vl] [Fintype Vr] [Fintype E] [DecidableEq Vl] [DecidableEq Vr]
    [DecidableEq E] (srcL : E → Vl) (dstR : E → Vr) (pinsL : List (Vl × Fin l))
    (pinsR : List (Vr × Fin r)) (cL : PinsConsistent pinsL) (cR : PinsConsistent pinsR)
    (bL bR : ℕ → G.Axis → Bool)
    (hbL : ∀ a s d, classMoment G.leftCore G.leftWord G.leftPhase a s d =
      classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d * wordSign (bL d) s)
    (hbR : ∀ a s d, classMoment G.rightCore G.rightWord G.rightPhase a s d =
      classMoment G.rightCore G.rightWord G.rightPhase a (fun _ => false) d * wordSign (bR d) s) :
    (∑ σL : Vl → Fin l, ∑ σR : Vr → Fin r,
        if (∀ p ∈ pinsL, σL p.1 = p.2) ∧ (∀ p ∈ pinsR, σR p.1 = p.2) then
          ∏ ε, A (σL (srcL ε)) (σR (dstR ε)) else 0) =
      (transport π γ G.scale / G.scale) ^ Fintype.card E *
        (∏ v, Sum.elim
          (fun a => sidePinFactor (shoreFactor π γ I.rows k)
            (fun x => G.leftPhase (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) *
              (transport π γ (I.rows.w x))⁻¹) (fun x => G.leftPhase (pL x).1) (pinOfList pinsL a))
          (fun b => sidePinFactor (shoreFactor π γ I.cols k)
            (fun y => G.rightPhase (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) *
              (transport π γ (I.cols.w y))⁻¹) (fun y => G.rightPhase (pR y).1) (pinOfList pinsR b))
          v ((sideGraph srcL dstR).degree v)) *
        (∑ σL : Vl → {i // G.leftWord i = fun _ => false},
          ∑ σR : Vr → {j // G.rightWord j = fun _ => false},
          if (∀ a x, pinOfList pinsL a = some x → σL a = pL x) ∧
              (∀ b y, pinOfList pinsR b = some y → σR b = pR y) then
            ∏ ε, (I.lift k).entry (σL (srcL ε)).1 (σR (dstR ε)).1 else 0) *
        ∏ ν, pinnedSiteIsingSum (sideGraph srcL dstR) (transport π γ (G.axis ν))
          (fun v => Sum.elim (fun _ => bL) (fun _ => bR) v
            ((sideGraph srcL dstR).degree v) ν)
          (fun v => Sum.elim
            (fun a => (pinOfList pinsL a).map fun x =>
              G.leftWord (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) ν)
            (fun b => (pinOfList pinsR b).map fun y =>
              G.rightWord (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) ν) v) := by
  classical
  have hD : (I.lift k).entry =
      copyTable I.rows.A (I.rows.E k (I.copiesL k)) (I.cols.E k (I.copiesR k)) I.rows.w I.cols.w :=
    funext fun i => funext fun j => I.lift_block k i j
  let Gc := presentationOfEq hD G
  let Gt : GridPresentation (copyTable I.cols.A (I.cols.E k (I.copiesR k))
      (I.rows.E k (I.copiesL k)) I.cols.w I.rows.w) :=
    presentationOfEq (copyTable_transpose I.rows.A _ _ _ _) Gc.transpose
  let : Fintype Gc.Core := Gc.coreFintype
  let : DecidableEq Gc.Core := Gc.coreDecEq
  let : Fintype Gc.Axis := Gc.axisFintype
  let : DecidableEq Gc.Axis := Gc.axisDecEq
  have ontoL := I.rows.E_surjective k (I.copiesL k)
  have ontoR := I.cols.E_surjective k (I.copiesR k)
  have hRL := shore_momentRatio (π := π) (γ := γ) I.rows k (I.copiesL k)
    (I.cols.E k (I.copiesR k)) I.cols.w ontoR Gc hk.2.1
  have hRR := shore_momentRatio (π := π) (γ := γ) I.cols k (I.copiesR k)
    (I.rows.E k (I.copiesL k)) I.rows.w ontoL Gt hk.2.2
  let ιL := Function.surjInv ontoL
  let ιR := Function.surjInv ontoR
  let φL : Fin l → ℂ := fun x => Gc.leftPhase (ιL x) * (transport π γ (I.rows.w x))⁻¹
  let φR : Fin r → ℂ := fun y => Gt.leftPhase (ιR y) * (transport π γ (I.cols.w y))⁻¹
  have hB : ∀ x y, IsPurified π (I.rows.A x y) := fun x y => (hA x y).1
  have hentry : ∀ x y, A x y = transport π γ Gc.scale * φL x * φR y *
      Gc.core (Gc.leftCore (ιL x)) (Gt.leftCore (ιR y)) *
      wordFactor (fun ν => transport π γ (Gc.axis ν)) (Gc.leftWord (ιL x))
          (Gt.leftWord (ιR y)) := by
    intro x y
    rw [← (hA x y).2, transport_entry I.rows.A _ _ I.rows.w I.cols.w Gc inj pos ontoL ontoR hB
      (shore_isPurified_w I.rows hB) (shore_isPurified_w I.cols (fun y x => hB x y)) x y]
    simp only [div_eq_mul_inv]
    rfl
  let pinX := sidePins pinsL pinsR
  let pinY := sidePinsVia pinsL pinsR (fun x => (pL x).1) (fun y => (pR y).1)
  let R : Vl ⊕ Vr → ℕ → ℂ := fun v => Sum.elim
    (fun a => sidePinFactor (shoreFactor π γ I.rows k) φL (fun x => Gc.leftPhase (pL x).1)
      (pinOfList pinsL a))
    (fun b => sidePinFactor (shoreFactor π γ I.cols k) φR (fun y => Gt.leftPhase (pR y).1)
      (pinOfList pinsR b)) v
  have main := pinned_dependent_formula (sideGraph srcL dstR)
    (X := SideColours (Fin l) (Fin r)) (Y := SideColours _ _)
    (sideRec (fun x => Gc.leftCore (ιL x)) (fun y => Gt.leftCore (ιR y)))
    (sideRec (fun x => Gc.leftWord (ιL x)) (fun y => Gt.leftWord (ιR y))) (sideRec φL φR)
    (sideRec Gc.leftCore Gt.leftCore) (sideRec Gc.leftWord Gt.leftWord)
    (sideRec Gc.leftPhase Gt.leftPhase)
    (transport π γ Gc.scale) Gc.scale Gc.scale_ne_zero Gc.core (fun ν => transport π γ (Gc.axis ν))
    R (fun v => Sum.elim (fun _ => bL) (fun _ => bR) v) pinX pinY
    (by
      rintro (a | b) hx
      · have hx' : pinOfList pinsL a = none := hx
        refine ⟨by show (pinOfList pinsL a).map _ = none; rw [hx']; rfl, fun c s d => ?_,
          fun c s d => hbL c s d⟩
        have hR : R (.inl a) d = shoreFactor π γ I.rows k d := by
          show sidePinFactor _ _ _ (pinOfList pinsL a) d = _
          rw [hx']
          rfl
        rw [hR]
        exact hRL c s d
      · have hx' : pinOfList pinsR b = none := hx
        refine ⟨by show (pinOfList pinsR b).map _ = none; rw [hx']; rfl, fun c s d => ?_,
          fun c s d => hbR c s d⟩
        have hR : R (.inr b) d = shoreFactor π γ I.cols k d := by
          show sidePinFactor _ _ _ (pinOfList pinsR b) d = _
          rw [hx']
          rfl
        rw [hR]
        exact hRR c s d)
    (by
      rintro (a | b) x₀ hx
      · have hx' : pinOfList pinsL a = some x₀ := hx
        refine ⟨(pL x₀).1, by show (pinOfList pinsL a).map _ = _; rw [hx']; rfl, (pL x₀).2,
          hpL x₀, ne_zero_of_finOrder (G.leftPhase_torsion _), fun d => ?_⟩
        show sidePinFactor _ _ _ (pinOfList pinsL a) d = _
        rw [hx']
        rfl
      · have hx' : pinOfList pinsR b = some x₀ := hx
        refine ⟨(pR x₀).1, by show (pinOfList pinsR b).map _ = _; rw [hx']; rfl, (pR x₀).2,
          hpR x₀, ne_zero_of_finOrder (G.rightPhase_torsion _), fun d => ?_⟩
        show sidePinFactor _ _ _ (pinOfList pinsR b) d = _
        rw [hx']
        rfl)
  have lhs := sum_agree_sides cL cR (fun σL σR => ∏ ε, A (σL (srcL ε)) (σR (dstR ε)))
  have integrand : (∑ σ : (∀ v, PinTy (SideColours (Fin l) (Fin r)) (sidePins pinsL pinsR) v),
      ∏ ε, A (σ (.inl (srcL ε))).1 (σ (.inr (dstR ε))).1) =
      ∑ σ : (∀ v, PinTy (SideColours (Fin l) (Fin r)) pinX v), ∏ ε,
        transport π γ Gc.scale * sideRec φL φR _ (σ ((sideGraph srcL dstR).src ε)).1 *
          sideRec φL φR _ (σ ((sideGraph srcL dstR).dst ε)).1 *
          Gc.core (sideRec (fun x => Gc.leftCore (ιL x)) (fun y => Gt.leftCore (ιR y)) _
              (σ ((sideGraph srcL dstR).src ε)).1)
            (sideRec (fun x => Gc.leftCore (ιL x)) (fun y => Gt.leftCore (ιR y)) _
              (σ ((sideGraph srcL dstR).dst ε)).1) *
          wordFactor (fun ν => transport π γ (Gc.axis ν))
            (sideRec (fun x => Gc.leftWord (ιL x)) (fun y => Gt.leftWord (ιR y)) _
              (σ ((sideGraph srcL dstR).src ε)).1)
            (sideRec (fun x => Gc.leftWord (ιL x)) (fun y => Gt.leftWord (ιR y)) _
              (σ ((sideGraph srcL dstR).dst ε)).1) :=
    Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => hentry _ _
  have sheet := sum_pinTy_sides Gc.leftWord Gt.leftWord pinsL pinsR pL pR
    (fun σ₁ σ₂ => ∏ ε, Gc.scale * Gc.leftPhase (σ₁ (srcL ε)).1 * Gt.leftPhase (σ₂ (dstR ε)).1 *
      Gc.core (Gc.leftCore (σ₁ (srcL ε)).1) (Gt.leftCore (σ₂ (dstR ε)).1))
  have entries : ∀ (i : {i // G.leftWord i = fun _ => false})
      (j : {j // G.rightWord j = fun _ => false}),
      (I.lift k).entry i.1 j.1 = Gc.scale * Gc.leftPhase i.1 * Gt.leftPhase j.1 *
        Gc.core (Gc.leftCore i.1) (Gt.leftCore j.1) := by
    intro i j
    rw [G.entry, i.2, j.2, wordFactor_self, mul_one]
    rfl
  have sheetEntries : (∑ σL : Vl → {i // G.leftWord i = fun _ => false},
      ∑ σR : Vr → {j // G.rightWord j = fun _ => false},
        if (∀ a x, pinOfList pinsL a = some x → σL a = pL x) ∧
            (∀ b y, pinOfList pinsR b = some y → σR b = pR y) then
          ∏ ε, (I.lift k).entry (σL (srcL ε)).1 (σR (dstR ε)).1 else 0) =
      ∑ σL : Vl → {i // Gc.leftWord i = fun _ => false},
        ∑ σR : Vr → {j // Gt.leftWord j = fun _ => false},
        if (∀ a x, pinOfList pinsL a = some x → σL a = pL x) ∧
            (∀ b y, pinOfList pinsR b = some y → σR b = pR y) then
          ∏ ε, Gc.scale * Gc.leftPhase (σL (srcL ε)).1 * Gt.leftPhase (σR (dstR ε)).1 *
            Gc.core (Gc.leftCore (σL (srcL ε)).1) (Gt.leftCore (σR (dstR ε)).1) else 0 :=
    Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ =>
      if_congr Iff.rfl (Finset.prod_congr rfl fun ε _ => entries _ _) rfl
  rw [lhs, integrand, main, sheetEntries]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl sheet) ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold pinnedSiteIsingSum
  congr 1
  funext v
  rcases v with a | b <;> rfl


/-- **The formula of Theorem 4.1 with pins, sorted mode.** At the passing data of
`sorted_formula_of_transport`, with colours `pL x`, `pR y` of word zero of
the lift carrying the core labels of the copies `ιL x`, `ιR y`, the value of
`A` over the colourings of a bipartite multigraph agreeing with consistent
pins on both shores is the scalar `J(λ)/λ` per edge, the local factor
`sidePinFactor` of its shore per vertex, the value of the zero sheet over
the colourings agreeing with the pins `pL x_v`, `pR y_v`, and one pinned
Ising sum per bit. -/
theorem pinned_sorted_formula_of_transport {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ)
    (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k) (G : GridPresentation (I.lift k).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (A : Fin l → Fin r → ℂ)
    (hA : ∀ x y, IsPurified π (I.rows.A x y) ∧ transport π γ (I.rows.A x y) = A x y)
    (pL : Fin l → {i // G.leftWord i = fun _ => false})
    (hpL : ∀ x, G.leftCore (pL x).1 =
      G.leftCore (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x))
    (pR : Fin r → {j // G.rightWord j = fun _ => false})
    (hpR : ∀ y, G.rightCore (pR y).1 =
      G.rightCore (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y))
    {Vl Vr E : Type} [Fintype Vl] [Fintype Vr] [Fintype E] [DecidableEq Vl] [DecidableEq Vr]
    [DecidableEq E] (srcL : E → Vl) (dstR : E → Vr) (pinsL : List (Vl × Fin l))
    (pinsR : List (Vr × Fin r)) (cL : PinsConsistent pinsL) (cR : PinsConsistent pinsR) :
    (∑ σL : Vl → Fin l, ∑ σR : Vr → Fin r,
        if (∀ p ∈ pinsL, σL p.1 = p.2) ∧ (∀ p ∈ pinsR, σR p.1 = p.2) then
          ∏ ε, A (σL (srcL ε)) (σR (dstR ε)) else 0) =
      (transport π γ G.scale / G.scale) ^ Fintype.card E *
        (∏ v, Sum.elim
          (fun a => sidePinFactor (shoreFactor π γ I.rows k)
            (fun x => G.leftPhase (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) *
              (transport π γ (I.rows.w x))⁻¹) (fun x => G.leftPhase (pL x).1) (pinOfList pinsL a))
          (fun b => sidePinFactor (shoreFactor π γ I.cols k)
            (fun y => G.rightPhase (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) *
              (transport π γ (I.cols.w y))⁻¹) (fun y => G.rightPhase (pR y).1) (pinOfList pinsR b))
          v ((sideGraph srcL dstR).degree v)) *
        (∑ σL : Vl → {i // G.leftWord i = fun _ => false},
          ∑ σR : Vr → {j // G.rightWord j = fun _ => false},
          if (∀ a x, pinOfList pinsL a = some x → σL a = pL x) ∧
              (∀ b y, pinOfList pinsR b = some y → σR b = pR y) then
            ∏ ε, (I.lift k).entry (σL (srcL ε)).1 (σR (dstR ε)).1 else 0) *
        ∏ ν, pinnedSiteIsingSum (sideGraph srcL dstR) (transport π γ (G.axis ν))
          (fun v => Sum.elim (fun _ => leftCharacter G) (fun _ => rightCharacter G) v
            ((sideGraph srcL dstR).degree v) ν)
          (fun v => Sum.elim
            (fun a => (pinOfList pinsL a).map fun x =>
              G.leftWord (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) ν)
            (fun b => (pinOfList pinsR b).map fun y =>
              G.rightWord (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) ν) v) :=
  pinned_sorted_formula_of_character I k hk G inj pos A hA pL hpL pR hpR srcL dstR pinsL pinsR cL cR
    (leftCharacter G) (rightCharacter G) (leftCharacter_law G) (rightCharacter_law G)

end Formula

end SymPlGH.Paper.Witnesses
