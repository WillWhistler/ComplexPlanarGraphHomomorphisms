module

public import SymPlGH.Core.CyclicCarrierProducts
public import SymPlGH.Problem.Placed.PlacedCyclicCarrierProduct

/-!
# Original-field realizations at all cyclic carrier grades

A single charged passage supplies the positive powers by repeating
the same placed COPY product. The common period supplies the
neutral grade on the same original numbered boundary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {code : Fin n → Bool} {g : Fin n → R.PortCurrent} {side : Bool}
  {D X : Type} [Fintype D] [Fintype X]

local notation "Colour" => (Fin l ⊕ Fin r)
local notation "Site" => (fun _ : Fin 1 => side)
local notation "Current[" c "]" => (fun _ : Fin 1 => c)

/-- The exact original graph and its nonzero field multiplier on
both occupied charts at a specified carrier current. -/
structure PlacedCarrierRead (embed : P.field.K →+* ℂ)
    (J : Matrix (Fin n → Colour) D ℂ) (K : Matrix (Fin 1 → Colour) X ℂ)
    (c : R.PortCurrent) (T : Matrix (X × D) (D × X) ℂ) where
  placed : MarkedRectangularOperator R (Fin.append code Site) (Fin.append Site code)
    (Fin.append g Current[c]) (Fin.append Current[c] g)
  scale : P.field.K
  live : scale ≠ 0
  read : placed.table.map embed = embed scale •
    (orderedProductChart K J * T * (orderedProductChart J K)ᴴ)

variable [DecidableEq D] [DecidableEq X]

/-- On a cyclic family of carrier wires with real scales, the
charge-one operator realizes every coefficient power, including
the original neutral cut at a positive representative of zero. -/
theorem nonempty_placedCarrierPowers
    (M : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ a b, embed (P.block a b ^ (M.period-1)) = star (embed (P.block a b)))
    (left : ∀ m a, embed (P.leftFields.get (M.leftLabel m) a) = star (embed (P.leftFields.get m a)))
    (right : ∀ m b, embed (P.rightFields.get (M.rightLabel m) b) = star (embed (P.rightFields.get m b)))
    (J : Matrix (Fin n → Colour) D ℂ) (jIso : Jᴴ * J = 1)
    (pins : X ↪ (Fin 1 → Colour))
    (complete : ∀ x, (∀ i, shoreSide (x i) = side) → x ∈ Set.range pins)
    (codeWire : MarkedRectangularOperator R code code g g)
    (s : P.field.K) (sLive : s ≠ 0) (codeRead : codeWire.table.map embed = embed s • (J * Jᴴ))
    (d : ℕ → R.PortCurrent) (add : ∀ k j, d (k+j) = d k + d j)
    (wires : ∀ k, ∃ G : MarkedRectangularOperator R Site Site Current[d k] Current[d k],
      ∃ w : P.field.K, w ≠ 0 ∧ star (embed w) = embed w ∧
        ∀ x y, G.table (pins x) (pins y) = if x = y then w else 0)
    (T : Matrix (X × D) (D × X) ℂ)
    (normal : ∀ x y, (carrierCodePassageBlock T x y)ᴴ * carrierCodePassageBlock T x y =
      carrierCodePassageBlock T x y * (carrierCodePassageBlock T x y)ᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock T)))
    (one : PlacedCarrierRead (code := code) (g := g) (side := side) embed J (physicalPinChart pins) (d 1) T)
    (N : ℕ) (positive : 0 < N) (dPeriod : d N = 0)
    (seam : carrierPowerPassage T N = carrierPowerPassage T 0) (k : ℕ) :
    Nonempty (PlacedCarrierRead (code := code) (g := g) (side := side) embed J
      (physicalPinChart pins) (d k) (carrierPowerPassage T k)) := by
  let K := physicalPinChart pins
  let B := carrierCodePassageBlock T
  have powerOne : carrierPowerPassage T 1 = T := by
    ext ⟨x,j⟩ ⟨i,y⟩
    exact congrFun (congrFun (supportedCarrierPower_one (B x y) (normal x y) (magic.idempotent x y)) j) i
  have run (m : ℕ) : Nonempty (PlacedCarrierRead (code := code) (g := g) (side := side)
      embed J K (d (m+1)) (carrierPowerPassage T (m+1))) := by
    induction m with
    | zero => simpa only [Nat.zero_add,powerOne] using (show Nonempty _ from ⟨one⟩)
    | succ m old =>
      obtain ⟨first⟩ := old
      obtain ⟨wireL,u,uLive,uReal,readU⟩ := wires (m+1)
      obtain ⟨wireR,v,vLive,vReal,readV⟩ := wires 1
      let p₁ := first.scale
      let p₂ := one.scale
      let w := ((u*v)*s) * (((u*p₂)*(p₁*v))*(s*(u*v)))
      let firstPower := carrierPowerPassage T (m+1)
      let step := carrierPowerPassage T (m+1+1)
      have mRead : embed (u*v) = star (embed (u*v)) := by rw [map_mul,star_mul,uReal,vReal,mul_comm]
      have readOne : one.placed.table.map embed = embed p₂ •
          (orderedProductChart K J * carrierPowerPassage T 1 * (orderedProductChart J K)ᴴ) := by
        rw [powerOne]
        exact one.read
      have matrix := table_map_placedCarrierProduct codeWire wireL wireR first.placed one.placed
        M embed edge left right J jIso pins complete firstPower (carrierPowerPassage T 1) step
        s u v p₁ p₂ (u*v) mRead codeRead readU readV first.read readOne
        (carrierPowerPassage_copyProduct T normal magic (m+1) 1)
      have wLive : w ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero uLive vLive) sLive) (mul_ne_zero
          (mul_ne_zero (mul_ne_zero uLive one.live) (mul_ne_zero first.live vLive))
          (mul_ne_zero sLive (mul_ne_zero uLive vLive)))
      rw [show m.succ+1 = (m+1)+1 from rfl,add (m+1) 1]
      exact ⟨⟨placedCarrierProduct codeWire wireL wireR first.placed one.placed M,w,wLive,matrix⟩⟩
  have period (m : ℕ) : carrierPowerPassage T (m+N) = carrierPowerPassage T m := by
    ext ⟨x,j⟩ ⟨i,y⟩
    have eq := congrArg (fun V => carrierCodePassageBlock V x y) seam
    simp only [carrierPowerPassage_block] at eq
    have periodic : supportedCarrierPower (B x y) (m+N) = supportedCarrierPower (B x y) m := by
      rw [← supportedCarrierPower_add _ (normal x y) (magic.idempotent x y),eq,
        supportedCarrierPower_add _ (normal x y) (magic.idempotent x y),Nat.add_zero]
    exact congrFun (congrFun periodic j) i
  have dEq : d (k+N) = d k := by rw [add,dPeriod,add_zero]
  have paid : Nonempty (PlacedCarrierRead (code := code) (g := g) (side := side) embed J K
      (d (k+N)) (carrierPowerPassage T (k+N))) := by
    obtain ⟨m,same⟩ : ∃ m, k+N = m+1 := ⟨k+N-1,by omega⟩
    rw [same]
    exact run m
  rwa [dEq,period k] at paid

end SymPlGH.TwoSorted.MarkedRectangularOperator
