module

public import SymPlGH.Problem.Mixed.MixedEntranceHostSum
public import SymPlGH.Core.Native.NativeSourceOneNetworkValue

/-!
# Cancel the native chart gauges and the physical host identifications together

The native strips use their paid matrix comparisons. The physical host
strips have their single old coordinate at both ends and no additional
unit. The source-one value comparison therefore applies to the union.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.NativeOwner
open scoped Classical Matrix BigOperators

variable {E H : Type}

/-- A fixed family on the native signed strips and the same
host coordinate type on each physical host rail. -/
abbrev EntranceWithHosts (native : E → Type) (host : Type) : E ⊕ H → Type
  | .inl e => native e
  | .inr _ => host

/-- The entrance colours with hosts are finite. -/
instance EntranceWithHosts.finite (native : E → Type) (host : Type)
    [finite : ∀ e, Fintype (native e)] [hostFinite : Fintype host] : (a : E ⊕ H) →
        Fintype (EntranceWithHosts native host a)
  | .inl e => finite e
  | .inr _ => hostFinite

/-- The entrance colours with hosts have decidable equality. -/
instance EntranceWithHosts.decidable (native : E → Type) (host : Type)
    [dec : ∀ e, DecidableEq (native e)] [hostDec : DecidableEq host] : (a : E ⊕ H) →
        DecidableEq (EntranceWithHosts native host a)
  | .inl e => dec e
  | .inr _ => hostDec

variable {l r : ℕ} {X Y Z : E → Type}
local notation "Pin" => (Fin 1 → Fin l ⊕ Fin r)
local notation "out" => EntranceWithHosts Y Pin
local notation "inlet" => EntranceWithHosts Z Pin
local notation "raw" => EntranceWithHosts X (Fin l)

/-- The original signed chart is kept on every native cut. At a
physical host the same singleton inclusion is used at both ends. -/
def mixedEntranceChart (chart : ∀ e, Matrix (Y e) (X e) ℂ) : ∀ a : E ⊕ H, Matrix (out a) (raw a) ℂ
  | .inl e => chart e
  | .inr _ => physicalLeftHostChart

/-- Physical host rails have unit gauge and need no comparison
payment. Both ledgers extend on precisely the original rail names. -/
def mixedEntranceUnits {M : Type*} [One M] (value : E → M) : E ⊕ H → M
  | .inl e => value e
  | .inr _ => 1

variable {K : Type} [Field K]

variable {V : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype H]
  [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] [∀ e, Fintype (Y e)] [∀ e, Fintype (Z e)]
  (src dst : E ⊕ H → V)
  (embed : K →+* ℂ)
  (A : ∀ e, Matrix (Y e) (X e) ℂ) (B : ∀ e, Matrix (Z e) (X e) ℂ)
  (start finish : E → ℂˣ) (seamScale : E → K) (couponScale : V → K)
  (seam : ∀ e, Matrix (Z e) (Y e) K)
  (T : ∀ v, EntranceCoupon src dst (EntranceWithHosts X (Fin l)) v)
  (coupon : ∀ v, Matrix ((e : {e // src e = v}) → EntranceWithHosts Y (Fin 1 → Fin l ⊕ Fin r) e.val)
    ((e : {e // dst e = v}) → EntranceWithHosts Z (Fin 1 → Fin l ⊕ Fin r) e.val) K)

local notation "AC" => mixedEntranceChart (H := H) (l := l) (r := r) A
local notation "BC" => mixedEntranceChart (H := H) (l := l) (r := r) B

end SymPlGH.TwoSorted.NativeSourceOneRoster
