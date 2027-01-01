module

public import SymPlGH.Even.Direct.Program

/-!
# The recipe of a completed coupon

Lemma 14.20
(the owner normal form). The owner of a completed coupon `c`, a state on `V ++ dualWord w` with
`w` the word of the two flagged vacua, is `J (ω_B ⊗ ω_A)` with `J : w → V` the coupon followed by the genuine cap of
`w`. Its naturality and its value are in `CompletedOwner`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- The map of a completed coupon: the coupon `lc` on the word at `xc`, beside the identity of the vacuum word at
`xIn`, followed by the identity of the open word at `xV` beside the genuine cap of the vacuum word at `w`. -/
def completedMap (lc e₀ xc xIn xV w : ℕ) : Expr :=
  .comp (.tensor (.coupon lc e₀ xc) (.identity xIn)) (.tensor (.identity xV) (.cap w))

/-- **The owner recipe of a completed coupon** (for Lemma 14.13): the two vacua, then the map of the coupon. -/
def completedOwner (lb la lc e₀ xB xA xc xIn xV w : ℕ) : Expr :=
  .comp (.tensor (.coupon lb e₀ xB) (.coupon la e₀ xA)) (completedMap lc e₀ xc xIn xV w)

end SymPlGH.Record.Direct
