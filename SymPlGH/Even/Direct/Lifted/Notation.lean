module

/-!
# Shared notations of `SymPlGH/Even/Direct/Lifted`

Notations that several files of `SymPlGH/Even/Direct/Lifted` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Record.Direct.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it
declared them.
-/

@[expose] public section

namespace SymPlGH.Record.Direct.Notation.𝓦_lifted

set_option hygiene false in
/-- `𝓦` abbreviates a term built from `tdWordReader`. -/
scoped notation "𝓦" => tdWordReader TL lo tl loT hτ pv D₀ untyped hcount ((routeDeco X p).prog (respellState p)) κ
  (routeEx X) ((routeDeco X p).words (respellState p)) wp outP

end SymPlGH.Record.Direct.Notation.𝓦_lifted

namespace SymPlGH.Record.Direct.Notation.𝒞_lifted

set_option hygiene false in
/-- `𝒞` abbreviates a term built from `VarCarriedL`. -/
scoped notation "𝒞" => VarCarriedL (d := d) outP (SlotAtTD TL lo hτ pv D₀ ((routeDeco X p).prog (respellState p)) st d)

end SymPlGH.Record.Direct.Notation.𝒞_lifted
