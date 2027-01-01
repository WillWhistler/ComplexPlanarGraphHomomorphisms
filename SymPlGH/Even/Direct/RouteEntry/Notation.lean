module

/-!
# Shared notations of `SymPlGH/Even/Direct/RouteEntry`

Notations that several files of `SymPlGH/Even/Direct/RouteEntry` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Record.Direct.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it
declared them.
-/

@[expose] public section

namespace SymPlGH.Record.Direct.Notation.𝓜𝓞

set_option hygiene false in
/-- `𝓜𝓞` abbreviates a term built from `nodePortsOf`. -/
scoped notation "𝓜𝓞" => nodePortsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt
  (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
  (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
  ((routeDeco X p).resetFlags (routeTableSide X).NT) (respellState p)

end SymPlGH.Record.Direct.Notation.𝓜𝓞

namespace SymPlGH.Record.Direct.Notation.sT

set_option hygiene false in
/-- `sT` abbreviates `routePerm X`. -/
scoped notation "sT" => routePerm X

end SymPlGH.Record.Direct.Notation.sT

namespace SymPlGH.Record.Direct.Notation.curT_m0T

set_option hygiene false in
/-- `curT` abbreviates `RouteCurTD X`. -/
scoped notation "curT" => RouteCurTD X

set_option hygiene false in
/-- `m0T` abbreviates `routeM₀ X`. -/
scoped notation "m0T" => routeM₀ X

end SymPlGH.Record.Direct.Notation.curT_m0T

namespace SymPlGH.Record.Direct.Notation.hmT_mtT

set_option hygiene false in
/-- `hmT` abbreviates `routeM₀_mem X`. -/
scoped notation "hmT" => routeM₀_mem X

set_option hygiene false in
/-- `mtT` abbreviates `tablePerm_dual D DL DR C X.fixed X.finite`. -/
scoped notation "mtT" => tablePerm_dual D DL DR C X.fixed X.finite

end SymPlGH.Record.Direct.Notation.hmT_mtT

namespace SymPlGH.Record.Direct.Notation.𝒲_𝒫_etc

set_option hygiene false in
/-- `𝒫` abbreviates `routeDecoProg X p`. -/
scoped notation "𝒫" => routeDecoProg X p

set_option hygiene false in
/-- `𝒲` abbreviates `routeDecoWords X p`. -/
scoped notation "𝒲" => routeDecoWords X p

set_option hygiene false in
/-- `𝒸𝓋` abbreviates a term built from `cvDecoOf`. -/
scoped notation "𝒸𝓋" => cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p)

set_option hygiene false in
/-- `𝒸𝓌` abbreviates a term built from `cwDecoOf`. -/
scoped notation "𝒸𝓌" => cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p)

end SymPlGH.Record.Direct.Notation.𝒲_𝒫_etc
