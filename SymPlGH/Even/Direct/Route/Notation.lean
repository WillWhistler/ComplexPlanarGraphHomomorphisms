module

public import Mathlib
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs

/-!
# Shared notations of `SymPlGH/Even/Direct/Route`

Notations that several files of `SymPlGH/Even/Direct/Route` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Record.Direct.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it
declared them.
-/

@[expose] public section

namespace SymPlGH.Record.Direct.Notation.𝒦

set_option hygiene false in
/-- `𝒦` abbreviates a term built from `routeCouponsAt`. -/
scoped notation "𝒦" => (routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

end SymPlGH.Record.Direct.Notation.𝒦

namespace SymPlGH.Record.Direct.Notation.𝔇

set_option hygiene false in
/-- `𝔇` abbreviates `routeDeco X p`. -/
scoped notation "𝔇" => routeDeco X p

end SymPlGH.Record.Direct.Notation.𝔇

namespace SymPlGH.Record.Direct.Notation.𝔭

set_option hygiene false in
/-- `𝔭` abbreviates `respellState p`. -/
scoped notation "𝔭" => respellState p

end SymPlGH.Record.Direct.Notation.𝔭

namespace SymPlGH.Record.Direct.Notation.𝓷𝓽

set_option hygiene false in
/-- `𝓷𝓽` abbreviates `(routeTableSide X).NT`. -/
scoped notation "𝓷𝓽" => (routeTableSide X).NT

end SymPlGH.Record.Direct.Notation.𝓷𝓽

namespace SymPlGH.Record.Direct.Notation.𝒯

set_option hygiene false in
/-- `𝒯` abbreviates `routeTable X (routeTyping X)`. -/
scoped notation "𝒯" => routeTable X (routeTyping X)

end SymPlGH.Record.Direct.Notation.𝒯

namespace SymPlGH.Record.Direct.Notation.𝒲

set_option hygiene false in
/-- `𝒲` abbreviates `(routeDeco X p).words (respellState p)`. -/
scoped notation "𝒲" => (routeDeco X p).words (respellState p)

end SymPlGH.Record.Direct.Notation.𝒲

namespace SymPlGH.Record.Direct.Notation.calP

set_option hygiene false in
/-- `𝒫` abbreviates `(routeDeco X p).prog (respellState p)`. -/
scoped notation "𝒫" => (routeDeco X p).prog (respellState p)

end SymPlGH.Record.Direct.Notation.calP

namespace SymPlGH.Record.Direct.Notation.𝓢

set_option hygiene false in
/-- `𝓢` abbreviates `(routeDeco X p).segsAt (respellState p)`. -/
scoped notation "𝓢" => (routeDeco X p).segsAt (respellState p)

end SymPlGH.Record.Direct.Notation.𝓢

namespace SymPlGH.Record.Direct.Notation.𝓐

set_option hygiene false in
/-- `𝓐` abbreviates `(routeDeco X p).addrOf (respellState p)`. -/
scoped notation "𝓐" => (routeDeco X p).addrOf (respellState p)

end SymPlGH.Record.Direct.Notation.𝓐

namespace SymPlGH.Record.Direct.Notation.𝓡𝓐

set_option hygiene false in
/-- `𝓡𝓐` abbreviates `(routeDeco X p).raOf (respellState p)`. -/
scoped notation "𝓡𝓐" => (routeDeco X p).raOf (respellState p)

end SymPlGH.Record.Direct.Notation.𝓡𝓐

namespace SymPlGH.Record.Direct.Notation.𝓒

set_option hygiene false in
/-- `𝓒` abbreviates `(routeDeco X p).cutsAt (respellState p)`. -/
scoped notation "𝓒" => (routeDeco X p).cutsAt (respellState p)

end SymPlGH.Record.Direct.Notation.𝓒

namespace SymPlGH.Record.Direct.Notation.𝓔₀

set_option hygiene false in
/-- `𝓔₀` abbreviates `((routeDeco X p).progOf (respellState p)).length`. -/
scoped notation "𝓔₀" => ((routeDeco X p).progOf (respellState p)).length

end SymPlGH.Record.Direct.Notation.𝓔₀

namespace SymPlGH.Record.Direct.Notation.𝓁

set_option hygiene false in
/-- `𝓁` abbreviates a term built from `readLetterOf`. -/
scoped notation "𝓁" => readLetterOf (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)

end SymPlGH.Record.Direct.Notation.𝓁

namespace SymPlGH.Record.Direct.Notation.«𝑒»

set_option hygiene false in
/-- `𝑒` abbreviates `readEnd ((routeDeco X p).prog (respellState p))`. -/
scoped notation "𝑒" => readEnd ((routeDeco X p).prog (respellState p))

end SymPlGH.Record.Direct.Notation.«𝑒»

namespace SymPlGH.Record.Direct.Notation.«𝑠»

set_option hygiene false in
/-- `𝑠` abbreviates a term built from `startPieces`. -/
scoped notation "𝑠" => startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p)

end SymPlGH.Record.Direct.Notation.«𝑠»

namespace SymPlGH.Record.Direct.Notation.𝒸𝓌ₒ

set_option hygiene false in
/-- `𝒸𝓌ₒ` abbreviates a term built from `cwDecoOf`. -/
scoped notation "𝒸𝓌ₒ" => cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf

end SymPlGH.Record.Direct.Notation.𝒸𝓌ₒ

namespace SymPlGH.Record.Direct.Notation.𝒸𝓋ₒ

set_option hygiene false in
/-- `𝒸𝓋ₒ` abbreviates a term built from `cvDecoOf`. -/
scoped notation "𝒸𝓋ₒ" => cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf

end SymPlGH.Record.Direct.Notation.𝒸𝓋ₒ

namespace SymPlGH.Record.Direct.Notation.𝒸𝓌

set_option hygiene false in
/-- `𝒸𝓌 v` abbreviates a term built from `cwDecoOf`. -/
scoped notation "𝒸𝓌" v:max => cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v

end SymPlGH.Record.Direct.Notation.𝒸𝓌

namespace SymPlGH.Record.Direct.Notation.𝒸𝓋

set_option hygiene false in
/-- `𝒸𝓋 v` abbreviates a term built from `cvDecoOf`. -/
scoped notation "𝒸𝓋" v:max => cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).raOf (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v

end SymPlGH.Record.Direct.Notation.𝒸𝓋

namespace SymPlGH.Record.Direct.Notation.𝓡

set_option hygiene false in
/-- `𝓡` abbreviates a term built from `rdTD`. -/
scoped notation "𝓡" => rdTD TL lo tl loT hτ pv D₀ untyped hcount ((routeDeco X p).prog (respellState p)) κ

end SymPlGH.Record.Direct.Notation.𝓡

namespace SymPlGH.Record.Direct.Notation.𝒜

set_option hygiene false in
/-- `𝒜` abbreviates `AdmTD hτ outP ν`. -/
scoped notation "𝒜" => AdmTD hτ outP ν

end SymPlGH.Record.Direct.Notation.𝒜

namespace SymPlGH.Record.Direct.Notation.𝒱

set_option hygiene false in
/-- `𝒱` abbreviates `VarReadsL outP (VarReadTD hτ code)`. -/
scoped notation "𝒱" => VarReadsL outP (VarReadTD hτ code)

end SymPlGH.Record.Direct.Notation.𝒱

namespace SymPlGH.Record.Direct.Notation.𝒸𝓁

set_option hygiene false in
/-- `𝒸𝓁` abbreviates a term built from `_`. -/
scoped notation "𝒸𝓁" => fun _ t g => (tdCl TL lo tl loT hτ pv D₀ untyped hcount
  ((routeDeco X p).prog (respellState p)) κ t g : H)

end SymPlGH.Record.Direct.Notation.𝒸𝓁

namespace SymPlGH.Record.Direct.Notation.𝔑

set_option hygiene false in
/-- `𝔑 v` abbreviates a term built from `nodeW`. -/
scoped notation "𝔑" v:max => nodeW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (nodePortsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt
    (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
    (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
    (decoRd (routeTableSide X).NT (routeDeco X p)))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p) v

end SymPlGH.Record.Direct.Notation.𝔑

namespace SymPlGH.Record.Direct.Notation.𝒩

set_option hygiene false in
/-- `𝒩 v` abbreviates a term built from `nodeW`. -/
scoped notation "𝒩" v:max => nodeW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p) v

end SymPlGH.Record.Direct.Notation.𝒩

namespace SymPlGH.Record.Direct.Notation.𝒮𝒩

set_option hygiene false in
/-- `𝒮𝒩` abbreviates a term built from `stateNodesW`. -/
scoped notation "𝒮𝒩" => stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)

end SymPlGH.Record.Direct.Notation.𝒮𝒩

namespace SymPlGH.Record.Direct.Notation.𝔩

set_option hygiene false in
/-- `𝔩` abbreviates a term built from `elimLift`. -/
scoped notation "𝔩" => elimLift TL (routeEx X) ((routeDeco X p).words (respellState p))
  ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).progOf (respellState p)).length
  ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
  (respellState p).1.ribbonNames.length
  (stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
    (respellState p))

end SymPlGH.Record.Direct.Notation.𝔩

namespace SymPlGH.Record.Direct.Notation.𝒞𝓡

set_option hygiene false in
/-- `𝒞𝓡` abbreviates a term built from `compressReplayC`. -/
scoped notation "𝒞𝓡" => compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (respellState p)

end SymPlGH.Record.Direct.Notation.𝒞𝓡

namespace SymPlGH.Record.Direct.Notation.𝒻𝒲

set_option hygiene false in
/-- `𝒻𝒲` abbreviates a term built from `finalW`. -/
scoped notation "𝒻𝒲" => finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (routeDeco X p).segsOf (routeDeco X p).entOf (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)

end SymPlGH.Record.Direct.Notation.𝒻𝒲

namespace SymPlGH.Record.Direct.Notation.𝒩𝓘

set_option hygiene false in
/-- `𝒩𝓘 v` abbreviates a term built from `nodeW`. -/
scoped notation "𝒩𝓘" v:max => nodeW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (CutGraph.decoInputsOf (routeTableSide X).NT (routeDeco X p) (routeTable X (routeTyping X)).transportLabel)
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p) v

end SymPlGH.Record.Direct.Notation.𝒩𝓘

namespace SymPlGH.Record.Direct.Notation.𝒻𝒲𝓘

set_option hygiene false in
/-- `𝒻𝒲𝓘` abbreviates a term built from `finalW`. -/
scoped notation "𝒻𝒲𝓘" => finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (routeDeco X p).segsOf (routeDeco X p).entOf (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (CutGraph.decoInputsOf (routeTableSide X).NT (routeDeco X p) (routeTable X (routeTyping X)).transportLabel)
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)

end SymPlGH.Record.Direct.Notation.𝒻𝒲𝓘

namespace SymPlGH.Record.Direct.Notation.𝒻𝓜

set_option hygiene false in
/-- `𝒻𝓜` abbreviates a term built from `finalM`. -/
scoped notation "𝒻𝓜" => finalM (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (routeDeco X p).segsOf (routeDeco X p).entOf (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
  (decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)

end SymPlGH.Record.Direct.Notation.𝒻𝓜

namespace SymPlGH.Record.Direct.Notation.𝔐

set_option hygiene false in
/-- `𝔐 v` abbreviates a term built from `decoTypingNodeMarks`. -/
scoped notation "𝔐" v:max => decoTypingNodeMarks (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)
  (respellState p) v

end SymPlGH.Record.Direct.Notation.𝔐

namespace SymPlGH.Record.Direct.Notation.ℭ

set_option hygiene false in
/-- `ℭ r` abbreviates a term built from `recipeC`. -/
scoped notation "ℭ" r:max => recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p))
  ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p)) r

end SymPlGH.Record.Direct.Notation.ℭ

namespace SymPlGH.Record.Direct.Notation.𝒫𝒞

set_option hygiene false in
/-- `𝒫𝒞 v r` abbreviates a term built from `passCuts`. -/
scoped notation "𝒫𝒞" v:max r:max => passCuts (routeTableSide X).NT ((routeDeco X p).words (respellState p))
  ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
  ((routeDeco X p).segsAt (respellState p))
  (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
  (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v) (routeEx X) letterCup r
  0 0 0 []

end SymPlGH.Record.Direct.Notation.𝒫𝒞

namespace SymPlGH.Record.Direct.Notation.𝒫ℛ

set_option hygiene false in
/-- `𝒫ℛ v r` abbreviates a term built from `passCarriedR`. -/
scoped notation "𝒫ℛ" v:max r:max => passCarriedR (routeTableSide X).NT ((routeDeco X p).words (respellState p))
  ((routeDeco X p).raOf (respellState p)) ((routeDeco X p).cutsAt (respellState p))
  ((routeDeco X p).segsAt (respellState p))
  (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
  (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf (respellState p) v)
  ((routeDeco X p).prog (respellState p)) r 0 0 []

end SymPlGH.Record.Direct.Notation.𝒫ℛ

namespace SymPlGH.Record.Direct.Notation.ℛ𝒟

set_option hygiene false in
/-- `ℛ𝒟 v` abbreviates a term built from `decoReadsCarried`. -/
scoped notation "ℛ𝒟" v:max => decoReadsCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p) (respellState p) v

end SymPlGH.Record.Direct.Notation.ℛ𝒟

namespace SymPlGH.Record.Direct.Notation.𝒪

set_option hygiene false in
/-- `𝒪` abbreviates a term built from `routeTabOrig`. -/
scoped notation "𝒪" => routeTabOrig (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  ((routeDeco X p).words (respellState p))

end SymPlGH.Record.Direct.Notation.𝒪

namespace SymPlGH.Record.Direct.Notation.𝒮

set_option hygiene false in
/-- `𝒮` abbreviates a term built from `routeTabSteps`. -/
scoped notation "𝒮" => routeTabSteps (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  ((routeDeco X p).words (respellState p))

end SymPlGH.Record.Direct.Notation.𝒮

namespace SymPlGH.Record.Direct.Notation.LX

set_option hygiene false in
/-- `LX` abbreviates `(routeLetters X).K`. -/
scoped notation "LX" => (routeLetters X).K

end SymPlGH.Record.Direct.Notation.LX

namespace SymPlGH.Record.Direct.Notation.𝔩_2

set_option hygiene false in
/-- `𝔩` abbreviates a term built from `elimLift`. -/
scoped notation "𝔩" => elimLift (routeTL X) (routeEx X) ((routeDeco X p).words (respellState p))
  ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).progOf (respellState p)).length
  ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
  (respellState p).1.ribbonNames.length
  (stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X p) tabVOf (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
    (respellState p))

end SymPlGH.Record.Direct.Notation.𝔩_2

namespace SymPlGH.Record.Direct.Notation.𝓈𝓉

set_option hygiene false in
/-- `𝓈𝓉` abbreviates a term built from `routeStart`. -/
scoped notation "𝓈𝓉" => routeStart (routeTL X) (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
  (routeDecoFinal X hpos p).2
  (labelDefault (routeEx X) (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S)
    (routeRecipeDatum X p).cuts)))

end SymPlGH.Record.Direct.Notation.𝓈𝓉

namespace SymPlGH.Record.Direct.Notation.𝓈𝓉_2

set_option hygiene false in
/-- `𝓈𝓉` abbreviates a term built from `routeStart`. -/
scoped notation "𝓈𝓉" => routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
  (routeDecoFinal X hpos p).2 a₀

end SymPlGH.Record.Direct.Notation.𝓈𝓉_2

namespace SymPlGH.Record.Direct.Notation.𝓡_2

set_option hygiene false in
/-- `𝓡` abbreviates a term built from `rdTD`. -/
scoped notation "𝓡" => rdTD TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount
  ((routeDeco X p).prog (respellState p)) κ

end SymPlGH.Record.Direct.Notation.𝓡_2

namespace SymPlGH.Record.Direct.Notation.𝓦

set_option hygiene false in
/-- `𝓦` abbreviates a term built from `tdWordReader`. -/
scoped notation "𝓦" => tdWordReader TL (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount
  ((routeDeco X p).prog (respellState p)) κ (routeEx X) ((routeDeco X p).words (respellState p)) wp outP

end SymPlGH.Record.Direct.Notation.𝓦

namespace SymPlGH.Record.Direct.Notation.𝒜_2

set_option hygiene false in
/-- `𝒜` abbreviates `AdmTD hτ outP (routeDecoTwist X TL hpos p)`. -/
scoped notation "𝒜" => AdmTD hτ outP (routeDecoTwist X TL hpos p)

end SymPlGH.Record.Direct.Notation.𝒜_2

namespace SymPlGH.Record.Direct.Notation.𝒞

set_option hygiene false in
open scoped 𝓈𝓉_2 in
/-- `𝒞` abbreviates a term built from `VarCarriedL`. -/
scoped notation "𝒞" => VarCarriedL (d := d) outP
  (SlotAtTD TL (routeEx X).letterOf hτ pv D₀ ((routeDeco X p).prog (respellState p)) 𝓈𝓉 d)

end SymPlGH.Record.Direct.Notation.𝒞

namespace SymPlGH.Record.Direct.Notation.𝓅𝓁

set_option hygiene false in
/-- `𝓅𝓁` abbreviates a term built from `lam`. -/
scoped notation "𝓅𝓁" => fun (lam : H) (q : ℕ × Bool) =>
  (permLift (portPermL outP ((routeDeco X p).addrOf (respellState p)) q) lam : H)

end SymPlGH.Record.Direct.Notation.𝓅𝓁

namespace SymPlGH.Record.Direct.Notation.𝒯𝒱

set_option hygiene false in
/-- `𝒯𝒱` abbreviates a term built from `routeTabVOf`. -/
scoped notation "𝒯𝒱" => routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).segsAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (stripLetterVal (routeDeco X p).segsAt)

end SymPlGH.Record.Direct.Notation.𝒯𝒱

namespace SymPlGH.Record.Direct.Notation.𝔑_2

set_option hygiene false in
open scoped «𝒯𝒱» in
/-- `𝔑 v` abbreviates a term built from `nodeW`. -/
scoped notation "𝔑" v:max => nodeW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (nodePortsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
    (routeDeco X p).cutsAt (routeDeco X p).segsAt
    (cwDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
    (cvDecoOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
      (routeDeco X p).cutsAt (routeDeco X p).segsAt (routeDeco X p).memOf)
    (decoRd (routeTableSide X).NT (routeDeco X p)))
  (decoNodeTurns (routeTableSide X).NT (routeDeco X p) 𝒯𝒱 (routeRail X))
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p) v

end SymPlGH.Record.Direct.Notation.𝔑_2

namespace SymPlGH.Record.Direct.Notation.𝔩_3

set_option hygiene false in
open scoped «𝒯𝒱» in
/-- `𝔩` abbreviates a term built from `elimLift`. -/
scoped notation "𝔩" => elimLift TL (routeEx X) ((routeDeco X p).words (respellState p))
  ((routeDeco X p).segsOf (respellState p)) ((routeDeco X p).progOf (respellState p)).length
  ((routeDeco X p).addrOf (respellState p)) ((routeDeco X p).entOf (respellState p))
  (respellState p).1.ribbonNames.length
  (stateNodesW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p).progOf
    (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
    (decoNodePorts (routeTableSide X).NT (routeDeco X p))
    (decoNodeTurns (routeTableSide X).NT (routeDeco X p) 𝒯𝒱 (routeRail X))
    (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p))
    (respellState p))

end SymPlGH.Record.Direct.Notation.𝔩_3

namespace SymPlGH.Record.Direct.Notation.𝓉𝓇

set_option hygiene false in
/-- `𝓉𝓇` abbreviates `(routeTable X (routeTyping X)).transportLabel`. -/
scoped notation "𝓉𝓇" => (routeTable X (routeTyping X)).transportLabel

end SymPlGH.Record.Direct.Notation.𝓉𝓇

namespace SymPlGH.Record.Direct.Notation.𝓡_3

set_option hygiene false in
/-- `𝓡` abbreviates a term built from `rdTD`. -/
scoped notation "𝓡" => rdTD (routeTL X) lo tl loT hτ pv D₀ untyped hcount ((routeDeco X p).prog (respellState p)) κ

end SymPlGH.Record.Direct.Notation.𝓡_3

namespace SymPlGH.Record.Direct.Notation.𝓦_2

set_option hygiene false in
/-- `𝓦` abbreviates a term built from `tdWordReader`. -/
scoped notation "𝓦" => tdWordReader (routeTL X) lo tl loT hτ pv D₀ untyped hcount ((routeDeco X p).prog
  (respellState p)) κ
  (routeEx X) ((routeDeco X p).words (respellState p)) wp outP

end SymPlGH.Record.Direct.Notation.𝓦_2

namespace SymPlGH.Record.Direct.Notation.𝒞_2

set_option hygiene false in
/-- `𝒞` abbreviates a term built from `VarCarriedL`. -/
scoped notation "𝒞" => VarCarriedL (d := d) outP (SlotAtTD (routeTL X) lo hτ pv D₀ ((routeDeco X p).prog
  (respellState p)) st d)

end SymPlGH.Record.Direct.Notation.𝒞_2

namespace SymPlGH.Record.Direct.Notation.𝒸𝓁_2

set_option hygiene false in
/-- `𝒸𝓁` abbreviates a term built from `_`. -/
scoped notation "𝒸𝓁" => fun _ t g => (tdCl (routeTL X) lo tl loT hτ pv D₀ untyped hcount
  ((routeDeco X p).prog (respellState p)) κ t g : (Equiv.Perm (ClassVariant D DL DR C)))

end SymPlGH.Record.Direct.Notation.𝒸𝓁_2

namespace SymPlGH.Record.Direct.Notation.𝒩𝓘_2

set_option hygiene false in
/-- `𝒩𝓘 v` abbreviates a term built from `nodeW`. -/
scoped notation "𝒩𝓘" v:max => nodeW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoInputsOf (routeTableSide X).NT (routeDeco X p) (routeTable X (routeTyping X)).transportLabel)
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p) v

end SymPlGH.Record.Direct.Notation.𝒩𝓘_2

namespace SymPlGH.Record.Direct.Notation.𝒻𝒲𝓘_2

set_option hygiene false in
/-- `𝒻𝒲𝓘` abbreviates a term built from `finalW`. -/
scoped notation "𝒻𝒲𝓘" => finalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
  (routeDeco X p).segsOf (routeDeco X p).entOf (decoNodePorts (routeTableSide X).NT (routeDeco X p))
  (decoInputsOf (routeTableSide X).NT (routeDeco X p) (routeTable X (routeTyping X)).transportLabel)
  (decoNodeCarried (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p)) (respellState p)

end SymPlGH.Record.Direct.Notation.𝒻𝒲𝓘_2

namespace SymPlGH.Record.Direct.Notation.«𝐬𝐭𝐑»

set_option hygiene false in
/-- `𝐬𝐭𝐑` abbreviates a term built from `routeStart`. -/
scoped notation "𝐬𝐭𝐑" => routeStart (routeTL X) (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
  (routeDecoFinal X hpos p).2
  (labelDefault (routeEx X) (compactProg Sh (compactDecoW (respellState p) (slpChains (respellState p) S)
    (routeRecipeDatum X p).cuts)))

end SymPlGH.Record.Direct.Notation.«𝐬𝐭𝐑»

namespace SymPlGH.Record.Direct.Notation.«𝐓𝐦𝐑»

set_option hygiene false in
open scoped «𝒻𝒲» in
/-- `𝐓𝐦𝐑` abbreviates `codedTable (𝒻𝒲).2.2.1`. -/
scoped notation "𝐓𝐦𝐑" => codedTable (𝒻𝒲).2.2.1

end SymPlGH.Record.Direct.Notation.«𝐓𝐦𝐑»

namespace SymPlGH.Record.Direct.Notation.«𝐥𝐟𝐑»

set_option hygiene false in
open scoped «𝒞𝓡» in
/-- `𝐥𝐟𝐑` abbreviates `tdLeaf (routeTL X) hτ code outP (𝒞𝓡) y`. -/
scoped notation "𝐥𝐟𝐑" => tdLeaf (routeTL X) hτ code outP (𝒞𝓡) y

end SymPlGH.Record.Direct.Notation.«𝐥𝐟𝐑»

namespace SymPlGH.Record.Direct.Notation.«𝐟𝐫𝐑»

set_option hygiene false in
/-- `𝐟𝐫𝐑` abbreviates `tdFrames (routeTL X) hτ ν`. -/
scoped notation "𝐟𝐫𝐑" => tdFrames (routeTL X) hτ ν

end SymPlGH.Record.Direct.Notation.«𝐟𝐫𝐑»

namespace SymPlGH.Record.Direct.Notation.«𝐩𝐯𝐎»

set_option hygiene false in
open scoped «𝐟𝐫𝐑» «𝐥𝐟𝐑» «𝒻𝒲» in
/-- `𝐩𝐯𝐎` abbreviates `codedValue (𝒻𝒲).2.2.1 𝐥𝐟𝐑 𝐟𝐫𝐑`. -/
scoped notation "𝐩𝐯𝐎" => codedValue (𝒻𝒲).2.2.1 𝐥𝐟𝐑 𝐟𝐫𝐑

end SymPlGH.Record.Direct.Notation.«𝐩𝐯𝐎»

namespace SymPlGH.Record.Direct.Notation.LHK_PHK

set_option hygiene false in
/-- `LHK` abbreviates a term built from `routeRestLHK`. -/
scoped notation "LHK" => routeRestLHK X M p hpos TP ss rd S hrL Bm Tr NT states Dᵢ psf Sh x
  (railPC := railPC) (exprPC := exprPC) (PcPC := PcPC) (phiPC := phiPC) (sharedPC := sharedPC)
  (origTPC := origTPC) (trLabelC := trLabelC)

set_option hygiene false in
/-- `PHK` abbreviates a term built from `routeRestPHK`. -/
scoped notation "PHK" => routeRestPHK X M p hpos TP ss rd S hrL Bm Tr NT states Dᵢ psf Sh x (mateC := mateC)
  (railPC := railPC) (exprPC := exprPC) (PcPC := PcPC) (phiPC := phiPC) (sharedPC := sharedPC)
  (origTPC := origTPC) (trLabelC := trLabelC)

end SymPlGH.Record.Direct.Notation.LHK_PHK

namespace SymPlGH.Record.Direct.Notation.LOCL

set_option hygiene false in
/-- `LOCL` abbreviates `fun l' => Dᵢ.closeL l' || Dᵢ.localL l'`. -/
scoped notation "LOCL" => fun l' => Dᵢ.closeL l' || Dᵢ.localL l'

end SymPlGH.Record.Direct.Notation.LOCL

namespace SymPlGH.Record.Direct.Notation.𝓜_𝓡_etc

set_option hygiene false in
open scoped calP in
/-- `𝓡` abbreviates a term built from `rdTD`. -/
scoped notation "𝓡" => rdTD (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ

set_option hygiene false in
/-- `𝓣𝓒` abbreviates a term built from `typedCouponOut`. -/
scoped notation "𝓣𝓒" => typedCouponOut (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) hposT

set_option hygiene false in
/-- `𝓣𝓚` abbreviates a term built from `typedCarries`. -/
scoped notation "𝓣𝓚" => typedCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))

set_option hygiene false in
open scoped calP «𝒲» in
/-- `𝓦` abbreviates a term built from `tdWordReader`. -/
scoped notation "𝓦" => tdWordReader (routeTL X) (routeEx X).letterOf tl loT hτ pv D₀ untyped hcount 𝒫 κ (routeEx X) 𝒲
  wp outP

end SymPlGH.Record.Direct.Notation.𝓜_𝓡_etc

namespace SymPlGH.Record.Direct.Notation.𝓣𝓥

set_option hygiene false in
/-- `𝓣𝓥 v` abbreviates a term built from `routeTabVOf`. -/
scoped notation "𝓣𝓥" v:max => routeTabVOf hpos (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf
  (routeDeco X p).segsAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
  (stripLetterVal (routeDeco X p).segsAt) (respellState p) v

end SymPlGH.Record.Direct.Notation.𝓣𝓥

namespace SymPlGH.Record.Direct.Notation.𝓜_𝓡_etc

set_option hygiene false in
open scoped calP «𝒲» «𝒸𝓋» «𝒸𝓌» «𝓒» «𝓡𝓐» «𝓢» «𝓣𝓥» in
/-- `𝓕 v` abbreviates a term built from `TableFlowAtL`. -/
scoped notation "𝓕" v:max => TableFlowAtL (routeTL X) hreaders code hr act inProgram outP (routeEx X) 𝒲 letterCup couponOutL
  carries ((routeTL X).liftTabC I (routeTD_laws X (routeTyping X)) hreaders (routeEx X) 𝒲 (fun _ => false) 𝓣𝓒 𝓣𝓚)
  ((routeTL X).liftTabF I (routeTD_laws X (routeTyping X)) hreaders (routeEx X) 𝒲 couponOutL) sm
  (routeTableSide X).NT 𝓡𝓐 𝓒 𝓢 (𝒸𝓌 v) (𝒸𝓋 v) (𝓣𝓥 v) 𝓡 𝒫 (fun (lam : Equiv.Perm (ClassVariant D DL DR C)) q =>
    (permLift (outP (.identity q)) lam : Equiv.Perm (ClassVariant D DL DR C))) 𝓦 ev

set_option hygiene false in
/-- `𝓜` abbreviates `(routeDeco X p).memOf (respellState p) v`. -/
scoped notation "𝓜" => (routeDeco X p).memOf (respellState p) v

end SymPlGH.Record.Direct.Notation.𝓜_𝓡_etc

namespace SymPlGH.Record.Direct.Notation.𝔩𝔦𝔫𝔢_𝔩₀_etc

set_option hygiene false in
/-- `𝔩₀` abbreviates a term built from `routeDatumAt`. -/
scoped notation "𝔩₀" => (routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false)

set_option hygiene false in
/-- `𝔩𝔦𝔫𝔢` abbreviates `routeLine X (routeTyping X)`. -/
scoped notation "𝔩𝔦𝔫𝔢" => routeLine X (routeTyping X)

set_option hygiene false in
/-- `𝔡` abbreviates `dualOf (routeRd X) 𝔩𝔦𝔫𝔢 𝔩₀`. -/
scoped notation "𝔡" => dualOf (routeRd X) 𝔩𝔦𝔫𝔢 𝔩₀

set_option hygiene false in
/-- `𝔣` abbreviates `farOf (n := (routeRd X).letters) 𝔩𝔦𝔫𝔢 𝔩₀`. -/
scoped notation "𝔣" => farOf (n := (routeRd X).letters) 𝔩𝔦𝔫𝔢 𝔩₀

set_option hygiene false in
/-- `𝔤𝔞𝔱𝔢` abbreviates a term built from `stripGate`. -/
scoped notation "𝔤𝔞𝔱𝔢" => stripGate (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X)) (routeTable X (routeTyping X))
  (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)) 𝔩𝔦𝔫𝔢 𝔩₀

set_option hygiene false in
/-- `𝔩𝔢𝔤𝔰` abbreviates a term built from `legPorts`. -/
scoped notation "𝔩𝔢𝔤𝔰" => legPorts (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X))

end SymPlGH.Record.Direct.Notation.𝔩𝔦𝔫𝔢_𝔩₀_etc

namespace SymPlGH.Record.Direct.Notation.𝓷_𝔚_etc

set_option hygiene false in
open scoped «𝓡𝓐» «𝓢» in
/-- `𝓷` abbreviates `(((𝓢 (𝓡𝓐 t)).length - (𝓢 (𝓡𝓐 s)).length) / 2)`. -/
scoped notation "𝓷" => (((𝓢 (𝓡𝓐 t)).length - (𝓢 (𝓡𝓐 s)).length) / 2)

set_option hygiene false in
open scoped «𝒲» «𝓡𝓐» in
/-- `𝔔` abbreviates a term built from `portWordAt`. -/
scoped notation "𝔔" => ((portWordAt 𝒲 (𝓡𝓐 s, false)).map
  (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) :
    List (Fin (routeRd X).letters))

set_option hygiene false in
open scoped «𝒲» «𝓡𝓐» in
/-- `𝔚` abbreviates a term built from `RouteCoupons.farWordOf`. -/
scoped notation "𝔚" => ((RouteCoupons.farWordOf (portWordAt 𝒲 (𝓡𝓐 t, false))).map
  (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) :
    List (Fin (routeRd X).letters))

end SymPlGH.Record.Direct.Notation.𝓷_𝔚_etc

namespace SymPlGH.Record.Direct.Notation.𝔪_𝔩𝔬

set_option hygiene false in
open scoped 𝓜_𝓡_etc «𝓡𝓐» «𝓢» in
/-- `𝔪` abbreviates `(𝓢 (𝓡𝓐 t)).map 𝓜`. -/
scoped notation "𝔪" => (𝓢 (𝓡𝓐 t)).map 𝓜

end SymPlGH.Record.Direct.Notation.𝔪_𝔩𝔬

namespace SymPlGH.Record.Direct.Notation.𝓷_𝔚_etc

set_option hygiene false in
open scoped «𝓡𝓐» «𝓢» 𝔪_𝔩𝔬 in
/-- `𝔳` abbreviates a term built from `DecoSel.cat`. -/
scoped notation "𝔳" => DecoSel.cat (segSel (R := routeRd X) σs ((𝔪).take σs.length))
  (segSel (dualSegs σs) ((𝔪).drop (σs.length + (𝓢 (𝓡𝓐 s)).length)))

end SymPlGH.Record.Direct.Notation.𝓷_𝔚_etc

namespace SymPlGH.Record.Direct.Notation.𝔪_𝔩𝔬

set_option hygiene false in
open scoped «𝒲» «𝓡𝓐» in
/-- `𝔩𝔬` abbreviates a term built from `leftLift`. -/
scoped notation "𝔩𝔬" => (leftLift (routeTL X).σ ((portWordAt 𝒲 (𝓡𝓐 t, false)).map (routeEx X).letterOf) ρ :
  Equiv.Perm (ClassVariant D DL DR C))

end SymPlGH.Record.Direct.Notation.𝔪_𝔩𝔬
