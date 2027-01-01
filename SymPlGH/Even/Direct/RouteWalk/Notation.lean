module

public import Mathlib

/-!
# Shared notations of `SymPlGH/Even/Direct/RouteWalk`

Notations that several files of `SymPlGH/Even/Direct/RouteWalk` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Record.Direct.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it
declared them.
-/

@[expose] public section

namespace SymPlGH.Record.Direct.Notation.XE

set_option hygiene false in
/-- `XE` abbreviates a term built from `datumExpansionAt`. -/
scoped notation "XE" => datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀

end SymPlGH.Record.Direct.Notation.XE

namespace SymPlGH.Record.Direct.Notation.TT

set_option hygiene false in
/-- `TT` abbreviates `routeLiftedU C f conj s C₀`. -/
scoped notation "TT" => routeLiftedU C f conj s C₀

end SymPlGH.Record.Direct.Notation.TT

namespace SymPlGH.Record.Direct.Notation.PTX

set_option hygiene false in
/-- `PTX` abbreviates a term built from `typedDecoProgram`. -/
scoped notation "PTX" => typedDecoProgram (routeLiftedU C f conj s C₀)
  (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀).letterOf tl P

end SymPlGH.Record.Direct.Notation.PTX

namespace SymPlGH.Record.Direct.Notation.DTX

set_option hygiene false in
/-- `DTX Y` abbreviates a term built from `rwDT`. -/
scoped notation "DTX" Y => rwDT C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj)
  C₀.lo hd₀ rail table₀) loT un
  hcount hτ P c mk Ws D₀ Y

end SymPlGH.Record.Direct.Notation.DTX

namespace SymPlGH.Record.Direct.Notation.RDX

set_option hygiene false in
/-- `RDX Y` abbreviates a term built from `RouteDom`. -/
scoped notation "RDX" Y => RouteDom readers code (fun k ρ => (C.datum f conj).LiftNatural laws
  (routeLiftedU C f conj s C₀).dim (routeLiftedU C f conj s C₀).σ ((routeLiftedU C f conj s C₀).passage laws)
  (routeMat C₀ f conj) A ρ k) (EvenProg.outPC (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj)
    C₀.lo hd₀ rail table₀)
  (eraseDecorated P)) c Y

end SymPlGH.Record.Direct.Notation.RDX

namespace SymPlGH.Record.Direct.Notation.ORX

set_option hygiene false in
/-- `ORX Y` abbreviates a term built from `rwOr`. -/
scoped notation "ORX" Y => rwOr C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj)
  C₀.lo hd₀ rail table₀)
  hreaders₀ hτ P c Tm Wo wp Y

end SymPlGH.Record.Direct.Notation.ORX

namespace SymPlGH.Record.Direct.Notation.HCX

set_option hygiene false in
/-- `HCX Y` abbreviates a term built from `rw_hc`. -/
scoped notation "HCX" Y => rw_hc C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj)
  C₀.lo hd₀ rail table₀) tl loT
  un hunlo hcount hτ P c mk Ws D₀ hlo hdual hmate Y

end SymPlGH.Record.Direct.Notation.HCX

namespace SymPlGH.Record.Direct.Notation.HRX

set_option hygiene false in
/-- `HRX Y` abbreviates a term built from `rw_hr`. -/
scoped notation "HRX" Y => rw_hr C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj)
  C₀.lo hd₀ rail table₀) tl loT
  un hun hunlo hcount hτ P c mk Ws D₀ hlo hdual Y

end SymPlGH.Record.Direct.Notation.HRX

namespace SymPlGH.Record.Direct.Notation.HOX

set_option hygiene false in
open scoped «HCX» in
/-- `HOX Y` abbreviates a term built from `tdHoutLR`. -/
scoped notation "HOX" Y => tdHoutLR (R₀ := C₀.datum f conj) laws (routeLiftedU C f conj s C₀) readers hreaders un hun
  act _ _ hunlo hS (HCX Y) I C₀.lo table₀ (eraseDecorated P) couponOut cl tr trLabel hrd couponOutL code
  (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀).letterOf P D.stripL (Or Y) (IrB Y)

end SymPlGH.Record.Direct.Notation.HOX

namespace SymPlGH.Record.Direct.Notation.ALX

set_option hygiene false in
/-- `ALX Y` abbreviates a term built from `rwAL`. -/
scoped notation "ALX" Y => rwAL C f conj s C₀ A act readers hreaders code (datumExpansionAt (R := C₀.datum f conj)
  C₀.lo hd₀ rail table₀) tl loT
  un hun hunlo hS hcount hτ P c mk Ws D₀ hlo hdual hmate Y

end SymPlGH.Record.Direct.Notation.ALX

namespace SymPlGH.Record.Direct.Notation.HRLX

set_option hygiene false in
/-- `HRLX Y` abbreviates a term built from `letters_den_retypeRef`. -/
scoped notation "HRLX" Y => letters_den_retypeRef (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail
  table₀).letterOf tl loT P (D₀ Y) un
  hcount (fun h => (pairValue hτ.act hτ.mul Ws (liftLeaf (routeLiftedU C f conj s C₀) code
    (EvenProg.outPC (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀)
      (eraseDecorated P)) c Y)
      h).left)
  (routeKappaL (routeLiftedU C f conj s C₀) (datumExpansionAt (R := C₀.datum f conj) C₀.lo hd₀ rail table₀)
    (eraseDecorated P) c mk Ws P) hun
  hunlo hlo hdual hmate

end SymPlGH.Record.Direct.Notation.HRLX
