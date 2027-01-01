module

public import SymPlGH.Paper.Section14RecordPlusExpand

/-!
# The rails of a detached tree (Section 14.10; Lemma 14.37)

In the expansion `D⁺` a detached tree, after its inclusion, is a map `F` from the colour wire `A` of its side to the
string `U` of its tree, between the dual colour wire `Aᵛ` and the colour wire `A`, followed by **the rail of `U`**
(`PlusCatalogue.railC`): the crossing of `A` with `U` from its right, then the equality tensor of two legs on
`Aᵛ A`. The whole is the map wrapped in the rail (`PlusCatalogue.wrapRail`); the content of a detached node after its
inclusion is the tree after the equality tensor of one leg, wrapped in the rail of its string
(`wrapRail_detachedRest`).

**The identification of the dual colour wire with the colour wire** (`PlusCatalogue.copyIdC`, `Aᵛ → A`) is the
equality tensor of one leg followed by that of three legs beside `Aᵛ`, then the equality tensor of two legs on the
first two wires. A map from `A` read from `Aᵛ` is this identification followed by the map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The rail of a string of ports** `U` on the side `s`, `Aᵛ U A → U`: the crossing of the colour wire with `U` from
its right, then the map `two` on `Aᵛ A` beside the identity of `U`. -/
def PlusCatalogue.railC (s : Bool) (two : CExpr P.R.signature) (U : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false U)) (.tensor two (Cat.idPorts ws U))

/-- **A map wrapped in the rail of its string**: the map between the identities of `Aᵛ` and `A`, then the rail. -/
def PlusCatalogue.wrapRail (s : Bool) (two : CExpr P.R.signature) (U : List (ℕ × Bool)) (F : CExpr P.R.signature) :
    CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s true)) (.tensor F (.identity (Cat.colourPort ws s false))))
    (Cat.railC ws s two U)

/-- **The identification of the dual colour wire with the colour wire**, `Aᵛ → A`: the map `one` (`[] → A`) and the
map `dup` (`A → A A`) beside `Aᵛ`, then the map `two` (`Aᵛ A → []`) on the first two wires. -/
def PlusCatalogue.copyIdC (s : Bool) (one dup two : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s true)) (.comp one dup))
    (.tensor two (.identity (Cat.colourPort ws s false)))

/-- **The content of a detached node after its inclusion is its tree wrapped in the rail of its string.** -/
theorem wrapRail_detachedRest (s : Bool) (one tm two : CExpr P.R.signature) (U : List (ℕ × Bool)) :
    CExpr.comp (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor (.comp one tm) (.identity (Cat.colourPort ws s false))))
      (.comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false U))
        (.tensor two (Cat.idPorts ws U))) =
      Cat.wrapRail ws s two U (.comp one tm) := rfl

/-- The legs without readers: the identity of the leaf of every letter. -/
def PlusCatalogue.idLegs : ℕ → Letter → CExpr P.R.signature := fun _ a => .identity (Cat.leafAddr ws a, false)

/-- **The equality tensor of two legs** on `Aᵛ A`, without readers. -/
def PlusCatalogue.twoC (s : Bool) : Option (CExpr P.R.signature) :=
  (Cat.eqTwo s).map fun k => Cat.wrapOcc ws (Cat.idLegs ws) k [Cat.colourLetter s true, Cat.colourLetter s false] []

/-- **The identification of the dual colour wire with the colour wire** with the equality tensors of one, three and
two legs, without readers. -/
def PlusCatalogue.copyIdOpt (s : Bool) : Option (CExpr P.R.signature) :=
  (Cat.eqOne s).bind fun k₁ => (Cat.eqDup s).bind fun k₃ => (Cat.twoC ws s).map fun two =>
    Cat.copyIdC ws s (Cat.wrapOcc ws (Cat.idLegs ws) k₁ [] [Cat.colourLetter s false])
      (Cat.wrapOcc ws (Cat.idLegs ws) k₃ [Cat.colourLetter s false]
        [Cat.colourLetter s false, Cat.colourLetter s false]) two

/-- The ports of the leaves of a word. -/
def PlusCatalogue.leafPorts (w : Word) : List (ℕ × Bool) := w.map fun a => (Cat.leafAddr ws a, false)

end SymPlGH.Paper.Section14Record
