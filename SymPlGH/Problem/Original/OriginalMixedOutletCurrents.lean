module

public import SymPlGH.Problem.Mixed.MixedEntrancePieces

/-!
# Read a named mixed source's physical outlet currents

A measured source prints one signed group and two host sockets
per arm. Its named socket equivalence recovers the current of
any actual directed output, including all parallel occurrences.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph
open scoped Classical

variable {l r m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {v : V} (w : E × Bool → ℕ)
  {shore : MixedEntrancePort G w (.inl v) → Bool}
  (piece : NativeOrderedRailPiece R (MixedEntrancePort G w (.inl v)) shore)
  {a : Fin m → ℕ} (e : Fin m → E) (h : Fin m → Fin 2 → H)
  (size : ∀ j, w (e j,false) = a j)
  (names : (Σ j : Fin m, Fin (a j+2)) ≃ MixedEntrancePort G w (.inl v))

local notation "Port" => EntranceSitePort G (mixedEntranceWidth w) (.inl v)
local notation "Lane" => EntranceFineLane (mixedEntranceWidth (H := H) w)

variable (arms : ∀ j i, (names ⟨j,Fin.castAdd 2 i⟩).val = ⟨(.inl (e j),false),Fin.cast (size j).symm i⟩)
  (hosts : ∀ j k, (names ⟨j,Fin.natAdd (a j) k⟩).val = ⟨(.inr (h j k),false),(0 : Fin 1)⟩)

end SymPlGH.TwoSorted.NativeSourceOneRoster
