module

public import SymPlGH.Paper.Section14RecordPlusEntryWalkShape
public import SymPlGH.Even.Direct.Route.RouteCutIslands
public import SymPlGH.Even.Direct.Route.RouteIslandText
public import SymPlGH.Even.Direct.CapsOffRailsC
public import SymPlGH.Even.Direct.Route.RouteReaderHandle

/-!
# The leaves outside the island cores of an expression

An expression whose island cores are read as wholes has its leaves outside the cores and its cores (`LeavesOut`): a
composite is an island core with a property `Core`, or both its arms have the leaves outside the cores; a tensor
product has both factors; a leaf has the property `Lf`. From it:

* the tables of the labels of a class `coreL` lie inside the cores when no leaf outside the cores is such a table
  (`LeavesOut.coreTablesIn`);
* the caps outside the cores close words off the rails (`LeavesOut.capsOffRails`);
* the layers of readers are short (`LeavesOut.layersLE`);
* a property of the nodes of the cores holds at every node of every composite passing the island test, when no table
  heading a composite outside the cores passes it (`LeavesOut.cores`);
* a property of the leaves holds at every node, when it holds at the leaves outside the cores and at every node of the
  cores (`LeavesOut.nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} (island : CExpr S → Bool) (Lf Core : CExpr S → Prop)

/-- **The leaves outside the island cores and the cores of an expression**: a composite is an island core with the
property `Core` or both its arms have the property, a tensor product has both factors, a leaf has the property
`Lf`. -/
def LeavesOut : CExpr S → Prop
  | .comp f g => (island (.comp f g) = true ∧ Core (.comp f g)) ∨ (LeavesOut f ∧ LeavesOut g)
  | .tensor f g => LeavesOut f ∧ LeavesOut g
  | s => Lf s

variable {island Lf Core}

/-- Both arms give a composite. -/
theorem LeavesOut.comp {f g : CExpr S} (hf : LeavesOut island Lf Core f) (hg : LeavesOut island Lf Core g) :
    LeavesOut island Lf Core (.comp f g) := Or.inr ⟨hf, hg⟩

/-- An island core with its property. -/
theorem LeavesOut.core {f g : CExpr S} (hi : island (.comp f g) = true) (hc : Core (.comp f g)) :
    LeavesOut island Lf Core (.comp f g) := Or.inl ⟨hi, hc⟩

/-- Both factors give a tensor product. -/
theorem LeavesOut.tensor {f g : CExpr S} (hf : LeavesOut island Lf Core f) (hg : LeavesOut island Lf Core g) :
    LeavesOut island Lf Core (.tensor f g) := ⟨hf, hg⟩

/-- Weaker properties of the leaves and of the cores. -/
theorem LeavesOut.mono {Lf' Core' : CExpr S → Prop} (hL : ∀ s, Lf s → Lf' s) (hC : ∀ s, Core s → Core' s) :
    ∀ {c : CExpr S}, LeavesOut island Lf Core c → LeavesOut island Lf' Core' c
  | .comp _ _, h => h.imp (fun h => ⟨h.1, hC _ h.2⟩) fun h => ⟨LeavesOut.mono hL hC h.1, LeavesOut.mono hL hC h.2⟩
  | .tensor _ _, h => ⟨LeavesOut.mono hL hC h.1, LeavesOut.mono hL hC h.2⟩
  | .occ _, h => hL _ h
  | .read _, h => hL _ h
  | .select _, h => hL _ h
  | .table _ _ _, h => hL _ h
  | .identity _, h => hL _ h
  | .cup _, h => hL _ h
  | .cap _, h => hL _ h

/-- **The tables of a class lie inside the island cores** when no leaf outside the cores is a table of the class. -/
theorem LeavesOut.coreTablesIn (coreL : ℕ → Bool) (hL : ∀ l a b, Lf (.table l a b) → coreL l = false) :
    ∀ {c : CExpr S}, LeavesOut island Lf Core c → CExpr.CoreTablesIn coreL island c
  | .comp _ _, h => h.imp (fun h => h.1) fun h =>
      ⟨LeavesOut.coreTablesIn coreL hL h.1, LeavesOut.coreTablesIn coreL hL h.2⟩
  | .tensor _ _, h => ⟨LeavesOut.coreTablesIn coreL hL h.1, LeavesOut.coreTablesIn coreL hL h.2⟩
  | .table l a b, h => hL l a b h
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **The caps outside the island cores close words off the rails** when the leaves outside the cores do. -/
theorem LeavesOut.capsOffRails (ws : WordProgram) (rail : Letter → Bool)
    (hL : ∀ q, Lf (.cap q) → ∀ a ∈ portWordAt ws q, rail a = false) :
    ∀ {c : CExpr S}, LeavesOut island Lf Core c → CExpr.CapsOffRailsC island ws rail c
  | .comp _ _, h => h.imp (fun h => h.1) fun h =>
      ⟨LeavesOut.capsOffRails ws rail hL h.1, LeavesOut.capsOffRails ws rail hL h.2⟩
  | .tensor _ _, h => ⟨LeavesOut.capsOffRails ws rail hL h.1, LeavesOut.capsOffRails ws rail hL h.2⟩
  | .cap q, h => hL q h
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial

/-- **The layers of readers are short** when they are outside the island cores and in the cores. -/
theorem LeavesOut.layersLE (m : ℕ) (hL : ∀ ls, Lf (.select ls) → ls.length ≤ m)
    (hC : ∀ s, Core s → s.LayersLE m) :
    ∀ {c : CExpr S}, LeavesOut island Lf Core c → c.LayersLE m
  | .comp _ _, h => h.elim (fun h => hC _ h.2) fun h => ⟨LeavesOut.layersLE m hL hC h.1, LeavesOut.layersLE m hL hC h.2⟩
  | .tensor _ _, h => ⟨LeavesOut.layersLE m hL hC h.1, LeavesOut.layersLE m hL hC h.2⟩
  | .select ls, h => hL ls h
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

/-- **A property of the nodes of the cores holds at every node of every composite passing the island test**, when
the cores have it at all their nodes, only composites headed by a table pass the test, and no table outside the cores
heads a composite passing it. -/
theorem LeavesOut.cores (Pn : CExpr S → Prop) (hC : ∀ s, Core s → ∀ g, COccurs g s → Pn g)
    (hL : ∀ l a b, Lf (.table l a b) → ∀ g, island (.comp (.table l a b) g) = false)
    (hhead : ∀ J, island J = true → ∃ l a b g, J = .comp (.table l a b) g) (c : CExpr S)
    (h : LeavesOut island Lf Core c) : ∀ J, COccurs J c → island J = true → ∀ g, COccurs g J → Pn g := by
  induction c
  case comp f g' ihf ihg =>
      intro J hJ hi g hg
      rcases h with h | h
      · exact hC _ h.2 g (hg.trans hJ)
      · cases hJ with
        | refl =>
            obtain ⟨l, a, b, g₀, he⟩ := hhead _ hi
            cases he
            rw [hL l a b h.1 g'] at hi
            cases hi
        | compL hJ => exact ihf h.1 J hJ hi g hg
        | compR hJ => exact ihg h.2 J hJ hi g hg
  case tensor f g' ihf ihg =>
      intro J hJ hi g hg
      cases hJ with
      | refl => obtain ⟨_, _, _, _, he⟩ := hhead _ hi; cases he
      | tens_l hJ => exact ihf h.1 J hJ hi g hg
      | tens_r hJ => exact ihg h.2 J hJ hi g hg
  all_goals
    intro J hJ hi g hg
    cases hJ
    obtain ⟨_, _, _, _, he⟩ := hhead _ hi
    cases he

/-- **A property holds at every node occurring in an expression** when it holds at the leaves outside the cores, at
every node of the cores, and at every composite and tensor product. -/
theorem LeavesOut.nodes (Pn : CExpr S → Prop) (hL : ∀ s, Lf s → Pn s) (hC : ∀ s, Core s → ∀ g, COccurs g s → Pn g)
    (hcomp : ∀ f g, Pn (.comp f g)) (hten : ∀ f g, Pn (.tensor f g)) (c : CExpr S)
    (h : LeavesOut island Lf Core c) : ∀ g, COccurs g c → Pn g := by
  induction c
  case comp f g' ihf ihg =>
      intro g hg
      rcases h with h | h
      · exact hC _ h.2 g hg
      · cases hg with
        | refl => exact hcomp f g'
        | compL hg => exact ihf h.1 g hg
        | compR hg => exact ihg h.2 g hg
  case tensor f g' ihf ihg =>
      intro g hg
      cases hg with
      | refl => exact hten f g'
      | tens_l hg => exact ihf h.1 g hg
      | tens_r hg => exact ihg h.2 g hg
  all_goals
    intro g hg
    cases hg
    exact hL _ h

end Generic

end SymPlGH.Paper.Section14Record
