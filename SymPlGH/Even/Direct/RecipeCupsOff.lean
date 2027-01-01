module

public import SymPlGH.Even.Direct.RecipePortsIn
public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Even.Direct.RecipeAnchorsShape

/-!
# The cups of the owners read words off the rails

Lemma 14.23 (every owner is an old-only disk), Theorem 14.1 (everything but the strands, their COPY maps, the chart and
the host is old), Lemma 14.37 (the enlarged recursion of an island core holds the rails; it has local maps, strips,
leaves and decoders, and no cup).

Every cup address of a recipe has a property (`Expr.CupsIn`) when the property holds at the word of every cup. An
enlarged root has no cup (`Expr.cupsIn_of_enlargedR`), so neither has an island core (`Expr.cupsIn_of_islandCoreR`).
A recipe reading good letters at its ports outside its island cores (`Expr.PortsIn`), whose islands are island cores
at the same closure labels, reads good letters at every cup (`Expr.cupsIn_of_portsIn`). A respelled recipe reads at
its cups the words of the cups of the recipe it respells (`Expr.CupsIn.of_wordsRel`). The cups of the owners of a
state close words off the rails (`CupsOffAt`) when the owners read old letters at their ports outside their cores,
have their islands at island cores and the old letters are off the rails (`cupsOffAt_of_portsIn`), and then also at
the respelled state (`CupsOffAt.respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace Expr

/-- **Every cup address of a recipe has the property `P`.** -/
def CupsIn (P : ℕ → Prop) : Recipe → Prop
  | .coupon _ _ _ => True
  | .identity _ => True
  | .cup w => P w
  | .cap _ => True
  | .comp f g => CupsIn P f ∧ CupsIn P g
  | .tensor f g => CupsIn P f ∧ CupsIn P g

/-- Cups in `P` are cups in any weaker predicate. -/
theorem CupsIn.mono {P Q : ℕ → Prop} (hPQ : ∀ w, P w → Q w) : ∀ {r : Recipe}, r.CupsIn P → r.CupsIn Q
  | .coupon _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup w, h => hPQ w h
  | .cap _, _ => trivial
  | .comp _ _, h => ⟨CupsIn.mono hPQ h.1, CupsIn.mono hPQ h.2⟩
  | .tensor _ _, h => ⟨CupsIn.mono hPQ h.1, CupsIn.mono hPQ h.2⟩

section Cores

variable {closeL localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop}

/-- **An enlarged root has no cup** (Lemma 14.37): its nodes are local coupons, strips, leaves and enlarged decoder
leaves, with identities, one cap and tensor products. -/
theorem cupsIn_of_enlargedR {P : ℕ → Prop} {e : Recipe} (h : EnlargedR localL stripL leafL decOK e) : e.CupsIn P := by
  induction h with
  | node _ _ ih => exact ⟨trivial, ih⟩
  | tensor _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | strip _ _ ih => exact ⟨trivial, trivial, ih, trivial⟩
  | leaf _ => trivial
  | decLeaf _ _ => simp [CupsIn]

/-- **An island core has no cup** (Lemma 14.37). -/
theorem cupsIn_of_islandCoreR {P : ℕ → Prop} {e : Recipe} (h : IslandCoreR closeL localL stripL leafL decOK e) :
    e.CupsIn P := by
  match e, h with
  | .comp (.coupon _ _ _) _, h => exact ⟨trivial, cupsIn_of_enlargedR h.2⟩

/-- **A recipe reading good letters at its ports outside its island cores reads good letters at its cups** when its
islands are island cores at the same closure labels (Lemmas 14.23 and 14.37). -/
theorem cupsIn_of_portsIn {ws : WordProgram} {good : Letter → Prop} :
    ∀ r : Recipe, r.PortsIn closeL ws good → r.IslandsR closeL (IslandCoreR closeL localL stripL leafL decOK) →
      r.CupsIn fun w => ∀ a ∈ ws.word w, good a
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, h, _ => h
  | .cap _, _, _ => trivial
  | .tensor f g, h, hI => ⟨cupsIn_of_portsIn f h.1 hI.1, cupsIn_of_portsIn g h.2 hI.2⟩
  | .comp f g, h, hI => by
      rcases h with hc | ⟨hf, hg⟩
      · cases f with
        | coupon l s t =>
            exact cupsIn_of_islandCoreR (hI.1 (by simpa [isIslandR, coreHead] using hc))
        | _ => simp [coreHead] at hc
      · exact ⟨cupsIn_of_portsIn f hf hI.2.1, cupsIn_of_portsIn g hg hI.2.2⟩

end Cores

/-- **A respelled recipe reads at its cups the words of the cups of the recipe it respells.** -/
theorem CupsIn.of_wordsRel {ws ws' : WordProgram} {Q : Word → Prop} :
    ∀ {r r' : Recipe}, WordsRel ws ws' r r' → r.CupsIn (fun w => Q (ws.word w)) → r'.CupsIn fun w => Q (ws'.word w)
  | .coupon _ _ _, r', hrel, _ => by
      obtain ⟨_, _, rfl, -, -⟩ := wordsRel_coupon hrel
      trivial
  | .identity _, r', hrel, _ => by
      obtain ⟨_, rfl, -⟩ := wordsRel_identity hrel
      trivial
  | .cup _, r', hrel, h => by
      obtain ⟨_, rfl, e⟩ := wordsRel_cup hrel
      show Q _
      rw [e]
      exact h
  | .cap _, r', hrel, _ => by
      obtain ⟨_, rfl, -⟩ := wordsRel_cap hrel
      trivial
  | .comp _ _, r', hrel, h => by
      obtain ⟨_, _, rfl, hf, hg⟩ := wordsRel_comp hrel
      exact ⟨CupsIn.of_wordsRel hf h.1, CupsIn.of_wordsRel hg h.2⟩
  | .tensor _ _, r', hrel, h => by
      obtain ⟨_, _, rfl, hf, hg⟩ := wordsRel_tensor hrel
      exact ⟨CupsIn.of_wordsRel hf h.1, CupsIn.of_wordsRel hg h.2⟩

end Expr

/-! ## The cups of the owners of a state -/

/-- **The cups of the owners of a state close words off the rails** (Lemmas 14.23 and 14.37). -/
def CupsOffAt (rail : Letter → Bool) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CupsIn fun w => ∀ a ∈ p.1.1.word w, rail a = false

/-- **The cups of the owners close words off the rails** when the owners read good letters at their ports outside
their island cores, have their islands at island cores of the same closure labels, and good letters are off the rails
(Lemmas 14.23 and 14.37). -/
theorem cupsOffAt_of_portsIn {rail : Letter → Bool} {p : MacroState} {closeL localL stripL leafL : ℕ → Bool}
    {decOK : ℕ → ℕ → ℕ → Prop} {good : Letter → Prop} (hgood : ∀ a, good a → rail a = false)
    (hports : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.PortsIn closeL p.1.1 good)
    (hislands : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      r.IslandsR closeL (IslandCoreR closeL localL stripL leafL decOK)) :
    CupsOffAt rail p :=
  fun v hv r hr => (Expr.cupsIn_of_portsIn r (hports v hv r hr) (hislands v hv r hr)).mono
    fun _ h a ha => hgood a (h a ha)

/-- **The cups of the respelled owners close words off the rails** when those of the owners do. -/
theorem CupsOffAt.respell {rail : Letter → Bool} {p : MacroState} (h : CupsOffAt rail p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : CupsOffAt rail (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, r, hr, hrel⟩ := exists_respelled hwf hv' hr'
  exact Expr.CupsIn.of_wordsRel (Q := fun W => ∀ a ∈ W, rail a = false) hrel (h v hv r hr)

end SymPlGH.Record.Direct
