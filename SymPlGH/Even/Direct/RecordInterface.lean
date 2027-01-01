module

public import SymPlGH.Even.Direct.OwnerForm
public import SymPlGH.Even.Direct.DrawingMap
public import SymPlGH.Even.Direct.RecordHistory
public import SymPlGH.Even.Direct.Strands
public import SymPlGH.Even.Direct.StartsLabels

/-!
# The record block of the direct replay, stated on the replay state

Lemmas 14.24, 14.34, 14.35, 14.32, 14.36 and 14.37. After the last move every physical
component has been completed (Section 42): the drawing of the final state holds old
material only (owners, vacua, junctions, cups), with its wiring record, strand starts and
island probes. The record of Lemma 14.34 is read from this state.

* `Macro.WellFormed`: the drawing is a closed planar network: distinct ribbon names, every
  port on a ribbon, every ribbon at exactly two ports, word addresses and recipes inside the
  word program (Section 14).
* `TerminalState`: over the replay table `T` (`ReplayTable`), a well-formed drawing of old
  letters and old nodes, each coupon node natural for both passages, a bounded local map or a
  vacuum standing alone, owners in the owner form (Lemma 14.20), island probes on old material and the two
  rails, with a well formed wiring record (`WiringWellFormed`, Lemmas 14.23 and 14.34) replaying the ribbon words.
* `RecordObligations`: the four record identities of Lemmas 14.34 and 14.36 (`recordSum`,
  `recordMember`, `recordOffArity`, `recordFrame`) at every terminal state, for a design
  whose program type is `MacroState`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open scoped NumberField BigOperators

/-- The ribbon names of a macro drawing. -/
abbrev Macro.ribbonNames (m : Macro) : List ℕ := m.2.1.map Prod.fst

/-- A closed planar network (Section 14): distinct ribbon names, every port on a ribbon, every
ribbon at exactly two ports, word addresses and recipes inside the word program. -/
structure Macro.WellFormed (m : Macro) : Prop where
  names : m.ribbonNames.Nodup
  ports : ∀ v ∈ m.2.2, ∀ port ∈ v.2, port.1 ∈ m.ribbonNames
  twice : ∀ e ∈ m.ribbonNames, (m.2.2.flatMap fun v => v.2.map Prod.fst).count e = 2
  addresses : ∀ r ∈ m.2.1, r.2 < m.1.length
  recipes : ∀ v ∈ m.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length

/-- **The two ends of every ribbon carry opposite flags** (Section 14): one end reads the
word, the other its dual; the cups and caps of the planar drawing pair a word with its dual. -/
def Macro.OppositeEnds (m : Macro) : Prop :=
  ∀ e ∈ m.ribbonNames, (e,false) ∈ m.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.2.2.flatMap Prod.snd

/-- **The final state of the replay** (Lemmas 14.23 and 14.34, over the replay table `T`): a well-formed plane drawing
with its nesting record (Lemma 14.23) whose ribbons carry old letters only; whose nodes are old coupons of the table
or owners reading old coupons and old words, each coupon natural for both passages, a bounded local map of the record
or a vacuum standing alone (Section 14), every owner in the owner form of Lemma 14.20; whose island probes are recipes
on old material and the two physical rails; with its well-formed wiring record, whose replay from the words of the
strand starts reproduces the ribbon words. The entries of the table coupons are those of
the actual maps by the fields of `T`. -/
structure TerminalState {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : MacroState) : Prop where
  wellFormed : m.1.WellFormed
  plane : m.1.IsPlaneDrawing m.nesting
  oldLetters : ∀ e ∈ m.1.ribbonNames, ∀ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters
  oldNodes : ∀ v ∈ m.1.2.2, T.RecordNode m.1 v
  natural : ∀ v ∈ m.1.2.2, (∃ l, v.1 = .inl l) → T.NaturalNode m.1 v ∨ T.LocalNode v ∨ T.VacuumNode v
  normalForm : ∀ v ∈ m.1.2.2, ∀ recipe, v.1 = .inr recipe → T.OwnerForm m.1.1 recipe
  probes : ∀ p ∈ m.probes, T.IslandRecipe m.1.1 p
  wiring : WiringWellFormed m.wiring
  opposite : m.1.OppositeEnds
  /-- The replay of the wiring record from the words of the strand starts reproduces every ribbon
  word (for Lemma 14.34). -/
  history : m.StartsHistory

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  [NumberField (Fld D d)]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
  (embedding : ScalarLedger G k →* S.unit (Fld D d))
  {K' : Type} [Field K'] [StarRing K'] (ι : Fld D d →+* K')

/-- **The record block on the replay state** (Lemmas 14.34, 14.35 and 14.36): for every terminal state `p`, the entry
writer of the design reads a record
whose sum over all labels is `Z_prog p` (read in `K'` through `ι`) (Lemmas 14.34 and 14.36),
whose full table lies in the family of the root pair (Lemmas 14.34 and 14.35), which
is zero off its printed arity, and whose frame witnesses its support (Lemmas 12.7 and 14.36). -/
structure RecordObligations (T : ReplayTable K')
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (family : RouteSRecordFamily (Base D d)) : Prop where
  recordSum : ∀ p : MacroState, TerminalState T p →
    stateDenote T.alphabet p = ι (∑ a : Fin (recordArity design p) → Fin d, recordValue S embedding design p (List.ofFn a))
  recordMember : ∀ p : MacroState, TerminalState T p →
    (fun a : Fin (recordArity design p) → Fin d => recordValue S embedding design p (List.ofFn a)) ∈
      family.closed.functions (recordArity design p)
  recordOffArity : ∀ p : MacroState, TerminalState T p →
    ∀ a : List (Fin d), a.length ≠ recordArity design p → recordValue S embedding design p a = 0
  recordFrame : ∀ p : MacroState, TerminalState T p →
    RecordFrameFor (fun a : Fin (recordArity design p) → Fin d => recordValue S embedding design p (List.ofFn a) ≠ 0)
      (design.frame.run p)

end SymPlGH.Record.Direct
