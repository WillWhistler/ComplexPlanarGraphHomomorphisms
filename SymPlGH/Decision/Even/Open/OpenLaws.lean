module

public import SymPlGH.Decision.Even.Open.StateInv
public import SymPlGH.Decision.Even.Open.LPRegion
public import SymPlGH.Decision.Even.Open.OldNF

/-!
# What the open moves read of the plane maps and the trees

Theorem 42.1: the row of a closed tree is allowed by Lemma 14.22, and at a disk the collection rule applies.
Besides the laws of the kit (`KitLaws`), the moves read two facts:

* `ClosedPlane`: the state of a closed tree of one shore (a root tree and a graft at a common root colour, summed,
  without leaves), read against its contour on the dual of its word, is a plane map — the retirement of an unmarked tree;
* `VacOpposite`: the vacuum of a current of one bank is natural for the passage of the other strand
  (Theorem 42.1, test 4),
  the exit of a vacuum through a gate of the other shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Closed trees are plane** (Theorem 42.1; its row is allowed by Lemma 14.22): for every shore `s`, a root tree `T`
and a graft
`g` of that shore at a common root colour, summed, well formed, with listed decoders, without leaves and with distinct
legs, have their state, read against their contour (the indices of the legs `T.legs ++ g.legs` reversed) on the dual
of
their word, in the plane maps. -/
def ClosedPlane (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) : Prop :=
  ∀ (s : Bool) (T g : CTree), T.WF (Kt.strand s) letters → g.WF (Kt.strand s) letters →
    T.DecsIn (decs s) → g.DecsIn (decs s) → T.leaves = [] → g.leaves = [] → (T.legs ++ g.legs).Nodup →
      PM.mem (WordNode.dualWord (T.word (Kt.strand s) ++ g.word (Kt.strand s)))
        (fun l => closedState (Kt.strand s) T g (T.legs ++ g.legs) l.reverse)

/-- **Vacua pass the opposite strand** (Theorem 42.1, test 4): the vacuum of a current `M` of the bank of the shore `s`
is a natural state of the passage of the other shore. -/
def VacOpposite (Kt : OpenKit) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ) : Prop :=
  ∀ (s : Bool) (M : Letter), bank s M →
    IsNaturalState Kt.dim Kt.q (Kt.pass (!s)) [M] (fun l => vac M (l.headD 0))

end SymPlGH.Decision.Even.Open
