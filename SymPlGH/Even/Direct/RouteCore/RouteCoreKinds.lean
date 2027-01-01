module

public import Mathlib.Data.List.GetD
public import Batteries.Tactic.Alias
public import Mathlib.Basic.Logic.Basic

/-!
# The kinds of the island core coupons and the sources of the segments of the tables

Section 14 (the strands are the maximal paths of one letter through the
continuations, the gates, host passages, travelling arguments of transports, genuine cups and caps and junctions; a
strand ends at a leg of a bounded coupon that is not a continuation or at a current argument of a transport; no event
copies a strand), Lemmas 14.34 and 14.37 (the coupons of the
enlarged island recipe).

The coupons of the island cores over the datum of the route have five kinds, each on one side of the strand
(`CoreKind`): the closure of a chart, the unit and the split of the enlarged COPY, the enlarged strip and the
enlarged leaf.

At a table with `n` input and `m` output segments, the output segment `j` either continues a segment or starts its
strand.
`tableSrcAt` gives the segment continued by every output segment, in the list of the segments of the input followed by
those of the output: an index below `n` is an input segment, an index `n + j'` is the output segment `j'` joined to `j`
by a bend inside the table.

* a transport `X M → N′ X`: the current `N′` (the first output segment) starts its strand (a current argument of the
  transport), and the output segment `j + 1` continues the input segment `j` of `X` (its travelling argument);
* the unit `Aᵛ A → Aᵛ Aᵛ A` of the enlarged COPY: the rails continue, the leg (a leg of COPY) starts;
* the split `Aᵛ Aᵛ A → Aᵛ Aᵛ A Aᵛ Aᵛ A` of an enlarged leg: the left rail continues on the first leg and the right rail
  on the second, the right rail of the first leg and the left rail of the second are the two ends of the coevaluation,
  and the two legs (legs of COPY) start;
* the enlarged strip `Aᵛ Aᵛ A → Y Aᵛ Aᵛ A Yᵛ`, one segment for every letter of the far word `Y`: the segments of the
  leg continue, and every letter of `Y` and its dual letter are the two ends of the cup of the travelling word in the
  strip;
* the enlarged leaf `Aᵛ Z A → Z`: the segments of `Z` continue;
* every other table (the closures of the charts, COPY and the charts) starts the strands of all its output segments.

Over the segments of the words at their addresses, `tableSrcOf` reads the numbers of segments at the source and the
target addresses. `routeFreshFlags` lists, for a label and the numbers of input and output segments, the output segments
that start their strands (`routeFreshFlags_getD`); `routeInFlags` lists the input segments read at their ends: the
last, the old current, at a transport (Section 14).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- **The kinds of the coupons of the island cores** (Lemma 14.37), each on the side `s` of the strand: the closure
of the chart `ch`, the unit and the split of the enlarged COPY, the enlarged strip and the enlarged leaf. -/
inductive CoreKind
  | cl (s : Bool) (ch : ℕ)
  | cu (s : Bool)
  | dp (s : Bool)
  | sl (s : Bool)
  | dl (s : Bool)
  deriving DecidableEq

/-- The sources of the output segments of the unit `Aᵛ A → Aᵛ Aᵛ A` of the enlarged COPY: the rails continue, the leg
starts. -/
def cuSrc : ℕ → Option ℕ
  | 0 => some 0
  | 2 => some 1
  | _ => none

/-- The sources of the output segments of the split `Aᵛ Aᵛ A → Aᵛ Aᵛ A Aᵛ Aᵛ A` of an enlarged leg with `n` input
segments: the left rail continues on the first leg and the right rail on the second, the right rail of the first leg
and the left rail of the second are joined by the coevaluation, the two legs start. -/
def dpSrc (n : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | 2 => some (n + 3)
  | 3 => some (n + 2)
  | 5 => some 2
  | _ => none

/-- **The sources of the letters of an enlarged strip** `Aᵛ Aᵛ A → Y Aᵛ Aᵛ A Yᵛ` (Lemma 14.37) with `n` input and
`m` output segments, one for every letter: the far word `Y` has `(m - n) / 2` letters; its letters and those of its
dual are joined by the cup of the travelling word, and the letters of the leg continue. -/
def slLetterSrc (n m j : ℕ) : Option ℕ :=
  if j < (m - n) / 2 then some (n + (m - 1 - j))
  else if j < (m - n) / 2 + n then some (j - (m - n) / 2)
  else if j < m then some (n + (m - 1 - j))
  else none

/-- **The sources of the output segments of a table with `n` input and `m` output segments** (Lemma 14.34): at the
table `l`, the segment continued by the output segment `j` in the list of the input segments followed by the output
segments, `none` when the output segment starts its strand. The label `transportLabel` is that of
the transports and `coreOf` gives the kinds of the island core coupons. -/
def tableSrcAt (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (l n m j : ℕ) : Option ℕ :=
  if l = transportLabel then (if j = 0 then none else some (j - 1)) else
    match coreOf l with
    | some (.cu _) => cuSrc j
    | some (.dp _) => dpSrc n j
    | some (.sl _) => slLetterSrc n m j
    | some (.dl _) => some (j + 1)
    | _ => none

/-- **The sources of the output segments of the tables** over the segments `segs` of the words at their addresses: at
the table `l` between the words at the addresses `s` and `t`, `tableSrcAt` with the numbers of segments at `s` and at
`t`. -/
def tableSrcOf (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
    (l s t j : ℕ) : Option ℕ :=
  tableSrcAt transportLabel coreOf l (segs s).length (segs t).length j

/-- **The output segments of a table on reader-line letters** (Lemmas 14.36 and 14.37: the physical rails are not
reader-line letters): the current `N′` of a transport and the current `N` of a chart, each its first
output segment. Every other
output segment of these tables and of COPY and the island core coupons lies on the physical rails. -/
def lineOut (transportLabel : ℕ) (chartL : ℕ → Bool) (l j : ℕ) : Bool :=
  (decide (l = transportLabel) || chartL l) && decide (j = 0)

/-- **The output segments of a table read at their starts**: for the label `l` with `ns` input segments and `nt` output
segments, the output segment `j` is flagged exactly when it has no source and lies on a reader-line letter. The labels
of the charts are those with `chartL`. -/
def routeFreshFlags (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool) (l ns nt : ℕ) :
    List Bool :=
  (List.range nt).map fun j => (tableSrcAt transportLabel coreOf l ns nt j).isNone && lineOut transportLabel chartL l j

/-- **The inputs of a table read at their ends** (Section 14): a transport, with `ns` input pieces or segments,
reads its old current, the last of them; no other table reads an input. -/
def routeInFlags (transportLabel : ℕ) (l ns _nt : ℕ) : List Bool :=
  if l = transportLabel then (List.range ns).map fun j => decide (j + 1 = ns) else []

/-- **The route reads only the old current of a transport**: a flagged input is the last input of a transport. -/
theorem routeInFlags_spec {transportLabel l ns nt j : ℕ}
    (h : (routeInFlags transportLabel l ns nt).getD j false = true) : l = transportLabel ∧ j + 1 = ns := by
  unfold routeInFlags at h
  by_cases hl : l = transportLabel
  · simp only [hl, ↓reduceIte, List.getD_eq_getElem?_getD] at h
    refine ⟨hl, ?_⟩
    by_cases hj : j < ns
    · rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, decide_eq_true_eq] at h
      exact h
    · rw [List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)] at h
      exact absurd h (by simp)
  · simp only [hl, ↓reduceIte] at h
    exact absurd h (by simp)

section Src

variable (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

@[simp] theorem length_routeFreshFlags (l ns nt : ℕ) :
    (routeFreshFlags transportLabel coreOf chartL l ns nt).length = nt := by
  simp [routeFreshFlags]

/-- **The current of a transport starts its strand.** -/
@[simp] theorem tableSrcOf_transport_zero (s t : ℕ) :
    tableSrcOf transportLabel coreOf segs transportLabel s t 0 = none := by
  simp [tableSrcOf, tableSrcAt]

/-- **The output segment `j + 1` of a transport continues the input segment `j`.** -/
@[simp] theorem tableSrcOf_transport_succ (s t j : ℕ) :
    tableSrcOf transportLabel coreOf segs transportLabel s t (j + 1) = some j := by
  simp [tableSrcOf, tableSrcAt]

variable {transportLabel coreOf} {l : ℕ} (hl : l ≠ transportLabel)
include hl

end Src

end SymPlGH.Record.Direct
