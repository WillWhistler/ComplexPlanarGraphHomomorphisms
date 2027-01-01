module

public import SymPlGH.Even.Direct.MacroSemantics

/-!
# The replay state: macro drawing, wiring record, strand starts and island probes

Lemmas 14.22, 14.23 and 14.37: the state
written by every writer of the direct replay is

* the macro drawing `Macro` (word program, ribbons, nodes with owner recipes, Lemma 14.23);
* the **wiring record** of Lemma 14.23: one event per cut, join, turn (cup or cap of a word) or
  subdivision of ribbons, and one per continuation through a passage, a host passage, a
  transport or a junction, each with the intervals of ribbons it touches;
* the **strand starts** of Lemma 14.23: for every strand, the ribbon and letter position of
  its first occurrence;
* the **island probes** of Lemmas 14.22 and 14.37, kept as owner recipes;
* the **nesting record** of Lemma 14.23: for every connected component of the drawing, the
  component and the face in which it lies (`NestingEntry`, read in `DrawingMap.lean`).

Only the drawing enters the value `Z_prog` (`stateDenote`); the other three parts are read
by the record (Lemma 14.24). Every writer appends to the wiring record and never rewrites it
(Lemma 14.23: the wiring record has one entry per event and per constructor).

`netValue_replace` and `macroDenote_replace` are the substitution lemma of Lemma 14.34 in
the form every writer uses: a region of the drawing is replaced by another with the same
boundary ribbons, over an extended word program, possibly with new internal ribbons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- An interval of a ribbon: its name, the position of its first letter in the ribbon word,
and its number of letters (Section 14). -/
abbrev WiringInterval := ℕ × ℕ × ℕ

/-- One event of the wiring record (Section 14): a kind and the intervals of ribbons it
touches, in order. -/
abbrev WiringEvent := ℕ × List WiringInterval

namespace WiringEvent

/-- The event kinds of Lemma 14.23. -/
def cut : ℕ := 0
/-- The event kind of a join. -/
def join : ℕ := 1
/-- The event kind of a turn. -/
def turn : ℕ := 2
/-- The event kind of a subdivision. -/
def subdivide : ℕ := 3
/-- A continuation of whole strands through a passage, a host passage, the travelling
argument of a transport or a junction (Lemma 14.23). -/
def continuation : ℕ := 4

end WiringEvent

/-- The start of a strand (Section 14): a ribbon name and a letter position in its word. -/
abbrev StrandStart := ℕ × ℕ

/-- One entry of the nesting record (Lemma 14.23): a component of the drawing (its least dart)
and, unless it is an outer component, the enclosing component (its least dart) and a dart of
the face of the enclosing component in which it lies. -/
abbrev NestingEntry := ℕ × Option (ℕ × ℕ)

/-- The replay state of the direct route (Lemmas 14.22 and 14.23): the macro drawing,
the wiring record, the strand starts, the island probes and the nesting record. -/
abbrev MacroState := Macro × (List WiringEvent × (List StrandStart × (List Expr × List NestingEntry)))

namespace MacroState

variable (m : MacroState)

/-- The drawing of a replay state. -/
abbrev drawing : Macro := m.1
/-- The wiring record of a replay state. -/
abbrev wiring : List WiringEvent := m.2.1
/-- The strand starts of a replay state. -/
abbrev strands : List StrandStart := m.2.2.1
/-- The island probes of a replay state. -/
abbrev probes : List Expr := m.2.2.2.1
/-- The nesting record of a replay state. -/
abbrev nesting : List NestingEntry := m.2.2.2.2

/-- Append events to the wiring record. -/
def record (events : List WiringEvent) : MacroState := (m.1,(m.2.1 ++ events,m.2.2))

/-- Replace the drawing, keeping the record, the strands and the probes. -/
def withDrawing (d : Macro) : MacroState := (d,m.2)

end MacroState

/-- The bit encoding of a wiring event. -/
abbrev wiringEventBits : BitEncoding WiringEvent :=
  prodBitEncoding natBitEncoding
    (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))

/-- The bit encoding of the replay state. -/
abbrev macroStateBits : BitEncoding MacroState :=
  prodBitEncoding macroBits
    (prodBitEncoding (listBitEncoding wiringEventBits)
      (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
        (prodBitEncoding (listBitEncoding exprBits)
          (listBitEncoding (prodBitEncoding natBitEncoding
            (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))))))

/-- `Z_prog` of a replay state (Section 14): the contraction of its drawing. -/
def stateDenote {K : Type} [CommRing K] (A : Alphabet K) (m : MacroState) : K := macroDenote A m.1

/-- Recording events does not change the denotation of a state. -/
@[simp] theorem stateDenote_record {K : Type} [CommRing K] (A : Alphabet K) (m : MacroState)
    (events : List WiringEvent) : stateDenote A (m.record events) = stateDenote A m := rfl

/-- The denotation of a state with a new drawing is the denotation of the drawing. -/
@[simp] theorem stateDenote_withDrawing {K : Type} [CommRing K] (A : Alphabet K) (m : MacroState) (d : Macro) :
    stateDenote A (m.withDrawing d) = macroDenote A d := rfl

/-! ## The conventions of the wiring record (Section 14)

An event `(kind, intervals)` lists its input intervals, then its output intervals; an
interval `(ribbon, first, length)` counts letters of the expanded word of that ribbon at the
time of the event (that clause refers to the history of the word program and is kept by
the writers; it is not part of `WiringWellFormed`).

* cut `[in, out₁, out₂]`: `out₁ out₂` is `in` cut at one cursor;
* join `[in₁, in₂, out]`: `out` is `in₁ in₂` in path order;
* turn `[in, out]`: `out` runs through the letters of `in` reversed, with duals (a cup or a
  cap joining `X` to `X^v`);
* subdivide `[in, out₁, …, out_r]`: consecutive pieces of `in`, in order, `r ≥ 1`;
* continuation `[in, out]`: the same letters in the same order (a gate, a host passage, the
  travelling argument of a transport, a junction). The entrance lists every ribbon `r` of
  the seed once as the continuation `[r, r]`.

The output ribbons of a cut, a join or a subdivision are fresh: no earlier event names them. A
ribbon read as an input is never written again, except by a continuation onto itself.
A strand start names a ribbon of the record or of the drawing. The island probes are listed
in the order of the island completions, the `i`-th probe being the island coefficient `J_M`
of Lemma 14.37 of the `i`-th completed tree. -/

namespace WiringEvent

/-- The number of input intervals of an event of a given kind. -/
def inputCount (kind : ℕ) : ℕ := if kind = join then 2 else 1

/-- The output intervals of an event. -/
def outputs (ev : WiringEvent) : List WiringInterval := ev.2.drop (inputCount ev.1)

/-- The shape of one event: the number of intervals fixed by its kind and the letter counts
of inputs and outputs in agreement. -/
def Shaped (ev : WiringEvent) : Prop :=
  (ev.1 = cut ∧ ∃ a b c : WiringInterval, ev.2 = [a,b,c] ∧ b.2.2 + c.2.2 = a.2.2) ∨
  (ev.1 = join ∧ ∃ a b c : WiringInterval, ev.2 = [a,b,c] ∧ a.2.2 + b.2.2 = c.2.2) ∨
  (ev.1 = turn ∧ ∃ a b : WiringInterval, ev.2 = [a,b] ∧ a.2.2 = b.2.2) ∨
  (ev.1 = subdivide ∧ ∃ (a : WiringInterval) (outs : List WiringInterval), ev.2 = a :: outs ∧ outs ≠ [] ∧
    (outs.map fun o => o.2.2).sum = a.2.2) ∨
  (ev.1 = continuation ∧ ∃ a b : WiringInterval, ev.2 = [a,b] ∧ a.2.2 = b.2.2)

/-- The outputs of this event are fresh ribbons (cut, join, subdivision). -/
def CreatesRibbons (ev : WiringEvent) : Prop := ev.1 = cut ∨ ev.1 = join ∨ ev.1 = subdivide

/-- The input intervals of an event. -/
def inputs (ev : WiringEvent) : List WiringInterval := ev.2.take (inputCount ev.1)

/-- The event is the continuation of an interval onto itself (the entrance lists every ribbon so). -/
def IsIdentity (ev : WiringEvent) : Prop := ∃ iv : WiringInterval, ev = (continuation,[iv,iv])

end WiringEvent

/-- **The wiring record is well formed** (for Lemma 14.34): every event has the shape of its kind; the
outputs of cuts, joins and subdivisions are ribbons no earlier event names; and a ribbon, once
an event has read it as an input, is written again as an output only by a continuation of an
interval onto itself (so the letter positions of the record carry one content each). -/
def WiringWellFormed (record : List WiringEvent) : Prop :=
  (∀ ev ∈ record, ev.Shaped) ∧
    (∀ (i j : ℕ) (hi : i < record.length) (_ : j < i), record[i].CreatesRibbons →
      ∀ out ∈ record[i].outputs, ∀ iv ∈ (record[j]'(by omega)).2, iv.1 ≠ out.1) ∧
    ∀ (i j : ℕ) (hi : i < record.length) (_ : j ≤ i), ∀ out ∈ record[i].outputs,
      ∀ iv ∈ (record[j]'(by omega)).inputs, iv.1 = out.1 → record[i].IsIdentity

/-- The empty wiring record is well formed. -/
theorem wiringWellFormed_nil : WiringWellFormed [] :=
  ⟨fun _ h => absurd h List.not_mem_nil,fun _ _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-! ## Substitution of a region with two word contexts -/

section Replace

variable {K : Type} [CommRing K] (dim : ℕ → ℕ)

/-- The sum over the listed ribbons reads the word only on these ribbons. -/
theorem sumCol_congr_word (word word' : ℕ → Word) (es : List ℕ) (same : ∀ e ∈ es, word' e = word e)
    (f : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) : sumCol dim word' es f c = sumCol dim word es f c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
      simp only [sumCol]
      rw [same e List.mem_cons_self]
      congr 1
      funext l
      exact ih (fun e' h => same e' (List.mem_cons_of_mem e h)) _

variable (A : Alphabet K)

/-- The tensor of a node reads the word only at its ports, and a recipe whose addresses lie
in the old word program has the same value over an extension. -/
theorem vertexTensor_congr (ws more : WordProgram) (word word' : ℕ → Word) (c : ℕ → List ℕ)
    (v : MacroVertex) (same : ∀ port ∈ v.2, word' port.1 = word port.1)
    (inside : ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    vertexTensor A (ws ++ more) word' c v = vertexTensor A ws word c v := by
  obtain ⟨kind,ports⟩ := v
  have words : ports.flatMap (portWord word') = ports.flatMap (portWord word) :=
    List.flatMap_congr fun port member => by simp only [portWord,same port member]
  cases kind with
  | inl label =>
      unfold vertexTensor
      simp only
      rw [words]
  | inr recipe =>
      unfold vertexTensor
      simp only
      rw [Expr.eval_append A ws more recipe (inside recipe rfl)]

/-- **Substitution of a region, two contexts** (Section 14). The old drawing
`rest ++ region` over the ribbons `B ++ I` and the new drawing `rest ++ region'` over
`B ++ I'` may read different words on their internal ribbons and different word programs;
the untouched nodes read the same tensors in both, and none of them touches an internal
ribbon. If the region contracts over `I` to `λ` times the new region over `I'` at every
boundary assignment, the values differ by `λ`. -/
theorem netValue_replace (ws ws' : WordProgram) (word word' : ℕ → Word)
    (names names' B I I' : List ℕ) (rest region region' : List MacroVertex) (lam : K)
    (oldNames : names.Perm (B ++ I)) (newNames : names'.Perm (B ++ I'))
    (oldDistinct : (B ++ I).Nodup) (newDistinct : (B ++ I').Nodup)
    (sameB : ∀ e ∈ B, word' e = word e)
    (restAway : ∀ v ∈ rest, ∀ e, e ∈ I ∨ e ∈ I' → e ∉ v.2.map Prod.fst)
    (restSame : ∀ v ∈ rest, ∀ c, vertexTensor A ws' word' c v = vertexTensor A ws word c v)
    (local_ : ∀ c : ℕ → List ℕ, (∀ e ∈ B, Valid A.dim (word e) (c e)) →
      sumCol A.dim word I (fun c' => (region.map (vertexTensor A ws word c')).prod) c =
        lam * sumCol A.dim word' I' (fun c' => (region'.map (vertexTensor A ws' word' c')).prod) c) :
    netValue A ws word names (rest ++ region) = lam * netValue A ws' word' names' (rest ++ region') := by
  unfold netValue
  rw [sumCol_perm A.dim word oldNames (oldNames.nodup_iff.mpr oldDistinct),
    sumCol_perm A.dim word' newNames (newNames.nodup_iff.mpr newDistinct),sumCol_append,sumCol_append,
    sumCol_congr_word A.dim word word' B sameB]
  have distinctB := (List.nodup_append.mp oldDistinct).1
  rw [← sumCol_mul_left A.dim word B (fun _ => lam) _ (fun _ _ _ _ => rfl)]
  refine sumCol_congr A.dim word B distinctB _ _ _ fun c validB _ => ?_
  simp only [List.map_append,List.prod_append]
  have restOld : ∀ c e l, e ∈ I → (rest.map (vertexTensor A ws word (Function.update c e l))).prod =
      (rest.map (vertexTensor A ws word c)).prod :=
    fun c e l member => prod_update A ws word rest c e l fun v hv => restAway v hv e (Or.inl member)
  have restNew : ∀ c e l, e ∈ I' → (rest.map (vertexTensor A ws' word' (Function.update c e l))).prod =
      (rest.map (vertexTensor A ws' word' c)).prod :=
    fun c e l member => prod_update A ws' word' rest c e l fun v hv => restAway v hv e (Or.inr member)
  rw [sumCol_mul_left A.dim word I _ _ restOld,sumCol_mul_left A.dim word' I' _ _ restNew,local_ c validB]
  have restEq : (rest.map (vertexTensor A ws' word' c)).prod = (rest.map (vertexTensor A ws word c)).prod := by
    congr 1
    exact List.map_congr_left fun v hv => restSame v hv c
  rw [restEq]
  ring

/-- The ribbon names of a macro drawing. -/
abbrev Macro.names (m : Macro) : List ℕ := m.2.1.map Prod.fst

/-- **Substitution on replay drawings.** The new drawing extends the word program, keeps the
untouched nodes `rest` (whose ports are boundary ribbons and whose recipes lie in the old
word program), keeps the words of the boundary ribbons, and replaces `region` by
`region'`; the region identity at every boundary assignment gives the value. -/
theorem macroDenote_replace (m m' : Macro) (more : WordProgram) (B I I' : List ℕ)
    (rest region region' : List MacroVertex) (lam : K)
    (extend : m'.1 = m.1 ++ more) (oldNodes : m.2.2 = rest ++ region) (newNodes : m'.2.2 = rest ++ region')
    (oldNames : m.names.Perm (B ++ I)) (newNames : m'.names.Perm (B ++ I'))
    (oldDistinct : (B ++ I).Nodup) (newDistinct : (B ++ I').Nodup)
    (sameB : ∀ e ∈ B, macroWord m' e = macroWord m e)
    (restPorts : ∀ v ∈ rest, ∀ port ∈ v.2, port.1 ∈ B)
    (restInside : ∀ v ∈ rest, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length)
    (local_ : ∀ c : ℕ → List ℕ, (∀ e ∈ B, Valid A.dim (macroWord m e) (c e)) →
      sumCol A.dim (macroWord m) I (fun c' => (region.map (vertexTensor A m.1 (macroWord m) c')).prod) c =
        lam * sumCol A.dim (macroWord m') I' (fun c' => (region'.map (vertexTensor A m'.1 (macroWord m') c')).prod) c) :
    macroDenote A m = lam * macroDenote A m' := by
  unfold macroDenote
  rw [oldNodes,newNodes]
  refine netValue_replace A m.1 m'.1 (macroWord m) (macroWord m') m.names m'.names B I I' rest region region' lam
    oldNames newNames oldDistinct newDistinct sameB ?_ ?_ local_
  · intro v hv e inside onPort
    obtain ⟨port,member,rfl⟩ := List.mem_map.mp onPort
    have inB := restPorts v hv port member
    rcases inside with inI | inI'
    · exact List.disjoint_of_nodup_append oldDistinct inB inI
    · exact List.disjoint_of_nodup_append newDistinct inB inI'
  · intro v hv c
    rw [extend]
    exact vertexTensor_congr A m.1 more (macroWord m) (macroWord m') c v
      (fun port member => sameB port.1 (restPorts v hv port member)) (restInside v hv)

end Replace

end SymPlGH.Record.Direct
