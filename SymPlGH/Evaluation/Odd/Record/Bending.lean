module

public import SymPlGH.Evaluation.Odd.Record.Entry

/-!
# Bending the grown coupons of a record expression

Lemma 15.23 (inside `Delta` the diagram is a tree of bounded-arity nodes, a
branch having only reference ports and a coupon one reference port and its arms, and the strands outside
it are arcs with both ends on its boundary, pairwise disjoint, a noncrossing matching of the
perimeter; the arcs are closed by the ordered genuine caps; the tree is made of completed leaves,
branches, passages, their adjoints, rotations and support restrictions).

A tree state of `IsTreeState` composes coupons onto letters (`IsTreeState.grow`): the strand from
the output of one coupon to the input of the next is internal. In Lemma 15.23 that strand is a
perimeter arc closed by a cap. Bending turns every grown coupon `k : [a] → V` into its rotation
`k̂ : [] → [a^v] ++ V` (the cup `[] → [a^v, a]` followed by `k`), inserted as a state in the gap
just after the letter `a`; the letter `a` and the new letter `a^v` after it are adjacent, carry
readers, and are closed by the cap `[a, a^v] → []` before the caps of the original system. The
snake identity `(cap_a ⊗ id_a)(id_a ⊗ cup_a) = id_a` and the interchange law give the same value.
The letters of `V` follow the pair, so a position of the unbent word moves by two for every
grown coupon at or before it.

Placement. The rotation is inserted in a gap of the current word, not at its end, so
juxtaposition does not suffice: the tree states after bending use the insertion of a state at a
gap (`IsFlatTreeState.insert`, the reference loop of the state through the letters before the
gap). The added caps join adjacent letters and are closed first, so the cap order stays
noncrossing: every added pair is adjacent in the final word, since later insertions go directly
after letters of the unbent word, and the letter `a` of a pair has been consumed.

* `BendSignature S S' dual`: a signature `S'` containing the coupons of `S` (`emb`), the rotation
  of each coupon with one input (`bent`), and the cups and caps of the letters.
* `TreeSyn S w`: the tree states of `IsTreeState` as data (`TreeSyn.toExpr`).
* `gapWord`, `pairsWord`: a word of the unbent letters with adjacent pairs `[a, a^v]` in its gaps.
* `BentTree`, `TreeSyn.bend`: the bent tree state and its gaps; `pairCaps`: the caps of the pairs
  followed by a cap system of the unbent word.
* The bent tree states are `IsFlatTreeState` (Entry.lean): states, states inserted at gaps, readers
  and juxtaposition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Bend

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ}

/-- **A signature with the rotations of the coupons of `S`**, with the cups `[] → [a^v, a]` and
the caps `[a, a^v] → []` of the letters. -/
structure BendSignature (S S' : CouponSignature n) (dual : Fin n → Fin n) where
  emb : Fin S.coupons → Fin S'.coupons
  emb_input : ∀ k, S'.input (emb k) = S.input k
  emb_output : ∀ k, S'.output (emb k) = S.output k
  bent : (k : Fin S.coupons) → (a : Fin n) → S.input k = [a] → Fin S'.coupons
  bent_input : ∀ k a h, S'.input (bent k a h) = []
  bent_output : ∀ k a h, S'.output (bent k a h) = [dual a] ++ S.output k
  cupOf : Fin n → Fin S'.coupons
  cupOf_input : ∀ a, S'.input (cupOf a) = []
  cupOf_output : ∀ a, S'.output (cupOf a) = [dual a, a]
  capOf : Fin n → Fin S'.coupons
  capOf_input : ∀ a, S'.input (capOf a) = [a, dual a]
  capOf_output : ∀ a, S'.output (capOf a) = []

variable {S S' : CouponSignature n} {dual : Fin n → Fin n}

/-- An expression with both words rewritten along equalities. -/
def castExpr {S : CouponSignature n} {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : Expr S u v) : Expr S u' v' :=
  hu ▸ hv ▸ e

/-- The coupons of `S` as coupons of `S'`. -/
def embedExpr (B : BendSignature S S' dual) : ∀ {u v : List (Fin n)}, Expr S u v → Expr S' u v
  | _, _, .coupon k => castExpr (B.emb_input k) (B.emb_output k) (.coupon (B.emb k))
  | _, _, .id w => .id w
  | _, _, .read a => .read a
  | _, _, .comp f g => .comp (embedExpr B f) (embedExpr B g)
  | _, _, .tensor f g => .tensor (embedExpr B f) (embedExpr B g)

/-! ## Tree states as data -/

/-- **Tree states as data**: the four constructors of `IsTreeState`. -/
inductive TreeSyn (S : CouponSignature n) : List (Fin n) → Type
  | state (k : Fin S.coupons) (h : S.input k = []) : TreeSyn S (S.output k)
  | grow {l r : List (Fin n)} {a : Fin n} (s : TreeSyn S (l ++ [a] ++ r)) (k : Fin S.coupons)
      (h : S.input k = [a]) : TreeSyn S (l ++ S.output k ++ r)
  | read {l r : List (Fin n)} {a : Fin n} (s : TreeSyn S (l ++ [a] ++ r)) :
      TreeSyn S (l ++ [a] ++ r)
  | juxtapose {w w' : List (Fin n)} (s : TreeSyn S w) (s' : TreeSyn S w') : TreeSyn S (w ++ w')

/-- The expression of a tree state, constructor by constructor as in `IsTreeState`. -/
def TreeSyn.toExpr : ∀ {w : List (Fin n)}, TreeSyn S w → Expr S [] w
  | _, .state k h => h ▸ Expr.coupon k
  | _, .grow (l := l) (r := r) (a := a) s k h =>
      Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l)
        (h ▸ Expr.coupon k : Expr S [a] (S.output k))) (Expr.id r))
  | _, .read (l := l) (r := r) (a := a) s =>
      Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))
  | _, .juxtapose s s' => Expr.tensor s.toExpr s'.toExpr

/-! ## Words with pairs in their gaps -/

variable (dual) in
/-- The adjacent pairs `[a, a^v]` of a list of letters. -/
def pairsWord (ps : List (Fin n)) : List (Fin n) := ps.flatMap fun a => [a, dual a]

variable (dual) in
/-- A word of letters `x`, each preceded by the pairs of its gap, and a final gap. -/
def gapWord (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)) : List (Fin n) :=
  G.flatMap (fun e => pairsWord dual e.1 ++ [e.2]) ++ pairsWord dual fin

/-- Put the pairs `ps` in front of the first gap. -/
def prefixGap (ps : List (Fin n)) : List (List (Fin n) × Fin n) → List (Fin n) →
    List (List (Fin n) × Fin n) × List (Fin n)
  | [], fin => ([], ps ++ fin)
  | (q, x) :: G, fin => ((ps ++ q, x) :: G, fin)

/-- The letters `V` with the gap `ps` before the first, followed by `(G, fin)`. -/
def attachLetters (ps : List (Fin n)) (V : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) : List (List (Fin n) × Fin n) × List (Fin n) :=
  match V with
  | [] => prefixGap ps G fin
  | v :: V => ((ps, v) :: V.map (fun x => ([], x)) ++ G, fin)

/-- The pair word of a concatenation is the concatenation of the pair words. -/
theorem pairsWord_append (ps qs : List (Fin n)) :
    pairsWord dual (ps ++ qs) = pairsWord dual ps ++ pairsWord dual qs := by
  simp [pairsWord]

/-- The gap word after prefixing `ps` to the first gap is the pair word of `ps` followed by the gap
    word. -/
theorem gapWord_prefixGap (ps : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) :
    gapWord dual (prefixGap ps G fin).1 (prefixGap ps G fin).2 =
      pairsWord dual ps ++ gapWord dual G fin := by
  cases G with
  | nil => simp [prefixGap, gapWord, pairsWord_append]
  | cons e G => obtain ⟨q, x⟩ := e; simp [prefixGap, gapWord, pairsWord_append]

/-- The gap word after attaching `V` to the gaps is the pair word of `ps`, then `V`, then the gap
    word. -/
theorem gapWord_attachLetters (ps V : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) :
    gapWord dual (attachLetters ps V G fin).1 (attachLetters ps V G fin).2 =
      pairsWord dual ps ++ V ++ gapWord dual G fin := by
  cases V with
  | nil => simp [attachLetters, gapWord_prefixGap]
  | cons v V =>
    simp only [attachLetters, gapWord, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
      List.append_assoc]
    have : V.flatMap (fun x => pairsWord dual ([] : List (Fin n)) ++ [x]) = V := by
      simp [pairsWord]
    rw [this]
    simp

/-- Prefixing letters to the first gap keeps the letters of the gaps. -/
theorem prefixGap_letters (ps : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) : (prefixGap ps G fin).1.map Prod.snd = G.map Prod.snd := by
  cases G with
  | nil => rfl
  | cons e G => obtain ⟨q, x⟩ := e; rfl

/-- Attaching the letters `V` puts `V` in front of the letters of the gaps. -/
theorem attachLetters_letters (ps V : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) : (attachLetters ps V G fin).1.map Prod.snd = V ++ G.map Prod.snd := by
  cases V with
  | nil => simp [attachLetters, prefixGap_letters]
  | cons v V => simp [attachLetters, Function.comp_def]

/-! ## The bent tree state -/

/-- **A bent tree state** over the unbent word `w`: the letters of `w` with the pairs in their
gaps, and a tree state on that word. -/
structure BentTree (S' : CouponSignature n) (dual : Fin n → Fin n) (w : List (Fin n)) where
  gaps : List (List (Fin n) × Fin n)
  fin : List (Fin n)
  letters : gaps.map Prod.snd = w
  tree : Expr S' [] (gapWord dual gaps fin)

/-- The gap word of a concatenation of gap lists is the concatenation of the gap words, the final word going with the
second. -/
theorem gapWord_append (G H : List (List (Fin n) × Fin n)) (fin : List (Fin n)) :
    gapWord dual (G ++ H) fin = gapWord dual G [] ++ gapWord dual H fin := by
  simp [gapWord, pairsWord]

/-- The gap word of a list headed by `(ps, x)` is the pair word of `ps`, then `x`, then the gap word of the tail. -/
theorem gapWord_cons (ps : List (Fin n)) (x : Fin n) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) :
    gapWord dual ((ps, x) :: G) fin = pairsWord dual ps ++ [x] ++ gapWord dual G fin := by
  simp [gapWord]

/-- The gap word splits at any number of gaps. -/
theorem gapWord_take_drop (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)) (i : ℕ) :
    gapWord dual G fin = gapWord dual (G.take i) [] ++ gapWord dual (G.drop i) fin := by
  rw [← gapWord_append, List.take_append_drop]

/-- The gap word of letters with empty gaps is the word of the letters. -/
theorem gapWord_nil_gaps (V : List (Fin n)) :
    gapWord dual (V.map fun x => (([] : List (Fin n)), x)) [] = V := by
  simp [gapWord, pairsWord, List.flatMap_map]

/-- The split of the gapped word at the letter `i`: the gaps before it, its own gap, its letter
and the rest. -/
structure GapSplit (G : List (List (Fin n) × Fin n)) (i : ℕ) where
  ps : List (Fin n)
  x : Fin n
  rest : List (List (Fin n) × Fin n)
  eq : G.drop i = (ps, x) :: rest

/-- The split exists at every position of a letter. -/
def gapSplit (G : List (List (Fin n) × Fin n)) (i : ℕ) (hi : i < G.length) : GapSplit G i :=
  match h : G.drop i with
  | [] => absurd (List.drop_eq_nil_iff.mp h) (by omega)
  | (ps, x) :: rest => ⟨ps, x, rest, h⟩

/-- The letters around the split of the gaps at the position of a letter. -/
theorem gapSplit_letters {G : List (List (Fin n) × Fin n)} {l r : List (Fin n)} {a : Fin n}
    (hG : G.map Prod.snd = l ++ [a] ++ r) (sp : GapSplit G l.length) :
    (G.take l.length).map Prod.snd = l ∧ sp.x = a ∧ sp.rest.map Prod.snd = r := by
  have h1 : (G.take l.length).map Prod.snd = l := by
    rw [List.map_take, hG]; simp
  have h2 : (G.drop l.length).map Prod.snd = [a] ++ r := by
    rw [List.map_drop, hG]; simp
  rw [sp.eq] at h2
  simp only [List.map_cons, List.singleton_append, List.cons.injEq] at h2
  exact ⟨h1, h2.1, h2.2⟩

/-- A letter of the gaps lies at a position below the number of gaps. -/
theorem length_of_letters {G : List (List (Fin n) × Fin n)} {l r : List (Fin n)} {a : Fin n}
    (hG : G.map Prod.snd = l ++ [a] ++ r) : l.length < G.length := by
  have := congrArg List.length hG
  simp at this; omega

variable (B : BendSignature S S' dual)

/-- The tree state of a state. -/
def bentState (k : Fin S.coupons) (h : S.input k = []) : BentTree S' dual (S.output k) where
  gaps := (S.output k).map fun x => ([], x)
  fin := []
  letters := by simp [Function.comp_def]
  tree := castExpr ((B.emb_input k).trans h) ((B.emb_output k).trans (gapWord_nil_gaps _).symm)
    (Expr.coupon (B.emb k))

/-- A reader on the letter at `|l|` of a bent tree state. -/
def bentRead {l r : List (Fin n)} {a : Fin n} (b : BentTree S' dual (l ++ [a] ++ r)) :
    BentTree S' dual (l ++ [a] ++ r) :=
  let sp := gapSplit b.gaps l.length (length_of_letters b.letters)
  let hx := (gapSplit_letters b.letters sp).2.1
  have hw : gapWord dual b.gaps b.fin =
      (gapWord dual (b.gaps.take l.length) [] ++ pairsWord dual sp.ps) ++ [a] ++
        gapWord dual sp.rest b.fin := by
    rw [gapWord_take_drop _ _ l.length, sp.eq, gapWord_cons, hx]; simp
  { gaps := b.gaps
    fin := b.fin
    letters := b.letters
    tree := castExpr rfl hw.symm
      (Expr.comp (castExpr rfl hw b.tree)
        (Expr.tensor (Expr.tensor (Expr.id _) (Expr.read a)) (Expr.id _))) }

/-- **A grown coupon, bent**: the rotation `k̂ : [] → [a^v] ++ V` inserted in the gap just after
the letter `a` at `|l|`, readers on `a` and on `a^v`; the pair `[a, a^v]` joins the gap of `a`,
which becomes the gap before the first letter of `V`. -/
def bentGrow {l r : List (Fin n)} {a : Fin n} (b : BentTree S' dual (l ++ [a] ++ r))
    (k : Fin S.coupons) (h : S.input k = [a]) : BentTree S' dual (l ++ S.output k ++ r) :=
  let sp := gapSplit b.gaps l.length (length_of_letters b.letters)
  let hs := gapSplit_letters b.letters sp
  let L' := gapWord dual (b.gaps.take l.length) [] ++ pairsWord dual sp.ps
  let R' := gapWord dual sp.rest b.fin
  let A := attachLetters (sp.ps ++ [a]) (S.output k) sp.rest b.fin
  have hw : gapWord dual b.gaps b.fin = (L' ++ [a]) ++ [] ++ R' := by
    simp only [L', R']
    rw [gapWord_take_drop _ _ l.length, sp.eq, gapWord_cons, hs.2.1]; simp
  have hw2 : (L' ++ [a]) ++ S'.output (B.bent k a h) ++ R' =
      L' ++ [a] ++ ([dual a] ++ S.output k ++ R') := by
    rw [B.bent_output]; simp
  have hw3 : L' ++ [a] ++ ([dual a] ++ S.output k ++ R') =
      (L' ++ [a]) ++ [dual a] ++ (S.output k ++ R') := by simp
  have hw4 : (L' ++ [a]) ++ [dual a] ++ (S.output k ++ R') =
      gapWord dual (b.gaps.take l.length ++ A.1) A.2 := by
    simp only [L', R', A]
    rw [gapWord_append, gapWord_attachLetters, pairsWord_append]
    simp [pairsWord]
  { gaps := b.gaps.take l.length ++ A.1
    fin := A.2
    letters := by
      simp only [A]
      rw [List.map_append, attachLetters_letters, hs.1, hs.2.2]
      simp
    tree := castExpr rfl hw4
      (Expr.comp
        (castExpr rfl hw3
          (Expr.comp
            (castExpr rfl hw2
              (Expr.comp (castExpr rfl hw b.tree)
                (Expr.tensor (Expr.tensor (Expr.id (L' ++ [a]))
                  (B.bent_input k a h ▸ Expr.coupon (B.bent k a h) :
                    Expr S' [] (S'.output (B.bent k a h))))
                  (Expr.id R'))))
            (Expr.tensor (Expr.tensor (Expr.id L') (Expr.read a))
              (Expr.id ([dual a] ++ S.output k ++ R')))))
        (Expr.tensor (Expr.tensor (Expr.id (L' ++ [a])) (Expr.read (dual a)))
          (Expr.id (S.output k ++ R')))) }

/-- Two bent tree states side by side: the final gap of the first goes before the first letter
of the second. -/
def bentJuxtapose {w w' : List (Fin n)} (b : BentTree S' dual w) (b' : BentTree S' dual w') :
    BentTree S' dual (w ++ w') where
  gaps := b.gaps ++ (prefixGap b.fin b'.gaps b'.fin).1
  fin := (prefixGap b.fin b'.gaps b'.fin).2
  letters := by rw [List.map_append, prefixGap_letters, b.letters, b'.letters]
  tree := castExpr rfl
    (by rw [gapWord_append, gapWord_prefixGap]; simp [gapWord, pairsWord])
    (Expr.tensor b.tree b'.tree)

/-- **The bending of a tree state** (Section 15): every grown coupon replaced by its rotation. -/
def TreeSyn.bend : ∀ {w : List (Fin n)}, TreeSyn S w → BentTree S' dual w
  | _, .state k h => bentState B k h
  | _, .grow s k h => bentGrow B (s.bend) k h
  | _, .read s => bentRead (s.bend)
  | _, .juxtapose s s' => bentJuxtapose (s.bend) (s'.bend)

/-! ## The caps of the pairs -/

/-- Close the pairs `ps` after `pre`, one cap at a time from the left, then continue with `k`. -/
def closeGap (pre : List (Fin n)) : ∀ (ps post : List (Fin n)), Expr S' (pre ++ post) [] →
    Expr S' (pre ++ pairsWord dual ps ++ post) []
  | [], post, k => castExpr (by simp [pairsWord]) rfl k
  | p :: ps, post, k =>
      castExpr (by rw [B.capOf_input]; simp [pairsWord]) rfl
        (Expr.comp
          (Expr.tensor (Expr.tensor (Expr.id pre)
            (B.capOf_output p ▸ Expr.coupon (B.capOf p) : Expr S' (S'.input (B.capOf p)) []))
            (Expr.id (pairsWord dual ps ++ post)))
          (castExpr (by simp) rfl (closeGap pre ps post k)))

/-- **The caps of the pairs of a gapped word**, gap by gap from the left, followed by a cap
system `rest` of its letters. -/
def pairCaps : ∀ (pre : List (Fin n)) (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)),
    Expr S' (pre ++ G.map Prod.snd) [] → Expr S' (pre ++ gapWord dual G fin) []
  | pre, [], fin, rest => castExpr (by simp [gapWord]) rfl
      (closeGap B pre fin [] (castExpr (by simp) rfl rest))
  | pre, (ps, x) :: G, fin, rest => castExpr (by rw [gapWord_cons]; simp) rfl
      (closeGap B pre ps ([x] ++ gapWord dual G fin)
        (castExpr (by simp) rfl (pairCaps (pre ++ [x]) G fin (castExpr (by simp) rfl rest))))

/-- **The bent record expression**: the bent tree state followed by the caps of its pairs and the
cap system `c` of the unbent word. -/
def bentRecord {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []) : Expr S' [] [] :=
  Expr.comp (y.bend B).tree
    (castExpr (by simp) rfl
      (pairCaps B [] (y.bend B).gaps (y.bend B).fin
        (castExpr (by simp [(y.bend B).letters]) rfl (embedExpr B c))))

/-! ## The statements -/

variable {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)

/-- The cup `[] → [a^v, a]` of `S'`. -/
abbrev cupE (a : Fin n) : Expr S' [] [dual a, a] :=
  castExpr (B.cupOf_input a) (B.cupOf_output a) (Expr.coupon (B.cupOf a))

/-- The cap `[a, a^v] → []` of `S'`. -/
abbrev capE (a : Fin n) : Expr S' [a, dual a] [] :=
  castExpr (B.capOf_input a) (B.capOf_output a) (Expr.coupon (B.capOf a))

/-- The matrices of `S'` on the coupons of `S`, their rotations, the cups and the caps, in letter
coordinates: the embedded coupons keep their matrices; the rotation of `k : [a] → V` has the entry
`∑_x cup(d, x) k(v, x)` at `(d, v)`; the cup and cap of every letter satisfy the snake identity
`∑_d cap(α, d) cup(d, x) = [x = α]`, that is `(cap_a ⊗ id_a)(id_a ⊗ cup_a) = id_a`. -/
structure BendMatrices : Prop where
  emb : ∀ k, Expr.value dim mat' (embedExpr B (Expr.coupon k)) = Expr.value dim mat (Expr.coupon k)
  bent : ∀ k a (h : S.input k = [a]) (d : Fin (dim (dual a))) (v : WordIdx dim (S.output k)),
    Expr.value dim mat' (castExpr (B.bent_input k a h) (B.bent_output k a h)
        (Expr.coupon (B.bent k a h)) : Expr S' [] ([dual a] ++ S.output k)) (d, v) () =
      ∑ x : Fin (dim a), Expr.value dim mat' (cupE B a) (d, x, ()) () *
        Expr.value dim mat' (embedExpr B (h ▸ Expr.coupon k : Expr S [a] (S.output k))) v (x, ())
  snake : ∀ a (α x : Fin (dim a)), ∑ d : Fin (dim (dual a)),
      Expr.value dim mat' (capE B a) () (α, d, ()) * Expr.value dim mat' (cupE B a) (d, x, ()) () =
    if x = α then 1 else 0

/-- **Bending keeps the value** (Lemma 15.23, the snake identity at every grown coupon): the bent
record has the value of the tree state followed by its cap system. -/
def BendValue : Prop :=
  BendMatrices B dim mat mat' →
    ∀ {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []),
      Expr.value dim mat' (bentRecord B y c) = Expr.value dim mat (Expr.comp y.toExpr c)

/-- **The bent record has the shape of Lemma 15.23**: a tree state without grows followed by a
cap system. -/
def BendShape : Prop :=
  ∀ {w : List (Fin n)} (y : TreeSyn S w) (c : Expr S w []), IsCapSystem c →
    IsFlatTreeState (y.bend B).tree ∧
      IsCapSystem (castExpr (by simp) rfl
        (pairCaps B [] (y.bend B).gaps (y.bend B).fin
          (castExpr (by simp [(y.bend B).letters]) rfl (embedExpr B c))) :
          Expr S' (gapWord dual (y.bend B).gaps (y.bend B).fin) [])

end SymPlGH.Evaluation.Odd.Record.Bend
