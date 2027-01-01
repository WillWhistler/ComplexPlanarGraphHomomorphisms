module

public import Mathlib

/-!
# Discs, and the composite (Section 14.10, Lemma 14.43): the three constructions

A composite of maps (`Term`) is built from maps of a list of kinds (`Kinds`: their source and
target strings of wires, the dual wire, the colour wires, the local tensors, the crossings, the cup
of a wire and the pairings), identities, composites (`comp f g` is `f`, then `g`) and juxtapositions.
In the renumbering tree of a composite (Section 13.9) the edge branches at a composite without being
led through a wire, and at a juxtaposition `f ⊗ f'` the edge of `f'` is led through the source of `f`:
`Term.led K t p` lists the wires through which the edge is led from the root of `t` down to the
position `p`.

A disc has a port and a front; its term is a map from the string of the port to the string of the
front. The family of discs is obtained from the innermost outwards by three constructions:

* (C1) `Disc.local`: one local tensor `Λ` or none, in its port (`Λ'`: `Λ` with identities and cups,
  `InPort`), followed by the juxtaposition of the terms of discs `Δ₁, …, Δₘ` and of the legs of `Λ` in
  the front: `T_Δ = (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}) ∘ Λ'`;
* (C2) `Disc.wrap`: the string `X` of a factor, or of a node of the program as one band, wraps a disc `Δ'`
  whose port has colour wires only:
  `T_Δ = (1_X ⊗ T_{Δ'} ⊗ 1_{X^∨}) ∘ (χ ⊗ 1_{X^∨}) ∘ (1 ⊗ cup of X)`, with `χ` a composite of
  crossings;
* (C3) `Disc.bend`, `Disc.pairing`, `Disc.bendFront`: the disc of a bend, the pairing of two adjacent
  parts `Y Y^∨` of the front, and the last auxiliary wires of the port bent into the front.

The results (`Disc.term_typed`, `Disc.atoms_term`, `Disc.card_family_le`, `Disc.edges`) are the
assertions of Lemma 14.43 about the family: the term of a disc is a map from its port to its front;
every part of it is a part of exactly one disc of the family; the family has fewer than twice as many
discs as the term has parts; and the edge of the term of every disc of the family is led only through
(a) wires of the ports of the discs `Δᵢ` and legs of `Λ` in the front that stand before it in a
construction (C1), or (b) the factor `X` of a construction (C2), and these wires stand before its port
in a source, so that the edge reaches the disc through its port.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

/-! ## Composites and their renumbering tree -/

/-- **A composite of maps**: maps of the kinds, identities on strings of wires, composites (`comp f g` is
`f`, then `g`) and juxtapositions. -/
inductive Term (W A : Type) where
  | atom (a : A)
  | ident (w : List W)
  | comp (f g : Term W A)
  | tensor (f g : Term W A)
  deriving Inhabited

/-- **The kinds of the maps of a composite**: the source and target strings of every map, the dual of a
wire, the colour wires (the other wires are auxiliary), the local tensors, the crossings, the cup
`[] → X X^∨` of a string and the pairings. -/
structure Kinds (W A : Type) where
  src : A → List W
  tgt : A → List W
  dual : W → W
  colour : W → Prop
  isLocal : A → Prop
  isCrossing : A → Prop
  isPairing : A → Prop
  cup : List W → A
  src_cup : ∀ X, src (cup X) = []
  tgt_cup : ∀ X, tgt (cup X) = X ++ (X.map dual).reverse

variable {W A : Type} (K : Kinds W A)

namespace Term

/-- The source string of a composite. -/
def src : Term W A → List W
  | atom a => K.src a
  | ident w => w
  | comp f _ => src f
  | tensor f g => src f ++ src g

/-- The target string of a composite. -/
def tgt : Term W A → List W
  | atom a => K.tgt a
  | ident w => w
  | comp _ g => tgt g
  | tensor f g => tgt f ++ tgt g

/-- A composite is **typed** when the target of the first map of every composite is the source of the
second. -/
def Typed : Term W A → Prop
  | atom _ => True
  | ident _ => True
  | comp f g => Typed f ∧ Typed g ∧ tgt K f = src K g
  | tensor f g => Typed f ∧ Typed g

/-- The number of the maps of the kinds in a composite, its parts. -/
def atoms : Term W A → ℕ
  | atom _ => 1
  | ident _ => 0
  | comp f g => atoms f + atoms g
  | tensor f g => atoms f + atoms g

/-- The number of local tensors in a composite. -/
def locals [DecidablePred K.isLocal] : Term W A → ℕ
  | atom a => if K.isLocal a then 1 else 0
  | ident _ => 0
  | comp f g => locals f + locals g
  | tensor f g => locals f + locals g

end Term

/-- A step from a node of a composite to one of its two children. -/
inductive Step where
  | compL | compR | tens_l | tens_r
  deriving DecidableEq

namespace Term

/-- The part of a composite at a position. -/
def sub : Term W A → List Step → Option (Term W A)
  | t, [] => some t
  | comp f _, Step.compL :: p => sub f p
  | comp _ g, Step.compR :: p => sub g p
  | tensor f _, Step.tens_l :: p => sub f p
  | tensor _ g, Step.tens_r :: p => sub g p
  | _, _ :: _ => none

/-- **The wires through which an edge of the renumbering tree is led** from the root of a composite
down to a position: none at a composite, and at a juxtaposition `f ⊗ f'` the source of `f` for the
edge of `f'` (Section 13.9). -/
def led : Term W A → List Step → List W
  | _, [] => []
  | comp f _, Step.compL :: p => led f p
  | comp _ g, Step.compR :: p => led g p
  | tensor f _, Step.tens_l :: p => led f p
  | tensor f g, Step.tens_r :: p => src K f ++ led g p
  | _, _ :: _ => []

end Term

/-- **A local tensor in its port**: identities, cups, and maps of the kinds, juxtaposed, of which at
most one is a local tensor and every other one a cup. -/
inductive InPort : Term W A → Prop
  | ident (w : List W) : InPort (.ident w)
  | cup (X : List W) : InPort (.atom (K.cup X))
  | atom (a : A) : K.isLocal a → InPort (.atom a)
  | tensor {f g : Term W A} : InPort f → InPort g → InPort (.tensor f g)

/-- **A composite of crossings**: crossings and identities, juxtaposed and composed. -/
inductive Crossings : Term W A → Prop
  | ident (w : List W) : Crossings (.ident w)
  | atom (a : A) : K.isCrossing a → Crossings (.atom a)
  | tensor {f g : Term W A} : Crossings f → Crossings g → Crossings (.tensor f g)
  | comp {f g : Term W A} : Crossings f → Crossings g → Crossings (.comp f g)

/-- The dual string `Y^∨` of a string `Y`. -/
def dualStr (Y : List W) : List W := (Y.map K.dual).reverse

/-! ## Discs -/

mutual
/-- **A disc of the family**, by the construction that makes it. -/
inductive Disc (W A : Type) where
  /-- (C1): the port, the local tensor in its port (or none), and the discs and legs of `Λ` in the
  front, in their order. -/
  | local (port : List W) (lam : Option (Term W A)) (body : Body W A)
  /-- (C2): the port, the string `X` of the factor (a string given by a node of the program wraps as one
  band, the wraps of its factors of which only the last is counted), the composite `χ` of the crossings, and
  the disc it wraps. -/
  | wrap (port : List W) (X : List W) (chi : Term W A) (inner : Disc W A)
  /-- (C3): the disc of a bend, with the empty port. -/
  | bend (X : List W)
  /-- (C3): the pairing `p` of the parts `Y Y^∨` of the front `L Y Y^∨ R` of a disc. -/
  | pairing (inner : Disc W A) (L Y R : List W) (p : A)
  /-- (C3): the last wires `X` of the port of a disc bent into the front, the port of the new disc being
  `port`. -/
  | bendFront (port : List W) (inner : Disc W A) (X : List W)

/-- The discs of a construction (C1) and the legs of `Λ` in the front between them. -/
inductive Body (W A : Type) where
  | nil
  | disc (d : Disc W A) (rest : Body W A)
  | leg (w : List W) (rest : Body W A)
end

mutual
/-- The string of the port of a disc. -/
def Disc.port : Disc W A → List W
  | .local p _ _ => p
  | .wrap p _ _ _ => p
  | .bend _ => []
  | .pairing d _ _ _ _ => d.port
  | .bendFront p _ _ => p
end

mutual
/-- The string of the front of a disc. -/
def Disc.front : Disc W A → List W
  | .local _ _ b => b.front
  | .wrap _ X _ d => X ++ (d.front ++ dualStr K X)
  | .bend X => X ++ dualStr K X
  | .pairing _ L _ R _ => L ++ R
  | .bendFront _ d X => d.front ++ dualStr K X

/-- The string of the front of the discs and legs of a construction (C1). -/
def Body.front : Body W A → List W
  | .nil => []
  | .disc d r => d.front ++ r.front
  | .leg w r => w ++ r.front
end

/-- The source of the juxtaposition of a construction (C1): the ports of its discs and the legs of `Λ`. -/
def Body.src : Body W A → List W
  | .nil => []
  | .disc d r => d.port ++ r.src
  | .leg w r => w ++ r.src

mutual
/-- **The term of a disc**, the composite inside it. -/
def Disc.term : Disc W A → Term W A
  | .local _ none b => b.term
  | .local _ (some l) b => .comp l b.term
  | .wrap p X chi d =>
      .comp (.tensor (.ident p) (.atom (K.cup X)))
        (.comp (.tensor chi (.ident (dualStr K X))) (.tensor (.ident X) (.tensor d.term (.ident (dualStr K X)))))
  | .bend X => .atom (K.cup X)
  | .pairing d L _ R p => .comp d.term (.tensor (.ident L) (.tensor (.atom p) (.ident R)))
  | .bendFront p d X => .comp (.tensor (.ident p) (.atom (K.cup X))) (.tensor d.term (.ident (dualStr K X)))

/-- The juxtaposition `T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}` of a construction (C1), with the identities on the legs of
`Λ` in the front. -/
def Body.term : Body W A → Term W A
  | .nil => .ident []
  | .disc d r => .tensor d.term r.term
  | .leg w r => .tensor (.ident w) r.term
end

/-- The number of the discs of a construction (C1). -/
def Body.discs : Body W A → ℕ
  | .nil => 0
  | .disc _ r => r.discs + 1
  | .leg _ r => r.discs

/-- A construction (C1) without a local tensor has no legs in the front. -/
def Body.NoLegs : Body W A → Prop
  | .nil => True
  | .disc _ r => r.NoLegs
  | .leg _ _ => False

mutual
/-- **The conditions of the three constructions.** (C1): `Λ'` is a local tensor in its port, a map from
the port to the ports of the discs and the legs in the front; without a local tensor there are no
legs in the front, the port is the string of the ports of the discs, and there are at least two
discs or `Λ'` has a part. (C2): `χ` is a composite of crossings from the port of `Δ` and `X` to `X`
and the port of `Δ'`, the port of `Δ'` has colour wires only and `X` is auxiliary. (C3): the pairing
pairs `Y Y^∨` in the front `L Y Y^∨ R`; a wire bent into the front is the last wire of the port and is
auxiliary. -/
def Disc.Valid : Disc W A → Prop
  | .local p none b => b.Valid ∧ b.NoLegs ∧ p = b.src ∧ 2 ≤ b.discs
  | .local p (some l) b => b.Valid ∧ InPort K l ∧ l.Typed K ∧ l.src K = p ∧ l.tgt K = b.src ∧
      (0 < l.atoms ∨ 2 ≤ b.discs)
  | .wrap p X chi d => d.Valid ∧ Crossings K chi ∧ chi.Typed K ∧ chi.src K = p ++ X ∧
      chi.tgt K = X ++ d.port ∧ (∀ w ∈ d.port, K.colour w) ∧ ∀ w ∈ X, ¬ K.colour w
  | .bend X => ∀ w ∈ X, ¬ K.colour w
  | .pairing d L Y R p => d.Valid ∧ Disc.front K d = L ++ Y ++ dualStr K Y ++ R ∧ K.isPairing p ∧
      K.src p = Y ++ dualStr K Y ∧ K.tgt p = []
  | .bendFront p d X => d.Valid ∧ d.port = p ++ X ∧ ∀ w ∈ X, ¬ K.colour w

/-- The conditions of the discs of a construction (C1). -/
def Body.Valid : Body W A → Prop
  | .nil => True
  | .disc d r => d.Valid ∧ r.Valid
  | .leg _ r => r.Valid
end

/-! ## The term is a map from the port to the front -/

mutual
theorem Disc.term_typed : ∀ d : Disc W A, d.Valid K →
    (d.term K).Typed K ∧ (d.term K).src K = d.port ∧ (d.term K).tgt K = d.front K
  | .local p none b, h => by
      obtain ⟨hb, -, hp, -⟩ := h
      obtain ⟨t1, t2, t3⟩ := Body.term_typed b hb
      exact ⟨t1, by simp [Disc.term, Disc.port, t2, hp], by simp [Disc.term, Disc.front, t3]⟩
  | .local p (some l) b, h => by
      obtain ⟨hb, -, hl, hs, ht, -⟩ := h
      obtain ⟨t1, t2, t3⟩ := Body.term_typed b hb
      refine ⟨⟨hl, t1, by rw [ht, t2]⟩, by simp [Disc.term, Disc.port, Term.src, hs],
        by simp [Disc.term, Disc.front, Term.tgt, t3]⟩
  | .wrap p X chi d, h => by
      obtain ⟨hd, -, hc, hs, ht, -, -⟩ := h
      obtain ⟨t1, t2, t3⟩ := Disc.term_typed d hd
      refine ⟨⟨⟨trivial, trivial⟩, ⟨⟨hc, trivial⟩, ⟨trivial, t1, trivial⟩, ?_⟩, ?_⟩, ?_, ?_⟩
      · simp [Term.tgt, Term.src, ht, t2]
      · simp [Term.tgt, Term.src, hs, K.tgt_cup, dualStr]
      · simp [Disc.term, Disc.port, Term.src, K.src_cup]
      · simp [Disc.term, Disc.front, Term.tgt, t3]
  | .bend x, _ => ⟨trivial, by simp [Disc.term, Disc.port, Term.src, K.src_cup],
      by simp [Disc.term, Disc.front, Term.tgt, K.tgt_cup, dualStr]⟩
  | .pairing d L Y R p, h => by
      obtain ⟨hd, hf, -, hs, ht⟩ := h
      obtain ⟨t1, t2, t3⟩ := Disc.term_typed d hd
      refine ⟨⟨t1, ⟨trivial, trivial, trivial⟩, ?_⟩, by simp [Disc.term, Disc.port, Term.src, t2], ?_⟩
      · simp [Term.src, t3, hf, hs]
      · simp [Disc.term, Disc.front, Term.tgt, ht]
  | .bendFront q d x, h => by
      obtain ⟨hd, hp, -⟩ := h
      obtain ⟨t1, t2, t3⟩ := Disc.term_typed d hd
      refine ⟨⟨⟨trivial, trivial⟩, ⟨t1, trivial⟩, ?_⟩, ?_, ?_⟩
      · simp [Term.tgt, Term.src, K.tgt_cup, t2, hp, dualStr]
      · simp [Disc.term, Disc.port, Term.src, K.src_cup]
      · simp [Disc.term, Disc.front, Term.tgt, t3]

theorem Body.term_typed : ∀ b : Body W A, b.Valid K →
    (b.term K).Typed K ∧ (b.term K).src K = b.src ∧ (b.term K).tgt K = b.front K
  | .nil, _ => ⟨trivial, rfl, rfl⟩
  | .disc d r, h => by
      obtain ⟨t1, t2, t3⟩ := Disc.term_typed d h.1
      obtain ⟨u1, u2, u3⟩ := Body.term_typed r h.2
      exact ⟨⟨t1, u1⟩, by simp [Body.term, Body.src, Term.src, t2, u2],
        by simp [Body.term, Body.front, Term.tgt, t3, u3]⟩
  | .leg w r, h => by
      obtain ⟨u1, u2, u3⟩ := Body.term_typed r h
      exact ⟨⟨trivial, u1⟩, by simp [Body.term, Body.src, Term.src, u2],
        by simp [Body.term, Body.front, Term.tgt, u3]⟩
end

/-! ## The discs of the family, and the edges of their terms -/

/-- Unfold the composites. -/
local macro "tsimp" : tactic =>
  `(tactic| simp [Term.sub, Term.led, Term.src, Disc.term, Body.term])

/-- The source of an item of a construction (C1): the port of a disc, or a string of legs of `Λ`. -/
def itemSrc : Disc W A ⊕ List W → List W
  | .inl d => d.port
  | .inr w => w

/-- The items of a construction (C1): its discs and its strings of legs of `Λ` in the front, in their
order. -/
def Body.items : Body W A → List (Disc W A ⊕ List W)
  | .nil => []
  | .disc d r => .inl d :: r.items
  | .leg w r => .inr w :: r.items

/-- **The discs of a construction (C1)**, each with the position of its term in the juxtaposition and the
items that stand before it. -/
def Body.entries : Body W A → List (Disc W A × List Step × List (Disc W A ⊕ List W))
  | .nil => []
  | .disc d r => (d, [Step.tens_l], []) :: r.entries.map fun e => (e.1, Step.tens_r :: e.2.1, .inl d :: e.2.2)
  | .leg w r => r.entries.map fun e => (e.1, Step.tens_r :: e.2.1, .inr w :: e.2.2)

/-- **The discs inside a disc**, those of the construction that makes it, each with the position of its
term in the term of the disc and the wires through which its edge is led there: in (C1) the ports of
the discs and the legs of `Λ` that stand before it, in (C2) the factor `X`, in (C3) none. -/
def Disc.children : Disc W A → List (Disc W A × List Step × List W)
  | .local _ none b => b.entries.map fun e => (e.1, e.2.1, e.2.2.flatMap itemSrc)
  | .local _ (some _) b => b.entries.map fun e => (e.1, Step.compR :: e.2.1, e.2.2.flatMap itemSrc)
  | .wrap _ X _ d => [(d, [Step.compR, Step.compR, Step.tens_r, Step.tens_l], X)]
  | .bend _ => []
  | .pairing d _ _ _ _ => [(d, [Step.compL], [])]
  | .bendFront _ d _ => [(d, [Step.compR, Step.tens_l], [])]

theorem Body.entries_spec : ∀ b : Body W A, b.Valid K → ∀ e ∈ b.entries,
    (b.term K).sub e.2.1 = some (e.1.term K) ∧ (b.term K).led K e.2.1 = e.2.2.flatMap itemSrc ∧
      (∃ rest, b.src = e.2.2.flatMap itemSrc ++ e.1.port ++ rest) ∧ e.2.2 ++ [.inl e.1] <+: b.items ∧
      e.1.Valid K
  | .nil, _, e, he => by simp [Body.entries] at he
  | .disc d r, h, e, he => by
      simp only [Body.entries, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨(by tsimp), (by tsimp), ⟨r.src, by simp [Body.src]⟩, by simp [Body.items], h.1⟩
      · obtain ⟨a1, a2, ⟨rest, a3⟩, a4, a5⟩ := Body.entries_spec r h.2 e' he'
        refine ⟨a1, ?_, ⟨rest, by simp [Body.src, a3, itemSrc]⟩, ?_, a5⟩
        · simp [Body.term, Term.led, a2, (Disc.term_typed K d h.1).2.1, itemSrc]
        · simpa [Body.items] using a4
  | .leg w r, h, e, he => by
      simp only [Body.entries, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      obtain ⟨a1, a2, ⟨rest, a3⟩, a4, a5⟩ := Body.entries_spec r h e' he'
      refine ⟨a1, ?_, ⟨rest, by simp [Body.src, a3, itemSrc]⟩, ?_, a5⟩
      · simp [Body.term, Term.led, a2, Term.src, itemSrc]
      · simpa [Body.items] using a4

/-- **The edges of the terms of the discs** (Lemma 14.43): for every disc `Δ'` inside a disc `Δ` of the
family, its term stands in the term of `Δ` at its position, and its edge is led there exactly through
the listed wires, which are

* (a) the ports of the discs and the legs of `Λ` in the front that stand before `Δ'` in a construction
  (C1), `Δ'` standing after them; or
* (b) the factor `X` of a construction (C2) that wraps `Δ'`; or none, in a construction (C3).

These wires stand before the port of `Δ'` in the source of the composite in which they are met: the
edge reaches `Δ'` through its port, and it is led through no wire of the front of `Δ'`. -/
theorem Disc.edges (Δ : Disc W A) (h : Δ.Valid K) : ∀ c ∈ Δ.children,
    (Δ.term K).sub c.2.1 = some (c.1.term K) ∧ (Δ.term K).led K c.2.1 = c.2.2 ∧ c.1.Valid K ∧
    ((∃ (p : List W) (lam : Option (Term W A)) (b : Body W A) (pre : List (Disc W A ⊕ List W)),
        Δ = .local p lam b ∧ pre ++ [.inl c.1] <+: b.items ∧ c.2.2 = pre.flatMap itemSrc) ∨
      (∃ (p X : List W) (chi : Term W A), Δ = .wrap p X chi c.1 ∧ c.2.2 = X) ∨
      c.2.2 = []) ∧
    ∃ (q r : List Step) (t : Term W A) (rest : List W), c.2.1 = q ++ r ∧ (Δ.term K).sub q = some t ∧
      t.led K r = c.2.2 ∧ t.src K = c.2.2 ++ c.1.port ++ rest := by
  intro c hc
  match Δ, h, hc with
  | .local p none b, h, hc =>
      simp only [Disc.children, List.mem_map] at hc
      obtain ⟨e, he, rfl⟩ := hc
      obtain ⟨a1, a2, ⟨rest, a3⟩, a4, a5⟩ := Body.entries_spec K b h.1 e he
      refine ⟨a1, a2, a5, .inl ⟨p, none, b, e.2.2, (by tsimp), a4, (by tsimp)⟩, [], e.2.1, b.term K, rest, (by tsimp), (by tsimp), a2, ?_⟩
      rw [(Body.term_typed K b h.1).2.1, a3]
  | .local p (some l) b, h, hc =>
      simp only [Disc.children, List.mem_map] at hc
      obtain ⟨e, he, rfl⟩ := hc
      obtain ⟨a1, a2, ⟨rest, a3⟩, a4, a5⟩ := Body.entries_spec K b h.1 e he
      refine ⟨a1, a2, a5, .inl ⟨p, some l, b, e.2.2, rfl, a4, rfl⟩, [Step.compR], e.2.1, b.term K, rest, rfl,
        (by tsimp), a2, ?_⟩
      rw [(Body.term_typed K b h.1).2.1, a3]
  | .wrap p X chi d, h, hc =>
      simp only [Disc.children, List.mem_singleton] at hc
      subst hc
      refine ⟨(by tsimp), ?_, h.1, .inr (.inl ⟨p, X, chi, (by tsimp), (by tsimp)⟩), [Step.compR, Step.compR],
        [Step.tens_r, Step.tens_l], _, (dualStr K X), rfl, rfl, by simp [Term.led, Term.src], ?_⟩
      · simp [Disc.term, Term.led, Term.src]
      · simp [Term.src, (Disc.term_typed K d h.1).2.1]
  | .bend _, _, hc => simp [Disc.children] at hc
  | .pairing d L Y R pp, h, hc =>
      simp only [Disc.children, List.mem_singleton] at hc
      subst hc
      refine ⟨(by tsimp), (by tsimp), h.1, .inr (.inr (by tsimp)), [Step.compL], [], d.term K, [], (by tsimp), (by tsimp), (by tsimp), ?_⟩
      simp [(Disc.term_typed K d h.1).2.1]
  | .bendFront q d x, h, hc =>
      simp only [Disc.children, List.mem_singleton] at hc
      subst hc
      refine ⟨(by tsimp), (by tsimp), h.1, .inr (.inr (by tsimp)), [Step.compR, Step.tens_l], [], d.term K, [], (by tsimp), (by tsimp), (by tsimp), ?_⟩
      simp [(Disc.term_typed K d h.1).2.1]

/-! ## Every part lies in one disc; the number of discs -/

/-- The parts that a construction adds to the parts of the discs inside it: those of `Λ'` in (C1), the
cup of `X` and the crossings of `χ` in (C2), the bend or the pairing in (C3). -/
def Disc.ownAtoms : Disc W A → ℕ
  | .local _ none _ => 0
  | .local _ (some l) _ => l.atoms
  | .wrap _ _ chi _ => chi.atoms + 1
  | .bend _ => 1
  | .pairing _ _ _ _ _ => 1
  | .bendFront _ _ _ => 1

theorem Body.atoms_term : ∀ b : Body W A, (b.term K).atoms = (b.entries.map fun e => (e.1.term K).atoms).sum
  | .nil => rfl
  | .disc d r => by
      simp only [Body.term, Term.atoms, Body.entries, List.map_cons, List.sum_cons, List.map_map]
      rw [Body.atoms_term r]
      rfl
  | .leg w r => by
      simp only [Body.term, Term.atoms, Body.entries, List.map_map, Body.atoms_term r, zero_add]
      rfl

/-- **Every part of the term of a disc is a part of exactly one disc of the family**: the parts of the
term are those that its construction adds and those of the terms of the discs inside it. -/
theorem Disc.atoms_term (Δ : Disc W A) :
    (Δ.term K).atoms = Δ.ownAtoms + (Δ.children.map fun c => (c.1.term K).atoms).sum := by
  cases Δ with
  | «local» p lam b =>
      cases lam with
      | none => simp [Disc.term, Disc.ownAtoms, Disc.children, List.map_map, Body.atoms_term K b]; rfl
      | some l => simp [Disc.term, Disc.ownAtoms, Disc.children, Term.atoms, List.map_map, Body.atoms_term K b]; rfl
  | wrap p X chi d => simp [Disc.term, Disc.ownAtoms, Disc.children, Term.atoms]; omega
  | bend x => simp [Disc.term, Disc.ownAtoms, Disc.children, Term.atoms]
  | pairing d L Y R pp => simp [Disc.term, Disc.ownAtoms, Disc.children, Term.atoms]; omega
  | bendFront q d x => simp [Disc.term, Disc.ownAtoms, Disc.children, Term.atoms]

mutual
/-- **The family of discs of a disc**: the disc and all discs inside it, each with the position of its
term in the term of the disc. -/
def Disc.family : Disc W A → List (Disc W A × List Step)
  | .local p none b => (.local p none b, []) :: b.family
  | .local p (some l) b => (.local p (some l) b, []) :: b.family.map fun e => (e.1, Step.compR :: e.2)
  | .wrap p X chi d => (.wrap p X chi d, []) ::
      (Disc.family d).map fun e => (e.1, [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e.2)
  | .bend x => [(.bend x, [])]
  | .pairing d L Y R pp => (.pairing d L Y R pp, []) :: (Disc.family d).map fun e => (e.1, Step.compL :: e.2)
  | .bendFront q d x => (.bendFront q d x, []) :: (Disc.family d).map fun e => (e.1, Step.compR :: Step.tens_l :: e.2)

/-- The families of the discs of a construction (C1), with their positions in the juxtaposition. -/
def Body.family : Body W A → List (Disc W A × List Step)
  | .nil => []
  | .disc d r => ((Disc.family d).map fun e => (e.1, Step.tens_l :: e.2)) ++
      r.family.map fun e => (e.1, Step.tens_r :: e.2)
  | .leg _ r => r.family.map fun e => (e.1, Step.tens_r :: e.2)
end

theorem Term.sub_append : ∀ (t : Term W A) (p q : List Step) (u : Term W A), t.sub p = some u →
    t.sub (p ++ q) = u.sub q
  | t, [], q, u, h => by simp only [Term.sub, Option.some.injEq] at h; subst h; rfl
  | .comp f _, Step.compL :: p, q, u, h => Term.sub_append f p q u h
  | .comp _ g, Step.compR :: p, q, u, h => Term.sub_append g p q u h
  | .tensor f _, Step.tens_l :: p, q, u, h => Term.sub_append f p q u h
  | .tensor _ g, Step.tens_r :: p, q, u, h => Term.sub_append g p q u h
  | .atom _, _ :: _, _, _, h => by simp [Term.sub] at h
  | .ident _, _ :: _, _, _, h => by simp [Term.sub] at h
  | .comp _ _, Step.tens_l :: _, _, _, h => by simp [Term.sub] at h
  | .comp _ _, Step.tens_r :: _, _, _, h => by simp [Term.sub] at h
  | .tensor _ _, Step.compL :: _, _, _, h => by simp [Term.sub] at h
  | .tensor _ _, Step.compR :: _, _, _, h => by simp [Term.sub] at h

mutual
/-- **Every disc of the family lies in the disc at its position**: the part of the term at the position
of a disc of the family is its term, and it is a valid disc. -/
theorem Disc.family_sub : ∀ Δ : Disc W A, Δ.Valid K → ∀ e ∈ Δ.family, (Δ.term K).sub e.2 = some (e.1.term K) ∧
    e.1.Valid K
  | .local p none b, h, e, he => by
      simp only [Disc.family, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨(by tsimp), h⟩
      · exact Body.family_sub b h.1 e he
  | .local p (some l) b, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨rfl, h⟩
      · exact Body.family_sub b h.1 e' he'
  | .wrap p X chi d, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨rfl, h⟩
      · obtain ⟨a1, a2⟩ := Disc.family_sub d h.1 e' he'
        exact ⟨by rw [Term.sub_append _ _ _ (d.term K) (by tsimp), a1], a2⟩
  | .bend x, h, e, he => by
      simp only [Disc.family, List.mem_singleton] at he
      subst he; exact ⟨rfl, h⟩
  | .pairing d L Y R pp, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨rfl, h⟩
      · exact Disc.family_sub d h.1 e' he'
  | .bendFront q d x, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨rfl, h⟩
      · exact Disc.family_sub d h.1 e' he'

theorem Body.family_sub : ∀ b : Body W A, b.Valid K → ∀ e ∈ b.family, (b.term K).sub e.2 = some (e.1.term K) ∧
    e.1.Valid K
  | .nil, _, e, he => by simp [Body.family] at he
  | .disc d r, h, e, he => by
      simp only [Body.family, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · exact Disc.family_sub d h.1 e' he'
      · exact Body.family_sub r h.2 e' he'
  | .leg _ r, h, e, he => by
      simp only [Body.family, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact Body.family_sub r h e' he'
end

mutual
theorem Disc.family_length : ∀ Δ : Disc W A, Δ.Valid K → Δ.family.length + 1 ≤ 2 * (Δ.term K).atoms
  | .local p none b, h => by
      have := Body.family_length b h.1
      have h2 := h.2.2.2
      simp only [Disc.family, List.length_cons, Disc.term]
      omega
  | .local p (some l) b, h => by
      have := Body.family_length b h.1
      have h2 := h.2.2.2.2.2
      simp only [Disc.family, List.length_cons, List.length_map, Disc.term, Term.atoms]
      omega
  | .wrap p X chi d, h => by
      have := Disc.family_length d h.1
      simp only [Disc.family, List.length_cons, List.length_map, Disc.term, Term.atoms]
      omega
  | .bend x, _ => by simp [Disc.family, Disc.term, Term.atoms]
  | .pairing d L Y R pp, h => by
      have := Disc.family_length d h.1
      simp only [Disc.family, List.length_cons, List.length_map, Disc.term, Term.atoms]
      omega
  | .bendFront q d x, h => by
      have := Disc.family_length d h.1
      simp only [Disc.family, List.length_cons, List.length_map, Disc.term, Term.atoms]
      omega

theorem Body.family_length : ∀ b : Body W A, b.Valid K → b.family.length + b.discs ≤ 2 * (b.term K).atoms
  | .nil, _ => by simp [Body.family, Body.discs, Body.term, Term.atoms]
  | .disc d r, h => by
      have := Disc.family_length d h.1
      have := Body.family_length r h.2
      simp only [Body.family, List.length_append, List.length_map, Body.discs, Body.term, Term.atoms]
      omega
  | .leg _ r, h => by
      have := Body.family_length r h
      simp only [Body.family, List.length_map, Body.discs, Body.term, Term.atoms]
      omega
end

/-- **The number of the discs** (Lemma 14.43): the family of a disc has fewer than twice as many discs
as its term has parts. -/
theorem Disc.card_family_le (Δ : Disc W A) (h : Δ.Valid K) : Δ.family.length < 2 * (Δ.term K).atoms := by
  have := Disc.family_length K Δ h
  omega

/-- **Nested or disjoint**: of two positions in a composite, one is a prefix of the other, or they part
at a node. -/
theorem nested_or_disjoint : ∀ p q : List Step, p <+: q ∨ q <+: p ∨
    ∃ (r s t : List Step) (a b : Step), a ≠ b ∧ p = r ++ a :: s ∧ q = r ++ b :: t
  | [], q => .inl (List.nil_prefix)
  | p, [] => .inr (.inl (List.nil_prefix))
  | a :: p, b :: q => by
      by_cases hab : a = b
      · subst hab
        rcases nested_or_disjoint p q with h | h | ⟨r, s, t, c, d, hcd, hp, hq⟩
        · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact .inr (.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        · exact .inr (.inr ⟨a :: r, s, t, c, d, hcd, by simp [hp], by simp [hq]⟩)
      · exact .inr (.inr ⟨[], p, q, a, b, hab, rfl, rfl⟩)

end SymPlGH.Paper.Section14Composite
