module

public import SymPlGH.Even.Direct.CompactOracle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoMemoSegs

/-!
# Read cups and caps split at the letter midpoint

See Section 9.

A value at a read cap lists the genuine duals of its segments, then the segments; a value at a read cup the segments,
then their duals. The two halves have one number of letters, but they may cut the port word into different runs, so
the halves are found by letters, not by references. A reference `(i, g, b)` counts the letters of its node `i`. The
letter midpoint of a term is the number of its references within the first half of their letters (`midRefs`); the
keys of the segments of a read cap are the references after it (`capMidKeys`), those of a read cup the references
before it (`cupMidKeys`), each in the other orientation, as the keys `capSegKeys`, `cupSegKeys` of the read caps and
cups. The cap and cup lists of these keys (`capNorm`, `cupNorm`) have them as their keys (`capSegKeys_capNorm`,
`cupSegKeys_cupNorm`).

When the references of a term are two lists with one number of letters, no reference of the first on an empty node,
the midpoint is the length of the first list (`midRefs_of_halves`), so the keys are the second list
(`capMidKeys_of_halves`) or the first (`cupMidKeys_of_halves`); a cap or cup list on nonempty nodes is its own split
(`capMidKeys_capSegs`, `cupMidKeys_cupSegs`). The split reads only the nodes of the references: it commutes with the
members (`capNorm_map`, `cupNorm_map`) and with a program placed after another (`capNorm_shiftRefs`,
`cupNorm_shiftRefs`).

A value at a strip table node is split the same way into the concatenation of its references before the midpoint and
of those after it (`refsCat`, `stripNorm`); a value with no references is kept. The split keeps the references in
order (`refs_stripNorm`) and commutes with the members and with a program placed after another (`stripNorm_map`,
`stripNorm_shiftRefs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The split -/

section Split

variable {G : Type}

/-- **The number of references within the first `n` letters** of a list of references, the reference `(i, g, b)`
counting the `len i` letters of its node: the references are taken while letters remain. -/
def refsWithin (len : ℕ → ℕ) : ℕ → List (ℕ × G × Bool) → ℕ
  | _, [] => 0
  | n, r :: rs => if n = 0 then 0 else refsWithin len (n - len r.1) rs + 1

/-- **The letter midpoint of a term**: the number of its references within the first half of their letters. -/
def midRefs (len : ℕ → ℕ) (σ : DecoSel R G) : ℕ :=
  refsWithin len ((σ.refs.map fun r => len r.1).sum / 2) σ.refs

/-- **The keys of the segments of a read cap at the letter midpoint**: the references after it, each in the other
orientation. -/
def capMidKeys (len : ℕ → ℕ) (σ : DecoSel R G) : List (ℕ × Bool × G) :=
  (σ.refs.drop (midRefs len σ)).map fun r => (r.1, !r.2.2, r.2.1)

/-- **The keys of the segments of a read cup at the letter midpoint**: the references before it, each in the other
orientation. -/
def cupMidKeys (len : ℕ → ℕ) (σ : DecoSel R G) : List (ℕ × Bool × G) :=
  (σ.refs.take (midRefs len σ)).map fun r => (r.1, !r.2.2, r.2.1)

/-- **A read cap value split at its letter midpoint**: the cap list of the keys of the references after it. -/
def capNorm (len : ℕ → ℕ) (σ : DecoSel R G) : DecoSel R G := capSegs (capMidKeys len σ)

/-- **A read cup value split at its letter midpoint**: the cup list of the keys of the references before it. -/
def cupNorm (len : ℕ → ℕ) (σ : DecoSel R G) : DecoSel R G := cupSegs (cupMidKeys len σ)

/-- **Two lists of references with the same numbers of letters, reference by reference, have one count within any
number of letters.** -/
theorem refsWithin_congr {G' : Type} {len len' : ℕ → ℕ} : ∀ (n : ℕ) {rs : List (ℕ × G × Bool)}
    {rs' : List (ℕ × G' × Bool)}, List.Forall₂ (fun r r' => len r.1 = len' r'.1) rs rs' →
      refsWithin len n rs = refsWithin len' n rs'
  | _, _, _, .nil => rfl
  | n, _, _, .cons (a := r) (b := r') h hs => by
      simp only [refsWithin, h, refsWithin_congr (n - len' r'.1) hs]

/-- **The first of two lists of references, none of it on an empty node, lies within its own letters.** -/
theorem refsWithin_append (len : ℕ → ℕ) : ∀ (xs ys : List (ℕ × G × Bool)), (∀ r ∈ xs, 0 < len r.1) →
    refsWithin len (xs.map fun r => len r.1).sum (xs ++ ys) = xs.length
  | [], ys, _ => by cases ys <;> simp [refsWithin]
  | r :: xs, ys, h => by
      have hr := h r List.mem_cons_self
      have ih := refsWithin_append len xs ys fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
      simp only [List.map_cons, List.sum_cons, List.cons_append, refsWithin, List.length_cons]
      split_ifs with h0
      · omega
      · rw [Nat.add_sub_cancel_left, ih]

/-- **The midpoint of two halves with one number of letters** is the length of the first, when no reference of the
first is on an empty node. -/
theorem midRefs_of_halves {len : ℕ → ℕ} {σ : DecoSel R G} {xs ys : List (ℕ × G × Bool)} (h : σ.refs = xs ++ ys)
    (hsum : (xs.map fun r => len r.1).sum = (ys.map fun r => len r.1).sum) (hpos : ∀ r ∈ xs, 0 < len r.1) :
    midRefs len σ = xs.length := by
  have e : ((σ.refs.map fun r => len r.1).sum / 2) = (xs.map fun r => len r.1).sum := by
    rw [h, List.map_append, List.sum_append, ← hsum]
    omega
  rw [midRefs, e, h]
  exact refsWithin_append len xs ys hpos

/-- **The keys of a read cap of two halves** are the references of the second half in the other orientation. -/
theorem capMidKeys_of_halves {len : ℕ → ℕ} {σ : DecoSel R G} {xs ys : List (ℕ × G × Bool)} (h : σ.refs = xs ++ ys)
    (hsum : (xs.map fun r => len r.1).sum = (ys.map fun r => len r.1).sum) (hpos : ∀ r ∈ xs, 0 < len r.1) :
    capMidKeys len σ = ys.map fun r => (r.1, !r.2.2, r.2.1) := by
  rw [capMidKeys, midRefs_of_halves h hsum hpos, h, List.drop_left' rfl]

/-- **The keys of a read cup of two halves** are the references of the first half in the other orientation. -/
theorem cupMidKeys_of_halves {len : ℕ → ℕ} {σ : DecoSel R G} {xs ys : List (ℕ × G × Bool)} (h : σ.refs = xs ++ ys)
    (hsum : (xs.map fun r => len r.1).sum = (ys.map fun r => len r.1).sum) (hpos : ∀ r ∈ xs, 0 < len r.1) :
    cupMidKeys len σ = xs.map fun r => (r.1, !r.2.2, r.2.1) := by
  rw [cupMidKeys, midRefs_of_halves h hsum hpos, h, List.take_left' rfl]

end Split

/-! ## The split along the members and the nodes -/

section Moves

variable {G G' : Type}

/-- The references of a term with its members mapped. -/
theorem refs_map_members (f : G → G') : ∀ σ : DecoSel R G,
    (σ.map f).refs = σ.refs.map fun r => (r.1, f r.2.1, r.2.2)
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [DecoSel.map, DecoSel.refs, refs_map_members f x, refs_map_members f y, List.map_append]
  | .dupRef _ _ _ _ => rfl

/-- The references of a term with its nodes moved. -/
theorem refs_shiftRefs_nodes (n : ℕ) : ∀ σ : DecoSel R G,
    (σ.shiftRefs n).refs = σ.refs.map fun r => (r.1 + n, r.2)
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by
      simp only [DecoSel.shiftRefs, DecoSel.refs, refs_shiftRefs_nodes n x, refs_shiftRefs_nodes n y,
        List.map_append]
  | .dupRef _ _ _ _ => rfl

/-- Mapping a selection keeps its middle references. -/
theorem midRefs_map (len : ℕ → ℕ) (f : G → G') (σ : DecoSel R G) : midRefs len (σ.map f) = midRefs len σ := by
  unfold midRefs
  rw [refs_map_members, List.map_map]
  exact refsWithin_congr _ (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl))

/-- Shifting references keeps the middle references, when the lengths shift with them. -/
theorem midRefs_shiftRefs {len len' : ℕ → ℕ} (n : ℕ) (hlen : ∀ i, len' (i + n) = len i) (σ : DecoSel R G) :
    midRefs len' (σ.shiftRefs n) = midRefs len σ := by
  unfold midRefs
  rw [refs_shiftRefs_nodes, List.map_map]
  have e : ((σ.refs.map ((fun r => len' r.1) ∘ fun r => (r.1 + n, r.2))).sum) = (σ.refs.map fun r => len r.1).sum := by
    simp only [Function.comp_def, hlen]
  rw [e]
  exact refsWithin_congr _ (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ => hlen _))

/-- Mapping a selection maps its cap midpoint keys. -/
theorem capMidKeys_map (len : ℕ → ℕ) (f : G → G') (σ : DecoSel R G) :
    capMidKeys len (σ.map f) = (capMidKeys len σ).map fun k => (k.1, k.2.1, f k.2.2) := by
  simp only [capMidKeys, midRefs_map, refs_map_members, List.map_drop, List.map_map, Function.comp_def]

/-- Mapping a selection maps its cup midpoint keys. -/
theorem cupMidKeys_map (len : ℕ → ℕ) (f : G → G') (σ : DecoSel R G) :
    cupMidKeys len (σ.map f) = (cupMidKeys len σ).map fun k => (k.1, k.2.1, f k.2.2) := by
  simp only [cupMidKeys, midRefs_map, refs_map_members, List.map_take, List.map_map, Function.comp_def]

/-- Shifting references shifts the cap midpoint keys. -/
theorem capMidKeys_shiftRefs {len len' : ℕ → ℕ} (n : ℕ) (hlen : ∀ i, len' (i + n) = len i) (σ : DecoSel R G) :
    capMidKeys len' (σ.shiftRefs n) = (capMidKeys len σ).map fun k => (k.1 + n, k.2) := by
  simp only [capMidKeys, midRefs_shiftRefs n hlen, refs_shiftRefs_nodes, List.map_drop, List.map_map,
    Function.comp_def]

/-- Shifting references shifts the cup midpoint keys. -/
theorem cupMidKeys_shiftRefs {len len' : ℕ → ℕ} (n : ℕ) (hlen : ∀ i, len' (i + n) = len i) (σ : DecoSel R G) :
    cupMidKeys len' (σ.shiftRefs n) = (cupMidKeys len σ).map fun k => (k.1 + n, k.2) := by
  simp only [cupMidKeys, midRefs_shiftRefs n hlen, refs_shiftRefs_nodes, List.map_take, List.map_map,
    Function.comp_def]

/-- A cap list with its members mapped is the cap list of the mapped segments. -/
theorem map_capSegs (f : G → G') (ks : List (ℕ × Bool × G)) :
    (capSegs (R := R) ks).map f = capSegs (ks.map fun k => (k.1, k.2.1, f k.2.2)) := by
  simp only [capSegs, DecoSel.map_catAll, List.map_append, List.map_map, List.map_reverse]
  rfl

/-- A cup list with its members mapped is the cup list of the mapped segments. -/
theorem map_cupSegs (f : G → G') (ks : List (ℕ × Bool × G)) :
    (cupSegs (R := R) ks).map f = cupSegs (ks.map fun k => (k.1, k.2.1, f k.2.2)) := by
  simp only [cupSegs, DecoSel.map_catAll, List.map_append, List.map_map, List.map_reverse]
  rfl

/-- Shifting references commutes with concatenation. -/
theorem shiftRefs_catAll (n : ℕ) : ∀ xs : List (DecoSel R G),
    (DecoSel.catAll xs).shiftRefs n = DecoSel.catAll (xs.map (·.shiftRefs n))
  | [] => rfl
  | x :: xs => by simp only [DecoSel.catAll, DecoSel.shiftRefs, List.map_cons, shiftRefs_catAll n xs]

/-- A cup list with its references moved is the cup list of the moved segments. -/
theorem shiftRefs_cupSegs (n : ℕ) (ks : List (ℕ × Bool × G)) :
    (cupSegs (R := R) ks).shiftRefs n = cupSegs (ks.map fun k => (k.1 + n, k.2)) := by
  simp only [cupSegs, shiftRefs_catAll, List.map_append, List.map_map, List.map_reverse]
  rfl

/-- Normalizing caps commutes with mapping. -/
theorem capNorm_map (len : ℕ → ℕ) (f : G → G') (σ : DecoSel R G) :
    capNorm len (σ.map f) = (capNorm len σ).map f := by
  rw [capNorm, capNorm, map_capSegs, capMidKeys_map]

/-- Normalizing cups commutes with mapping. -/
theorem cupNorm_map (len : ℕ → ℕ) (f : G → G') (σ : DecoSel R G) :
    cupNorm len (σ.map f) = (cupNorm len σ).map f := by
  rw [cupNorm, cupNorm, map_cupSegs, cupMidKeys_map]

/-- Normalizing cups commutes with shifting references. -/
theorem cupNorm_shiftRefs {len len' : ℕ → ℕ} (n : ℕ) (hlen : ∀ i, len' (i + n) = len i) (σ : DecoSel R G) :
    cupNorm len' (σ.shiftRefs n) = (cupNorm len σ).shiftRefs n := by
  rw [cupNorm, cupNorm, shiftRefs_cupSegs, cupMidKeys_shiftRefs n hlen]

/-- **The concatenation of a list of references**, each reference keeping its node, member and orientation. -/
def refsCat (rs : List (ℕ × G × Bool)) : DecoSel R G := DecoSel.catAll (rs.map fun r => .ref r.1 r.2.1 r.2.2)

/-- **The split of a strip value at the letter midpoint** (the strip nodes as the read caps): the
concatenation of its references within half of its letters, then of the others, every reference kept as it is; a
value without references kept. -/
def stripNorm (len : ℕ → ℕ) (σ : DecoSel R G) : DecoSel R G :=
  if σ.refs = [] then σ else .cat (refsCat (σ.refs.take (midRefs len σ))) (refsCat (σ.refs.drop (midRefs len σ)))

/-- The references of a concatenation of references are those references. -/
theorem refs_refsCat : ∀ rs : List (ℕ × G × Bool), (refsCat (R := R) rs).refs = rs
  | [] => rfl
  | r :: rs => by
      show [(r.1, r.2.1, r.2.2)] ++ (refsCat (R := R) rs).refs = r :: rs
      rw [refs_refsCat rs]
      rfl

/-- The split of a strip value keeps its references in order. -/
theorem refs_stripNorm (len : ℕ → ℕ) (σ : DecoSel R G) : (stripNorm len σ).refs = σ.refs := by
  unfold stripNorm
  split_ifs
  · rfl
  · show (refsCat (R := R) _).refs ++ (refsCat (R := R) _).refs = _
    rw [refs_refsCat, refs_refsCat, List.take_append_drop]

/-- Mapping concatenated references maps the references. -/
theorem map_refsCat (f : G → G') (rs : List (ℕ × G × Bool)) :
    (refsCat (R := R) rs).map f = refsCat (rs.map fun r => (r.1, f r.2.1, r.2.2)) := by
  simp only [refsCat, DecoSel.map_catAll, List.map_map]
  rfl

/-- Normalizing strips commutes with mapping. -/
theorem stripNorm_map (len : ℕ → ℕ) (f : G → G') (σ : DecoSel R G) :
    stripNorm len (σ.map f) = (stripNorm len σ).map f := by
  by_cases h : σ.refs = []
  · have h' : (σ.map f).refs = [] := by rw [refs_map_members, h, List.map_nil]
    simp only [stripNorm, h, h', ↓reduceIte]
  · have h' : σ.refs.map (fun r => (r.1, f r.2.1, r.2.2)) ≠ [] := fun h0 => h (List.map_eq_nil_iff.mp h0)
    simp only [stripNorm, h, h', ↓reduceIte, midRefs_map, refs_map_members, DecoSel.map, map_refsCat,
      List.map_take, List.map_drop]

/-- **The nodes of a program placed after another keep their lengths.** -/
theorem len_compactProg (S : SharedPositions R) (P : DecoProgram) (i : ℕ) :
    (compactProg S P).len (i + P.length) = S.extra.len i := by
  unfold DecoProgram.len compactProg
  rw [show i + P.length = P.length + i by omega, DecoProgram.word_append_shiftRefs]

end Moves

end SymPlGH.Record.Direct
