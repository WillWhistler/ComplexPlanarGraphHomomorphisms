module

public import SymPlGH.Even.Direct.Core.CoreExpr
public import SymPlGH.Even.Direct.IslandEnlarged

/-!
# The tokens of the enlarged recipe of an island owner

Lemma 14.22 (the enlarged tree, with the maps `t̃_j` applied in order) and
Lemma 14.23. When the labels of the five kinds of coupon do not depend on the words of the shapes
(one label for the strip coupons, one for the leaf coupons, one for the unit and one for the split of the enlarged COPY,
and one for the closure of the chart), the postfix tokens of the enlarged recipe of an island owner (`islandJE`) are, in
closed form, maps over the grafts and the strips of the tree: an enlarged chain is the tokens before each strip in
order, the tokens of its leaf, and the tokens after each strip in reverse order (`serialize_enlargedBranch`); the
enlarged COPY of the legs is, for every graft, the split before it unless it is the last, then its chain, and at the end
a tensor and a composite for every split (`serialize_enlargedComb`, `combToks_eq`); and the recipe adds the closure and
the unit of the COPY around them (`serialize_islandJE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record SymPlGH.Record.Direct

/-- The tensor token. -/
abbrev tensorTok : Token := (5, 0, 0, 0)
/-- The composite token. -/
abbrev compTok : Token := (4, 0, 0, 0)

variable (ta : TreeAddrs) (ea : EnlargedAddrs)

/-- The tokens of the enlarged chain of the graft `j` before the rest of the chain at its strip `k`: the strip coupon
on the enlarged port and the identity of the first `Y` part. -/
def preToks (slL j k : ℕ) : List Token := [(0, slL, ea.leg, ea.stripOut j k), (1, ta.yFirst j k, 0, 0)]

/-- The tokens of the enlarged chain of the graft `j` after the rest of the chain at its strip `k`: the identity of
the last `Y` part, two tensors and the composite. -/
def postToks (j k : ℕ) : List Token := [(1, ta.yLast j k, 0, 0), tensorTok, tensorTok, compTok]

/-- The tokens of the enlarged leaf of the graft `j` with the decoder `dec`. -/
def leafToks (dlL dec j : ℕ) : List Token :=
  [(1, ta.dualStrand, 0, 0), (0, dec, ta.empty, ta.decWord j), (1, ta.dualStrand, 0, 0), tensorTok,
    (1, ta.input j, 0, 0), (3, ta.dualStrand, 0, 0), (1, ta.empty, 0, 0), tensorTok, tensorTok, compTok,
    (1, ta.strand, 0, 0), tensorTok, tensorTok, (0, dlL, ea.leafIn j, ta.input j), compTok]

/-- The tokens of the enlarged chain of a graft from its strip `k` on. -/
def chainToks (slL dlL dec j k : ℕ) (links : List StripLink) : List Token :=
  (links.mapIdx fun i _ => preToks ta ea slL j (k + i)).flatten ++
    (leafToks ta ea dlL dec j ++ (links.mapIdx fun i _ => postToks ta j (k + i)).reverse.flatten)

/-- The token of the split of an enlarged leg. -/
abbrev dpTok (dpL : ℕ) : Token := (0, dpL, ea.leg, ea.leg2)

/-- The tokens of the enlarged COPY of the legs from the graft `j` on. -/
def combToks (slL dlL dpL : ℕ) : ℕ → List GraftedDecoder → List Token
  | _, [] => [(1, ta.empty, 0, 0)]
  | j, [g] => chainToks ta ea slL dlL g.decoder j 0 g.links
  | j, g :: g' :: gs => dpTok ea dpL :: (chainToks ta ea slL dlL g.decoder j 0 g.links ++
      (combToks slL dlL dpL (j + 1) (g' :: gs) ++ [tensorTok, compTok]))

/-- **The tokens of the enlarged COPY of the legs in closed form**: for every graft, the split unless it is the last,
then its chain; at the end a tensor and a composite for every split. -/
theorem combToks_eq (slL dlL dpL : ℕ) : ∀ (j : ℕ) (gs : List GraftedDecoder), gs ≠ [] →
    combToks ta ea slL dlL dpL j gs =
      (gs.mapIdx fun i g => (if i + 1 < gs.length then [dpTok ea dpL] else []) ++
        chainToks ta ea slL dlL g.decoder (j + i) 0 g.links).flatten ++
        (List.replicate (gs.length - 1) [tensorTok, compTok]).flatten
  | _, [], h => absurd rfl h
  | j, [g], _ => by simp [combToks]
  | j, g :: g' :: gs, _ => by
      rw [combToks, combToks_eq slL dlL dpL (j + 1) (g' :: gs) (List.cons_ne_nil _ _)]
      have e : List.mapIdx (fun i g'' => (if i + 1 < (g :: g' :: gs).length then [dpTok ea dpL] else []) ++
            chainToks ta ea slL dlL g''.decoder (j + i) 0 g''.links) (g :: g' :: gs) =
          ([dpTok ea dpL] ++ chainToks ta ea slL dlL g.decoder j 0 g.links) ::
            List.mapIdx (fun i g'' => (if i + 1 < (g' :: gs).length then [dpTok ea dpL] else []) ++
              chainToks ta ea slL dlL g''.decoder (j + 1 + i) 0 g''.links) (g' :: gs) := by
        refine List.mapIdx_cons.trans (congrArg₂ List.cons (by simp) (congrArg (List.mapIdx · (g' :: gs))
          (funext fun i => funext fun g'' => ?_)))
        simp only [List.length_cons, Nat.add_lt_add_iff_right, show j + (i + 1) = j + 1 + i by omega]
      rw [e]
      simp only [List.flatten_cons, List.length_cons, Nat.add_sub_cancel, List.replicate_succ', List.flatten_append,
        List.flatten_nil, List.append_nil, List.cons_append, List.singleton_append, List.nil_append,
        List.append_assoc]

variable (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)

/-- **The tokens of an enlarged leaf.** -/
theorem serialize_enlargedLeaf {dlL : ℕ} (hdl : ∀ Z, lab (.dl A Z) = dlL) (dec j : ℕ) :
    (ta.enlargedLeaf ea ws lab A dec j).serialize = leafToks ta ea dlL dec j := by
  simp [TreeAddrs.enlargedLeaf, TreeAddrs.decoderStep, Expr.serialize, hdl, leafToks]

/-- **The tokens of an enlarged chain**: before each strip in order, the leaf, after each strip in reverse order. -/
theorem serialize_enlargedBranch {slL dlL : ℕ} (hsl : ∀ Y, lab (.sl A Y) = slL) (hdl : ∀ Z, lab (.dl A Z) = dlL)
    (dec j : ℕ) : ∀ (k : ℕ) (links : List StripLink),
    (ta.enlargedBranch ea ws lab A dec j k links).serialize = chainToks ta ea slL dlL dec j k links
  | _, [] => by simp [TreeAddrs.enlargedBranch, chainToks, serialize_enlargedLeaf ta ea ws lab A hdl]
  | k, l :: rest => by
      have ih := serialize_enlargedBranch hsl hdl dec j (k + 1) rest
      have h1 : (fun (i : ℕ) (_ : StripLink) => preToks ta ea slL j (k + (i + 1))) =
          fun i _ => preToks ta ea slL j (k + 1 + i) := by
        funext i _
        rw [show k + (i + 1) = k + 1 + i by omega]
      have h2 : (fun (i : ℕ) (_ : StripLink) => postToks ta j (k + (i + 1))) =
          fun i _ => postToks ta j (k + 1 + i) := by
        funext i _
        rw [show k + (i + 1) = k + 1 + i by omega]
      rw [TreeAddrs.enlargedBranch]
      simp only [Expr.serialize, ih, chainToks, List.mapIdx_cons, h1, h2, Nat.add_zero, List.flatten_cons,
        List.reverse_cons, List.flatten_append, List.flatten_nil, List.append_nil, List.append_assoc]
      simp only [preToks, postToks, hsl, List.cons_append, List.nil_append, List.singleton_append, tensorTok,
        compTok]

/-- **The tokens of the enlarged COPY of the legs**: the split before every graft but the last, the chains, then a
tensor and a composite for every split. -/
theorem serialize_enlargedComb {slL dlL dpL : ℕ} (hsl : ∀ Y, lab (.sl A Y) = slL) (hdl : ∀ Z, lab (.dl A Z) = dlL)
    (hdp : lab (.dp A) = dpL) : ∀ (j : ℕ) (gs : List GraftedDecoder),
    (ta.enlargedComb ea ws lab A j gs).serialize = combToks ta ea slL dlL dpL j gs
  | _, [] => by simp [TreeAddrs.enlargedComb, combToks, Expr.serialize]
  | j, [g] => by
      simp [TreeAddrs.enlargedComb, combToks, serialize_enlargedBranch ta ea ws lab A hsl hdl]
  | j, g :: g' :: gs => by
      simp only [TreeAddrs.enlargedComb, Expr.serialize]
      rw [serialize_enlargedComb hsl hdl hdp (j + 1) (g' :: gs), serialize_enlargedBranch ta ea ws lab A hsl hdl]
      simp only [combToks, hdp, dpTok, tensorTok, compTok, List.singleton_append, List.cons_append,
        List.append_assoc, List.nil_append]

/-- The tokens of the enlarged recipe of an island owner. -/
def ownerToks (slL dlL cuL dpL clL : ℕ) (ad : IslandAddrs) (gs : List GraftedDecoder) : List Token :=
  (0, clL, ad.input, ea.root) :: (0, cuL, ea.root, ea.leg) :: (combToks ta ea slL dlL dpL 0 gs ++ [compTok, compTok])

/-- **The tokens of the enlarged recipe of an island owner.** -/
theorem serialize_islandJE {slL dlL cuL dpL clL : ℕ} (hsl : ∀ Y, lab (.sl A Y) = slL)
    (hdl : ∀ Z, lab (.dl A Z) = dlL) (hcu : lab (.cu A) = cuL) (hdp : lab (.dp A) = dpL) {chartL : ℕ}
    (hcl : ∀ N, lab (.cl A N chartL) = clL) (ad : IslandAddrs) (N : ℕ) (gs : List GraftedDecoder) :
    (islandJE ta ea ws lab A ad N chartL gs).serialize = ownerToks ta ea slL dlL cuL dpL clL ad gs := by
  simp only [islandJE, TreeAddrs.enlargedTree, Expr.serialize, serialize_enlargedComb ta ea ws lab A hsl hdl hdp,
    hcu, hcl, ownerToks, List.singleton_append, List.cons_append, List.append_assoc, List.nil_append]

end SymPlGH.Record.Direct.CoreProg
