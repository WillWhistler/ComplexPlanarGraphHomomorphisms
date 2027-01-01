module

public import SymPlGH.Paper.Section14CompositeNodes
public import SymPlGH.Paper.Section14DiscLinkedBalance
public import SymPlGH.Paper.Section14RecordPlusRunsChainSearch
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusValueNodes
public import SymPlGH.Paper.Section14RecordPlusCloseFold

/-!
# Locating wrapping cups in a compressed expression

A step into the right arm adds the number of leaves of the left arm.
A nested cup on a list of ports places its j-th cup two leaves per
preceding port after the initial offset. The path in the compressed
record and the path in the flattened disc have distinct origins.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Paths
open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- Follow a path in the compressed expression. -/
def compressedSub : CExpr S → List Step → Option (CExpr S)
  | t, [] => some t
  | .comp f _, .compL :: p => compressedSub f p
  | .comp _ g, .compR :: p => compressedSub g p
  | .tensor f _, .tens_l :: p => compressedSub f p
  | .tensor _ g, .tens_r :: p => compressedSub g p
  | _, _ :: _ => none

/-- First leaf of a subexpression at a valid path starting at offset o. -/
def compressedBase : CExpr S → List Step → ℕ → ℕ
  | _, [], o => o
  | .comp f _, .compL :: p, o => compressedBase f p o
  | .comp f g, .compR :: p, o => compressedBase g p (o + leafCount f)
  | .tensor f _, .tens_l :: p, o => compressedBase f p o
  | .tensor f g, .tens_r :: p, o => compressedBase g p (o + leafCount f)
  | _, _ :: _, o => o

end Paths

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- Every successful descent in a compressed expression locates the subtree
with all of its leaves, bands and joins. -/
theorem SitsAt.of_compressedSub {D c t : CExpr P.R.signature} {o : ℕ} {p : List Step}
    (h : SitsAt Cat ws D c o) (hp : compressedSub c p = some t) :
    SitsAt Cat ws D t (compressedBase c p o) := by
  induction p generalizing c o with
  | nil =>
      simp only [compressedSub, Option.some.injEq] at hp
      subst t
      simpa only [compressedBase] using h
  | cons s p ih =>
      cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp
      · exact ih h.comp_left hp
      · exact ih h.comp_right hp
      · exact ih h.tensor_left hp
      · exact ih h.tensor_right hp

/-- Flattening preserves the path down to the root of each subterm. -/
theorem compressedSub_flatten {t u : Term Letter (Piece P)} {p : List Step}
    (h : t.sub p = some u) :
    compressedSub (flatten Cat ws t) p = some (flatten Cat ws u) := by
  induction p generalizing t with
  | nil =>
      simp only [Term.sub, Option.some.injEq] at h
      subst u
      simp only [compressedSub]
  | cons s p ih =>
      cases s <;> cases t <;> simp only [Term.sub, reduceCtorEq] at h <;> exact ih h

/-- The empty identity still occupies a leaf. -/
theorem wrap_id_count (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ ps : List (ℕ × Bool), leafCount (Cat.idPorts ws ps) = max 1 ps.length
  | [] => rfl
  | [_] => rfl
  | a :: b :: ps => by
      simp only [PlusCatalogue.idPorts, leafCount]
      rw [wrap_id_count Cat ws (b :: ps)]
      simp only [List.length_cons]
      omega

/-- All cup leaves of a list of compressed ports have an explicit position.
A non-last cup is immediately followed by the identity on its port. -/
theorem cupPorts_leaf_pos (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (ps : List (ℕ × Bool)) (o j : ℕ) (q : ℕ × Bool), ps[j]? = some q →
      (o + 2 * j, CExpr.cup q) ∈ leavesFrom (Cat.cupPorts ws ps) o
  | [], _, _, _, h => by simp at h
  | [a], o, 0, q, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst q
      simp [PlusCatalogue.cupPorts, leavesFrom]
  | [a], o, j+1, q, h => by simp at h
  | a :: b :: ps, o, 0, q, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst q
      simp [PlusCatalogue.cupPorts, leavesFrom]
  | a :: b :: ps, o, j+1, q, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [PlusCatalogue.cupPorts, leavesFrom, List.mem_append, leafCount]
      refine .inr (.inr (.inl ?_))
      rw [show o + 2 * (j+1) = o + 1 + 1 + 2 * j by omega]
      exact cupPorts_leaf_pos Cat ws (b :: ps) (o + 1 + 1) j q h

/-- A cup at a port of a known subexpression has that very leaf in D. -/
theorem SitsAt.cupPorts_leaf {D : CExpr P.R.signature} {ps : List (ℕ × Bool)}
    {o j : ℕ} {q : ℕ × Bool} (h : SitsAt Cat ws D (Cat.cupPorts ws ps) o)
    (hq : ps[j]? = some q) : (o + 2 * j, CExpr.cup q) ∈ leavesFrom D 0 :=
  h.2.1 _ (cupPorts_leaf_pos Cat ws ps o j q hq)

/-- In a flattened wrap, the port identity precedes one cup per letter.
This is a position in the flattened disc itself. -/
theorem wrap_leaf_flatten {Δ : Disc Letter (Piece P)} (hv : Δ.Valid (plusKinds Cat ws))
    {p : List Step} {U X : Word} {χ : Term Letter (Piece P)} {d : Disc Letter (Piece P)}
    (hp : (Disc.wrap U X χ d, p) ∈ Δ.family) {j : ℕ} {a : Letter} (ha : X[j]? = some a) :
    let D := flatten Cat ws (Δ.term (plusKinds Cat ws))
    (compressedBase D p 0 + max 1 U.length + 2 * j, CExpr.cup (Cat.leafAddr ws a, false)) ∈
      leavesFrom D 0 := by
  have hs := (Disc.family_sub (plusKinds Cat ws) Δ hv _ hp).1
  have h : SitsAt Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws)))
      (flatten Cat ws ((Disc.wrap U X χ d).term (plusKinds Cat ws)))
      (compressedBase (flatten Cat ws (Δ.term (plusKinds Cat ws))) p 0) :=
    (subAt_self _).of_compressedSub (compressedSub_flatten hs)
  have hh := h.comp_left.tensor_right
  change SitsAt Cat ws _ (Cat.cupPorts ws (leafPorts Cat ws X))
      (_ + leafCount (Cat.idPorts ws (leafPorts Cat ws U))) at hh
  rw [wrap_id_count, show (leafPorts Cat ws U).length = U.length by simp [leafPorts]] at hh
  exact hh.cupPorts_leaf (by simp [leafPorts, List.getElem?_map, ha])

/-- Direct extraction from any subexpression of the real compressed record.
The subexpression may occur at several paths, each with its own base. -/
theorem cupPorts_leaf_plusD {K : RecordKit} {r : Record} {p : List Step} {ps : List (ℕ × Bool)}
    {j : ℕ} {q : ℕ × Bool}
    (hp : compressedSub (Record.plusD Cat K r) p = some (Cat.cupPorts r.program ps))
    (hq : ps[j]? = some q) :
    (compressedBase (Record.plusD Cat K r) p 0 + 2 * j, CExpr.cup q) ∈
      leavesFrom (Record.plusD Cat K r) 0 :=
  ((subAt_self (Cat := Cat) (wsr := r.program) _).of_compressedSub hp).cupPorts_leaf hq

/-- The index supplied to the occurrence key is within the actual expression. -/
theorem cup_leaf_lt {D : CExpr P.R.signature} {q : ℕ × Bool} {o : ℕ}
    (h : (o, CExpr.cup q) ∈ leavesFrom D 0) : o < leafCount D := by
  simpa using (leavesFrom_range D 0 _ h).2

section Nodes

variable {K : RecordKit} {r : Record} {i o : ℕ}

/-- A node of the record occurring at offset o in its actual expansion. -/
def WrapNodeAt (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (i o : ℕ) : Prop :=
  ∃ c, r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i = some c ∧
    SitsAt Cat r.program (Record.plusD Cat K r) c o

theorem WrapNodeAt.root {c : CExpr P.R.signature}
    (hc : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
      K r.rootNode = some c) : WrapNodeAt Cat K r r.rootNode 0 := by
  refine ⟨c, hc, ?_⟩
  change SitsAt Cat r.program
    ((r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
      K r.rootNode).getD _) c 0
  rw [hc]
  exact subAt_self _

theorem WrapNodeAt.of_path {c : CExpr P.R.signature} {p : List Step}
    (hc : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
      K i = some c) (hp : compressedSub (Record.plusD Cat K r) p = some c) :
    WrapNodeAt Cat K r i (compressedBase (Record.plusD Cat K r) p 0) :=
  ⟨c, hc, (subAt_self _).of_compressedSub hp⟩

/-- A rotated content starts with the cups of the dual ports. -/
theorem WrapNodeAt.rotate (h : WrapNodeAt Cat K r i o) {a n : ℕ}
    (hi : r.exprs[i]? = some (.rotate a n))
    {la c : List Item × List Item} (hla : r.exprLegs K a = some la)
    (hc : splitItems r.program n la.2 = some c) :
    SitsAt Cat r.program (Record.plusD Cat K r)
      (Cat.cupPorts r.program (dualPorts (Cat.ports r.program c.1))) o := by
  obtain ⟨t, ht, hs⟩ := h
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [plusAt_eq _ _ _ _ _ hi, he] at ht
  simp only [PlusCatalogue.nodePlus, hla, hc, Option.bind_some, Option.map_some, Option.bind_eq_some_iff,
    Option.some.injEq] at ht
  obtain ⟨x, _, rfl⟩ := ht
  exact hs.comp_left

/-- A rotated map places the identity on the two side strings before the cups. -/
theorem WrapNodeAt.rotMap (h : WrapNodeAt Cat K r i o) {tR tL a k : ℕ}
    (hi : r.exprs[i]? = some (.rotMap tR tL a k))
    {lR lL lJ cR cL cJ : List Item × List Item}
    (hR : r.exprLegs K tR = some lR) (hL : r.exprLegs K tL = some lL) (hJ : r.exprLegs K a = some lJ)
    (hj : splitItems r.program k lJ.2 = some cJ)
    (hr : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR)
    (hl : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL) :
    SitsAt Cat r.program (Record.plusD Cat K r)
      (Cat.cupPorts r.program (dualPorts (Cat.ports r.program cJ.1)))
      (o + max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length) := by
  obtain ⟨t, ht, hs⟩ := h
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [plusAt_eq _ _ _ _ _ hi, he] at ht
  simp only [PlusCatalogue.nodePlus, hR, hL, hJ, hj, hr, hl, Option.bind_some, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at ht
  obtain ⟨xR, _, xL, _, xJ, _, cLt, _, cRt, _, rfl⟩ := ht
  rw [← wrap_id_count Cat r.program]
  exact hs.comp_left.tensor_right

/-- A cup node remains one leaf even if its word has many letters. This
also locates the original bend when an insertion turns it into a wrap. -/
theorem WrapNodeAt.cup (h : WrapNodeAt Cat K r i o) {a : ℕ}
    (hi : r.exprs[i]? = some (.cup a)) :
    (o, CExpr.cup (Cat.flatAddr r.program a, false)) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
  obtain ⟨t, ht, hs⟩ := h
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [plusAt_eq _ _ _ _ _ hi, he] at ht
  simp only [PlusCatalogue.nodePlus, Option.some.injEq] at ht
  subst t
  exact hs.2.1 _ (by simp [leavesFrom])

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- A placed cup follows the child and an identity on the left items.
The child remains at the same offset. -/
theorem WrapNodeAt.placeCup (h : WrapNodeAt Cat K r i o) {p a n : ℕ}
    (hi : r.exprs[i]? = some (.placeCup p a n))
    {la c : List Item × List Item} (hla : r.exprLegs K a = some la)
    (hc : splitItems r.program n la.2 = some c) :
    WrapNodeAt Cat K r a o ∧ ∃ x, r.plusAt Cat (rleg) K a = some x ∧
      (o + leafCount x + max 1 (Cat.ports r.program c.1).length, CExpr.cup (Cat.flatAddr r.program p, false)) ∈
        leavesFrom (Record.plusD Cat K r) 0 := by
  obtain ⟨t, ht, hs⟩ := h
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [plusAt_eq _ _ _ _ _ hi, he] at ht
  simp only [PlusCatalogue.nodePlus, hla, hc, Option.bind_some, Option.map_some, Option.bind_eq_some_iff,
    Option.some.injEq] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  split_ifs at hx
  refine ⟨⟨x, hx, hs.comp_left⟩, x, hx, ?_⟩
  rw [← wrap_id_count Cat r.program]
  exact hs.comp_right.tensor_right.tensor_left.2.1 _ (by simp [leavesFrom])

/-- Every standard leg is a single compressed leaf. -/
private theorem readsAt_std_count (Cat : PlusCatalogue P) (ws : WordProgram)
    (sel starts : ℕ → ℕ → ℕ → Bool) (i j n : ℕ) (u : Word) :
    leafCount (Cat.readsAt ws (Cat.stdLegS ws sel starts i j) n u) = u.length + 1 := by
  induction u generalizing n with
  | nil => rfl
  | cons a u ih =>
      rw [PlusCatalogue.readsAt, leafCount, ih]
      have h : leafCount (Cat.stdLegS ws sel starts i j n a) = 1 := by
        unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
        split_ifs <;> rfl
      rw [h, List.length_cons]
      omega

private theorem occAt_std_count {sel starts : ℕ → ℕ → ℕ → Bool} {j : ℕ}
    {k : Option (Fin P.R.signature.coupons)} {u v : Word} {c : CExpr P.R.signature}
    (h : Cat.occAt ws (Cat.stdLegS ws sel starts) i j k u v = some c) :
    leafCount c = u.length + v.length + 3 := by
  obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [PlusCatalogue.wrapOcc, leafCount, readsAt_std_count]
  omega

/-- A detached subtree with its actual tensor counter and initial leaf. -/
def WrapTreeAt (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (i : ℕ) (s : Bool) (t : RTree) (j o : ℕ) : Prop :=
  ∃ tm, Cat.treeMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    i s t j = some tm ∧ SitsAt Cat r.program (Record.plusD Cat K r) tm.1 o

/-- The inclusion, the identity of the colour and the one-leg tensor
precede the subtree in a detached expression. -/
theorem WrapNodeAt.detached (h : WrapNodeAt Cat K r i o) {t : RTree} {w : ℕ}
    (hi : r.exprs[i]? = some (.detached t w)) {m : Letter}
    (hm : (K.detached t r.program w).src = [m]) :
    WrapTreeAt Cat K r i (Cat.side m) t 2 (o + (Cat.wl m).length + 10) := by
  obtain ⟨c, hc, hs⟩ := h
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [plusAt_eq _ _ _ _ _ hi, he] at hc
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨incl, hi, one, ho, tm, htm, two, _, l, _, rfl⟩ := hc
  refine ⟨tm, htm, ?_⟩
  have htm' := hs.comp_right.comp_left.tensor_right.tensor_left.comp_right
  have hi' := occAt_std_count hi
  have ho' := occAt_std_count ho
  simp only [hi', ho', leafCount, List.length_cons, List.length_nil] at htm'
  exact htm'

variable {s : Bool} {j : ℕ} {t : RTree}

/-- In the actual crossing there is one leading identity, then the cup.
The inner subtree starts after two leaves, thirteen crossing leaves and
one more identity. -/
private theorem crossing_offsets {Y Yd : ℕ × Bool} {x D : CExpr P.R.signature}
    (h : SitsAt Cat ws D
      (.comp (.tensor (.identity (Cat.colourPort ws s false)) (.cup Y))
        (.comp (.tensor (Cat.crossRight ws s false [Y]) (.identity Yd))
          (.tensor (.identity Y) (.tensor x (.identity Yd))))) o) :
    (o + 1, CExpr.cup Y) ∈ leavesFrom D 0 ∧ SitsAt Cat ws D x (o + 16) := by
  refine ⟨h.comp_left.tensor_right.2.1 _ (by simp [leavesFrom, leafCount]), ?_⟩
  exact h.comp_right.comp_right.tensor_right.tensor_left

/-- The original compressed cup for a tree crossing, before any splitting
of its port into blocks by the disc construction. -/
theorem WrapTreeAt.crossing {key a : ℕ} {inv : Bool}
    (h : WrapTreeAt Cat K r i s (.crossing key a inv t) j o) :
    (o + 1, CExpr.cup (Cat.flatAddr r.program a, !inv)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧
      WrapTreeAt Cat K r i s t j (o + 16) := by
  obtain ⟨tm, htm, hs⟩ := h
  simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at htm
  obtain ⟨cj, hc, rfl⟩ := htm
  obtain ⟨hl, ht⟩ := crossing_offsets hs
  refine ⟨?_, cj, hc, ht⟩
  cases inv <;> exact hl

/-- The position in the compressed expression of a readout with remaining
absorbed crossings. -/
def WrapReadAt (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (i : ℕ) (s : Bool) (k d p j o : ℕ) : Prop :=
  ∃ x, Cat.readoutMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    i s k d p j = some x ∧ SitsAt Cat r.program (Record.plusD Cat K r) x o

theorem WrapTreeAt.readout {key k p d : ℕ}
    (h : WrapTreeAt Cat K r i s (.readout key k p d) j o) :
    WrapReadAt Cat K r i s k d p j o := by
  obtain ⟨tm, htm, hs⟩ := h
  simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at htm
  obtain ⟨x, hx, rfl⟩ := htm
  exact ⟨x, hx, hs⟩

theorem WrapReadAt.step {k p d a b : ℕ} (h : WrapReadAt Cat K r i s k (d+1) p j o)
    (hab : readoutSplit r.program p = some (a,b)) :
    (o + 1, CExpr.cup (Cat.flatAddr r.program a, true)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧
      WrapReadAt Cat K r i s k d b j (o + 16) := by
  obtain ⟨x, hx, hs⟩ := h
  simp only [PlusCatalogue.readoutMap, hab, Option.bind_some, Option.map_eq_some_iff] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨hl, ht⟩ := crossing_offsets hs
  exact ⟨hl, z, hz, ht⟩

/-- A forest position in the actual expansion, including the counter
after its final tree. -/
def WrapForestAt (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (i : ℕ) (s : Bool) (ts : RForest) (j o : ℕ) : Prop :=
  ∃ tm, Cat.forestMap r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    i s ts j = some tm ∧ SitsAt Cat r.program (Record.plusD Cat K r) tm.1 o

theorem WrapTreeAt.equality {ts : RForest} (h : WrapTreeAt Cat K r i s (.equality ts) j o) :
    WrapForestAt Cat K r i s ts j o := by
  simpa only [WrapTreeAt, PlusCatalogue.treeMap, WrapForestAt] using h

theorem WrapForestAt.single (h : WrapForestAt Cat K r i s (.cons t .nil) j o) :
    WrapTreeAt Cat K r i s t j o := by
  simpa only [WrapForestAt, PlusCatalogue.forestMap, WrapTreeAt] using h

/-- A duplication has six leaves. In the expression for the forest the
remaining trees come before the first tree. -/
theorem WrapForestAt.cons {t' : RTree} {ts : RForest}
    (h : WrapForestAt Cat K r i s (.cons t (.cons t' ts)) j o) :
    ∃ tj rj, Cat.treeMap r.program (rleg) i s t (j+1) = some tj ∧
      Cat.forestMap r.program (rleg) i s (.cons t' ts) tj.2 = some rj ∧
      WrapForestAt Cat K r i s (.cons t' ts) tj.2 (o + 6) ∧
      WrapTreeAt Cat K r i s t (j+1) (o + 6 + leafCount rj.1) := by
  obtain ⟨tm, htm, hs⟩ := h
  simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at htm
  obtain ⟨dup, hd, tj, ht, rj, hr, rfl⟩ := htm
  have h6 : leafCount dup = 6 := occAt_std_count hd
  have h' := hs.comp_right
  rw [h6] at h'
  exact ⟨tj, rj, ht, hr, ⟨rj, hr, h'.tensor_left⟩, ⟨tj, ht, h'.tensor_right⟩⟩

/-- The path to a named child whose expansion is kept intact in the
compressed expression. For a rotated map the form itself is kept, while
the two side maps may be replaced by transport expressions. -/
inductive WrapChild : ENode → ℕ → List Step → Prop
  | juxtL {a b : ℕ} : WrapChild (.juxt a b) a [.tens_l]
  | juxtR {a b : ℕ} : WrapChild (.juxt a b) b [.tens_r]
  | mtensorL {a b : ℕ} : WrapChild (.mtensor a b) a [.tens_l]
  | mtensorR {a b : ℕ} : WrapChild (.mtensor a b) b [.tens_r]
  | mcompL {a b : ℕ} : WrapChild (.mcomp a b) a [.compL]
  | mcompR {a b : ℕ} : WrapChild (.mcomp a b) b [.compR]
  | applyL {a b : ℕ} : WrapChild (.apply b a) a [.compL]
  | applyR {a b : ℕ} : WrapChild (.apply b a) b [.compR]
  | placeCup {p a n : ℕ} : WrapChild (.placeCup p a n) a [.compL]
  | rotate {a k : ℕ} : WrapChild (.rotate a k) a [.compR, .compL, .tens_r, .tens_l]
  | close {a n p : ℕ} : WrapChild (.close a n p) a [.compL]
  | scalar {c a : ℕ} : WrapChild (.scalar c a) a []
  | bend {a k : ℕ} : WrapChild (.bend a k) a [.compR, .tens_r]
  | rotMap {tR tL a k : ℕ} : WrapChild (.rotMap tR tL a k) a [.compR, .compR, .compL, .tens_r, .tens_l]

/-- The child paths in the table follow the defining equations of nodePlus. -/
theorem WrapChild.sub {a : ℕ} {E : ENode} {p : List Step} (h : WrapChild E a p)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {legs : ℕ → Option (List Item × List Item)}
    {env : ℕ → Option (CExpr P.R.signature)} {c : CExpr P.R.signature}
    (hc : Cat.nodePlus ws leg K legs env i E = some c) :
    ∃ x, env a = some x ∧ compressedSub c p = some x := by
  cases h <;> simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  case scalar => exact ⟨c, hc, by simp [compressedSub]⟩
  case rotMap =>
    obtain ⟨xR, _, xL, _, xJ, hJ, lR, _, lL, _, lJ, _, cJ, _, cR, _, cL, _, cLt, _, cRt, _, rfl⟩ := hc
    exact ⟨xJ, hJ, by simp only [compressedSub]⟩
  case close =>
    obtain ⟨x, hx, la, _, c, _, d, _, rfl⟩ := hc
    exact ⟨x, hx, by simp only [compressedSub]⟩
  case placeCup | rotate | bend =>
    obtain ⟨x, hx, la, _, c, _, rfl⟩ := hc
    exact ⟨x, hx, by simp only [compressedSub]⟩
  all_goals
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    first | exact ⟨x, hx, by simp only [compressedSub]⟩ | exact ⟨y, hy, by simp only [compressedSub]⟩

/-- Concatenation of two valid compressed paths. -/
theorem compressedSub_append {c x : CExpr P.R.signature} {p : List Step} (q : List Step)
    (hp : compressedSub c p = some x) : compressedSub c (p ++ q) = compressedSub x q := by
  induction p generalizing c with
  | nil =>
      simp only [compressedSub, Option.some.injEq] at hp
      subst x
      rfl
  | cons s p ih =>
      cases s <;> cases c <;> simp only [compressedSub, reduceCtorEq] at hp <;> exact ih hp

/-- A path of retained children from the record root. This keeps track of
the occurrence even when a node is used more than once. -/
inductive WrapPath (K : RecordKit) (r : Record) : ℕ → List Step → Prop
  | root : WrapPath K r r.rootNode []
  | child {i a : ℕ} {E : ENode} {p q : List Step} (prev : WrapPath K r i p)
      (hi : r.exprs[i]? = some E) (step : WrapChild E a q) : WrapPath K r a (p ++ q)

/-- Reading the actual expansion along the path yields precisely the
expansion of its last node. -/
theorem WrapPath.sub {p : List Step} (h : WrapPath K r i p) {t : CExpr P.R.signature}
    (ht : r.plusAt Cat (rleg) K r.rootNode = some t) :
    ∃ x, r.plusAt Cat (rleg) K i = some x ∧ compressedSub t p = some x := by
  induction h with
  | root => exact ⟨t, ht, by simp [compressedSub]⟩
  | child prev hi step ih =>
      obtain ⟨c, hc, hp⟩ := ih
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hi
      rw [plusAt_eq _ _ _ _ _ hi, he] at hc
      obtain ⟨x, hx, hx'⟩ := step.sub hc
      split_ifs at hx
      exact ⟨x, hx, (compressedSub_append _ hp).trans hx'⟩

/-- The offset in D⁺ is the sum of left-sibling leaf counts along the
compressed path. No relative position of an intermediate node is assumed. -/
theorem WrapPath.nodeAt {p : List Step} (h : WrapPath K r i p) {t : CExpr P.R.signature}
    (ht : r.plusAt Cat (rleg) K r.rootNode = some t) :
    WrapNodeAt Cat K r i (compressedBase (Record.plusD Cat K r) p 0) := by
  obtain ⟨x, hx, hp⟩ := h.sub ht
  refine WrapNodeAt.of_path hx ?_
  change compressedSub ((r.plusAt Cat (rleg) K r.rootNode).getD _) p = some x
  rw [ht]
  exact hp

/-- At a covered record the expansion at the root exists. The only path
data needed are the choices of children in the record. -/
theorem WrapPath.nodeAt_covered {p : List Step} (h : WrapPath K r i p)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K)
    (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length) :
    WrapNodeAt Cat K r i (compressedBase (Record.plusD Cat K r) p 0) := by
  obtain ⟨src, tgt, hlg, -, -, -⟩ := hwt r.rootNode hroot
  obtain ⟨c, hc, -⟩ := PlusCatalogue.typed_fold r K (rleg)
    (fun i j o a ha => PlusCatalogue.typed_stdLegS _ _ i j o a ha) hl hold hwt r.exprs [] [] 0 rfl rfl rfl hcov
    (fun j la h => by simp at h) r.rootNode (src, tgt) hlg
  exact h.nodeAt hc

/-- The n-th absorbed crossing of a readout contributes a cup at
o + 16 n + 1. Its compressed port is the first component at the n-th split. -/
theorem WrapReadAt.nth {k d a : ℕ} (h : WrapReadAt Cat K r i s k d a j o)
    {n : ℕ} (hn : n < d) :
    ∃ u v, readoutSplit r.program (peelNode r.program a n) = some (u,v) ∧
      (o + 16 * n + 1, CExpr.cup (Cat.flatAddr r.program u, true)) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
  induction n generalizing d a o with
  | zero =>
      cases d with
      | zero => omega
      | succ d =>
          obtain ⟨x, hx, hs⟩ := h
          have h' : WrapReadAt Cat K r i s k (d+1) a j o := ⟨x, hx, hs⟩
          simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff] at hx
          obtain ⟨⟨u,v⟩, huv, _⟩ := hx
          exact ⟨u,v,huv,(h'.step huv).1⟩
  | succ n ih =>
      cases d with
      | zero => omega
      | succ d =>
          obtain ⟨x, hx, hs⟩ := h
          have h' : WrapReadAt Cat K r i s k (d+1) a j o := ⟨x, hx, hs⟩
          simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff] at hx
          obtain ⟨⟨u,v⟩, huv, _⟩ := hx
          obtain ⟨u', v', hs', hl⟩ := ih (h'.step huv).2 (by omega)
          refine ⟨u', v', by simpa only [peelNode, huv] using hs', ?_⟩
          rw [show o + 16 * (n + 1) + 1 = o + 16 + 16 * n + 1 by omega]
          exact hl

end Nodes


end SymPlGH.Paper.Section14Composite
