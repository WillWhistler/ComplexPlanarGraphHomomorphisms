module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Data.List.Nodup
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.List.Pairwise
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The ribbons of the program and their products (Section 14.10, Lemma 14.47)

Lemma 14.47 names every letter of a node of the program at every occurrence of the node
through polynomially many products of the lists of the leaves. This file sets out the data that its proof reads off
the diagram, and the products along the ribbons.

* The **program** (`RibbonDiagram.nodes`): the empty string, leaves (wires, one letter each), concatenations and duals.
  A child counts only when it is earlier (`RibbonDiagram.slotChild`): the slots of a concatenation are its two parts,
  the slot of a dual is its node read backwards.
* The **path of a node** (`RibbonDiagram.desc`): the ribbon of a node `Y` is a path, which consists of the own
  occurrences of `Y` and of one portion for each slot of a later node whose child is `Y`, the path of that node run
  through in one of its two directions (Lemma 14.47, "The path of a node contains the paths of its parents"). An
  occurrence is written as the chain of slots through which it is reached from an own occurrence (`Occ`);
  `RibbonDiagram.path` lists the occurrences of `Y` in the order of its ribbon.
* The **transitions** (`RibbonDiagram.trans`): between two consecutive pieces of a path the names change by the product of
  the lists of the discs whose edges are led through the band there, and their inverses ((NR1), (NR2) of Lemma 14.45);
  the list of a disc is the product of the lists of its inner discs and of leaves ((NR3), `RibbonDiagram.discs`).
* The **products** (`RibbonDiagram.r`, `RibbonDiagram.AV`, `RibbonDiagram.CV`, `RibbonDiagram.aOcc`): in any group, from the values of the
  lists of the leaves, the product `r` along the whole path of a node, the products at the first occurrence of each
  piece, and the bijection `aOcc` of every occurrence, computed node by node from the parents, never occurrence by
  occurrence.

The products at the two ends of a path are `1` and `r` (`RibbonDiagram.endsOK`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

/-! ## The program and the paths -/

/-- **A node of the program**: the empty string, a leaf (a wire, one letter), the concatenation of two nodes, or the
dual of a node; only earlier children count. -/
inductive PNode where
  | empty
  | leaf
  | cat (a b : ℕ)
  | dual (a : ℕ)
  deriving DecidableEq

/-- **A piece of the path of a node**: an own occurrence (a side of a crossing or a leg of a bend given by the node),
or the portion of the slot `c` of the concatenation `P`, run through backwards when `rev`. -/
inductive PathSeg where
  | own (o : ℕ)
  | portion (P c : ℕ) (rev : Bool)
  deriving DecidableEq

/-- **A factor of a list**: the list of a leaf of the tree, or of a disc. -/
inductive Atom where
  | leaf (ℓ : ℕ)
  | disc (d : ℕ)
  deriving DecidableEq

/-- **An occurrence of a node**: the slots through which it is reached, innermost first, and the own occurrence of the
last node reached. -/
abbrev Occ := List (ℕ × ℕ) × ℕ

/-- The part at the slot `c` of an occurrence of the concatenation `P`. -/
def partOcc (P c : ℕ) (x : Occ) : Occ := ((P, c) :: x.1, x.2)

/-- **The data that the proof of Lemma 14.47 reads off the diagram**, none of it depending on the labels: the program;
for every node the pieces of its path in the order of the ribbon and the factors of the transitions between consecutive
pieces; the factors of the list of every disc; and for every leaf of the program the end of its path to which the band
from the start of its run leads, with the factors of the transition along that band. -/
structure RibbonDiagram where
  nodes : List PNode
  desc : List (List PathSeg)
  trans : List (List (List (Atom × Bool)))
  discs : List (List (Atom × Bool))
  startEnd : List Bool
  startTr : List (List (Atom × Bool))

namespace RibbonDiagram

variable (D : RibbonDiagram)

/-- The number of nodes of the program. -/
def nNodes : ℕ := D.nodes.length

/-- The node `i` of the program. -/
def progNode (i : ℕ) : PNode := D.nodes.getD i .empty

/-- The pieces of the path of the node `Y`. -/
def descOf (Y : ℕ) : List PathSeg := D.desc.getD Y []

/-- The piece `k` of the path of `Y`. -/
def segOf (Y k : ℕ) : PathSeg := (D.descOf Y).getD k (.own 0)

/-- The factors of the transition after the piece `k` of the path of `Y`. -/
def transOf (Y k : ℕ) : List (Atom × Bool) := (D.trans.getD Y []).getD k []

/-- The factors of the list of the disc `d`. -/
def discOf (d : ℕ) : List (Atom × Bool) := D.discs.getD d []

/-- Whether the band from the start of the run of the leaf `Y` leads to the last end of its path. -/
def startEndOf (Y : ℕ) : Bool := D.startEnd.getD Y false

/-- The factors of the transition along the band from the start of the run of the leaf `Y`. -/
def startTrOf (Y : ℕ) : List (Atom × Bool) := D.startTr.getD Y []

/-- **The number of letters of a node.** -/
def len : ℕ → ℕ
  | i => match D.progNode i with
    | .empty => 0
    | .leaf => 1
    | .cat a b => (if h : a < i then len a else 0) + (if h : b < i then len b else 0)
    | .dual a => if h : a < i then len a else 0
termination_by i => i

/-- **The child at the slot `c` of a node**: the first (`0`) or the second (`1`) part of a concatenation, the node of a
dual (`0`); only an earlier child counts. -/
def slotChild (P c : ℕ) : Option ℕ :=
  match D.progNode P, c with
  | .cat a _, 0 => if a < P then some a else none
  | .cat _ b, 1 => if b < P then some b else none
  | .dual a, 0 => if a < P then some a else none
  | _, _ => none

/-- The occurrences of one piece, given the paths of the later nodes. -/
def segPath (pth : ℕ → List Occ) : PathSeg → List Occ
  | .own o => [([], o)]
  | .portion P c rv => if rv then ((pth P).map (partOcc P c)).reverse else (pth P).map (partOcc P c)

/-- **The path of a node**: its occurrences in the order of its ribbon. -/
def path : ℕ → List Occ
  | Y => (D.descOf Y).flatMap (segPath (fun P => if h : Y < P ∧ P < D.nNodes then path P else []))
termination_by Y => D.nNodes - Y
decreasing_by omega

/-- The paths of the nodes after `Y`. -/
def gp (Y P : ℕ) : List Occ := if Y < P ∧ P < D.nNodes then D.path P else []

theorem path_eq (Y : ℕ) : D.path Y = (D.descOf Y).flatMap (segPath (D.gp Y)) := by
  rw [path]; rfl

/-- **The key of a piece**: its own occurrence, or its slot. -/
def key : PathSeg → ℕ ⊕ (ℕ × ℕ)
  | .own o => .inl o
  | .portion P c _ => .inr (P, c)

/-- The place of a piece in the path of `Y`, by its key. -/
def segIdx (Y : ℕ) (k : ℕ ⊕ (ℕ × ℕ)) : ℕ := ((D.descOf Y).map key).idxOf k

/-! ## Products in a group -/

section Values

variable {M : Type*} [Group M] (lv : ℕ → M)

/-- A factor, inverted when its flag is set. -/
def fac (v : Atom → M) (x : Atom × Bool) : M := if x.2 then (v x.1)⁻¹ else v x.1

/-- The product of a list of factors, in its order. -/
def prodF (v : Atom → M) (l : List (Atom × Bool)) : M := (l.map (fac v)).prod

/-- **The list of a disc** ((NR3)): the product of its factors, the lists of leaves and of earlier discs. -/
def discV : ℕ → M
  | d => prodF (fun a => match a with
      | .leaf ℓ => lv ℓ
      | .disc e => if h : e < d then discV e else 1) (D.discOf d)
termination_by d => d

/-- The value of a factor. -/
def atomV : Atom → M
  | .leaf ℓ => lv ℓ
  | .disc d => D.discV lv d

/-- **The transition after the piece `k` of the path of `Y`.** -/
def trV (Y k : ℕ) : M := prodF (D.atomV lv) (D.transOf Y k)

/-- The transition along the band from the start of the run of a leaf. -/
def stTrV (Y : ℕ) : M := prodF (D.atomV lv) (D.startTrOf Y)

/-- **The products at the first occurrences of the pieces**: `1` at the first, and the transition after a piece times
the product along it at the next. -/
def startV (I T : ℕ → M) : ℕ → M
  | 0 => 1
  | k + 1 => T k * (I k * startV I T k)

/-- The product along a piece, given the products `rr` along the paths of the later nodes. -/
def innerV (rr : ℕ → M) : PathSeg → M
  | .own _ => 1
  | .portion P _ rv => if rv then (rr P)⁻¹ else rr P

/-- The correction of a piece: the inverse of the product of the parent at the first occurrence of the piece. -/
def corr (rr : ℕ → M) : PathSeg → M
  | .own _ => 1
  | .portion P _ rv => if rv then (rr P)⁻¹ else 1

/-- **The product along the whole path of a node.** -/
def r : ℕ → M
  | Y =>
    if (D.descOf Y).length = 0 then 1 else
      innerV (fun P => if h : Y < P ∧ P < D.nNodes then r P else 1) (D.segOf Y ((D.descOf Y).length - 1)) *
        startV (fun k => innerV (fun P => if h : Y < P ∧ P < D.nNodes then r P else 1) (D.segOf Y k)) (D.trV lv Y)
          ((D.descOf Y).length - 1)
termination_by Y => D.nNodes - Y
decreasing_by all_goals omega

/-- The products along the paths of the nodes after `Y`. -/
def rG (Y P : ℕ) : M := if Y < P ∧ P < D.nNodes then D.r lv P else 1

/-- The product along the piece `k` of the path of `Y`. -/
def IV (Y k : ℕ) : M := innerV (D.rG lv Y) (D.segOf Y k)

/-- **The product at the first occurrence of the piece `k`** of the path of `Y`. -/
def AV (Y k : ℕ) : M := startV (D.IV lv Y) (D.trV lv Y) k

/-- The product at the last occurrence of the piece `k`. -/
def EV (Y k : ℕ) : M := D.IV lv Y k * D.AV lv Y k

/-- **The factor of the piece `k`**: an occurrence of the parent with product `a` has, as an occurrence of `Y` in
that piece, the product `a * CV`. -/
def CV (Y k : ℕ) : M := corr (D.rG lv Y) (D.segOf Y k) * D.AV lv Y k

theorem r_eq (Y : ℕ) : D.r lv Y =
    if (D.descOf Y).length = 0 then 1 else D.EV lv Y ((D.descOf Y).length - 1) := by
  rw [r]; rfl

/-- **The bijection of an occurrence**, node by node through its slots. -/
def aOcc : ℕ → List (ℕ × ℕ) → ℕ → M
  | Y, [], o => D.AV lv Y (D.segIdx Y (.inl o))
  | Y, (P, c) :: s, o => aOcc P s o * D.CV lv Y (D.segIdx Y (.inr (P, c)))

end Values

/-! ## The conditions on the data -/

/-- **The conditions that the ribbons satisfy** (Lemma 14.47, "The ribbon is a path" and "The path of a node contains
the paths of its parents"): the pieces of the path of a node have distinct keys; a portion is the portion of a slot
whose child is the node, of a later node that occurs; every slot of a node that occurs has its portion in the path of
its child, when the child has a letter. -/
structure PathsWF : Prop where
  nodup : ∀ Y, ((D.descOf Y).map key).Nodup
  portion : ∀ Y P c rv, PathSeg.portion P c rv ∈ D.descOf Y →
    Y < P ∧ P < D.nNodes ∧ D.descOf P ≠ [] ∧ D.slotChild P c = some Y
  cover : ∀ P c ch, P < D.nNodes → D.descOf P ≠ [] → D.slotChild P c = some ch → 0 < D.len ch →
    ∃ rv, PathSeg.portion P c rv ∈ D.descOf ch

end RibbonDiagram

/-! ## Lists -/

theorem head?_flatMap_of_ne {α β : Type*} (f : α → List β) (l : List α) (h0 : 0 < l.length) (hf : f l[0] ≠ []) :
    (l.flatMap f).head? = (f l[0]).head? := by
  cases l with
  | nil => simp at h0
  | cons a l =>
    simp only [List.getElem_cons_zero] at hf ⊢
    rw [List.flatMap_cons, List.head?_append]
    cases h : f a with
    | nil => exact absurd h hf
    | cons b bs => rfl

theorem getLast?_flatMap_of_ne {α β : Type*} (f : α → List β) (l : List α) (h0 : 0 < l.length)
    (hf : f l[l.length - 1] ≠ []) : (l.flatMap f).getLast? = (f l[l.length - 1]).getLast? := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos h0
  have hl : l[l.length - 1] = l.getLast hne := by rw [List.getLast_eq_getElem]
  rw [hl] at hf ⊢
  conv_lhs => rw [← List.dropLast_concat_getLast hne]
  rw [List.flatMap_append, List.getLast?_append, List.flatMap_singleton]
  cases h : (f (l.getLast hne)).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hf
  | some b => rfl

namespace RibbonDiagram

variable {D : RibbonDiagram}

/-! ## The pieces of a path -/

theorem segOf_eq {Y k : ℕ} (hk : k < (D.descOf Y).length) : D.segOf Y k = (D.descOf Y)[k] := by
  simp [segOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem segOf_mem {Y k : ℕ} (hk : k < (D.descOf Y).length) : D.segOf Y k ∈ D.descOf Y := by
  rw [segOf_eq hk]; exact List.getElem_mem hk

theorem idx_key (hD : D.PathsWF) {Y k : ℕ} (hk : k < (D.descOf Y).length) : D.segIdx Y (key (D.segOf Y k)) = k := by
  unfold segIdx
  have hk' : k < ((D.descOf Y).map key).length := by simpa using hk
  have h2 : ((D.descOf Y).map key)[k] = key (D.descOf Y)[k] := List.getElem_map ..
  rw [segOf_eq hk, ← h2]
  exact (hD.nodup Y).idxOf_getElem k hk'

theorem mem_path {Y : ℕ} {x : Occ} :
    x ∈ D.path Y ↔ ∃ k < (D.descOf Y).length, x ∈ segPath (D.gp Y) (D.segOf Y k) := by
  rw [path_eq, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    exact ⟨k, hk, by rw [segOf_eq hk]; exact hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, segOf_mem hk, hx⟩

theorem gp_of {Y P : ℕ} (h1 : Y < P) (h2 : P < D.nNodes) : D.gp Y P = D.path P := by
  simp [gp, h1, h2]

theorem rG_of {M : Type*} [Group M] (lv : ℕ → M) {Y P : ℕ} (h1 : Y < P) (h2 : P < D.nNodes) :
    D.rG lv Y P = D.r lv P := by
  simp [rG, h1, h2]

theorem path_ne_nil_aux (hD : D.PathsWF) (m : ℕ) : ∀ Y, D.nNodes - Y = m → D.descOf Y ≠ [] →
    D.path Y ≠ [] ∧ ∀ k < (D.descOf Y).length, segPath (D.gp Y) (D.segOf Y k) ≠ [] := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Y hm hne
  have hseg : ∀ k < (D.descOf Y).length, segPath (D.gp Y) (D.segOf Y k) ≠ [] := by
    intro k hk
    have hmem := segOf_mem hk
    cases hs : D.segOf Y k with
    | own o => simp [segPath]
    | portion P c rv =>
      rw [hs] at hmem
      obtain ⟨hYP, hPn, hPd, -⟩ := hD.portion Y P c rv hmem
      have := (ih (D.nNodes - P) (by omega) P rfl hPd).1
      rw [segPath, gp_of hYP hPn]
      cases rv <;> simpa using this
  refine ⟨?_, hseg⟩
  have h0 : 0 < (D.descOf Y).length := List.length_pos_iff.mpr hne
  intro hp
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hseg 0 h0)
  have := mem_path.mpr ⟨0, h0, hx⟩
  rw [hp] at this
  simp at this

/-- **Every piece of a path has an occurrence**, and a node with a piece occurs. -/
theorem segPath_ne_nil (hD : D.PathsWF) {Y k : ℕ} (hk : k < (D.descOf Y).length) :
    segPath (D.gp Y) (D.segOf Y k) ≠ [] :=
  (path_ne_nil_aux hD _ Y rfl (List.ne_nil_of_length_pos (by omega))).2 k hk

theorem path_ne_nil (hD : D.PathsWF) {Y : ℕ} (h : D.descOf Y ≠ []) : D.path Y ≠ [] :=
  (path_ne_nil_aux hD _ Y rfl h).1

theorem head?_path (hD : D.PathsWF) {Y : ℕ} (h0 : 0 < (D.descOf Y).length) :
    (D.path Y).head? = (segPath (D.gp Y) (D.segOf Y 0)).head? := by
  rw [path_eq, head?_flatMap_of_ne _ _ h0, segOf_eq h0]
  rw [← segOf_eq h0]; exact segPath_ne_nil hD h0

theorem getLast?_path (hD : D.PathsWF) {Y : ℕ} (h0 : 0 < (D.descOf Y).length) :
    (D.path Y).getLast? = (segPath (D.gp Y) (D.segOf Y ((D.descOf Y).length - 1))).getLast? := by
  have hk : (D.descOf Y).length - 1 < (D.descOf Y).length := by omega
  rw [path_eq, getLast?_flatMap_of_ne _ _ h0, segOf_eq hk]
  rw [← segOf_eq hk]; exact segPath_ne_nil hD hk

/-! ## The products at the ends of the pieces -/

section Ends

variable {M : Type*} [Group M] (lv : ℕ → M)

/-- The products at the two ends of the path of a node: `1` at the first occurrence, `r` at the last. -/
def EndsOK (Y : ℕ) : Prop :=
  D.descOf Y ≠ [] → (∀ x, (D.path Y).head? = some x → D.aOcc lv Y x.1 x.2 = 1) ∧
    (∀ x, (D.path Y).getLast? = some x → D.aOcc lv Y x.1 x.2 = D.r lv Y)

theorem aOcc_seg_of (hD : D.PathsWF) {Y : ℕ} (hQ : ∀ P, Y < P → P < D.nNodes → D.EndsOK lv P) {k : ℕ}
    (hk : k < (D.descOf Y).length) :
    (∀ x, (segPath (D.gp Y) (D.segOf Y k)).head? = some x → D.aOcc lv Y x.1 x.2 = D.AV lv Y k) ∧
    (∀ x, (segPath (D.gp Y) (D.segOf Y k)).getLast? = some x → D.aOcc lv Y x.1 x.2 = D.EV lv Y k) := by
  have hidx := idx_key hD hk
  have hmem := segOf_mem hk
  cases hs : D.segOf Y k with
  | own o =>
    rw [hs] at hidx
    simp only [key] at hidx
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    · simp only [segPath, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hx
      subst hx
      simp [aOcc, hidx, innerV, hs, EV, IV, CV]
  | portion P c rv =>
    rw [hs] at hidx hmem
    simp only [key] at hidx
    obtain ⟨hYP, hPn, hPd, -⟩ := hD.portion Y P c rv hmem
    obtain ⟨hh, hl⟩ := hQ P hYP hPn hPd
    have hr := rG_of (D := D) lv hYP hPn
    rw [segPath, gp_of hYP hPn]
    cases rv with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.head?_map, List.getLast?_map, Option.map_eq_some_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨xP, hxP, rfl⟩
        simp [partOcc, aOcc, hidx, hh xP hxP, corr, hs, EV, IV, CV]
      · rintro _ ⟨xP, hxP, rfl⟩
        simp [partOcc, aOcc, hidx, hl xP hxP, corr, innerV, hs, hr, EV, IV, CV]
    | true =>
      simp only [↓reduceIte, List.head?_reverse, List.getLast?_reverse, List.head?_map, List.getLast?_map,
        Option.map_eq_some_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨xP, hxP, rfl⟩
        simp [partOcc, aOcc, hidx, hl xP hxP, corr, hs, hr, EV, IV, CV]
      · rintro _ ⟨xP, hxP, rfl⟩
        simp [partOcc, aOcc, hidx, hh xP hxP, corr, innerV, hs, hr, EV, IV, CV]

theorem endsOK_aux (hD : D.PathsWF) (m : ℕ) : ∀ Y, D.nNodes - Y = m → D.EndsOK lv Y := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Y hm hne
  have hQ : ∀ P, Y < P → P < D.nNodes → D.EndsOK lv P := fun P h1 h2 => ih (D.nNodes - P) (by omega) P rfl
  have h0 : 0 < (D.descOf Y).length := List.length_pos_iff.mpr hne
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [head?_path hD h0] at hx
    rw [(aOcc_seg_of lv hD hQ h0).1 x hx]
    rfl
  · rw [getLast?_path hD h0] at hx
    rw [(aOcc_seg_of lv hD hQ (by omega)).2 x hx, r_eq]
    split_ifs with h
    · omega
    · rfl

/-- **The products at the ends of a path**: `1` at its first occurrence and the product `r` along the whole path at
its last. -/
theorem endsOK (hD : D.PathsWF) (Y : ℕ) : D.EndsOK lv Y := endsOK_aux lv hD _ Y rfl

/-- **The products at the ends of the pieces**: at the first occurrence of the piece `k` the product `AV`, at its
last the product `EV`. -/
theorem aOcc_seg (hD : D.PathsWF) {Y k : ℕ} (hk : k < (D.descOf Y).length) :
    (∀ x, (segPath (D.gp Y) (D.segOf Y k)).head? = some x → D.aOcc lv Y x.1 x.2 = D.AV lv Y k) ∧
    (∀ x, (segPath (D.gp Y) (D.segOf Y k)).getLast? = some x → D.aOcc lv Y x.1 x.2 = D.EV lv Y k) :=
  aOcc_seg_of lv hD (fun P _ _ => endsOK lv hD P) hk

end Ends

end RibbonDiagram

end SymPlGH.Paper.Decorations
