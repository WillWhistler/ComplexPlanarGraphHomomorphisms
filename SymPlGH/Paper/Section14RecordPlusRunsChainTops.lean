module

public import SymPlGH.Paper.Section14RecordPlusRunsChainEndsSpec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenamePlus
public import SymPlGH.Paper.Section14RecordPlusPorts

/-!
# The ports of `D⁺` enter the flattened program at the addresses of the nodes (Lemma 14.40, (R3))

The ports of the expansion are flattened addresses of nodes, the empty node and leaves of listed letters, and
concatenations of these with colour letters or listed letters (`PlusCatalogue.PortAddr`; `Record.portsIn_plusTagged`).
So the maximal flattened nodes of every port are addresses of nodes (`roots_top_of_portAddr`): a flattened node that
is no address of a node has no direct root (`Record.directRoots_nonTop`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The addresses of the ports -/

section Addr

variable {n : ℕ} {S : CouponSignature n}

/-- **Every port of an expression stands at an address with the property `G`.** -/
def PortsIn (G : ℕ → Prop) : CExpr S → Prop
  | .table _ s t => G s.1 ∧ G t.1
  | .identity w => G w.1
  | .cup w => G w.1
  | .cap w => G w.1
  | .comp f g => PortsIn G f ∧ PortsIn G g
  | .tensor f g => PortsIn G f ∧ PortsIn G g
  | _ => True

theorem portsIn_leafPorts (ws : WordProgram) (G : ℕ → Prop) :
    ∀ (c : CExpr S) (o : ℕ), PortsIn G c → ∀ e ∈ leavesFrom c o, ∀ bp ∈ leafPorts ws e.2, G bp.2.1
  | .comp f g, o, h, e, he, bp, hbp => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · exact portsIn_leafPorts ws G f _ h.1 e he bp hbp
      · exact portsIn_leafPorts ws G g _ h.2 e he bp hbp
  | .tensor f g, o, h, e, he, bp, hbp => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · exact portsIn_leafPorts ws G f _ h.1 e he bp hbp
      · exact portsIn_leafPorts ws G g _ h.2 e he bp hbp
  | .table l s t, o, h, e, he, bp, hbp => by
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
      rcases hbp with rfl | rfl
      · exact h.1
      · exact h.2
  | .identity w, o, h, e, he, bp, hbp => by
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp; exact h
  | .cup w, o, h, e, he, bp, hbp => by
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp; exact h
  | .cap w, o, h, e, he, bp, hbp => by
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only [leafPorts, List.mem_singleton] at hbp
      subst hbp; exact h
  | .occ _, o, h, e, he, bp, hbp => by simp [leavesFrom, leafPorts] at he; subst he; simp [leafPorts] at hbp
  | .read _, o, h, e, he, bp, hbp => by simp [leavesFrom, leafPorts] at he; subst he; simp [leafPorts] at hbp
  | .select _, o, h, e, he, bp, hbp => by simp [leavesFrom, leafPorts] at he; subst he; simp [leafPorts] at hbp

end Addr

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A base address**: the flattened address of a node, or the empty node or the leaf of a letter. -/
def BaseAddr (q : ℕ) : Prop := (∃ i, q = Cat.flatAddr ws i) ∨ (Cat.n0 ws ≤ q ∧ q < Cat.n1 ws)

/-- **The address of a port of the expansion**: a base address, the concatenation of a base address with a colour
letter, or of the flattened address of a node with a listed letter. -/
def PortAddr (A : ℕ) : Prop :=
  Cat.BaseAddr ws A ∨ (∃ q b s c af, A = Cat.catAddr ws q b s c af ∧ Cat.BaseAddr ws q) ∨
    (∃ q b a af, A = Cat.transAddr ws q b a af ∧ a ∈ Cat.letters ∧ ∃ i, q = Cat.flatAddr ws i)

/-- **The maximal flattened nodes of `A` are addresses of nodes.** -/
def RootsTop (A : ℕ) : Prop :=
  ∀ x ∈ flatRoots (Cat.plusProgram ws) (Cat.n0 ws) (A + 1) A, ∃ i, x.1 = Cat.flatAddr ws i

theorem getD_mid (a : ℕ) (h0 : Cat.n0 ws ≤ a) (h1 : a < Cat.n1 ws) :
    (Cat.plusProgram ws).getD a .empty = .empty ∨ ∃ c o, (Cat.plusProgram ws).getD a .empty = .letter c o := by
  rw [Cat.getD_low ws a h1]
  unfold PlusCatalogue.lowNodes
  have hf : (Cat.flat ws).length = Cat.n0 ws := rfl
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hf]
  rcases Nat.lt_or_ge (a - Cat.n0 ws) 1 with h | h
  · left
    rw [show a - Cat.n0 ws = 0 by omega]
    rfl
  · right
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    have hl : a - Cat.n0 ws - ([WordNode.empty] : WordProgram).length < Cat.letters.length := by
      simp only [List.length_singleton]
      unfold PlusCatalogue.n1 at h1
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
    exact ⟨_, _, rfl⟩

variable {Cat ws}

theorem n0_lt_n1_tops : Cat.n0 ws < Cat.n1 ws := by unfold PlusCatalogue.n1; omega

theorem baseAddr_lt {q : ℕ} (hfa : ∀ i, Cat.flatAddr ws i < Cat.n0 ws) (h : Cat.BaseAddr ws q) : q < Cat.n1 ws := by
  have := n0_lt_n1_tops (Cat := Cat) (ws := ws)
  rcases h with ⟨i, rfl⟩ | h
  · have := hfa i; omega
  · exact h.2

theorem baseAddr_leaf {a : Letter} (ha : a ∈ Cat.letters) : Cat.BaseAddr ws (Cat.leafAddr ws a) := by
  have := List.idxOf_lt_length_iff.mpr ha
  right
  unfold PlusCatalogue.leafAddr PlusCatalogue.n1
  constructor <;> omega

theorem rootsTop_base (hfa : ∀ i, Cat.flatAddr ws i < Cat.n0 ws) {q : ℕ} (h : Cat.BaseAddr ws q) :
    Cat.RootsTop ws q := by
  intro x hx
  rcases h with ⟨i, rfl⟩ | ⟨h0, h1⟩
  · simp only [flatRoots, hfa i, ↓reduceIte, List.mem_singleton] at hx
    subst hx; exact ⟨i, rfl⟩
  · simp only [flatRoots, show ¬ q < Cat.n0 ws by omega, ↓reduceIte] at hx
    rcases getD_mid Cat ws q h0 h1 with h | ⟨c, o, h⟩ <;> rw [h] at hx <;> simp at hx

theorem rootsTop_portNode (hfa : ∀ i, Cat.flatAddr ws i < Cat.n0 ws) {q : ℕ} (h : Cat.BaseAddr ws q) (b : Bool) :
    Cat.RootsTop ws (Cat.portNode ws q b) := by
  cases b
  · exact rootsTop_base hfa h
  · have hq := baseAddr_lt hfa h
    have hn := n0_lt_n1_tops (Cat := Cat) (ws := ws)
    intro x hx
    simp only [PlusCatalogue.portNode, PlusCatalogue.dualAddr, if_true] at hx
    simp only [flatRoots, show ¬ Cat.n1 ws + q < Cat.n0 ws by omega, ↓reduceIte, Cat.getD_dual ws q hq,
      show q < Cat.n1 ws + q by omega] at hx
    rw [flatRoots_fuel _ _ q (Cat.n1 ws + q) (q + 1) (by omega) le_rfl] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact rootsTop_base hfa h y hy

theorem rootsTop_cat {A a b : ℕ} (hA : Cat.n0 ws ≤ A) (hg : (Cat.plusProgram ws).getD A .empty = .cat a b)
    (ha : Cat.RootsTop ws a) (hb : Cat.RootsTop ws b) : Cat.RootsTop ws A := by
  intro x hx
  simp only [flatRoots, show ¬ A < Cat.n0 ws by omega, ↓reduceIte, hg, List.mem_append] at hx
  rcases hx with hx | hx
  · by_cases h : a < A
    · rw [if_pos h, flatRoots_fuel _ _ a A (a + 1) (by omega) le_rfl] at hx
      exact ha x hx
    · rw [if_neg h] at hx; simp at hx
  · by_cases h : b < A
    · rw [if_pos h, flatRoots_fuel _ _ b A (b + 1) (by omega) le_rfl] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hb y hy
    · rw [if_neg h] at hx; simp at hx

theorem rootsTop_of_portAddr (hfa : ∀ i, Cat.flatAddr ws i < Cat.n0 ws) {A : ℕ} (h : Cat.PortAddr ws A) :
    Cat.RootsTop ws A := by
  have hn := n0_lt_n1_tops (Cat := Cat) (ws := ws)
  rcases h with h | ⟨q, b, s, c, af, rfl, hq⟩ | ⟨q, b, a, af, rfl, ha, i, rfl⟩
  · exact rootsTop_base hfa h
  · have hq1 := baseAddr_lt hfa hq
    rw [Cat.catAddr_eq q b s c af]
    have hg := Cat.getD_cat ws q _ hq1 (PlusCatalogue.catAddr_rest_lt b s c af)
    have hmem : (Cat.catNodes ws q)[8 * b.toNat + 2 * colourIndex s c + af.toNat]'(by
        rw [Cat.length_catNodes]; exact PlusCatalogue.catAddr_rest_lt b s c af) ∈ Cat.catNodes ws q := List.getElem_mem _
    generalize (Cat.catNodes ws q)[8 * b.toNat + 2 * colourIndex s c + af.toNat]'(by
        rw [Cat.length_catNodes]; exact PlusCatalogue.catAddr_rest_lt b s c af) = nd at hmem hg
    unfold PlusCatalogue.catNodes at hmem
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    have hl : ∀ s' c', Cat.RootsTop ws (Cat.leafAddr ws (Cat.colourLetter s' c')) :=
      fun s' c' => rootsTop_base hfa (baseAddr_leaf (Cat.colourLetter_mem s' c'))
    have hp := rootsTop_portNode hfa hq
    have hA : Cat.n0 ws ≤ 2 * Cat.n1 ws + (16 * q + (8 * b.toNat + 2 * colourIndex s c + af.toNat)) := by omega
    rcases hmem with ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)) |
        ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;>
      exact rootsTop_cat hA hg (by first | exact hl _ _ | exact hp _) (by first | exact hl _ _ | exact hp _)
  · have hq1 : Cat.flatAddr ws i < Cat.n1 ws := by have := hfa i; omega
    have hL := Cat.letters_pos
    rw [Cat.transAddr_eq _ b a af]
    have hg := Cat.getD_trans ws _ _ hq1 (Cat.transAddr_rest_lt b a ha af)
    have hmem : (Cat.transNodes ws (Cat.flatAddr ws i))[2 * Cat.letters.length * b.toNat + 2 * Cat.letters.idxOf a +
        (!af).toNat]'(by rw [Cat.length_transNodes]; exact Cat.transAddr_rest_lt b a ha af) ∈
        Cat.transNodes ws (Cat.flatAddr ws i) := List.getElem_mem _
    generalize (Cat.transNodes ws (Cat.flatAddr ws i))[2 * Cat.letters.length * b.toNat + 2 * Cat.letters.idxOf a +
        (!af).toNat]'(by rw [Cat.length_transNodes]; exact Cat.transAddr_rest_lt b a ha af) = nd at hmem hg
    unfold PlusCatalogue.transNodes at hmem
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hp := rootsTop_portNode (q := Cat.flatAddr ws i) hfa (Or.inl ⟨i, rfl⟩)
    have hA : Cat.n0 ws ≤ 18 * Cat.n1 ws + (4 * Cat.letters.length * Cat.flatAddr ws i +
        (2 * Cat.letters.length * b.toNat + 2 * Cat.letters.idxOf a + (!af).toNat)) := by omega
    rcases hmem with ⟨l, hl, rfl | rfl⟩ | ⟨l, hl, rfl | rfl⟩ <;>
      exact rootsTop_cat hA hg (by first | exact rootsTop_base hfa (baseAddr_leaf hl) | exact hp _)
        (by first | exact rootsTop_base hfa (baseAddr_leaf hl) | exact hp _)

end PlusCatalogue

end SymPlGH.Paper.Section14Record
