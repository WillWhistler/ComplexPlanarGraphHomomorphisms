module

public import SymPlGH.Decision.Even.Open.EvenMoves
public import SymPlGH.Decision.Even.Open.StateMoveMarks

/-!
# The moves of the open state as transitions

Lemma 14.5 and Theorem 42.1: the moves are chosen with the marked vertices protected. At M2 the centre is
unmarked. The marks of either neighbour survive as separate legs at the merged root. The other possibilities are a
black or white bigon with distinct opposite faces, a leaf petal with unmarked tip, and a separating bigon at the outer
face (Lemmas 14.8, 14.9 and 14.11 and Theorem 14.10). A move as transitions (`MoveTransitions`):
every state with the invariant at which the move applies has a finite
list of states with the invariant on fewer darts, all with the number of black faces lowered by one `δ`, whose values
sum to `q^δ` times its value (`MoveTransitionsQ`: at mark colours below `q`, the colours the open induction reads). The
open selector finds a move in the component of every dart (`openSelector`), so the four kinds of moves give the
transitions of the open induction (`openTransitions_of_moves`).

M2 is a transition (`m2_moveTransitions`): one of the two darts of the centre has a black corner (`black_or_left`,
`M2At.other`); there the normal form for M2 and the state after M2 keep the invariant, the value, the marks and the
letters, on four darts fewer and with as many black faces (`m2_transition`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **A move as transitions** (Lemma 14.8): every state with the invariant at which the move applies at a dart has a
finite list of states with the invariant on fewer darts, all with the number of black faces lowered by one `δ`, whose
values sum to `q^δ` times its value. -/
def MoveTransitions (Kt : OpenKit) (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop)
    (Move : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → D → Prop) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), Inv st → ∀ d, Move st d →
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, Inv s) ∧ (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum

/-- **A move as transitions at mark colours below `q`** (for Theorem 42.1): as `MoveTransitions`,
the values compared at the
colours of the marks that the open induction reads. -/
def MoveTransitionsQ (Kt : OpenKit) (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop)
    (Move : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → D → Prop) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), Inv st → ∀ d, Move st d →
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, Inv s) ∧ (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q →
          st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum

/-- A move as transitions is one at mark colours below `q`. -/
theorem MoveTransitions.toQ {Kt : OpenKit} {Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop}
    {Move : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → D → Prop} (h : MoveTransitions Kt Inv Move) :
    MoveTransitionsQ Kt Inv Move := by
  intro D _ _ st hst d hd
  obtain ⟨E, hE, hE', sts, δ, hc, hi, hb, hv⟩ := h st hst d hd
  exact ⟨E, hE, hE', sts, δ, hc, hi, hb, fun m₁ m₂ _ _ => hv m₁ m₂⟩

/-- **The transitions of the open induction from the four kinds of moves** (Theorem 42.1, with
Theorem 42.1): the selector
data of the invariant give a move in the component of any dart. -/
theorem openTransitions_of_moves {Kt : OpenKit} {Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop}
    (hsel : ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), Inv st →
      OpenSelectorData st.S st.C st.OuterP st.markedP)
    (hM2 : MoveTransitionsQ Kt Inv fun st d => M2At st.S st.markedP d)
    (hB : MoveTransitionsQ Kt Inv fun st d => BigonAt st.S st.OuterP d)
    (hL : MoveTransitionsQ Kt Inv fun st d => LeafAt st.S st.OuterP st.markedP d)
    (hO : MoveTransitionsQ Kt Inv fun st d => OuterBigonAt st.S st.C st.OuterP st.markedP d) :
    OpenTransitions Kt Inv := by
  intro D _ _ st hst hne
  obtain ⟨d₀⟩ := hne
  obtain ⟨d, -, hmove⟩ := openSelector D st.S st.C st.OuterP st.markedP (hsel st hst) d₀
  rcases hmove with h | h | h | h
  · exact hM2 st hst d h
  · exact hB st hst d h
  · exact hL st hst d h
  · exact hO st hst d h

/-! ### M2 -/

section M2

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : PlaneMaps Kt.dim ℂ}

omit [Fintype D] [DecidableEq D] in
/-- **M2 at the other dart of the centre**, the marks being constant on vertices. -/
theorem M2At.other {S : PermutationSystem D} {marked : D → Prop} (hm : ∀ d, marked (S.left d) ↔ marked d) {d : D}
    (h : M2At S marked d) : M2At S marked (S.left d) := by
  obtain ⟨hc, hnm, hns⟩ := h
  have h2 : S.left (S.left d) = d := hc.second_to_first
  refine ⟨hc.next, fun hmk => hnm ((hm d).1 hmk), ?_⟩
  rw [h2]
  exact fun hs => hns hs.symm

/-- **One of the two darts of a vertex of degree two has a black corner**: its two corners lie in faces across an
edge. -/
theorem black_or_left (st : OState D) {d : D} (hc : TwoDartCycle st.S.left d) :
    st.black d = true ∨ st.black (st.S.left d) = true := by
  have h2 : st.S.left (st.S.left d) = d := hc.second_to_first
  have hl : st.C.faceColour (st.S.left d) = !st.C.faceColour d := by
    have h1 := st.C.colourAtFace (st.S.right d)
    rw [Equiv.Perm.mul_apply, st.C.pairInvolutive d] at h1
    rw [h1, st.C.colourAcrossEdge d]
  unfold OState.black
  rw [h2, hl]
  cases st.C.faceColour d <;> simp

/-- **The normal form for M2 keeps each mark read once.** -/
theorem OState.MarksOnce.m2Norm {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D}
    (move : M2At st.S st.markedP d) (hd : st.black d = true) (h : st.MarksOnce) : (st.m2Norm d).MarksOnce := by
  have inv₂ : StateInv Kt letters decs PM (st.m2Mid d) :=
    (inv.m2Rerooted hd).withRecords (inv.m2_vertsPerm move hd) (m2BlackTurn st.S d) (inv.m2_blacksPerm hd)
      (fun w => m2Turn st.S d w.ds) (List.Perm.refl _)
  exact OState.MarksOnce.rotatePieces inv₂ ((h.reroot _).withRecords _ _ _) (m2Turn st.S d)

/-- **The normal form for M2 keeps the tree pieces.** -/
theorem OState.RootsFirst.m2Norm {st : OState D} (h : st.RootsFirst) (d : D) : (st.m2Norm d).RootsFirst :=
  OState.RootsFirst.rotatePieces ((h.reroot _).withRecords _ _ _) (m2Turn st.S d)

/-- **M2 as a transition** (Lemma 14.8) at the dart of the centre with a black corner: the state after
M2 from the normal form, on four darts fewer, with as many black faces and the same value. -/
theorem m2_transition (laws : KitLaws Kt letters decs) {st : OState D} (hst : OpenInv Kt letters decs PM st) {d : D}
    (move : M2At st.S st.markedP d) (hd : st.black d = true) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, OpenInv Kt letters decs PM s) ∧
        (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum := by
  have inv₁ := hst.inv.m2Norm move hd
  have move₁ := M2At.m2Norm hst.inv move hd
  have normal₁ := M2Normal.of_m2Norm hst.inv move hd
  have hd₁ : (st.m2Norm d).black d = true := hd
  obtain ⟨yf, ys, fresh⟩ := M2Fresh.exists_of_supply inv₁ move₁ hd₁ normal₁ hst.supply
  refine ⟨(move₁.cut (st.m2Norm d).C).Dart, inferInstance, inferInstance,
    [(st.m2Norm d).m2Next Kt d move₁ yf ys], 0, ?_, fun s hs => ?_, fun s hs => ?_, fun m₁ m₂ => ?_⟩
  · have := (move₁.cut (st.m2Norm d).C).card
    omega
  · rw [List.mem_singleton] at hs
    subst hs
    exact ⟨inv₁.m2Next move₁ hd₁ normal₁ yf ys laws fresh,
      OState.MarksOnce.m2Next inv₁ move₁ hd₁ normal₁ fresh (OState.MarksOnce.m2Norm hst.inv move hd hst.marks),
      OState.RootsFirst.m2Next (OState.RootsFirst.m2Norm hst.roots d) move₁ yf ys, hst.supply⟩
  · rw [List.mem_singleton] at hs
    subst hs
    have h₁ : (st.m2Norm d).blacks.length = st.blacks.length := by
      show (st.m2Blacks d).length = _
      rw [(hst.inv.m2_blacksPerm hd).length_eq, List.length_map]
      rfl
    have h₂ := List.length_pos_of_ne_nil normal₁.blacks_ne
    show ((st.m2Norm d).m2Data Kt d move₁ yf ys).blacks.length + 0 = st.blacks.length
    simp only [OState.m2Data, List.length_map, List.length_cons, List.length_tail]
    omega
  · rw [pow_zero, one_mul, List.map_singleton, List.sum_singleton,
      OState.value_m2Next inv₁ move₁ hd₁ normal₁ fresh laws, OState.value_m2Norm hst.inv move hd laws]

/-- **M2 is a transition of the open induction** (Lemma 14.8, for Theorem 42.1): at either dart of the centre. -/
theorem m2_moveTransitions (laws : KitLaws Kt letters decs) :
    MoveTransitions Kt (OpenInv Kt letters decs PM) fun st d => M2At st.S st.markedP d := by
  intro D _ _ st hst d move
  rcases black_or_left st move.1 with hd | hd
  · exact m2_transition laws hst move hd
  · exact m2_transition laws hst (move.other hst.inv.sel.markedVertex) hd

end M2

end SymPlGH.Decision.Even.Open
