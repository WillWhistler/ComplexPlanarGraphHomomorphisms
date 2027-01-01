module

public import SymPlGH.Paper.Section14CompositeBodiesJuxt
public import SymPlGH.Paper.Section14CompositeBodiesMoveShaded
public import SymPlGH.Paper.Section14CompositeSourcesMoveLeafOp

/-!
# The constructions (C1) at the shaded doubled leaf (Lemma 14.9(b) with Lemma 14.22; Section 14.10, Lemma 14.43)

The shaded doubled leaf retires a closed tree into the content of the face `W` across the leaf (`slRetire`). Its
critical nodes:

* the map `φ_ψ` of the tree applied to the base vector (`slBoxStep`): the construction (C1) of its disc is the base
  vector with the one disc of the map;
* the composites of the map and of the node of a box with the identities of a regrouping (`slRegroup`): the tensor
  product of identities has no part in its local tensor (`slIdents_facts`), and the map and the node of the box either
  have no local tensor in their port, or are a fixed tensor whose disc has the empty front (the number `1`,
  `slUnitBox`), in which a cup can be placed at every gap; so the composite keeps the disc of the box
  (`bodyOK_mcomp_keep`, `Record.KeepOK`);
* the composite of the gathering map with the tensor product of the two maps (`slJuxtStep`).

So every step grows the content with its form (`pBGrow_slRetire`), and the shaded doubled leaf checks the
constructions (`shadedLeaf_moveSpecBodies`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit OState facePerm)
open SymPlGH.Paper.Section14OpenUnmarked (UInv)

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}

/-! ## A composite that keeps the disc of the first node -/

variable (Cat leg K) in
/-- **A node whose disc a regrouping keeps**: it has no local tensor in its port, or its local tensor is one part and
its disc has the empty front. -/
def Record.KeepOK (R : Record) (a : ℕ) : Prop :=
  (Record.partsAt Cat leg K R a).port = none ∨ ∃ x Δ, (Record.partsAt Cat leg K R a).port = some (.atom x) ∧
    (Record.partsAt Cat leg K R a).disc = some Δ ∧ Disc.front (plusKinds Cat R.program) Δ = []

/-- A cup can be placed everywhere in a disc with the empty front. -/
theorem placeable_of_front_nil {W A : Type} (Kd : Kinds W A) {Δ : Disc W A} (h : Disc.front Kd Δ = []) (n : ℕ) :
    Δ.Placeable Kd n := by
  cases Δ <;> (unfold Disc.Placeable; right; left; rw [h]; exact Nat.zero_le n)

theorem compParts_port {ws : WordProgram} {na nm : NodeParts P} {x : Disc Letter (Piece P)}
    (e : (compParts Cat ws na nm).disc = some x) : ∃ l, na.port = some l := by
  unfold compParts at e
  split at e
  · next l b hl _ => exact ⟨l, hl⟩
  · cases e

theorem compParts_port_none (ws : WordProgram) (na nm : NodeParts P) : (compParts Cat ws na nm).port = none := by
  unfold compParts
  split
  · split_ifs <;> rfl
  · rfl

theorem regroupParts_port_none (ws : WordProgram) (na nb : NodeParts P) (T : Option (List Item)) :
    (regroupParts Cat ws na nb T).port = none := by
  unfold regroupParts
  split
  · split_ifs
    · rfl
    · exact compParts_port_none ws _ _
  · exact compParts_port_none ws _ _

/-- **A composite with a tensor product of identities keeps the disc of the first node**, which is so checked. -/
theorem bodyOK_mcomp_keep {R : Record} {j a b : ℕ} (he : R.exprs[j]? = some (.mcomp a b)) (hbj : b < j)
    (hA : a < j → Record.KeepOK Cat leg K R a)
    (hB : ∃ t, (Record.partsAt Cat leg K R b).port = some t ∧ t.atoms = 0) (hL : (R.exprLegs K b).isSome)
    (hlt : ∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc R i) : Record.BodyOK Cat leg K Dc Bc Lc R j := by
  have hj : j < R.exprs.length := lt_of_getElem?_some he
  intro p lam bb hΔ
  rw [partsAt_eq Cat leg K R j hj, getElem_of_getElem?_some he] at hΔ
  simp only [nodeParts, if_pos hbj] at hΔ
  obtain ⟨t, ht, h0⟩ := hB
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hL
  have hna : ∀ na : NodeParts P, na.port = none →
      (regroupParts Cat R.program na (Record.partsAt Cat leg K R b) ((R.exprLegs K b).map Prod.snd)).disc =
        some (.local p lam bb) → na.disc = some (.local p lam bb) := by
    intro na hp e
    unfold regroupParts at e
    split at e
    · next Δ t' T' hd _ _ =>
      split_ifs at e
      · simp only [discParts, Option.some.injEq] at e; rw [hd, e]
      · obtain ⟨l, hl⟩ := compParts_port e; rw [hp] at hl; cases hl
    · obtain ⟨l, hl⟩ := compParts_port e; rw [hp] at hl; cases hl
  by_cases haj : a < j
  · rw [if_pos haj] at hΔ
    rcases hA haj with hp | ⟨x, Δ, hp, hd, hf⟩
    · exact hlt a haj p lam bb (hna _ hp hΔ)
    · have hg : GapsOK Cat R.program Δ T.2 := fun c₁ c₂ _ => placeable_of_front_nil _ hf _
      simp only [regroupParts, hd, ht, hT, Option.map_some, if_pos (And.intro h0 hg), discParts,
        Option.some.injEq] at hΔ
      exact hlt a haj p lam bb (by rw [hd, hΔ])
  · rw [if_neg haj] at hΔ
    have := hna _ rfl hΔ
    cases this

/-! ## The identities of a regrouping -/

theorem slIdents_length_pos_b (g : ℕ) : ∀ (l : List ℕ), l ≠ [] → 0 < (slIdents g l).length
  | [], h => absurd rfl h
  | [_], _ => by simp [slIdents]
  | _ :: _ :: _, _ => by simp [slIdents]

/-- **The identities of a regrouping**, read where they are written: every node has a tensor product of identities in
its port, and items. -/
theorem slIdents_facts {Rf : Record} : ∀ (l : List ℕ) (g : ℕ),
    (∀ i (hi : i < (slIdents g l).length), Rf.exprs[g + i]? = some (slIdents g l)[i]) →
    ∀ i, i < (slIdents g l).length →
      (∃ t, (Record.partsAt Cat leg K Rf (g + i)).port = some t ∧ t.atoms = 0) ∧ (Rf.exprLegs K (g + i)).isSome
  | [], _, _, i, hi => by simp [slIdents] at hi
  | [q], g, h, i, hi => by
      simp only [slIdents, List.length_singleton] at hi
      have h0 := h 0 (by simp [slIdents])
      obtain rfl : i = 0 := by omega
      simp only [slIdents, List.getElem_singleton, Nat.add_zero] at h0 ⊢
      refine ⟨⟨.ident (Cat.flatW (Rf.program.word q)), ?_, rfl⟩, ?_⟩
      · rw [partsAt_eq Cat leg K Rf g (lt_of_getElem?_some h0), getElem_of_getElem?_some h0]; rfl
      · rw [legs_at h0]; rfl
  | q :: q' :: qs, g, h, i, hi => by
      set S := slIdents (g + 1) (q' :: qs)
      have hL : slIdents g (q :: q' :: qs) = ENode.ident q :: (S ++ [.mtensor g (g + S.length)]) := rfl
      have h0 : Rf.exprs[g]? = some (.ident q) := by
        have := h 0 (by rw [hL]; simp); simpa [hL] using this
      have hS : ∀ i (hi : i < S.length), Rf.exprs[g + 1 + i]? = some S[i] := by
        intro i hi
        have := h (i + 1) (by rw [hL]; simp; omega)
        rw [show g + (i + 1) = g + 1 + i by omega] at this
        simpa [hL, List.getElem_append_left hi] using this
      have hpos : 0 < S.length := slIdents_length_pos_b (g + 1) (q' :: qs) (by simp)
      have f0 : (∃ t, (Record.partsAt Cat leg K Rf g).port = some t ∧ t.atoms = 0) ∧ (Rf.exprLegs K g).isSome := by
        refine ⟨⟨.ident (Cat.flatW (Rf.program.word q)), ?_, rfl⟩, ?_⟩
        · rw [partsAt_eq Cat leg K Rf g (lt_of_getElem?_some h0), getElem_of_getElem?_some h0]; rfl
        · rw [legs_at h0]; rfl
      rw [hL] at hi
      have hi' : i ≤ S.length + 1 := by simp at hi; omega
      rcases Nat.lt_or_ge i 1 with h1 | h1
      · obtain rfl : i = 0 := by omega
        exact f0
      rcases Nat.lt_or_ge (i - 1) S.length with h2 | h2
      · have := slIdents_facts (q' :: qs) (g + 1) hS (i - 1) h2
        rwa [show g + 1 + (i - 1) = g + i by omega] at this
      · obtain rfl : i = S.length + 1 := by omega
        have hT := h (S.length + 1) (by rw [hL]; simp)
        simp only [hL, List.getElem_cons_succ, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at hT
        have fS := slIdents_facts (q' :: qs) (g + 1) hS (S.length - 1) (show S.length - 1 < S.length by omega)
        rw [show g + 1 + (S.length - 1) = g + S.length by omega] at fS
        obtain ⟨⟨t₁, ht₁, a₁⟩, l₁⟩ := f0
        obtain ⟨⟨t₂, ht₂, a₂⟩, l₂⟩ := fS
        have hj : g + (S.length + 1) < Rf.exprs.length := lt_of_getElem?_some hT
        refine ⟨⟨.tensor t₁ t₂, ?_, by simp [Term.atoms, a₁, a₂]⟩, ?_⟩
        · rw [partsAt_eq Cat leg K Rf _ hj, getElem_of_getElem?_some hT]
          simp only [nodeParts, if_pos (show g < g + (S.length + 1) by omega),
            if_pos (show g + S.length < g + (S.length + 1) by omega), ht₁, ht₂]
          rfl
        · rw [legs_at hT]
          obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp l₁
          obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp l₂
          simp [ENode.legs, if_pos (show g < g + (S.length + 1) by omega),
            if_pos (show g + S.length < g + (S.length + 1) by omega), hx₁, hx₂]

theorem slIdents_not_bcritical : ∀ (g : ℕ) (l : List ℕ), ∀ e ∈ slIdents g l, ¬ ENode.BCritical e
  | _, [], e, he => by simp [slIdents] at he
  | _, [_], e, he => by simp only [slIdents, List.mem_singleton] at he; subst he; simp [ENode.BCritical]
  | g, q :: q' :: qs, e, he => by
      simp only [slIdents, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at he
      rcases he with rfl | he | rfl
      · simp [ENode.BCritical]
      · exact slIdents_not_bcritical (g + 1) (q' :: qs) e he
      · simp [ENode.BCritical]

theorem slRegroupNodes_length : ∀ (ws : WordProgram) (l : List (ℕ × Bool)), (slRegroupNodes ws l).1.length = l.length
  | _, [] => rfl
  | ws, x :: xs => by simp [slRegroupNodes, slRegroupNodes_length _ xs]

/-! ## The form of the node being written, for a regrouping -/

variable (Cat leg K) in
/-- **The map and the node of a form are kept by a regrouping**, read in every record that extends the record. -/
def KeepPair (rf : Record × BVForm) : Prop :=
  ∀ Rf, rf.1.Extends Rf → Record.KeepOK Cat leg K Rf rf.2.map ∧ Record.KeepOK Cat leg K Rf rf.2.node

theorem keepOK_port_none {R : Record} {a : ℕ} (h : (Record.partsAt Cat leg K R a).port = none) :
    Record.KeepOK Cat leg K R a := Or.inl h

/-- A placed cup on a node whose disc a regrouping keeps has no local tensor in its port. -/
theorem keepOK_placeCup {R : Record} {j p a i : ℕ} (he : R.exprs[j]? = some (.placeCup p a i))
    (ha : a < j → Record.KeepOK Cat leg K R a) : Record.KeepOK Cat leg K R j := by
  left
  have hj : j < R.exprs.length := lt_of_getElem?_some he
  rw [partsAt_eq Cat leg K R j hj, getElem_of_getElem?_some he]
  simp only [nodeParts]
  split
  · by_cases haj : a < j
    · simp only [if_pos haj]
      rcases ha haj with hp | ⟨x, Δ, hp, -, -⟩
      · rw [hp]; rfl
      · rw [hp]; rfl
    · simp only [if_neg haj]; rfl
  · rfl

theorem keepPair_of_mcomp {rf : Record × BVForm}
    (hm : ∀ Rf, rf.1.Extends Rf → ∃ a b, Rf.exprs[rf.2.map]? = some (.mcomp a b))
    (hn : ∀ Rf, rf.1.Extends Rf → ∃ a b, Rf.exprs[rf.2.node]? = some (.mcomp a b)) :
    KeepPair Cat leg K rf := by
  intro Rf hR
  obtain ⟨a, b, e₁⟩ := hm Rf hR
  obtain ⟨a', b', e₂⟩ := hn Rf hR
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  · rw [partsAt_eq Cat leg K Rf _ (lt_of_getElem?_some e₁), getElem_of_getElem?_some e₁]
    exact regroupParts_port_none _ _ _ _
  · rw [partsAt_eq Cat leg K Rf _ (lt_of_getElem?_some e₂), getElem_of_getElem?_some e₂]
    exact regroupParts_port_none _ _ _ _

/-- **The regrouping of a node with its form grows the pair** when the regrouping keeps its disc. -/
theorem pBGrow_slRegroup (cs : List (ℕ × Bool)) (rf : Record × BVForm) (hk : KeepPair Cat leg K rf) :
    PBGrow Cat leg K Dc Bc Lc c rf (slRegroup cs rf) ∧ KeepPair Cat leg K (slRegroup cs rf) := by
  unfold slRegroup
  split
  · exact ⟨PBGrow.refl rf, hk⟩
  next hcs =>
  dsimp only
  obtain ⟨more, hm⟩ := slRegroupNodes_extends rf.1.program cs
  set nq := slRegroupNodes rf.1.program cs
  set r₁ : Record := { rf.1 with program := nq.2 }
  set g := r₁.exprs.length
  set A := slIdents g nq.1
  set B := slIdents (g + A.length) nq.1
  set C : List ENode := [.mcomp rf.2.map (g + A.length - 1), .mcomp rf.2.node (g + A.length + B.length - 1)]
  have hn : (r₁.pushExprs (A ++ B ++ C)).exprs = rf.1.exprs ++ (A ++ B ++ C) := Record.pushExprs_exprs _ _
  have hg : g = rf.1.exprs.length := rfl
  have hx : rf.1.Extends (r₁.pushExprs (A ++ B ++ C)) :=
    ⟨⟨more, by simp only [Record.pushExprs_program, r₁]; exact hm⟩, ⟨_, hn⟩⟩
  have hne : nq.1 ≠ [] := by
    intro h0
    have := slRegroupNodes_length rf.1.program cs
    rw [h0] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  have hA : 0 < A.length := slIdents_length_pos_b g _ hne
  have hB : 0 < B.length := slIdents_length_pos_b _ _ hne
  have at_all : ∀ Rf, (r₁.pushExprs (A ++ B ++ C)).Extends Rf →
      ∀ i (hi : i < (A ++ B ++ C).length), Rf.exprs[g + i]? = some (A ++ B ++ C)[i] :=
    fun Rf hR i hi => at_new hn hR hi
  have aM : ∀ Rf, (r₁.pushExprs (A ++ B ++ C)).Extends Rf →
      Rf.exprs[g + A.length + B.length]? = some (.mcomp rf.2.map (g + A.length - 1)) := by
    intro Rf hR
    rw [show g + A.length + B.length = g + (A.length + B.length + 0) by omega,
      at_all Rf hR _ (by simp [C]), getElem_append3_right A B C (by simp [C])]
    rfl
  have aN : ∀ Rf, (r₁.pushExprs (A ++ B ++ C)).Extends Rf →
      Rf.exprs[g + A.length + B.length + 1]? = some (.mcomp rf.2.node (g + A.length + B.length - 1)) := by
    intro Rf hR
    rw [show g + A.length + B.length + 1 = g + (A.length + B.length + 1) by omega,
      at_all Rf hR _ (by simp [C]; omega), getElem_append3_right A B C (by simp [C])]
    rfl
  refine ⟨⟨hx, formShape_of_forms hx fun h hh => Or.inl (by simpa [r₁, Record.pushExprs_forms] using hh),
    fun _ => .one (aM _ (extends_refl _)) trivial, fun Rf hR _ _ => ?_⟩,
    keepPair_of_mcomp (fun Rf hR => ⟨_, _, aM Rf hR⟩) (fun Rf hR => ⟨_, _, aN Rf hR⟩)⟩
  have hI₁ : ∀ i (hi : i < A.length), Rf.exprs[g + i]? = some A[i] := by
    intro i hi
    rw [at_all Rf hR i (by simp; omega), getElem_append3_left A B C hi]
  have hI₂ : ∀ i (hi : i < B.length), Rf.exprs[g + A.length + i]? = some B[i] := by
    intro i hi
    rw [Nat.add_assoc, at_all Rf hR (A.length + i) (by simp; omega), getElem_append3_mid A B C hi]
  have fA := slIdents_facts (Cat := Cat) (leg := leg) (K := K) nq.1 g hI₁ (A.length - 1) (show A.length - 1 < A.length by omega)
  have fB := slIdents_facts (Cat := Cat) (leg := leg) (K := K) nq.1 (g + A.length) hI₂ (B.length - 1)
    (show B.length - 1 < B.length by omega)
  rw [show g + (A.length - 1) = g + A.length - 1 by omega] at fA
  rw [show g + A.length + (B.length - 1) = g + A.length + B.length - 1 by omega] at fB
  have hk' := hk Rf (extends_trans hx hR)
  intro j hj1 hj2 hlt e he hce
  rw [hn] at hj2
  simp only [List.length_append, C, List.length_cons, List.length_nil] at hj2
  rw [← hg] at hj1
  rcases Nat.lt_or_ge (j - g) (A.length + B.length) with h1 | h1
  · exfalso
    have hmem : e ∈ A ∨ e ∈ B := by
      have := at_all Rf hR (j - g) (by simp; omega)
      rw [show g + (j - g) = j by omega, he, Option.some.injEq] at this
      rw [this, List.getElem_append_left (by simp; omega)]
      exact List.mem_append.mp (List.getElem_mem _)
    rcases hmem with hm' | hm'
    · exact slIdents_not_bcritical _ _ e hm' hce
    · exact slIdents_not_bcritical _ _ e hm' hce
  have : j = g + A.length + B.length ∨ j = g + A.length + B.length + 1 := by omega
  rcases this with rfl | rfl
  · exact bodyOK_mcomp_keep (aM Rf hR) (by omega) (fun _ => hk'.1) fA.1 fA.2 hlt
  · exact bodyOK_mcomp_keep (aN Rf hR) (by omega) (fun _ => hk'.2) fB.1 fB.2 hlt

theorem pBGrow_slRegroupOut (V : List (ℕ × Bool)) :
    ∀ (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm), KeepPair Cat leg K rf →
      PBGrow Cat leg K Dc Bc Lc c rf (slRegroupOut V cf rf)
  | none, rf, _ => PBGrow.refl rf
  | some _, rf, hk => (pBGrow_slRegroup _ rf hk).1

/-! ## Rotations, closings and cups -/

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem pBGrow_slRotItem (x : ℕ × Bool) (rf : Record × BVForm) :
    PBGrow Cat leg K Dc Bc Lc c rf (slRotItem ops x rf) :=
  (pBGrow_program rf _ (slNearNode_extends _ _ _)).trans (pBGrow_rotStep ops _ _ _)

theorem pBGrow_slRotItems : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    PBGrow Cat leg K Dc Bc Lc c rf (slRotItems ops l rf)
  | [], rf => PBGrow.refl rf
  | x :: xs, rf => (pBGrow_slRotItem ops x rf).trans (pBGrow_slRotItems xs _)

theorem pBGrow_slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) (rf : Record × BVForm),
    PBGrow Cat leg K Dc Bc Lc c rf (slCloseItems i₀ l rf)
  | [], rf => PBGrow.refl rf
  | x :: xs, rf => ((pBGrow_program rf _ (slNearNode_extends _ _ _)).trans (pBGrow_closeStep _ _ _)).trans
      (pBGrow_slCloseItems i₀ xs _)

theorem pBGrow_slStubCloses : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (rf : Record × BVForm),
    PBGrow Cat leg K Dc Bc Lc c rf ((slStubCloses l its rf).1, (slStubCloses l its rf).2.1)
  | [], _, rf => PBGrow.refl rf
  | (key, p, inv) :: rest, its, rf => by
      rw [slStubCloses]
      exact ((pBGrow_program rf _ (slNearNode_extends rf.1.program p inv)).trans
        (pBGrow_closeStep _ _ _)).trans (pBGrow_slStubCloses rest _ _)

/-- Placing a cup keeps the map and the node of the form for a regrouping. -/
theorem keepPair_cupAtStep (k p : ℕ) (rf : Record × BVForm) (hk : KeepPair Cat leg K rf) :
    KeepPair Cat leg K (cupAtStep k p rf) := by
  have hn : (cupAtStep k p rf).1.exprs = rf.1.exprs ++ [.placeCup p rf.2.map k, .placeCup p rf.2.node k] :=
    Record.pushExprs_exprs _ _
  have hx : rf.1.Extends (cupAtStep k p rf).1 := ⟨⟨[], by simp [cupAtStep, Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  intro Rf hR
  have a0 := at_new hn hR (i := 0) (by simp)
  have a1 := at_new hn hR (i := 1) (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1
  have hk' := hk Rf (extends_trans hx hR)
  exact ⟨keepOK_placeCup a0 fun _ => hk'.1, keepOK_placeCup a1 fun _ => hk'.2⟩

theorem keepPair_program (rf : Record × BVForm) (ws : WordProgram) (hws : ∃ more, ws = rf.1.program ++ more)
    (hk : KeepPair Cat leg K rf) : KeepPair Cat leg K ({ rf.1 with program := ws }, rf.2) := by
  obtain ⟨more, hm⟩ := hws
  intro Rf hR
  exact hk Rf (extends_trans ⟨⟨more, hm⟩, ⟨[], by simp⟩⟩ hR)

theorem pBGrow_slCupChain (ws : WordProgram) : ∀ (l : List (ℕ × ℕ × ℕ × Bool)) (rf : Record × BVForm),
    KeepPair Cat leg K rf →
      PBGrow Cat leg K Dc Bc Lc c rf (slCupChain ws l rf) ∧ KeepPair Cat leg K (slCupChain ws l rf)
  | [], rf, hk => ⟨PBGrow.refl rf, hk⟩
  | (_, k, p, inv) :: rest, rf, hk => by
      have h₁ := keepPair_program rf _ (slNearNode_extends rf.1.program p inv) hk
      have h₂ := keepPair_cupAtStep k (slNearNode rf.1.program p inv).1 _ h₁
      obtain ⟨g, hk'⟩ := pBGrow_slCupChain ws rest _ h₂
      exact ⟨((pBGrow_program rf _ (slNearNode_extends _ _ _)).trans (pBGrow_cupAtStep _ _ _)).trans g, hk'⟩

/-! ## The boxes -/

/-- **The box of a closed tree** on the base vector of one displacement wire. -/
theorem bNew_slBoxStep (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (scale : ℕ → ℕ) (s : Bool)
    (t : RTree) (N : ℕ) (r : Record) :
    BNew Cat leg K Dc Bc Lc c r (slBoxStep ops scale s t N r) ∧ KeepPair Cat leg K (slBoxStep ops scale s t N r) := by
  unfold slBoxStep
  dsimp only
  set n := r.exprs.length
  set L : List ENode := [.fixed (ops.baseTag N) [] [r.program.length], .detached t N, .scalar (scale N) (n + 1),
    .apply (n + 2) n]
  set r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] }
  have hn : (r₁.pushExprs L).exprs = r.exprs ++ L := Record.pushExprs_exprs _ _
  have hx : r.Extends (r₁.pushExprs L) :=
    ⟨⟨[.letter (K.wire N).1 (K.wire N).2], by simp [Record.pushExprs_program, r₁]⟩, ⟨_, hn⟩⟩
  have ats : ∀ Rf, (r₁.pushExprs L).Extends Rf → Rf.exprs[n + 1]? = some (.detached t N) ∧
      Rf.exprs[n + 2]? = some (.scalar (scale N) (n + 1)) ∧ Rf.exprs[n + 3]? = some (.apply (n + 2) n) := by
    intro Rf hR
    have a1 := at_new hn hR (i := 1) (by simp [L])
    have a2 := at_new hn hR (i := 2) (by simp [L])
    have a3 := at_new hn hR (i := 3) (by simp [L])
    simp only [L, List.getElem_cons_succ, List.getElem_cons_zero] at a1 a2 a3
    exact ⟨a1, a2, a3⟩
  have shape2 : ∀ Rf, (r₁.pushExprs L).Extends Rf → Record.MapShape Cat c Rf (n + 2) := fun Rf hR =>
    .scalar (ats Rf hR).2.1 (by omega) (.one (ats Rf hR).1 trivial)
  refine ⟨⟨hx, formShape_of_forms hx fun h hh => Or.inl (by simpa [r₁, Record.pushExprs_forms] using hh),
    shape2 _ (extends_refl _), fun Rf hR _ => ?_⟩, fun Rf hR => ?_⟩
  · intro j hj1 hj2 _ e he hce
    rw [hn] at hj2
    simp only [List.length_append, L, List.length_cons, List.length_nil] at hj2
    obtain ⟨i, hi, rfl, rfl⟩ := new_mem hn hR hj1 (by rw [hn]; simp [L]; omega) he
    simp only [L, List.length_cons, List.length_nil] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd hce (by simp [L, ENode.BCritical])
    · exact absurd hce (by simp [L, ENode.BCritical])
    · exact absurd hce (by simp [L, ENode.BCritical])
    · refine bodyOK_apply (ats Rf hR).2.2 fun bb e => ?_
      rw [env_at, if_pos (show n + 2 < n + 3 by omega)] at e
      exact ((shape2 Rf hR).size bb e).fine.mono (by omega) (by omega) (by omega)
  · obtain ⟨a1, a2, a3⟩ := ats Rf hR
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · show (Record.partsAt Cat leg K Rf (n + 2)).port = none
      rw [partsAt_eq Cat leg K Rf _ (lt_of_getElem?_some a2), getElem_of_getElem?_some a2]
      simp only [nodeParts, if_pos (show n + 1 < n + 2 by omega)]
      rw [partsAt_eq Cat leg K Rf _ (lt_of_getElem?_some a1), getElem_of_getElem?_some a1]
      simp only [nodeParts]
      split
      · split
        · rfl
        · rfl
      · rfl
    · show (Record.partsAt Cat leg K Rf (n + 3)).port = none
      rw [partsAt_eq Cat leg K Rf _ (lt_of_getElem?_some a3), getElem_of_getElem?_some a3]
      exact compParts_port_none _ _ _

/-- The parts of the number `1` (a fixed tensor on the empty strings): its disc has the empty front. -/
theorem keepOK_unit {R : Record} {j t : ℕ} (he : R.exprs[j]? = some (.fixed t [] [])) :
    Record.KeepOK Cat leg K R j := by
  rw [Record.KeepOK, partsAt_eq Cat leg K R j (lt_of_getElem?_some he), getElem_of_getElem?_some he]
  simp only [nodeParts]
  split
  · right
    refine ⟨_, _, rfl, rfl, ?_⟩
    simp [Disc.front, Body.front, legWord, PlusCatalogue.flatW]
  · left; rfl

theorem keepOK_scalar {R : Record} {j c₀ a : ℕ} (he : R.exprs[j]? = some (.scalar c₀ a)) (ha : a < j)
    (h : Record.KeepOK Cat leg K R a) : Record.KeepOK Cat leg K R j := by
  have e : Record.partsAt Cat leg K R j = Record.partsAt Cat leg K R a := by
    rw [partsAt_eq Cat leg K R j (lt_of_getElem?_some he), getElem_of_getElem?_some he]
    simp only [nodeParts, if_pos ha]
  unfold Record.KeepOK; rw [e]; exact h

/-- **The box of a closed tree with no legs**: the number `1`. -/
theorem bNew_slUnitBox (r : Record) :
    BNew Cat leg K Dc Bc Lc c r (slUnitBox ops r) ∧ KeepPair Cat leg K (slUnitBox ops r) := by
  unfold slUnitBox
  dsimp only
  set n := r.exprs.length
  set L : List ENode := [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [],
    .scalar ops.qConst (n + 2)]
  have hn : (r.pushExprs L).exprs = r.exprs ++ L := Record.pushExprs_exprs _ _
  have hx : r.Extends (r.pushExprs L) := ⟨⟨[], by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩
  have ats : ∀ Rf, (r.pushExprs L).Extends Rf → Rf.exprs[n]? = some (.fixed ops.unitTag [] []) ∧
      Rf.exprs[n + 1]? = some (.scalar ops.qConst n) ∧ Rf.exprs[n + 2]? = some (.fixed ops.unitTag [] []) ∧
      Rf.exprs[n + 3]? = some (.scalar ops.qConst (n + 2)) := by
    intro Rf hR
    have a0 := at_new hn hR (i := 0) (by simp [L])
    have a1 := at_new hn hR (i := 1) (by simp [L])
    have a2 := at_new hn hR (i := 2) (by simp [L])
    have a3 := at_new hn hR (i := 3) (by simp [L])
    simp only [L, List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at a0 a1 a2 a3
    exact ⟨a0, a1, a2, a3⟩
  obtain ⟨b0, b1, -, -⟩ := ats _ (extends_refl _)
  refine ⟨⟨hx, formShape_of_forms hx fun h hh => Or.inl (by simpa [Record.pushExprs_forms] using hh),
    show Record.MapShape Cat c _ (n + 1) from .scalar b1 (by omega) (.one b0 trivial),
    fun Rf hR _ => bCritOK_of_none hn hR fun e he => ?_⟩, fun Rf hR => ?_⟩
  · simp only [L, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [ENode.BCritical]
  · obtain ⟨a0, a1, a2, a3⟩ := ats Rf hR
    exact show Record.KeepOK Cat leg K Rf (n + 1) ∧ Record.KeepOK Cat leg K Rf (n + 3) from
      ⟨keepOK_scalar a1 (by omega) (keepOK_unit a0), keepOK_scalar a3 (by omega) (keepOK_unit a2)⟩

theorem bNew_slBoxOf (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (scale : ℕ → ℕ) (s : Bool)
    (t : RTree) (N : ℕ) (r : Record) :
    BNew Cat leg K Dc Bc Lc c r (slBoxOf ops scale s t N r) ∧ KeepPair Cat leg K (slBoxOf ops scale s t N r) := by
  unfold slBoxOf
  split
  · exact bNew_slUnitBox ops r
  · exact bNew_slBoxStep ops hD hB hL scale s t N r

/-! ## The retirement of a closed tree -/

/-- **The retirement of a closed tree into a content grows the content with its form.** -/
theorem pBGrow_slRetire (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (scale : ℕ → ℕ) (s : Bool)
    (t t₀ : RTree) (N : ℕ) (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ)
    (cf : Option (List (ℕ × Bool))) (rf : Record × BVForm) :
    PBGrow Cat leg K Dc Bc Lc c rf (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  unfold slRetire
  dsimp only
  set ws := rf.1.program
  set rb := slBoxOf ops scale s t N rf.1
  set rbg := slRegroup t₀.clearStubs.contour.reverse rb
  set rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg
  set rbo := slRegroupOut V cf rbc
  set nV := slRegroupNodes rbo.1.program V
  set V' := nV.1.map fun q => (q, true)
  set rj := slJuxtStep ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2)
  set rr := slRotItems ops V' rj
  obtain ⟨b₀, k₀⟩ := bNew_slBoxOf (Cat := Cat) (leg := leg) ops hD hB hL scale s t N rf.1
  obtain ⟨g₁, k₁⟩ := pBGrow_slRegroup (Dc := Dc) (Bc := Bc) (Lc := Lc) (c := c) t₀.clearStubs.contour.reverse rb k₀
  obtain ⟨g₂, k₂⟩ := pBGrow_slCupChain (Dc := Dc) (Bc := Bc) (Lc := Lc) (c := c) ws (slStubCups ws t₀ stubs) rbg k₁
  have hNew : BNew Cat leg K Dc Bc Lc c rf.1 rbo := ((b₀.then g₁).then g₂).then (pBGrow_slRegroupOut V cf rbc k₂)
  obtain ⟨mV, hmV⟩ := slRegroupNodes_extends rbo.1.program V
  set s₀ : Record := { rbo.1 with program := nV.2 }
  have hV : rbo.1.Extends s₀ := ⟨⟨mV, hmV⟩, ⟨[], by simp [s₀]⟩⟩
  have hext₀ : rf.1.Extends s₀ := extends_trans hNew.ext hV
  -- the pair before the juxtaposition: the content with its form, on the record with the box
  have hP₀ : PBGrow Cat leg K Dc Bc Lc c rf (s₀, rf.2) := by
    refine ⟨hext₀, fun hF => formShape_of_forms hV (fun g hg => Or.inl (by simpa [s₀] using hg)) (hNew.forms hF),
      fun hm => hm.extend hext₀, fun Rf hR hF _ => ?_⟩
    intro j hj1 hj2 hlt e he hce
    exact hNew.step Rf (extends_trans hV hR) hF j hj1 (by simpa [s₀] using hj2) hlt e he hce
  have hJ := pBGrow_slJuxtStep (Cat := Cat) (leg := leg) (Dc := Dc) (Bc := Bc) (Lc := Lc) ops hD hB hL rbo.2 (s₀, rf.2)
    (hNew.map.extend hV)
  exact (hP₀.trans hJ).trans ((pBGrow_slRotItems ops V' rj).trans (pBGrow_slCloseItems _ _ rr))

/-! ## The move -/

section Move

variable {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)

/-- **The end of a move written by steps on a node with its form**: the record holds the old forms other than one
and the new form. -/
theorem finish_pBGrow {r r' : Record} {rf₀ rfE : Record × BVForm} (h0 : r.Extends rf₀.1)
    (hex : rf₀.1.exprs = r.exprs) (hP : PBGrow Cat leg K Dc Bc Lc c rf₀ rfE) (he : r'.exprs = rfE.1.exprs)
    (hp : r'.program = rfE.1.program) (hfm : rf₀.2 ∈ r.forms)
    (hforms : ∀ g ∈ r'.forms, g ∈ r.forms ∨ g = rfE.2) (hF₀ : Record.FormShape Cat c r → Record.FormShape Cat c rf₀.1) :
    Record.BGrow Cat leg K Dc Bc Lc c r r' := by
  have hE : rfE.1.Extends r' := ⟨⟨[], by simp [hp]⟩, ⟨[], by simp [he]⟩⟩
  have hext : r.Extends r' := extends_trans (extends_trans h0 hP.ext) hE
  refine ⟨hext, fun hF g hg => ?_, fun Rf hR hF => ?_⟩
  · rcases hforms g hg with hg' | rfl
    · exact (hF g hg').extend hext
    · exact (hP.map ((hF _ hfm).extend h0)).extend hE
  · intro j hj1 hj2 hlt e hej hce
    exact hP.step Rf (extends_trans hE hR) (hF₀ hF) ((hF _ hfm).extend h0) j (by rw [hex]; exact hj1)
      (by rw [← he]; exact hj2) hlt e hej hce

/-- **The shaded doubled leaf checks the constructions (C1)** (Lemma 14.9(b) with Lemma 14.22). -/
theorem shadedLeaf_moveSpecBodies (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) :
    MoveSpecBodies D K Kt letters decs PM Cat leg Dc Bc Lc c .shadedLeaf (shadedLeafOp ops test scale) := by
  refine moveSpecBodies_of_bGrow D decs PM fun x r r' d hH hA hop => ?_
  have hH' := hH
  obtain ⟨hI, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, hFS, -⟩ := hH'
  obtain ⟨e, hde⟩ := hden.exists_e
  have hA' := (sl_applies_slDart hde hu hA).1
  set d' := r.graph.slDart d
  have hf := slFace_mem hde hu hA'
  set f := r.faces.getD (Section14Record.faceOf r (r.graph.L d')) ([], [], 0)
  obtain ⟨hfm, -⟩ := Record.slFormOf_mem (hFS.2 f hf)
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hI d'
  have h0 : r.Extends ({ r with program := r.slProgram d' } : Record) := ⟨⟨more, hmore⟩, ⟨[], by simp⟩⟩
  have hF₀ : Record.FormShape Cat c r → Record.FormShape Cat c ({ r with program := r.slProgram d' } : Record) :=
    formShape_of_forms h0 fun g hg => Or.inl hg
  have hforms : ∀ (fE : BVForm) (g : BVForm),
      g ∈ (r.forms.filter fun h => decide (h.node ≠ f.2.2)) ++ [fE] → g ∈ r.forms ∨ g = fE := by
    intro fE g hg
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hg
    rcases hg with ⟨hg, -⟩ | rfl
    · exact Or.inl hg
    · exact Or.inr rfl
  unfold shadedLeafOp shadedLeafOpAt at hop
  simp only at hop
  split at hop
  · cases hop
  by_cases hfin : r.graph.slFinal d' = true
  · rw [if_pos hfin] at hop
    rcases htest : test (!r.graph.slSide d', r.slHubTree d', r.slProgram d') with _ | N'
    · rw [htest] at hop; cases hop
    rw [htest, Option.some.injEq] at hop
    subst hop
    exact finish_pBGrow (rf₀ := (({ r with program := r.slProgram d' } : Record), r.slFormOf f.2.2)) h0 rfl
      (((pBGrow_slRotItems ops _ _).trans (pBGrow_slRotItems ops _ _)).trans
        ((pBGrow_slRetire ops hD hB hL scale _ _ _ _ _ _ _ _ _).trans
          (pBGrow_slRetire ops hD hB hL scale _ _ _ _ _ _ _ _ _))) rfl rfl hfm (hforms _) hF₀
  · rw [if_neg hfin, Option.some.injEq] at hop
    subst hop
    exact finish_pBGrow (rf₀ := (({ r with program := r.slProgram d' } : Record), r.slFormOf f.2.2)) h0 rfl
      ((((pBGrow_slRotItems ops _ _).trans (pBGrow_slRotItems ops _ _)).trans
        ((pBGrow_slRetire ops hD hB hL scale _ _ _ _ _ _ _ _ _).trans (pBGrow_slRotItems ops _ _))).trans
          (pBGrow_slStubCloses _ _ _)) rfl rfl hfm (hforms _) hF₀

end Move

end SymPlGH.Paper.Section14Composite
