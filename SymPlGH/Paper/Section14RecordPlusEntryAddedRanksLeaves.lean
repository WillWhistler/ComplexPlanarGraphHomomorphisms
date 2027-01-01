module

public import SymPlGH.Paper.Section14RecordPlusEntryAddedLegLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksFlags

/-!
# The new variables of `D⁺` with readers on the added legs (Section 14.10; Lemma 14.37)

Two expressions that agree except at the legs, where an identity may become a reader (`LegUp`), have flags over the
variables of the second marking its new variables (`varFlags`): the readers that stand where the first expression has
the identity. The `k`-th new variable is the variable of the reader at the `k`-th leaf where the identity became a
reader (`changedLeaves`, `varLetters_changed`). For `D⁺` and `D⁺` with readers on the added legs, these leaves are the
leaves of the legs read backwards, in order (`changedLeaves_plusWith`), as soon as no run starts at a leg read
backwards (`runStarts_bwdOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **The flags of the new variables** of a second expression agreeing with a first one except at the legs: one flag
per variable of the second, set at the readers standing where the first has the identity. -/
def varFlags : CExpr S → CExpr S → List Bool
  | .comp f g, .comp f' g' => varFlags f f' ++ varFlags g g'
  | .tensor f g, .tensor f' g' => varFlags f f' ++ varFlags g g'
  | .identity _, .read _ => [true]
  | _, c' => List.replicate (nVars c') false

/-- **The leaves where the identity of the first expression is a reader of the second**, numbered from `o`. -/
def changedLeaves : CExpr S → CExpr S → ℕ → List ℕ
  | .comp f g, .comp f' g', o => changedLeaves f f' o ++ changedLeaves g g' (o + leafCount f)
  | .tensor f g, .tensor f' g', o => changedLeaves f f' o ++ changedLeaves g g' (o + leafCount f)
  | .identity _, .read _, o => [o]
  | _, _, _ => []

/-- **A leg of the first expression and of the second**: the same leaf, or the identity become a reader. -/
def LegUp (l l' : CExpr S) : Prop := IsLeaf l ∧ (l = l' ∨ ∃ x a, l = .identity x ∧ l' = .read a)

theorem varFlags_leaf_self {c : CExpr S} (h : IsLeaf c) : varFlags c c = List.replicate (nVars c) false := by
  cases c <;> first | rfl | exact absurd h id

theorem changedLeaves_leaf_self {c : CExpr S} (h : IsLeaf c) (o : ℕ) : changedLeaves c c o = [] := by
  cases c <;> first | rfl | exact absurd h id

theorem nVars_comp_add (f g : CExpr S) : nVars (.comp f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem nVars_tensor_add (f g : CExpr S) : nVars (.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem count_replicate_false (m : ℕ) : (List.replicate m false).count true = 0 := by
  simp [List.count_replicate]

theorem count_replicate_false' (m : ℕ) : (List.replicate m false).count false = m := by
  simp [List.count_replicate]

/-- **The flags of the new variables, counted.** -/
theorem varFlags_legUp : ∀ {c c' : CExpr S}, LegRel LegUp c c' → ∀ o,
    (varFlags c c').length = nVars c' ∧ (varFlags c c').count false = nVars c ∧
      (changedLeaves c c' o).length = (varFlags c c').count true ∧ leafCount c = leafCount c'
  | _, _, .plain (c := c) h, o => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      rw [varFlags_leaf_self hl, changedLeaves_leaf_self hl]
      simp [count_replicate_false, count_replicate_false']
  | _, _, .leg (c := c) (d := c') ⟨hl, h⟩, o => by
      rcases h with rfl | ⟨x, a, rfl, rfl⟩
      · rw [varFlags_leaf_self hl, changedLeaves_leaf_self hl]
        simp [count_replicate_false, count_replicate_false']
      · simp [varFlags, changedLeaves, nVars, CExpr.varKinds, leafCount]
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, o => by
      obtain ⟨a1, a2, a3, a4⟩ := varFlags_legUp hf o
      obtain ⟨b1, b2, b3, b4⟩ := varFlags_legUp hg (o + leafCount f)
      simp only [varFlags, changedLeaves, List.length_append, List.count_append, nVars_comp_add, leafCount]
      omega
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, o => by
      obtain ⟨a1, a2, a3, a4⟩ := varFlags_legUp hf o
      obtain ⟨b1, b2, b3, b4⟩ := varFlags_legUp hg (o + leafCount f)
      simp only [varFlags, changedLeaves, List.length_append, List.count_append, nVars_tensor_add, leafCount]
      omega

/-- **The `k`-th new variable is the variable of the reader at the `k`-th changed leaf.** -/
theorem varLetters_changed : ∀ {c c' : CExpr S}, LegRel LegUp c c' → ∀ (vb o k : ℕ),
    k < (varFlags c c').count true →
      (((changedLeaves c c' o).getD k 0, 1), vb + (trueIdx (varFlags c c')).getD k 0) ∈ varLetters c' vb o
  | _, _, .plain (c := c) h, vb, o, k, hk => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      rw [varFlags_leaf_self hl, count_replicate_false] at hk
      omega
  | _, _, .leg (c := c) (d := c') ⟨hl, h⟩, vb, o, k, hk => by
      rcases h with rfl | ⟨x, a, rfl, rfl⟩
      · rw [varFlags_leaf_self hl, count_replicate_false] at hk
        omega
      · simp only [varFlags, List.count_singleton_self] at hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp [varFlags, changedLeaves, trueIdx, varLetters]
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, vb, o, k, hk => by
      obtain ⟨a1, a2, a3, a4⟩ := varFlags_legUp hf o
      simp only [varFlags, changedLeaves, varLetters, List.count_append, List.mem_append] at hk ⊢
      rw [trueIdx_append]
      by_cases hkf : k < (varFlags f f').count true
      · left
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by rw [length_trueIdx]; omega)]
        exact varLetters_changed hf vb o k hkf
      · right
        have ih := varLetters_changed hg (vb + nVars f') (o + leafCount f') (k - (varFlags f f').count true)
          (by omega)
        rw [List.getD_append_right _ _ _ _ (by omega),
          getD_append_map _ _ _ _ (by rw [length_trueIdx, length_trueIdx]; omega),
          if_neg (by rw [length_trueIdx]; omega), length_trueIdx, a3, a1, ← a4]
        rw [← a4] at ih
        convert ih using 2
        omega
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, vb, o, k, hk => by
      obtain ⟨a1, a2, a3, a4⟩ := varFlags_legUp hf o
      simp only [varFlags, changedLeaves, varLetters, List.count_append, List.mem_append] at hk ⊢
      rw [trueIdx_append]
      by_cases hkf : k < (varFlags f f').count true
      · left
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by rw [length_trueIdx]; omega)]
        exact varLetters_changed hf vb o k hkf
      · right
        have ih := varLetters_changed hg (vb + nVars f') (o + leafCount f') (k - (varFlags f f').count true)
          (by omega)
        rw [List.getD_append_right _ _ _ _ (by omega),
          getD_append_map _ _ _ _ (by rw [length_trueIdx, length_trueIdx]; omega),
          if_neg (by rw [length_trueIdx]; omega), length_trueIdx, a3, a1, ← a4]
        rw [← a4] at ih
        convert ih using 2
        omega

theorem LegRel.mono {R R' : CExpr S → CExpr S → Prop} (h : ∀ c d, R c d → R' c d) :
    ∀ {c d : CExpr S}, LegRel R c d → LegRel R' c d
  | _, _, .plain hp => .plain hp
  | _, _, .leg hr => .leg (h _ _ hr)
  | _, _, .comp hf hg => .comp (LegRel.mono h hf) (LegRel.mono h hg)
  | _, _, .tensor hf hg => .tensor (LegRel.mono h hf) (LegRel.mono h hg)

/-- The changed leaves, read off the leaves side by side. -/
def idRead : CExpr S → CExpr S → Bool
  | .identity _, .read _ => true
  | _, _ => false

theorem changedLeaves_eq_leaves : ∀ {c c' : CExpr S}, LegRel LegUp c c' → ∀ o,
    changedLeaves c c' o = ((leavesFrom c o).zip (leavesFrom c' o)).filterMap
      fun e => if idRead e.1.2 e.2.2 then some e.1.1 else none
  | _, _, .plain (c := c) h, o => by
      have hl : IsLeaf c := by cases c <;> simp_all [PlainLeaf, IsLeaf]
      rw [changedLeaves_leaf_self hl, (leavesFrom_leaf hl o).1]
      cases c <;> simp_all [idRead, IsLeaf]
  | _, _, .leg (c := c) (d := c') ⟨hl, h⟩, o => by
      rcases h with rfl | ⟨x, a, rfl, rfl⟩
      · rw [changedLeaves_leaf_self hl, (leavesFrom_leaf hl o).1]
        cases c <;> simp_all [idRead, IsLeaf]
      · simp [changedLeaves, leavesFrom, idRead]
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, o => by
      have a4 := (varFlags_legUp hf o).2.2.2
      have hlen := (LegRel.leaves (fun c d (h : LegUp c d) => by
        rcases h with ⟨hl, rfl | ⟨x, a, rfl, rfl⟩⟩
        · exact ⟨hl, hl⟩
        · exact ⟨trivial, trivial⟩) hf o).2.length_eq
      simp only [changedLeaves, leavesFrom, changedLeaves_eq_leaves hf, changedLeaves_eq_leaves hg, ← a4]
      rw [List.zip_append hlen, List.filterMap_append]
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, o => by
      have a4 := (varFlags_legUp hf o).2.2.2
      have hlen := (LegRel.leaves (fun c d (h : LegUp c d) => by
        rcases h with ⟨hl, rfl | ⟨x, a, rfl, rfl⟩⟩
        · exact ⟨hl, hl⟩
        · exact ⟨trivial, trivial⟩) hf o).2.length_eq
      simp only [changedLeaves, leavesFrom, changedLeaves_eq_leaves hf, changedLeaves_eq_leaves hg, ← a4]
      rw [List.zip_append hlen, List.filterMap_append]

end Generic

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **No run starts at a leg read backwards**: the wire of a target leg whose letter is read as its dual does not
leave its local tensor there. -/
theorem runStarts_bwdOut {i j o : ℕ} (h : Record.bwdOut Cat K r i j o = true) : Record.runStarts Cat K r i j o = false := by
  unfold Record.bwdOut at h
  unfold Record.runStarts Record.legLeaving
  cases hw : Record.legWords Cat K r i j with
  | none => simp
  | some uv =>
      rw [hw] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, ⟨h1, -⟩, h3⟩ := h
      rw [List.getD_eq_getElem?_getD] at h3
      simp [show ¬ o < uv.1.length by omega, h3]

theorem stdLegS_legUp (starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    LegUp (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j o a)
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i j o a) := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg Record.addStarts
  refine ⟨by split_ifs <;> trivial, ?_⟩
  by_cases hs : Record.fwdOut Cat K r i j o = true
  · simp [hs]
  · by_cases h1 : starts i j o = true
    · simp [hs, h1]
    · by_cases h2 : Record.bwdOut Cat K r i j o = true
      · right; simp [hs, h1, h2]
      · left; simp [hs, h1, h2]

/-- **`D⁺` and `D⁺` with readers on the added legs agree except at the legs, where an identity may become a
reader.** -/
theorem plusWith_legUp (starts : ℕ → ℕ → ℕ → Bool) :
    LegRel LegUp (Record.plusWith Cat starts K r).2 (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 :=
  LegRel.mono (fun c d h => by obtain ⟨i, j, o, a, rfl, rfl⟩ := h; exact stdLegS_legUp Cat K r starts i j o a)
    (plusWithG_legRel Cat (leg₁ := Cat.stdLegS r.program (Record.fwdOut Cat K r) starts)
      (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K r)

theorem fwdOut_eq_false_of_bwdOut {i j o : ℕ} (h : Record.bwdOut Cat K r i j o = true) :
    Record.fwdOut Cat K r i j o = false := by
  unfold Record.bwdOut at h
  unfold Record.fwdOut
  cases hw : Record.legWords Cat K r i j with
  | none => simp
  | some uv =>
      rw [hw] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [fwdOutLeg, h.2, Bool.not_true, Bool.and_false]

theorem idRead_stdLegS (starts : ℕ → ℕ → ℕ → Bool)
    (hs : ∀ i j o, Record.bwdOut Cat K r i j o = true → starts i j o = false) (i j o : ℕ) (a b : Letter) :
    idRead (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i j o a)
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i j o b) =
        Record.bwdOut Cat K r i j o := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg Record.addStarts
  cases hb : Record.bwdOut Cat K r i j o
  · simp only [Bool.or_false]
    split_ifs <;> rfl
  · simp [fwdOut_eq_false_of_bwdOut Cat K r hb, hs i j o hb, idRead]

theorem filterMap_zip_of_forall₂ {α β γ δ : Type} {RA : α → β → Prop} {RB : α → γ → Prop} (g : β × γ → Option δ)
    (h : α → Option δ) (helem : ∀ t a b, RA t a → RB t b → g (a, b) = h t) :
    ∀ {T : List α} {A : List β} {B : List γ}, List.Forall₂ RA T A → List.Forall₂ RB T B →
      (A.zip B).filterMap g = T.filterMap h
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons ha hA, .cons hb hB => by
      rw [List.zip_cons_cons, List.filterMap_cons, List.filterMap_cons, helem _ _ _ ha hb,
        filterMap_zip_of_forall₂ g h helem hA hB]

theorem filter_filterMap_map {α β γ : Type} (f : α → Option β) (p : β → Bool) (q : β → γ) :
    ∀ T : List α, ((T.filterMap f).filter p).map q = T.filterMap fun t => (f t).bind fun e => if p e then some (q e) else none
  | [] => rfl
  | t :: T => by
      rw [List.filterMap_cons, List.filterMap_cons]
      cases f t with
      | none => exact filter_filterMap_map f p q T
      | some e =>
          simp only [Option.bind_some]
          by_cases he : p e
          · simp [List.filter_cons, he, filter_filterMap_map f p q T]
          · simp [List.filter_cons, he, filter_filterMap_map f p q T]

/-- The marker at a leaf, if any. -/
def markerAt (e : ℕ × CExpr P.R.signature) : Option (ℕ × ℕ × (ℕ × Bool)) :=
  match e.2 with
  | .table l s t => if s.2 && t.2 && s == t then some (e.1, l, s) else none
  | _ => none

theorem markers_eq_filterMap (c : CExpr P.R.signature) : markers c = (leavesFrom c 0).filterMap markerAt := by
  unfold markers; congr 1; funext e; rcases e with ⟨o, c⟩; cases c <;> rfl

theorem markerAt_plain {e : ℕ × CExpr P.R.signature} (h : PlainLeaf e.2) : markerAt e = none := by
  obtain ⟨o, c⟩ := e
  cases c <;> simp_all [markerAt, PlainLeaf]

theorem idRead_self {n : ℕ} {S : CouponSignature n} (c : CExpr S) : idRead c c = false := by
  cases c <;> rfl

/-- **The changed leaves of `D⁺` with readers on the added legs are the leaves of the legs read backwards**, in order,
when no reader of `D⁺` stands at a leg read backwards. -/
theorem changedLeaves_plusWith (starts : ℕ → ℕ → ℕ → Bool)
    (hs : ∀ i j o, Record.bwdOut Cat K r i j o = true → starts i j o = false) :
    changedLeaves (Record.plusWith Cat starts K r).2 (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 0 =
      (Record.bwdLegs Cat K r).map Prod.fst := by
  rw [changedLeaves_eq_leaves (plusWith_legUp Cat K r starts)]
  have hA := (LegRel.leaves (fun c d h => by
    obtain ⟨i, j, o, a, rfl, rfl⟩ := h
    exact ⟨isLeaf_legTag Cat r i j o a, isLeaf_stdLegS Cat r _ _ i j o a⟩)
    (plusWithG_legRel Cat (leg₁ := Cat.legTag r.program)
      (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K r) 0).2
  have hB := (LegRel.leaves (fun c d h => by
    obtain ⟨i, j, o, a, rfl, rfl⟩ := h
    exact ⟨isLeaf_legTag Cat r i j o a, isLeaf_stdLegS Cat r _ _ i j o a⟩)
    (plusWithG_legRel Cat (leg₁ := Cat.legTag r.program)
      (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K r) 0).2
  unfold Record.bwdLegs
  rw [markers_eq_filterMap, filter_filterMap_map]
  refine filterMap_zip_of_forall₂ _ _ ?_ hA hB
  intro t a b ha hb
  obtain ⟨e1, ha⟩ := ha
  obtain ⟨e2, hb⟩ := hb
  rcases ha with ⟨hta, hpl⟩ | ⟨i, j, o, x, htx, hax⟩
  · rcases hb with ⟨htb, -⟩ | ⟨i', j', o', x', htx', -⟩
    · simp only
      rw [← hta, ← htb, idRead_self, markerAt_plain hpl]
      rfl
    · rw [htx'] at hpl
      simp [PlainLeaf, PlusCatalogue.legTag] at hpl
  · rcases hb with ⟨-, hpl⟩ | ⟨i', j', o', x', htx', hbx⟩
    · rw [htx] at hpl
      simp [PlainLeaf, PlusCatalogue.legTag] at hpl
    · have hc : legCode i j o = legCode i' j' o' := by
        rw [htx] at htx'
        simp only [PlusCatalogue.legTag, CExpr.table.injEq] at htx'
        exact htx'.1
      have hijo : (i, j, o) = (i', j', o') := by
        rw [← legOfCode_legCode i j o, ← legOfCode_legCode i' j' o', hc]
      simp only [Prod.mk.injEq] at hijo
      obtain ⟨rfl, rfl, rfl⟩ := hijo
      have hm : markerAt t = some (t.1, legCode i j o, (Cat.leafAddr r.program x, true)) := by
        unfold markerAt; rw [htx]; simp [PlusCatalogue.legTag]
      simp only
      rw [hax, hbx, idRead_stdLegS Cat K r starts hs, hm, Option.bind_some, legOfCode_legCode, e1]

end Record

end SymPlGH.Paper.Section14Record
