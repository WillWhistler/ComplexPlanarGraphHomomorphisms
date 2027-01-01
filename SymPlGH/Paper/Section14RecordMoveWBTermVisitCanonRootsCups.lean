module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsFacts

/-!
# The cups of a face of a host visit of every corner, by gaps (proof of Theorem 14.10, `The diagram`)

For a host visit of every corner of the host but `q`, read by names (`VisitFactsAll`), the cups of the junction of an
edge of the host (`OState.junction`) are the cups between consecutive visits whose later visit lies on that edge
(`junction_cups_eq`), and so the cups of a white face (`OState.visFaceCups`) are, up to order, the cups between
consecutive visits read in the face (`visFaceCups_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Cups of runs and of tagged chains -/

theorem visitsCups_eq_gap {α : Type} (e : α) : ∀ T : List (List ℕ × List ℕ × List ℕ),
    visitsCups T = (visitGapCups (T.map fun z => (e, (z.1, z.2.2)))).map Prod.snd
  | [] => rfl
  | [_] => rfl
  | z :: z' :: zs => by
      have ih := visitsCups_eq_gap e (z' :: zs)
      simp only [List.map_cons] at ih ⊢
      simp only [visitsCups, visitGapCups, List.map_cons, ih]

theorem fringeVisits_tag {α : Type} (e : α) : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    xys.length = fs.length → (fringeVisits fs xys).map (fun z => (e, (z.1, z.2.2))) = xys.map (e, ·)
  | [], [], _ => rfl
  | f :: fs, xy :: xys, h => by
      have ih := fringeVisits_tag e fs xys (by simpa using h)
      simp only [fringeVisits, List.zip_cons_cons, List.map_cons] at ih ⊢
      rw [ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem visitGapCups_tags {α : Type} : ∀ (l : List (α × (List ℕ × List ℕ))), ∀ c ∈ visitGapCups l,
    ∃ a ∈ l.tail, c.1 = a.1
  | [], c, h => by simp [visitGapCups] at h
  | [_], c, h => by simp [visitGapCups] at h
  | a :: b :: l, c, h => by
      simp only [visitGapCups, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨b, by simp, rfl⟩
      · obtain ⟨x, hx, e⟩ := visitGapCups_tags (b :: l) c h
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

theorem visitGapCups_concat {α : Type} (l : List (α × (List ℕ × List ℕ))) (b : α × (List ℕ × List ℕ)) :
    visitGapCups (l ++ [b]) = visitGapCups l ++ (l.getLast?.map fun a => (b.1, (a.2.2, b.2.1.reverse))).toList := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · rfl
  · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, visitGapCups_append_cons]
    simp [visitGapCups]

theorem visitGapCups_cons_eq {α : Type} (a : α × (List ℕ × List ℕ)) {T B : List (α × (List ℕ × List ℕ))}
    (hg : visitGapCups T = visitGapCups B) (hx : T.map (fun a => a.2.1) = B.map (fun a => a.2.1)) :
    (visitGapCups (a :: T)).map Prod.snd =
      (match B.head? with
        | some b => [(a.2.2, b.2.1.reverse)]
        | none => []) ++ (visitGapCups B).map Prod.snd := by
  cases T with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B' => simp at hx
  | cons c T' =>
    cases B with
    | nil => simp at hx
    | cons b B' =>
      simp only [List.map_cons, List.cons.injEq] at hx
      simp only [visitGapCups, List.map_cons, List.head?_cons, hx.1, ← hg]
      rfl

/-- **The cups between consecutive visits with the edge `e`**, in a chain of blocks: the block of `e` after visits
with other edges and before visits with other edges. -/
theorem gapCups_block {α : Type} [DecidableEq α] (e : α) (A Bk C : List (α × (List ℕ × List ℕ)))
    (hA : ∀ a ∈ A, a.1 ≠ e) (hB : ∀ a ∈ Bk, a.1 = e) (hC : ∀ a ∈ C, a.1 ≠ e) :
    ((visitGapCups (A ++ Bk ++ C)).filter fun c => decide (c.1 = e)).map Prod.snd =
      (match A.getLast?, Bk.head? with
        | some a, some b => [(a.2.2, b.2.1.reverse)]
        | _, _ => []) ++ (visitGapCups Bk).map Prod.snd := by
  have hBg : ∀ c ∈ visitGapCups Bk, c.1 = e := fun c hc => by
    obtain ⟨a, ha, h⟩ := visitGapCups_tags Bk c hc
    rw [h]; exact hB a (List.mem_of_mem_tail ha)
  have hAg : ∀ c ∈ visitGapCups A, c.1 ≠ e := fun c hc => by
    obtain ⟨a, ha, h⟩ := visitGapCups_tags A c hc
    rw [h]; exact hA a (List.mem_of_mem_tail ha)
  have hCg : ∀ (c₀ : α × (List ℕ × List ℕ)) (C' : List (α × (List ℕ × List ℕ))), C = c₀ :: C' →
      ∀ c ∈ visitGapCups (c₀ :: C'), c.1 ≠ e := fun c₀ C' hc c h => by
    obtain ⟨a, ha, h'⟩ := visitGapCups_tags _ c h
    rw [h']; exact hC a (by rw [hc]; exact List.mem_of_mem_tail ha)
  have filt_none : ∀ X : List (α × (List ℕ × List ℕ)), (∀ c ∈ X, c.1 ≠ e) →
      X.filter (fun c => decide (c.1 = e)) = [] := fun X h =>
    List.filter_eq_nil_iff.mpr fun c hc => by simpa using h c hc
  have filt_all : ∀ X : List (α × (List ℕ × List ℕ)), (∀ c ∈ X, c.1 = e) →
      X.filter (fun c => decide (c.1 = e)) = X := fun X h => List.filter_eq_self.mpr fun c hc => by simpa using h c hc
  cases Bk with
  | nil =>
    simp only [List.append_nil, List.head?_nil, visitGapCups, List.map_nil]
    have : ∀ c ∈ visitGapCups (A ++ C), c.1 ≠ e := fun c hc => by
      obtain ⟨a, ha, h⟩ := visitGapCups_tags _ c hc
      rw [h]
      rcases List.mem_append.mp (List.mem_of_mem_tail ha) with h' | h'
      · exact hA a h'
      · exact hC a h'
    rw [filt_none _ this]
    cases A.getLast? <;> rfl
  | cons b Bk' =>
    rw [List.append_assoc, List.cons_append, visitGapCups_append_cons, visitGapCups_concat, List.filter_append,
      List.filter_append, filt_none _ hAg, List.nil_append]
    have hb : b.1 = e := hB b List.mem_cons_self
    have e₁ : ((A.getLast?.map fun a => (b.1, (a.2.2, b.2.1.reverse))).toList.filter fun c => decide (c.1 = e)) =
        (A.getLast?.map fun a => (b.1, (a.2.2, b.2.1.reverse))).toList :=
      filt_all _ fun c hc => by
        cases h : A.getLast? with
        | none => rw [h] at hc; simp at hc
        | some a => rw [h] at hc; simp at hc; rw [hc]; exact hb
    rw [e₁]
    -- the block and what comes after it
    have e₂ : ((visitGapCups (b :: Bk' ++ C)).filter fun c => decide (c.1 = e)) = visitGapCups (b :: Bk') := by
      cases C with
      | nil => rw [List.append_nil, filt_all _ hBg]
      | cons c₀ C' =>
        rw [visitGapCups_append_cons, visitGapCups_concat, List.filter_append, List.filter_append, filt_all _ hBg,
          filt_none _ (hCg c₀ C' rfl)]
        have hc₀ : c₀.1 ≠ e := hC c₀ List.mem_cons_self
        have : (((b :: Bk').getLast?.map fun a => (c₀.1, (a.2.2, c₀.2.1.reverse))).toList.filter
            fun c => decide (c.1 = e)) = [] := filt_none _ fun c hc => by
          cases h : (b :: Bk').getLast? with
          | none => rw [h] at hc; simp at hc
          | some a => rw [h] at hc; simp at hc; rw [hc]; exact hc₀
        rw [this]; simp
    rw [show b :: Bk' ++ C = b :: (Bk' ++ C) from rfl] at e₂
    rw [e₂, List.map_append]
    cases A.getLast? <;> simp

/-! ## The cups of a junction -/

section Junction

variable {dim : ℕ → ℕ} {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll dim t t' pl)

/-- The block of visits along an edge. -/
abbrev tagBlock (t : OState D) (pl : VisitPlan D) (e : D) : List (D × (List ℕ × List ℕ)) :=
  (pl.fsd e ++ (pl.csd (t.S.right e)).toList).map (e, ·)

theorem hostTagged_eq_blocks (t : OState D) (pl : VisitPlan D) :
    hostTagged t.S pl.L pl.fsd pl.csd = pl.L.flatMap (tagBlock t pl) := rfl

include vf in
/-- The head of the host is the edge after `q`. -/
theorem VisitFactsAll.head_eq : pl.L.head? = some (t.S.left pl.q) := by
  have hc := vf.hostCycle
  have hl := vf.last
  obtain ⟨L', z, hL⟩ := List.eq_nil_or_concat pl.L |>.resolve_left (fun h => hc.1 h)
  rw [List.concat_eq_append] at hL
  rw [hL, List.getLast?_concat, Option.some.injEq] at hl
  have hlen : 0 < pl.L.length := hc.length_pos
  have h := hc.2.2 (pl.L.length - 1) (by omega)
  have e₀ : (pl.L.length - 1 + 1) % pl.L.length = 0 := by rw [Nat.sub_add_cancel hlen, Nat.mod_self]
  simp only [e₀] at h
  have e₁ : pl.L[pl.L.length - 1] = z := by simp [hL]
  rw [e₁, hl] at h
  have h' : pl.L[0] = t.S.left pl.q := by
    rw [← h]
    show t.S.left (t.S.right (t.S.right pl.q)) = _
    rw [t.C.pairInvolutive]
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, h']

include vf in
/-- **The cups of the junction of an edge of the host** are the cups between consecutive visits whose later visit is
on that edge. -/
theorem VisitFactsAll.junction_cups_eq {e : D} (he : e ∈ pl.L) :
    visitsCups (t.junction pl.fsd pl.csd e) =
      ((visitGapCups (hostTagged t.S pl.L pl.fsd pl.csd)).filter fun c => decide (c.1 = e)).map Prod.snd := by
  have hnd := vf.hostCycle.2.1
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem he
  have he₁ : e ∉ L₁ := by
    rw [hL] at hnd; exact fun h => (List.nodup_append.mp hnd).2.2 e h e List.mem_cons_self rfl
  have he₂ : e ∉ L₂ := by
    rw [hL] at hnd; exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have htag : ∀ (M : List D), e ∉ M → ∀ a ∈ M.flatMap (tagBlock t pl), a.1 ≠ e := fun M hM a ha => by
    obtain ⟨e', he', ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨xy, -, rfl⟩ := List.mem_map.mp ha'
    exact fun h => hM (h ▸ he')
  rw [hostTagged_eq_blocks, hL, List.flatMap_append, List.flatMap_cons, ← List.append_assoc,
    gapCups_block e _ _ _ (htag L₁ he₁) (fun a ha => by obtain ⟨xy, -, rfl⟩ := List.mem_map.mp ha; rfl)
      (htag L₂ he₂)]
  -- the run of the edge and its cups
  have hl : (pl.fsd e).length = (t.fringes e).length := vf.fsd_len e he
  obtain ⟨T', hT', hg, hx⟩ : ∃ T', (fringeVisits (t.fringes e) (pl.fsd e) ++
      ((pl.csd (t.S.right e)).map fun xy => (xy.1, ([] : List ℕ), ([] : List ℕ))).toList).map
        (fun z => (e, (z.1, z.2.2))) = T' ∧ visitGapCups T' = visitGapCups (tagBlock t pl e) ∧
        T'.map (fun a => a.2.1) = (tagBlock t pl e).map (fun a => a.2.1) := by
    refine ⟨_, rfl, ?_, ?_⟩
    · unfold tagBlock
      rw [List.map_append, List.map_append, fringeVisits_tag e _ _ hl]
      cases pl.csd (t.S.right e) with
      | none => rfl
      | some xy =>
        simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil, List.append_nil]
        rw [visitGapCups_concat, visitGapCups_concat]
    · unfold tagBlock
      rw [List.map_append, List.map_append, fringeVisits_tag e _ _ hl]
      cases pl.csd (t.S.right e) <;> simp
  unfold OState.junction
  rw [List.append_assoc]
  -- the visit of the corner before the edge
  cases hL₁ : L₁.reverse with
  | nil =>
    have h0 : L₁ = [] := List.reverse_eq_nil_iff.mp hL₁
    subst h0
    have hq : t.S.left⁻¹ e = pl.q := by
      have := vf.head_eq
      rw [hL] at this
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
      rw [this]; simp
    have hcq : pl.csd (t.S.left⁻¹ e) = none := by
      rw [hq]
      cases h : pl.csd pl.q with
      | none => rfl
      | some _ => exact absurd ((vf.csd_some pl.q).mp (by rw [h]; rfl)).2 (by simp)
    rw [hcq]
    simp only [Option.map_none, Option.toList_none, List.nil_append, List.flatMap_nil, List.getLast?_nil]
    rw [visitsCups_eq_gap e, hT', hg]
  | cons e₀ L₁r =>
    have hL₁' : L₁ = L₁r.reverse ++ [e₀] := by rw [← List.reverse_reverse L₁, hL₁]; simp
    -- the edge before `e` ends at the corner before `e`
    have hnext : facePerm t.S e₀ = e := by
      have hc := vf.hostCycle
      have hi : L₁r.reverse.length < pl.L.length := by rw [hL, hL₁']; simp
      have h := hc.2.2 L₁r.reverse.length hi
      have e₁ : pl.L[L₁r.reverse.length] = e₀ := by simp [hL, hL₁']
      have e₂ : (L₁r.reverse.length + 1) % pl.L.length = L₁r.reverse.length + 1 :=
        Nat.mod_eq_of_lt (by rw [hL, hL₁']; simp)
      rw [e₁] at h
      simp only [e₂] at h
      rw [h]; simp [hL, hL₁']
    have hc₀ : t.S.right e₀ = t.S.left⁻¹ e := by
      rw [← hnext]; show t.S.right e₀ = t.S.left⁻¹ (t.S.left (t.S.right e₀)); simp
    have hne : t.S.left⁻¹ e ≠ pl.q := by
      intro h
      have hh := vf.head_eq
      have : e = t.S.left pl.q := by rw [← h]; simp
      rw [hL, hL₁'] at hh
      simp only [List.append_assoc, List.singleton_append, List.head?_append] at hh
      cases hr : L₁r.reverse with
      | nil =>
        rw [hr] at hh
        simp only [List.head?_nil, Option.none_or, List.head?_cons, Option.some.injEq] at hh
        rw [hL, hL₁', hr, hh, ← this] at hnd
        simp at hnd
      | cons y ys =>
        rw [hr] at hh
        simp only [List.head?_cons, Option.some_or, Option.some.injEq] at hh
        rw [hL, hL₁', hr, hh, ← this] at hnd
        simp at hnd
    obtain ⟨xy, hxy⟩ : ∃ xy, pl.csd (t.S.left⁻¹ e) = some xy := by
      have := (vf.csd_some (t.S.left⁻¹ e)).mpr ⟨by simp [he], hne⟩
      exact Option.isSome_iff_exists.mp this
    have hlast : (L₁.flatMap (tagBlock t pl)).getLast? = some (e₀, xy) := by
      rw [hL₁', List.flatMap_append, List.flatMap_singleton, tagBlock, hc₀, hxy, List.getLast?_append]
      simp
    rw [hxy, hlast]
    simp only [Option.map_some, Option.toList_some, List.singleton_append]
    rw [visitsCups_eq_gap e, List.map_cons, hT', visitGapCups_cons_eq _ hg hx]
    cases tagBlock t pl e <;> rfl


/-! ## The cups of a face -/

theorem chainCups_const (g : D → List (List ℕ × List ℕ)) :
    ∀ (p : D) (ws : List D), chainCups (fun w _ => g w) p ws = ws.reverse.flatMap g
  | _, [] => rfl
  | p, w :: ws => by
      rw [chainCups, chainCups_const g w ws, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]

theorem flatMap_append_perm {β γ : Type} [DecidableEq γ] (f g : β → List γ) (l : List β) :
    (l.flatMap fun w => f w ++ g w).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.flatMap_cons]
    refine ((List.Perm.refl _).append ih).trans ?_
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append]
    omega

theorem flatMap_single_of_nodup {β α γ : Type} [DecidableEq α] (r : β → α) (a : α) (x : γ) :
    ∀ (Lw : List β), (Lw.map r).Nodup →
      (Lw.flatMap fun w => if a = r w then [x] else []) = if (Lw.any fun w => decide (r w = a)) then [x] else []
  | [], _ => rfl
  | w :: Lw, hnd => by
      have ih := flatMap_single_of_nodup r a x Lw (List.nodup_cons.mp hnd).2
      simp only [List.flatMap_cons, ih, List.any_cons]
      by_cases h : a = r w
      · have hn : (Lw.any fun w => decide (r w = a)) = false := by
          rw [List.any_eq_false]
          intro y hy hy'
          apply (List.nodup_cons.mp hnd).1
          refine List.mem_map.mpr ⟨y, hy, ?_⟩
          have : r y = a := by simpa using hy'
          rw [this, h]
        simp only [hn, Bool.or_false, Bool.false_eq_true, ite_false, List.append_nil]
        simp [h]
      · have h' : decide (r w = a) = false := by simp [Ne.symm h]
        simp [h, h']

/-- **Cups filtered by a face, edge by edge**: the cups whose edge is across a dart of the face are, up to order, the
cups of each edge across a dart of the face, when the darts of the face have distinct edges. -/
theorem filter_any_perm {β α γ : Type} [DecidableEq α] [DecidableEq γ] (r : β → α) (Lw : List β)
    (hnd : (Lw.map r).Nodup) :
    ∀ X : List (α × γ), ((X.filter fun c => Lw.any fun w => decide (r w = c.1)).map Prod.snd).Perm
      (Lw.flatMap fun w => (X.filter fun c => decide (c.1 = r w)).map Prod.snd)
  | [] => by simp
  | c :: X => by
      have ih := filter_any_perm r Lw hnd X
      have e : (Lw.flatMap fun w => ((c :: X).filter fun c' => decide (c'.1 = r w)).map Prod.snd) =
          Lw.flatMap fun w => (if c.1 = r w then [c.2] else []) ++
            (X.filter fun c' => decide (c'.1 = r w)).map Prod.snd := by
        refine List.flatMap_congr fun w _ => ?_
        simp only [List.filter_cons]
        by_cases h : c.1 = r w <;> simp [h]
      rw [e]
      refine List.Perm.trans ?_ (flatMap_append_perm _ _ Lw).symm
      rw [flatMap_single_of_nodup r c.1 c.2 Lw hnd, List.filter_cons]
      by_cases h : (Lw.any fun w => decide (r w = c.1)) = true
      · simp only [h, ite_true, List.map_cons, List.singleton_append]
        exact ih.cons _
      · simp only [h, Bool.false_eq_true, ite_false, List.nil_append]
        exact ih

include vf in
/-- **The cups of a white face are, up to order, the cups between consecutive visits read in the face.** -/
theorem VisitFactsAll.visFaceCups_perm {Lw : List D} (hnd : Lw.Nodup) :
    (t.visFaceCups pl.L pl.fsd pl.csd Lw).Perm
      (faceCupsOf (fun e => Lw.any fun w => decide (t.S.right w = e)) (hostTagged t.S pl.L pl.fsd pl.csd)) := by
  have hnd' : (Lw.map t.S.right).Nodup := hnd.map t.S.right.injective
  have hv : (t.visFaceCups pl.L pl.fsd pl.csd Lw).Perm (Lw.flatMap (t.visCupsAt pl.L pl.fsd pl.csd)) := by
    unfold OState.visFaceCups
    cases hg : Lw.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.mp hg]
      exact List.Perm.refl _
    | some g =>
      simp only
      rw [chainCups_const]
      exact List.reverse_perm Lw |>.flatMap_right _
  refine hv.trans ?_
  unfold faceCupsOf
  refine List.Perm.trans ?_ (filter_any_perm t.S.right Lw hnd' _).symm
  refine List.Perm.of_eq (List.flatMap_congr fun w _ => ?_)
  unfold OState.visCupsAt
  split
  · rename_i h
    exact vf.junction_cups_eq h
  · rename_i h
    symm
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro c hc hce
    obtain ⟨a, ha, hca⟩ := visitGapCups_tags _ c hc
    have hce' : c.1 = t.S.right w := by simpa using hce
    obtain ⟨e', he', ha'⟩ := List.mem_flatMap.mp (List.mem_of_mem_tail ha)
    obtain ⟨xy, -, rfl⟩ := List.mem_map.mp ha'
    exact h (by rw [← hce', hca]; exact he')

end Junction

end SymPlGH.Decision.Even.Open
