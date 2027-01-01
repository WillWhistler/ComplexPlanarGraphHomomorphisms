module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsValue

/-!
# The host visit skipping the empty roots, read by names (proof of Theorem 14.10, `The diagram`)

For a host visit of every corner of the host but `q`, read by names (`VisitFactsAll`), from a state `t` without ghosts
to `t'`: wrapping the ghost roots of `t'` and removing every ghost at once (`OState.wrapRoot`, `OState.canonU`) gives
the host visit of `t` skipping the empty roots, read by names (`VisitFacts`, with the plan `VisitPlan.dropRoots`): the
strip of the visit of an empty root is a ghost, and capping it joins the cups on its two sides, or passes the outer
side of the chain of visits on to the next visit (`VisitFactsAll.dropRoots_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14Record

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Inner sides of chains -/

theorem mem_visitLegs_iff {n : ℕ} : ∀ l : List (List ℕ × List ℕ),
    n ∈ visitLegs l ↔ (∃ a ∈ l.dropLast, n ∈ a.2) ∨ (∃ b ∈ l.tail, n ∈ b.1)
  | [] => by simp [visitLegs]
  | [a] => by simp [visitLegs]
  | a :: b :: r => by
      have ih := mem_visitLegs_iff (n := n) (b :: r)
      simp only [visitLegs, List.mem_append, ih, List.dropLast_cons_cons, List.tail_cons, List.mem_cons,
        exists_eq_or_imp]
      constructor
      · rintro ((h | h) | (⟨x, hx, h⟩ | ⟨y, hy, h⟩))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr ⟨x, hx, h⟩)
        · exact Or.inr (Or.inr ⟨y, hy, h⟩)
      · rintro ((h | ⟨x, hx, h⟩) | (h | ⟨y, hy, h⟩))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl ⟨x, hx, h⟩)
        · exact Or.inl (Or.inr h)
        · cases r with
          | nil => simp at hy
          | cons c r' =>
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact Or.inr (Or.inr ⟨y, by simp, h⟩)
            · exact Or.inr (Or.inr ⟨y, by simp [hy], h⟩)

theorem sublist_dropLast' {α : Type} : ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → l₁.dropLast.Sublist l₂.dropLast
  | _, _, .slnil => .slnil
  | l₁, x :: l₂, .cons _ h => by
      have ih := sublist_dropLast' h
      cases l₂ with
      | nil =>
        have : l₁ = [] := List.eq_nil_of_sublist_nil h
        subst this; exact List.nil_sublist _
      | cons y l₂' =>
        rw [List.dropLast_cons_cons]
        exact ih.cons _
  | x :: l₁, _ :: l₂, .cons₂ _ h => by
      have ih := sublist_dropLast' h
      cases l₁ with
      | nil => exact List.nil_sublist _
      | cons y l₁' =>
        cases l₂ with
        | nil => exact absurd h (by simp)
        | cons z l₂' =>
          rw [List.dropLast_cons_cons, List.dropLast_cons_cons]
          exact ih.cons_cons _

/-- **The inner sides of a sub-chain are inner sides of the chain.** -/
theorem innerLegs_sublist {α : Type} {c c' : List (α × (List ℕ × List ℕ))} (h : c'.Sublist c) :
    ∀ n ∈ innerLegs c', n ∈ innerLegs c := by
  intro n hn
  unfold innerLegs at hn ⊢
  rw [mem_visitLegs_iff] at hn ⊢
  have hm := h.map Prod.snd
  rcases hn with ⟨a, ha, hn⟩ | ⟨b, hb, hn⟩
  · exact Or.inl ⟨a, (sublist_dropLast' hm).subset ha, hn⟩
  · exact Or.inr ⟨b, hm.tail.subset hb, hn⟩

theorem mem_tail_append_cons {β : Type} (A : List β) (p k : β) (B : List β) : k ∈ (A ++ p :: k :: B).tail := by
  cases A <;> simp

theorem mem_dropLast_append_cons {β : Type} (A : List β) (k b : β) (B : List β) :
    k ∈ (A ++ k :: b :: B).dropLast := by
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_cons]
  simp

theorem keptVisits_sublist {α : Type} (ent : List (Bool × (α × (List ℕ × List ℕ)))) :
    (keptVisits ent).Sublist (ent.map Prod.snd) :=
  (List.filter_sublist).map _

/-- **The entering side of the first kept visit**: that of the first visit, or inner sides of the chain. -/
theorem firstSide_keptVisits {α : Type} (ent : List (Bool × (α × (List ℕ × List ℕ)))) :
    firstSide (keptVisits ent) = firstSide (ent.map Prod.snd) ∨
      ∀ n ∈ firstSide (keptVisits ent), n ∈ innerLegs (ent.map Prod.snd) := by
  unfold keptVisits
  cases h : ent.filter (fun f => !f.1) with
  | nil => right; simp [firstSide]
  | cons k ks =>
    obtain ⟨l₁, l₂, rfl, -, -, -⟩ := List.filter_eq_cons_iff.mp h
    rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₁', p, rfl⟩
    · left; rfl
    · right
      intro n hn
      simp only [List.map_cons, firstSide_cons] at hn
      unfold innerLegs
      rw [mem_visitLegs_iff]
      right
      refine ⟨k.2.2, ?_, hn⟩
      rw [List.concat_eq_append]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      exact mem_tail_append_cons _ _ _ _

/-- **The leaving side of the last kept visit**: that of the last visit, or inner sides of the chain. -/
theorem lastSide_keptVisits {α : Type} (ent : List (Bool × (α × (List ℕ × List ℕ)))) :
    lastSide (keptVisits ent) = lastSide (ent.map Prod.snd) ∨
      ∀ n ∈ lastSide (keptVisits ent), n ∈ innerLegs (ent.map Prod.snd) := by
  unfold keptVisits
  rcases List.eq_nil_or_concat (ent.filter fun f => !f.1) with h | ⟨ks, k, h⟩
  · right; rw [h]; simp [lastSide]
  · rw [List.concat_eq_append] at h
    obtain ⟨A, B, rfl, -, hB⟩ := List.filter_eq_append_iff.mp h
    obtain ⟨B₁, B₂, rfl, -, -, hB₂⟩ := List.filter_eq_cons_iff.mp hB
    rw [h]
    cases B₂ with
    | nil =>
      left
      simp only [List.map_append, List.map_cons, List.map_nil, lastSide_concat]
      rw [show A.map Prod.snd ++ (B₁.map Prod.snd ++ [k.2]) = (A.map Prod.snd ++ B₁.map Prod.snd) ++ [k.2] by simp,
        lastSide_concat]
    | cons b B₃ =>
      right
      intro n hn
      simp only [List.map_append, List.map_cons, List.map_nil, lastSide_concat] at hn
      unfold innerLegs
      rw [mem_visitLegs_iff]
      left
      refine ⟨k.2.2, ?_, hn⟩
      simp only [List.map_append, List.map_cons, List.append_assoc]
      rw [← List.append_assoc]
      exact mem_dropLast_append_cons _ _ _ _


/-! ## The ghost legs -/

section Drop

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : UInv Kt letters decs PM t) (hu' : UInv Kt letters decs PM t')
  (hng : ∀ v ∈ t.verts, v.tree.hasGhost = false) (hroot : ∀ v ∈ t.verts, v.tree.isGhost = true → v.tree = .copy .nil)
  (hT₀ : pl.T₀.gclean = pl.T₀ ∧ pl.T₀.ghosts = [] ∧ pl.T₀.isGhost = false)
  (hbl : ∀ e ∈ t'.blacks.flatten, (t'.fringes e).any fringeHasGhost = false)

include vf in
/-- A visited empty root is the corner of a flagged visit of the host. -/
theorem VisitFactsAll.flagged_of_root {d : D} {xy : List ℕ × List ℕ} (hc : pl.csd d = some xy)
    (he : t.emptyRoot d = true) : (true, (t.S.right d, xy)) ∈ t.hostEnt pl.L pl.fsd pl.csd := by
  have hs := (vf.csd_some d).mp (by rw [hc]; rfl)
  have hR : t.S.right (t.S.right d) = d := t.C.pairInvolutive d
  have heL : t.S.right d ∈ pl.L := by
    have h₁ : facePerm t.S (t.S.right d) = t.S.left d := by
      show t.S.left (t.S.right (t.S.right d)) = _
      rw [hR]
    have := vf.hostCycle.inv_apply_mem (h₁ ▸ hs.1 : facePerm t.S (t.S.right d) ∈ pl.L)
    simpa using this
  refine List.mem_flatMap.mpr ⟨t.S.right d, heL, List.mem_append_right _ ?_⟩
  rw [hR, hc]
  simp [he]

include vf hu hng hroot hT₀ hbl in
theorem VisitFactsAll.mem_ghostLegs {n : ℕ} : n ∈ t'.wrapRoot.ghostLegsAll ↔
    ∃ f ∈ t.hostEnt pl.L pl.fsd pl.csd, f.1 = true ∧ n ∈ f.2.2.1 ++ f.2.2.2 := by
  unfold OState.ghostLegsAll
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hn⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ((vf.ghostList_perm hu hng hroot hT₀ hbl).mem_iff.mp hg)
    obtain ⟨hfe, hft⟩ := List.mem_filter.mp hf
    rw [ghostStrip_legs] at hn
    exact ⟨f, hfe, by simpa using hft, hn⟩
  · rintro ⟨f, hfe, hft, hn⟩
    refine ⟨ghostStrip (stackWord pl.ps) f.2.2, (vf.ghostList_perm hu hng hroot hT₀ hbl).mem_iff.mpr
      (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfe, by simpa using hft⟩, rfl⟩), ?_⟩
    rw [ghostStrip_legs]; exact hn

include vf hu in
/-- **The sides of the visit of an empty root** lie in the white corners before and after the root, which are one
corner. -/
theorem VisitFactsAll.ghost_segs {f : Bool × (D × (List ℕ × List ℕ))} (hf : f ∈ t.hostEnt pl.L pl.fsd pl.csd)
    (hft : f.1 = true) :
    t.black (t.S.left⁻¹ (t.S.right f.2.1)) = false ∧ t.S.left (t.S.right f.2.1) = t.S.left⁻¹ (t.S.right f.2.1) ∧
      (∀ n ∈ f.2.2.1 ++ f.2.2.2, Sum.inl n ∈ t'.seg (t.S.left⁻¹ (t.S.right f.2.1))) ∧
      t.seg (t.S.left⁻¹ (t.S.right f.2.1)) = [] := by
  obtain ⟨heL, hcs, hemp⟩ := hostEnt_flag hf hft
  set d := t.S.right f.2.1 with hd
  obtain ⟨v, hv, hr, ht⟩ := (t.emptyRoot_iff d).mp hemp
  have h2 : t.S.left (t.S.left d) = d := by rw [← hr]; exact uinv_emptyRoot_left_left hu hv ht
  have hbd : t.black d = true := by
    have := (vf.csd_some d).mp (by rw [hcs]; rfl)
    exact vf.hostBlack _ this.1
  have hc : t.black (t.S.left⁻¹ d) = false := by rw [OState.black_leftInv, hbd]; rfl
  have hll : t.S.left d = t.S.left⁻¹ d := by
    have : t.S.left (t.S.left d) = t.S.left (t.S.left⁻¹ d) := by rw [h2]; simp
    exact t.S.left.injective this
  have hl2 : t.S.left⁻¹ (t.S.left⁻¹ d) = d := by rw [← hll]; simp
  refine ⟨hc, hll, fun n hn => ?_, ?_⟩
  · rw [vf.seg _ hc]
    unfold OState.visSeg OState.visX OState.visY
    rw [show t.S.left (t.S.left⁻¹ d) = d by simp, hl2, hcs]
    simp only [Option.map_some, Option.getD_some, List.mem_append, List.mem_map]
    rcases List.mem_append.mp hn with h | h
    · exact Or.inl (Or.inl ⟨n, h, rfl⟩)
    · exact Or.inr ⟨n, h, rfl⟩
  · -- the white corner of the root is empty
    have cyc := hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
    have hm : t.S.left⁻¹ d ∈ d :: v.ds := by
      have := cyc.apply_mem (List.mem_cons_self (a := v.root) (l := v.ds))
      simp only [hr] at this; exact this
    have hds : t.S.left⁻¹ d ∈ v.ds := by
      rcases List.mem_cons.mp hm with h | h
      · exfalso; rw [h] at hc; rw [hc] at hbd; exact absurd hbd (by decide)
      · exact h
    have hit := hu.items v hv
    rw [ht] at hit
    have hci : t.cornerItems (t.S.left⁻¹ d) = [] := by
      have := List.flatten_eq_nil_iff.mp hit.symm
      exact this _ (List.mem_map_of_mem hds)
    unfold OState.cornerItems at hci
    rw [ite_eq_right (by rw [hc]; decide)] at hci
    exact hci

include vf hu hu' hng hroot hT₀ hbl in
/-- **The white corners after the visit skipping the empty roots**: those after the visit of every corner, without
the ghost legs. -/
theorem VisitFactsAll.seg_drop {u : D} (hwu : t.black u = false) :
    (t'.seg u).filter (ghostKeep t'.wrapRoot.ghostLegsAll) = t.visSeg pl.q pl.ps (pl.dropRoots t).csd u := by
  set ent := t.hostEnt pl.L pl.fsd pl.csd with hent
  by_cases hA : ∃ f ∈ ent, f.1 = true ∧ u = t.S.left⁻¹ (t.S.right f.2.1)
  · obtain ⟨f, hf, hft, rfl⟩ := hA
    obtain ⟨heL, hcs, hemp⟩ := hostEnt_flag hf hft
    obtain ⟨hc, hll, hsides, hseg⟩ := vf.ghost_segs hu hf hft
    set d := t.S.right f.2.1 with hd
    have hl2 : t.S.left⁻¹ (t.S.left⁻¹ d) = d := by rw [← hll]; simp
    have hcore : t.visCore pl.q pl.ps (t.S.left⁻¹ d) = [] := by
      unfold OState.visCore; rw [hseg]; simp
    rw [vf.seg _ hc]
    unfold OState.visSeg OState.visX OState.visY
    rw [show t.S.left (t.S.left⁻¹ d) = d by simp, hl2, hcore]
    simp only [VisitPlan.dropRoots, hemp, ite_true, Option.map_none, Option.getD_none, List.map_nil,
      List.append_nil]
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_append, List.mem_map, List.mem_map] at hx
    rcases hx with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    all_goals
      simp only [ghostKeep, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      refine (vf.mem_ghostLegs hu hng hroot hT₀ hbl).mpr ⟨f, hf, hft, ?_⟩
    · rw [hcs] at hn; exact List.mem_append_left _ hn
    · rw [hcs] at hn; exact List.mem_append_right _ hn
  · have hS : t'.S = t.S := congrArg Sigma.fst vf.base
    have hwu' : t'.black u = false := by rw [OState.black_of_base vf.base]; exact hwu
    -- no ghost leg in the corner
    have hkeep : (t'.seg u).filter (ghostKeep t'.wrapRoot.ghostLegsAll) = t'.seg u := by
      refine List.filter_eq_self.mpr fun x hx => ?_
      cases x with
      | inr _ => rfl
      | inl n =>
        simp only [ghostKeep, Bool.not_eq_true', decide_eq_false_iff_not]
        intro hg
        obtain ⟨f, hf, hft, hn⟩ := (vf.mem_ghostLegs hu hng hroot hT₀ hbl).mp hg
        obtain ⟨hc, -, hsides, -⟩ := vf.ghost_segs hu hf hft
        have hc' : t'.black (t.S.left⁻¹ (t.S.right f.2.1)) = false := by
          rw [OState.black_of_base vf.base]; exact hc
        exact hA ⟨f, hf, hft, uinv_seg_leg_unique hu' hwu' hc' hx (hsides n hn)⟩
    rw [hkeep, vf.seg _ hwu]
    have hX : (pl.dropRoots t).csd (t.S.left u) = pl.csd (t.S.left u) := by
      unfold VisitPlan.dropRoots
      simp only
      cases he : t.emptyRoot (t.S.left u)
      · rfl
      · cases hc : pl.csd (t.S.left u) with
        | none => simp
        | some xy =>
          exfalso
          refine hA ⟨_, vf.flagged_of_root hc he, rfl, ?_⟩
          simp only
          rw [t.C.pairInvolutive]; simp
    have hY : (pl.dropRoots t).csd (t.S.left⁻¹ u) = pl.csd (t.S.left⁻¹ u) := by
      unfold VisitPlan.dropRoots
      simp only
      cases he : t.emptyRoot (t.S.left⁻¹ u)
      · rfl
      · cases hc : pl.csd (t.S.left⁻¹ u) with
        | none => simp
        | some xy =>
          exfalso
          have hf := vf.flagged_of_root hc he
          obtain ⟨-, hll, -, -⟩ := vf.ghost_segs hu hf rfl
          refine hA ⟨_, hf, rfl, ?_⟩
          simp only at hll ⊢
          rw [t.C.pairInvolutive] at hll ⊢
          rw [← hll]; simp
    unfold OState.visSeg OState.visX OState.visY
    rw [hX, hY]

end Drop


/-! ## The legs -/

theorem firstSide_keptVisits_of_head {α : Type} {f : Bool × (α × (List ℕ × List ℕ))}
    {rest : List (Bool × (α × (List ℕ × List ℕ)))} (h : f.1 = false) :
    firstSide (keptVisits (f :: rest)) = firstSide ((f :: rest).map Prod.snd) := by
  simp [keptVisits, List.filter_cons, h, firstSide]

theorem lastSide_keptVisits_of_last {α : Type} {f : Bool × (α × (List ℕ × List ℕ))}
    {rest : List (Bool × (α × (List ℕ × List ℕ)))} (h : f.1 = false) :
    lastSide (keptVisits (rest ++ [f])) = lastSide ((rest ++ [f]).map Prod.snd) := by
  simp only [keptVisits, List.filter_append, List.filter_cons, h, Bool.not_false, ite_true, List.filter_nil,
    List.map_append, List.map_cons, List.map_nil, lastSide_concat]

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : UInv Kt letters decs PM t) (hu' : UInv Kt letters decs PM t')
  (hng : ∀ v ∈ t.verts, v.tree.hasGhost = false) (hroot : ∀ v ∈ t.verts, v.tree.isGhost = true → v.tree = .copy .nil)
  (hT₀ : pl.T₀.gclean = pl.T₀ ∧ pl.T₀.ghosts = [] ∧ pl.T₀.isGhost = false)
  (hbl : ∀ e ∈ t'.blacks.flatten, (t'.fringes e).any fringeHasGhost = false)
  (hne : keptVisits (t.hostEnt pl.L pl.fsd pl.csd) ≠ [])

include vf hu hu' hng hroot hT₀ hbl hne in
/-- **The legs after the visit skipping the empty roots**: the legs after the visit of every corner without the
ghost legs are the old legs, with the sides of the stack renamed, and the new inner sides. -/
theorem VisitFactsAll.legs_drop :
    (t'.legs.filter fun n => !decide (n ∈ t'.wrapRoot.ghostLegsAll)).Perm
      (t.legs.map (visitRen pl.ps (hostTagged t.S pl.L pl.fsd (pl.dropRoots t).csd)) ++
        visitLegs (visitNames (t.visitList pl.L pl.fsd (pl.dropRoots t).csd))) := by
  set ent := t.hostEnt pl.L pl.fsd pl.csd with hent
  set chain := ent.map Prod.snd with hchain
  set keep := keptVisits ent with hkeep
  have hsnd : chain = hostTagged t.S pl.L pl.fsd pl.csd := hostEnt_snd _ _ _ _
  have hkp : keep = hostTagged t.S pl.L pl.fsd (pl.dropRoots t).csd := hostEnt_keep t pl
  rw [← hkp]
  set A := outerLegs chain with hA
  set B := outerLegs keep with hB
  have hAst : A = stackFirst pl.ps ++ stackSecond pl.ps := by rw [hA, hsnd]; exact vf.outer_eq
  have hren : visitRen pl.ps keep = renameLegs A B := by rw [hAst]; rfl
  rw [hren]
  set GLs := t'.wrapRoot.ghostLegsAll with hGLs
  have hmG := fun n => vf.mem_ghostLegs hu hng hroot hT₀ hbl (n := n)
  have hnd : (chain.flatMap visitSides).Nodup := by rw [hsnd]; exact vf.sides_nodup
  have hchne : chain ≠ [] := by rw [hsnd]; exact vf.tagged_ne
  have hsub := keptVisits_sublist ent
  have hndk : (keep.flatMap visitSides).Nodup := hnd.sublist (hsub.flatMap _)
  have hws : ∀ a ∈ chain, a.2.1.map (fun n => Kt.dim (t.ltr n).1) = ((stackWord pl.ps).map fun x => Kt.dim x.1).reverse
      ∧ a.2.2.map (fun n => Kt.dim (t.ltr n).1) = (stackWord pl.ps).map fun x => Kt.dim x.1 := by
    rw [hsnd]; exact vf.sides_dims _ fun _ => rfl
  have hwsk : ∀ a ∈ keep, _ := fun a ha => hws a (hsub.subset ha)
  have hlenAB : A.length = B.length := by
    rw [hA, hB]; unfold outerLegs
    simp only [List.length_append]
    rw [firstSide_length hchne hws, lastSide_length hchne hws, firstSide_length hne hwsk, lastSide_length hne hwsk]
  have hndA : A.Nodup := outerLegs_nodup _ hnd
  have hndB : B.Nodup := outerLegs_nodup _ hndk
  have hsc : ∀ n, n ∈ chain.flatMap visitSides ↔ n ∈ A ∨ n ∈ innerLegs chain := fun n => by
    rw [flatMap_visitSides_eq _ hchne, hA]; unfold outerLegs; simp only [List.mem_append]; tauto
  have hsk : ∀ n, n ∈ keep.flatMap visitSides ↔ n ∈ B ∨ n ∈ innerLegs keep := fun n => by
    rw [flatMap_visitSides_eq _ hne, hB]; unfold outerLegs; simp only [List.mem_append]; tauto
  -- the ghost legs and the kept sides partition the sides
  have hndE : (ent.flatMap fun f => visitSides f.2).Nodup := by
    have := hnd; rw [hchain, List.flatMap_map] at this; exact this
  have hpart : ∀ n, n ∈ chain.flatMap visitSides ↔ n ∈ GLs ∨ n ∈ keep.flatMap visitSides := by
    intro n
    rw [hmG, hchain, hkeep, List.flatMap_map, List.flatMap_map]
    simp only [List.mem_flatMap, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨f, hf, hn⟩
      cases hft : f.1
      · exact Or.inr ⟨f, ⟨hf, hft⟩, hn⟩
      · exact Or.inl ⟨f, hf, hft, hn⟩
    · rintro (⟨f, hf, -, hn⟩ | ⟨f, ⟨hf, -⟩, hn⟩)
      · exact ⟨f, hf, hn⟩
      · exact ⟨f, hf, hn⟩
  have hdisj : ∀ n, n ∈ GLs → n ∉ keep.flatMap visitSides := by
    intro n hg hk
    obtain ⟨f, hf, hft, hn⟩ := (hmG n).mp hg
    rw [hkeep, List.flatMap_map] at hk
    obtain ⟨g, hg', hng'⟩ := List.mem_flatMap.mp hk
    obtain ⟨hge, hgt⟩ := List.mem_filter.mp hg'
    have e := eq_of_mem_flatMap_nodup (x := n) (fun f : Bool × (D × (List ℕ × List ℕ)) => visitSides f.2) hndE hf hge
      hn hng'
    subst e
    rw [hft] at hgt; exact absurd hgt (by decide)
  have hAl : ∀ n ∈ A, n ∈ t.legs := fun n hn => vf.stack.2 n (by rw [← hAst]; exact hn)
  have hfr : ∀ n ∈ innerLegs chain, n ∉ t.legs := by rw [hsnd]; exact vf.inner_fresh
  have hk4 : ∀ n, n ∈ chain.flatMap visitSides → n ∈ t.legs → n ∈ A := fun n h hl =>
    ((hsc n).mp h).resolve_right fun hi => hfr n hi hl
  have hinner : ∀ n ∈ innerLegs keep, n ∈ innerLegs chain := innerLegs_sublist hsub
  have hAsides : ∀ n ∈ A, n ∈ chain.flatMap visitSides := fun n hn => (hsc n).mpr (Or.inl hn)
  have hBsides : ∀ n ∈ B, n ∈ keep.flatMap visitSides := fun n hn => (hsk n).mpr (Or.inl hn)
  -- a side of the stack that is no ghost leg keeps its name
  have hk6 : ∀ n ∈ A, n ∉ GLs → renameLegs A B n = n := by
    intro n hnA hng'
    rw [show renameLegs A B n = renameLegs A A n from ?_, renameLegs_self]
    rw [hA, hB]; unfold outerLegs
    refine renameLegs_congr_target (by rw [firstSide_length hne hwsk, firstSide_length hchne hws]) rfl n
      (fun hX => ?_) (fun _ hY => ?_)
    · cases he : ent with
      | nil => rw [hchain, he] at hchne; exact absurd rfl hchne
      | cons f rest =>
        rw [hchain, he] at hX
        have hf0 : f.1 = false := by
          cases hft : f.1
          · rfl
          · exact absurd ((hmG n).mpr ⟨f, by rw [← hent, he]; exact List.mem_cons_self, hft,
              List.mem_append_left _ (by simpa [firstSide] using hX)⟩) hng'
        rw [hkeep, hchain, he]; exact firstSide_keptVisits_of_head hf0
    · rcases List.eq_nil_or_concat ent with he | ⟨rest, f, he⟩
      · rw [hchain, he] at hchne; exact absurd rfl hchne
      · rw [List.concat_eq_append] at he
        rw [hchain, he, List.map_append, List.map_singleton, lastSide_concat] at hY
        have hf0 : f.1 = false := by
          cases hft : f.1
          · rfl
          · exact absurd ((hmG n).mpr ⟨f, by rw [← hent, he]; simp, hft, List.mem_append_right _ hY⟩) hng'
        rw [hkeep, hchain, he]; exact lastSide_keptVisits_of_last hf0
  have hrenB : ∀ n ∈ A, renameLegs A B n ∈ B := fun n hn => renameLegs_mem (le_of_eq hlenAB) hn
  -- the legs after the visit of every corner
  have hT' : ∀ n, n ∈ t'.legs ↔ n ∈ t.legs ∨ n ∈ innerLegs chain := fun n => by
    rw [vf.legs.mem_iff, List.mem_append, hsnd,
      (visitNames_perm_inner t pl.L pl.fsd pl.csd vf.hfsd).mem_iff]
  have hVL : ∀ n, n ∈ visitLegs (visitNames (t.visitList pl.L pl.fsd (pl.dropRoots t).csd)) ↔
      n ∈ innerLegs keep := fun n => by
    rw [hkp]; exact (visitNames_perm_inner t pl.L pl.fsd (pl.dropRoots t).csd vf.hfsd).mem_iff
  -- the two lists hold the same distinct names
  refine (List.perm_ext_iff_of_nodup (hu'.legs_nodup.filter _) ?_).mpr fun n => ?_
  · refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hu.legs_nodup
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyA
        rw [renameLegs_getElem B hndA i hi (by omega), renameLegs_getElem B hndA j hj (by omega)] at hxy
        have hij : i = j := (List.Nodup.getElem_inj_iff hndB).mp hxy
        subst hij; rfl
      · rw [renameLegs_of_not_mem B hyA] at hxy
        exact absurd (hk4 y (by rw [hpart]; exact Or.inr (hBsides _ (hxy ▸ hrenB x hxA))) hy) hyA
      · rw [renameLegs_of_not_mem B hxA] at hxy
        exact absurd (hk4 x (by rw [hpart]; exact Or.inr (hBsides _ (hxy.symm ▸ hrenB y hyA))) hx) hxA
      · rwa [renameLegs_of_not_mem B hxA, renameLegs_of_not_mem B hyA] at hxy
    · refine (visitNames_perm_inner t pl.L pl.fsd (pl.dropRoots t).csd vf.hfsd).nodup_iff.mpr ?_
      rw [← hkp]
      have h := hndk
      rw [flatMap_visitSides_eq _ hne] at h
      exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
    · intro a ha b hb e
      subst e
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
      have hb' := (hVL _).mp hb
      by_cases hmA : m ∈ A
      · exact outer_not_inner keep hndk _ (hrenB m hmA) hb'
      · rw [renameLegs_of_not_mem B hmA] at hb'
        exact hfr m (hinner m hb') hm
  · simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append, List.mem_map]
    rw [hT', hVL]
    constructor
    · rintro ⟨hl | hi, hng'⟩
      · left
        by_cases hnA : n ∈ A
        · exact ⟨n, hl, hk6 n hnA hng'⟩
        · exact ⟨n, hl, renameLegs_of_not_mem B hnA⟩
      · have hk := ((hpart n).mp ((hsc n).mpr (Or.inr hi))).resolve_left hng'
        rcases (hsk n).mp hk with hb | hb
        · left
          obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hb
          refine ⟨A[i]'(by omega), hAl _ (List.getElem_mem _), ?_⟩
          rw [renameLegs_getElem B hndA i (by omega) hi']
        · exact Or.inr hb
    · rintro (⟨m, hm, rfl⟩ | hi)
      · by_cases hmA : m ∈ A
        · have hb := hrenB m hmA
          have hk := hBsides _ hb
          refine ⟨?_, fun hg => hdisj _ hg hk⟩
          rcases (hsc _).mp ((hpart _).mpr (Or.inr hk)) with h | h
          · exact Or.inl (hAl _ h)
          · exact Or.inr h
        · rw [renameLegs_of_not_mem B hmA]
          refine ⟨Or.inl hm, fun hg => hmA ?_⟩
          exact hk4 m ((hpart m).mpr (Or.inl hg)) hm
      · exact ⟨Or.inr (hinner n hi), fun hg => hdisj n hg ((hsk n).mpr (Or.inr hi))⟩

end Legs


/-! ## The host visit skipping the empty roots -/

theorem visitList_dropRoots_sub (t : OState D) (pl : VisitPlan D) {h : HLeaf × (List ℕ × List ℕ)}
    (hh : h ∈ t.visitList pl.L pl.fsd (pl.dropRoots t).csd) : h ∈ t.visitList pl.L pl.fsd pl.csd := by
  unfold OState.visitList at hh ⊢
  obtain ⟨e, he, hh⟩ := List.mem_flatMap.mp hh
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  unfold OState.visitGroup at hh ⊢
  rcases List.mem_append.mp hh with h' | h'
  · exact List.mem_append_left _ h'
  · refine List.mem_append_right _ ?_
    unfold VisitPlan.dropRoots at h'
    simp only at h'
    split at h'
    · simp at h'
    · exact h'

section Main

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : UInv Kt letters decs PM t) (hu' : UInv Kt letters decs PM t')
  (hng : ∀ v ∈ t.verts, v.tree.hasGhost = false) (hroot : ∀ v ∈ t.verts, v.tree.isGhost = true → v.tree = .copy .nil)
  (hT₀ : pl.T₀.gclean = pl.T₀ ∧ pl.T₀.ghosts = [] ∧ pl.T₀.isGhost = false)
  (hbl : ∀ e ∈ t'.blacks.flatten, (t'.fringes e).any fringeHasGhost = false)
  (hne : t.visitList pl.L pl.fsd (pl.dropRoots t).csd ≠ [])

include vf hu hu' hng hroot hT₀ hbl hne in
/-- **The host visit skipping the empty roots, read by names** (proof of Theorem 14.10, `The diagram`): for a host
visit of every corner of the host but `q`, read by names, from a state without ghosts whose only ghost roots are empty
COPY vertices, wrapping the ghost roots of the state after the visit and removing every ghost at once gives the host
visit skipping the empty roots, read by names. -/
theorem VisitFactsAll.dropRoots_facts {ds₀ : List D} (hp : t.pieces = [.face ds₀]) :
    VisitFacts Kt.dim t (t'.wrapRoot.canonU Kt) (pl.dropRoots t) := by
  have hkne : keptVisits (t.hostEnt pl.L pl.fsd pl.csd) ≠ [] := by
    rw [hostEnt_keep]
    intro h
    apply hne
    have := visitList_sides t pl.L pl.fsd (pl.dropRoots t).csd vf.hfsd
    rw [h] at this
    simpa using this
  have hsnd := hostEnt_snd t pl.L pl.fsd pl.csd
  have hkp := hostEnt_keep t pl
  have hsub := keptVisits_sublist (t.hostEnt pl.L pl.fsd pl.csd)
  have hchne : hostTagged t.S pl.L pl.fsd pl.csd ≠ [] := vf.tagged_ne
  have hws := vf.sides_dims (fun n => Kt.dim (t.ltr n).1) fun _ => rfl
  have hwsk : ∀ a ∈ keptVisits (t.hostEnt pl.L pl.fsd pl.csd), _ := fun a ha => hws a (by
    rw [← hsnd]; exact hsub.subset ha)
  have hndk : ((keptVisits (t.hostEnt pl.L pl.fsd pl.csd)).flatMap visitSides).Nodup :=
    (by rw [hsnd]; exact vf.sides_nodup : (((t.hostEnt pl.L pl.fsd pl.csd).map Prod.snd).flatMap visitSides).Nodup).sublist
      (hsub.flatMap _)
  have hVL := visitNames_perm_inner t pl.L pl.fsd (pl.dropRoots t).csd vf.hfsd
  rw [← hkp] at hVL
  have eL : (pl.dropRoots t).L = pl.L := rfl
  have eF : (pl.dropRoots t).fsd = pl.fsd := rfl
  have eps : (pl.dropRoots t).ps = pl.ps := rfl
  have eq : (pl.dropRoots t).q = pl.q := rfl
  have hfacesW : (t'.wrapRoot.canonU Kt).whites.map (·.ds) = t'.whites.map (·.ds) := by
    simp [OState.canonU, OState.wrapRoot, List.map_map, Function.comp_def]
  exact
  { memQ := vf.memQ
    blackQ := vf.blackQ
    shoreQ := vf.shoreQ
    hostCycle := vf.hostCycle
    hostBlack := vf.hostBlack
    last := vf.last
    fsd_len := vf.fsd_len
    fsd_off := vf.fsd_off
    csd_some := fun d => by
      show (if t.emptyRoot d then none else pl.csd d).isSome = true ↔ _
      rw [← t.emptyRoot_iff d, eL, eq]
      cases t.emptyRoot d <;> simp [vf.csd_some d]
    ne := hne
    ends := by
      rw [eL, eF, eps, ← hkp]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases firstSide_keptVisits (t.hostEnt pl.L pl.fsd pl.csd) with h | h
        · left; rw [h, hsnd]; exact vf.firstSide_eq
        · right; intro n hn; exact vf.inner_fresh n (by rw [← hsnd]; exact h n hn)
      · rcases lastSide_keptVisits (t.hostEnt pl.L pl.fsd pl.csd) with h | h
        · left; rw [h, hsnd]; exact vf.lastSide_eq
        · right; intro n hn; exact vf.inner_fresh n (by rw [← hsnd]; exact h n hn)
      · rw [firstSide_length hkne hwsk, ← vf.firstSide_eq, firstSide_length hchne hws]
      · rw [lastSide_length hkne hwsk, ← vf.lastSide_eq, lastSide_length hchne hws]
    nodup := by
      refine hVL.nodup_iff.mpr ?_
      have h := hndk
      rw [flatMap_visitSides_eq _ hkne] at h
      exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
    fresh := fun n hn => vf.inner_fresh n (by
      rw [← hsnd]; exact innerLegs_sublist hsub n (hVL.mem_iff.mp hn))
    sides := fun h hh => vf.sides h (visitList_dropRoots_sub t pl hh)
    segOld := vf.segOld
    base := vf.base
    cname := vf.cname
    ltr := vf.ltr
    pieces := vf.pieces
    verts_old := vf.verts_old
    verts := by
      refine ((vf.verts.map _).map _).trans (List.Perm.of_eq ?_)
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun u hu'' => ?_
      simp only [Function.comp]
      rw [(vf.rec_wrap hu hng hroot hT₀ (stackWord pl.ps) hu'').1]
      rfl
    fringes := fun e => by
      show (if e ∈ t'.wrapRoot.blacks.flatten then fringeClean (t'.fringes e) else t'.fringes e) = _
      split
      · rename_i h
        rw [(fringeClean_of_none (hbl e h)).1, vf.fringes e]; rfl
      · rw [vf.fringes e]; rfl
    seg := fun u hwu => vf.seg_drop hu hu' hng hroot hT₀ hbl hwu
    legs := vf.legs_drop hu hu' hng hroot hT₀ hbl hkne
    corners := vf.corners
    white := fun L hL w hw => vf.white L (by rw [← hfacesW]; exact hL) w hw
    whites := by
      obtain ⟨ws₁, p₁, f₁⟩ := vf.whites
      refine ⟨ws₁.map fun w₁ => (⟨w₁.ds, ghostCapMap (fun n => Kt.dim (t'.wrapRoot.ltr n).1) t'.wrapRoot.ghostList
          (itemLegs (t'.wrapRoot.deco.reading w₁.ds)) (itemLegs (t'.wrapRoot.canonBase.deco.reading w₁.ds)) w₁.R⟩ :
          WRec D), p₁.map _, ?_⟩
      rw [List.forall₂_map_right_iff]
      refine forall₂_imp_mem f₁ fun w hw w₁ hww => ⟨hww.1, fun ℓ hv => ?_⟩
      have hL : w.ds ∈ t.whites.map (·.ds) ++ facePieces t.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
      show ghostCapMap _ _ (itemLegs (t'.wrapRoot.deco.reading w₁.ds)) (itemLegs (t'.wrapRoot.canonBase.deco.reading w₁.ds))
        w₁.R _ = _
      rw [← hww.1]
      exact vf.face_value_lists hu hu' hng hroot hT₀ hbl hkne hL (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        (fun _ => Iff.rfl) (hww.2) ℓ hv
    outer := fun ℓ hv => by
      have hL : ds₀ ∈ t.whites.map (·.ds) ++ facePieces t.pieces := List.mem_append_right _ (by rw [hp]; simp [facePieces])
      have hp' : t'.pieces = [.face ds₀] := by rw [vf.pieces]; exact hp
      have hcups : (facePieces t.pieces).flatMap (t.visFaceCups pl.L pl.fsd pl.csd) = t.visFaceCups pl.L pl.fsd pl.csd ds₀ := by
        rw [hp]; simp [facePieces]
      have hcups' : (facePieces t.pieces).flatMap (faceGapCups t.S (hostTagged t.S pl.L pl.fsd (pl.dropRoots t).csd)) =
          faceGapCups t.S (hostTagged t.S pl.L pl.fsd (pl.dropRoots t).csd) ds₀ := by
        rw [hp]; simp [facePieces]
      rw [eL, eF, eps, hcups']
      refine vf.face_value_lists hu hu' hng hroot hT₀ hbl hkne hL (fun n => ?_) (fun n => ?_) (fun n => ?_)
        (fun ℓ' hv' => by rw [← hcups]; exact vf.outer ℓ' hv') ℓ hv
      · rw [OState.outerReading_face (st := t'.wrapRoot) hp', mem_itemLegs_afterMark]; rfl
      · rw [OState.outerReading_face (st := t'.wrapRoot.canonBase) hp', mem_itemLegs_afterMark]
      · rw [OState.outerReading_face hp, mem_itemLegs_afterMark] }

end Main

end SymPlGH.Decision.Even.Open
