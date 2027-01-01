module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsCups

/-!
# A visited empty root lies in one white face with the edge after it (proof of Theorem 14.10, `The diagram`)

A vertex whose tree is the empty COPY vertex has two darts: its root and one white corner, whose contents are empty
(`uinv_emptyRoot_left_left`). So the edge after a visited empty root of the host lies across the same white faces as
the edge before it, and every visit of an empty root is followed by a visit with its edge in the same white faces
(`VisitFactsAll.nextSame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Empty roots have two darts -/

section Degree

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t : OState D} (hu : SymPlGH.Paper.Section14OpenUnmarked.UInv Kt letters decs PM t)

include hu in
/-- **A vertex whose tree is the empty COPY vertex has two darts**: `left (left d) = d` at its root `d`. -/
theorem uinv_emptyRoot_left_left {v : VRec D} (hv : v ∈ t.verts) (ht : v.tree = .copy .nil) :
    t.S.left (t.S.left v.root) = v.root := by
  have cyc := hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hb : t.black v.root = true := hu.records.rootBlack (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hit := hu.items v hv
  rw [ht] at hit
  have hwhite : ∀ x ∈ v.ds, t.black x = false := fun x hx => by
    cases hbx : t.black x
    · rfl
    · exfalso
      have : Sum.inr (t.cname x) ∈ (v.ds.map t.cornerItems).flatten := by
        refine List.mem_flatten.mpr ⟨t.cornerItems x, List.mem_map_of_mem hx, ?_⟩
        unfold OState.cornerItems; rw [ite_eq_left hbx]; exact List.mem_singleton_self _
      rw [← hit] at this
      simp [CTree.items, CForest.items] at this
  obtain ⟨-, -, hstep⟩ := cyc
  cases hds : v.ds with
  | nil =>
    exfalso
    have h0 := hstep 0 (by simp [hds])
    simp only [hds, List.length_cons, List.length_nil, List.getElem_cons_zero] at h0
    have := OState.black_leftInv t v.root
    have e0 : t.S.left⁻¹ v.root = v.root := by simpa using h0
    rw [e0, hb] at this
    exact absurd this (by decide)
  | cons d₁ ds' =>
    have h0 : t.S.left⁻¹ v.root = d₁ := by
      have := hstep 0 (by simp [hds])
      simp only [hds, List.length_cons, List.getElem_cons_zero] at this
      rw [this]
      simp [Nat.mod_eq_of_lt (show 1 < ds'.length + 1 + 1 by omega)]
    cases ds' with
    | cons d₂ ds'' =>
      exfalso
      have h1 : t.S.left⁻¹ d₁ = d₂ := by
        have := hstep 1 (by simp [hds])
        simp only [hds, List.length_cons, List.getElem_cons_succ, List.getElem_cons_zero] at this
        rw [this]
        simp [Nat.mod_eq_of_lt (show 2 < ds''.length + 1 + 1 + 1 by omega)]
      have hw₂ := hwhite d₂ (by simp [hds])
      have hw₁ := hwhite d₁ (by simp [hds])
      have := OState.black_leftInv t d₁
      rw [h1, hw₂, hw₁] at this
      exact absurd this (by decide)
    | nil =>
      have h1 : t.S.left⁻¹ d₁ = v.root := by
        have := hstep 1 (by simp [hds])
        simp only [hds, List.length_cons, List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero] at this
        rw [this]
        simp
      have e₁ : t.S.left v.root = d₁ := by rw [← h1]; simp
      have e₂ : t.S.left d₁ = v.root := by rw [← h0]; simp
      rw [e₁, e₂]

end Degree

/-! ## Ghost visits followed by visits in the same faces -/

section Next

variable {α : Type}

theorem NextSame.append {P : α → Bool} {A B : List (Bool × (α × (List ℕ × List ℕ)))} (hA : NextSame P A)
    (hB : NextSame P B) (hj : ∀ f ∈ A.getLast?, f.1 = true → ∀ f' ∈ B.head?, P f'.2.1 = P f.2.1) :
    NextSame P (A ++ B) := by
  intro l₁ f f' l₂ e hf
  rcases List.append_eq_append_iff.mp e with ⟨a', rfl, e₂⟩ | ⟨c', e₁, e₂⟩
  · exact hB a' f f' l₂ e₂ hf
  · match c', e₂ with
    | [], e₂ => exact hB [] f f' l₂ (by simpa using e₂.symm) hf
    | [x], e₂ =>
      simp only [List.singleton_append, List.cons.injEq] at e₂
      obtain ⟨rfl, rfl⟩ := e₂
      exact hj f (by rw [e₁]; simp) hf f' rfl
    | x :: y :: c'', e₂ =>
      simp only [List.cons_append, List.cons.injEq] at e₂
      obtain ⟨rfl, rfl, -⟩ := e₂
      exact hA l₁ f f' c'' e₁ hf

theorem NextSame.of_unflagged {P : α → Bool} {A : List (Bool × (α × (List ℕ × List ℕ)))}
    (h : ∀ f ∈ A, f.1 = false) : NextSame P A := fun l₁ f f' l₂ e hf => by
  have := h f (by rw [e]; simp)
  rw [hf] at this; exact absurd this (by decide)

theorem NextSame.of_length_le_one {P : α → Bool} {A : List (Bool × (α × (List ℕ × List ℕ)))}
    (h : A.length ≤ 1) : NextSame P A := fun l₁ f f' l₂ e _ => by
  rw [e] at h; simp at h; omega

end Next

section HostNext

variable {dim : ℕ → ℕ} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {t t' : OState D} {pl : VisitPlan D}
  (vf : VisitFactsAll dim t t' pl) (hu : SymPlGH.Paper.Section14OpenUnmarked.UInv Kt letters decs PM t)

/-- The block of flagged visits along an edge. -/
abbrev entBlock (t : OState D) (pl : VisitPlan D) (e : D) : List (Bool × (D × (List ℕ × List ℕ))) :=
  (pl.fsd e).map (fun xy => (false, (e, xy))) ++
    (pl.csd (t.S.right e)).toList.map fun xy => (t.emptyRoot (t.S.right e), (e, xy))

/-- A face listed by `Lw` lies across the edge `e` exactly when it holds the dart across `e`. -/
theorem any_right_iff (t : OState D) (Lw : List D) (e : D) :
    (Lw.any fun w => decide (t.S.right w = e)) = true ↔ t.S.right e ∈ Lw := by
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [t.C.pairInvolutive]; exact hw
  · intro h; exact ⟨_, h, t.C.pairInvolutive e⟩

include vf hu in
/-- **Every visit of an empty root is followed by a visit with its edge in the same faces**, for every face that is a
cycle of the face walk. -/
theorem VisitFactsAll.nextSame {Lw : List D} (hLw : IsCycleList (facePerm t.S) Lw) :
    NextSame (fun e => Lw.any fun w => decide (t.S.right w = e)) (t.hostEnt pl.L pl.fsd pl.csd) := by
  set P : D → Bool := fun e => Lw.any fun w => decide (t.S.right w = e) with hP
  have hc := vf.hostCycle
  -- the faces of the edges around a visited empty root
  have hroot : ∀ e ∈ pl.L, t.emptyRoot (t.S.right e) = true → P (facePerm t.S e) = P e := by
    intro e _ he
    obtain ⟨v, hv, hr, ht⟩ := (t.emptyRoot_iff _).mp he
    have h2 := uinv_emptyRoot_left_left hu hv ht
    rw [hr] at h2
    have key : facePerm t.S (t.S.right (facePerm t.S e)) = t.S.right e := by
      show t.S.left (t.S.right (t.S.right (t.S.left (t.S.right e)))) = _
      rw [t.C.pairInvolutive]; exact h2
    rw [hP]
    simp only
    rw [Bool.eq_iff_iff, any_right_iff, any_right_iff]
    constructor
    · intro h; rw [← key]; exact hLw.apply_mem h
    · intro h
      have := hLw.inv_apply_mem h
      rw [← key] at this
      simpa using this
  -- induction along the suffixes of the host
  have main : ∀ (L₂ L₀ : List D), L₀ ++ L₂ = pl.L → NextSame P (L₂.flatMap (entBlock t pl)) := by
    intro L₂
    induction L₂ with
    | nil => intro _ _; exact NextSame.of_length_le_one (by simp)
    | cons e L₂ ih =>
      intro L₀ hL
      rw [List.flatMap_cons]
      refine NextSame.append (NextSame.append (NextSame.of_unflagged fun f hf => ?_)
          (NextSame.of_length_le_one (by cases pl.csd (t.S.right e) <;> simp)) fun f hf => ?_)
        (ih (L₀ ++ [e]) (by rw [← hL]; simp)) ?_
      · obtain ⟨xy, -, rfl⟩ := List.mem_map.mp hf; rfl
      · intro hft
        obtain ⟨xy, -, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hf)
        simp at hft
      · intro f hf hft f' hf'
        -- the last visit of the block of `e` is the visit of its empty root
        have hfe : f ∈ entBlock t pl e := List.mem_of_getLast? hf
        rcases List.mem_append.mp hfe with h | h
        · obtain ⟨xy, -, rfl⟩ := List.mem_map.mp h; simp at hft
        obtain ⟨xy, hxy, rfl⟩ := List.mem_map.mp h
        have hemp : t.emptyRoot (t.S.right e) = true := hft
        have he : e ∈ pl.L := by rw [← hL]; simp
        cases L₂ with
        | nil => simp at hf'
        | cons e' L₃ =>
          have hnext : facePerm t.S e = e' := by
            have hi : L₀.length < pl.L.length := by rw [← hL]; simp
            have h := hc.2.2 L₀.length hi
            have e₁ : pl.L[L₀.length] = e := by simp [← hL]
            have e₂ : (L₀.length + 1) % pl.L.length = L₀.length + 1 :=
              Nat.mod_eq_of_lt (by rw [← hL]; simp)
            rw [e₁] at h
            simp only [e₂] at h
            rw [h]; simp [← hL]
          rw [List.flatMap_cons] at hf'
          cases hb : entBlock t pl e' with
          | cons g gs =>
            rw [hb] at hf'
            simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hf'
            have hg : g.2.1 = e' := by
              have : g ∈ entBlock t pl e' := by rw [hb]; exact List.mem_cons_self
              rcases List.mem_append.mp this with h | h <;> obtain ⟨_, -, rfl⟩ := List.mem_map.mp h <;> rfl
            rw [← hf', hg, ← hnext]
            exact hroot e he hemp
          | nil =>
            exfalso
            -- an edge with no visit ends at `q`: it is the last edge
            have hcs : pl.csd (t.S.right e') = none := by
              have := congrArg List.length hb
              simp only [List.length_append, List.length_map] at this
              cases h : pl.csd (t.S.right e') with
              | none => rfl
              | some _ => rw [h] at this; simp at this
            have he' : e' ∈ pl.L := by rw [← hL]; simp
            have hq : t.S.right e' = pl.q := by
              by_contra hne
              have := (vf.csd_some (t.S.right e')).mpr ⟨by
                show facePerm t.S e' ∈ pl.L
                exact hc.apply_mem he', hne⟩
              rw [hcs] at this; exact absurd this (by decide)
            have hlast : pl.L.getLast? = some e' := by
              rw [vf.last, ← hq, t.C.pairInvolutive]
            rw [← hL] at hlast
            cases L₃ with
            | nil =>
              rw [hb] at hf'; simp at hf'
            | cons e'' L₄ =>
              have hnd := hc.2.1
              rw [← hL] at hnd
              have : e' = (e'' :: L₄).getLast (by simp) := by
                have := hlast
                rw [List.getLast?_eq_some_getLast (by simp)] at this
                simp only [Option.some.injEq] at this
                rw [← this]
                simp [List.getLast_append]
              have hm : e' ∈ e'' :: L₄ := by rw [this]; exact List.getLast_mem _
              have h3 : (e' :: e'' :: L₄).Nodup :=
                hnd.sublist ((List.sublist_cons_self e _).trans (List.sublist_append_right L₀ _))
              exact (List.nodup_cons.mp h3).1 hm
  exact main pl.L [] rfl

end HostNext

end SymPlGH.Decision.Even.Open
