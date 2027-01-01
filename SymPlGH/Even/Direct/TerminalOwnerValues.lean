module

public import SymPlGH.Even.Direct.TerminalFactors
public import SymPlGH.Even.Direct.TerminalRanks
public import SymPlGH.Even.Direct.TerminalStarts

/-!
# The values of the ends of the owner recipes at a terminal state

Lemma 14.34 (the position of a strand at a piece is its start variable carried along the
strand: unchanged through the continuations of Lemma 14.23, and moved by `h_c` across a branch of the reference with
the list `h`; a start reader is applied after the stored state, directly on its letter).

The strands of an owner recipe are cut at its cuts (`Expr.ownerCut`) and every end gets the value of the anchor of its
cut strand carried along the strand (`ownerVal`): by the factors of the joins (`joinFactor`), unchanged across a letter
and inside a table. So the value is carried to every partner by the factor of the step (`ownerVal_join`,
`ownerVal_letter`), is the anchor value at an end where a strand starts (`ownerVal_start`), and is one value on a table
piece (`ownerVal_piece`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace Expr

variable (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A join inside a coupon carries the value unchanged.** -/
theorem joinFactor_insideEnd (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
    (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
    (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) :
    ∀ (r : Recipe) (offV : ℕ), r.addresses.Nodup → ∀ c ∈ recipeTriples r, ∀ e e', InsideEnd c e →
      joinPartner ws0 listOne tsrc r e = some e' → joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e = .one
  | .coupon _ _ _, _, _, _, _, _, _, _, _ => rfl
  | .identity _, _, _, c, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, _, c, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, _, c, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, offV, hnd, c, hc, e, e', he, h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc' | hc'
      · have hj : joinPartner ws0 listOne tsrc f e = some e' := by
          rw [joinPartner_insideEnd ws0 listOne tsrc f hf c hc' e he]
          rw [joinPartner_insideEnd ws0 listOne tsrc (.comp f g) hnd c hc e he] at h
          exact h
        simp only [joinFactor, hj, Option.isSome_some, ↓reduceIte]
        exact joinFactor_insideEnd NT ws ra cutsAt segs f offV hf c hc' e e' he hj
      · have hpg : e.1 ∈ positions ws0 g := by
          have := (joinPartner_mem ws0 listOne tsrc g (e' := e') (by
            rw [joinPartner_insideEnd ws0 listOne tsrc g hg c hc' e he]
            rw [joinPartner_insideEnd ws0 listOne tsrc (.comp f g) hnd c hc e he] at h
            exact h)).1
          exact this
        have hfe : joinPartner ws0 listOne tsrc f e = none :=
          joinPartner_eq_none_of_not_mem ws0 listOne tsrc (fun hpf => disjoint_positions_append ws0 hnd hpf hpg)
        have hj : joinPartner ws0 listOne tsrc g e = some e' := by
          rw [joinPartner_insideEnd ws0 listOne tsrc g hg c hc' e he]
          rw [joinPartner_insideEnd ws0 listOne tsrc (.comp f g) hnd c hc e he] at h
          exact h
        simp only [joinFactor, hfe, hj, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
        exact joinFactor_insideEnd NT ws ra cutsAt segs g _ hg c hc' e e' he hj
  | .tensor f g, offV, hnd, c, hc, e, e', he, h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc' | hc'
      · have hj : joinPartner ws0 listOne tsrc f e = some e' := by
          rw [joinPartner_insideEnd ws0 listOne tsrc f hf c hc' e he]
          rw [joinPartner_insideEnd ws0 listOne tsrc (.tensor f g) hnd c hc e he] at h
          exact h
        simp only [joinFactor, hj, Option.isSome_some, ↓reduceIte]
        exact joinFactor_insideEnd NT ws ra cutsAt segs f offV hf c hc' e e' he hj
      · have hj : joinPartner ws0 listOne tsrc g e = some e' := by
          rw [joinPartner_insideEnd ws0 listOne tsrc g hg c hc' e he]
          rw [joinPartner_insideEnd ws0 listOne tsrc (.tensor f g) hnd c hc e he] at h
          exact h
        have hpg := (joinPartner_mem ws0 listOne tsrc g hj).1
        have hfe : joinPartner ws0 listOne tsrc f e = none :=
          joinPartner_eq_none_of_not_mem ws0 listOne tsrc (fun hpf => disjoint_positions_append ws0 hnd hpf hpg)
        simp only [joinFactor, hfe, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact joinFactor_insideEnd NT ws ra cutsAt segs g _ hg c hc' e e' he hj

/-- The letters of a coupon are no letters of a cap word. -/
theorem coupon_not_capAddrs : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r,
    c.2.1 ∉ capAddrs r ∧ c.2.2 ∉ capAddrs r
  | .coupon _ _ _, _, _, _ => by simp [capAddrs]
  | .identity _, _, c, hc => by simp [recipeTriples] at hc
  | .cup _, _, c, hc => by simp [recipeTriples] at hc
  | .cap _, _, c, hc => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc' | hc'
      · obtain ⟨h1, h2⟩ := coupon_not_capAddrs f hf c hc'
        obtain ⟨a1, a2⟩ := recipeTriples_addresses f c hc'
        refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> rcases List.mem_append.mp hm with hm | hm
        · exact h1 hm
        · exact List.disjoint_of_nodup_append hnd a1 (capAddrs_sub g _ hm)
        · exact h2 hm
        · exact List.disjoint_of_nodup_append hnd a2 (capAddrs_sub g _ hm)
      · obtain ⟨h1, h2⟩ := coupon_not_capAddrs g hg c hc'
        obtain ⟨a1, a2⟩ := recipeTriples_addresses g c hc'
        refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> rcases List.mem_append.mp hm with hm | hm
        · exact List.disjoint_of_nodup_append hnd (capAddrs_sub f _ hm) a1
        · exact h1 hm
        · exact List.disjoint_of_nodup_append hnd (capAddrs_sub f _ hm) a2
        · exact h2 hm
  | .tensor f g, hnd, c, hc => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc' | hc'
      · obtain ⟨h1, h2⟩ := coupon_not_capAddrs f hf c hc'
        obtain ⟨a1, a2⟩ := recipeTriples_addresses f c hc'
        refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> rcases List.mem_append.mp hm with hm | hm
        · exact h1 hm
        · exact List.disjoint_of_nodup_append hnd a1 (capAddrs_sub g _ hm)
        · exact h2 hm
        · exact List.disjoint_of_nodup_append hnd a2 (capAddrs_sub g _ hm)
      · obtain ⟨h1, h2⟩ := coupon_not_capAddrs g hg c hc'
        obtain ⟨a1, a2⟩ := recipeTriples_addresses g c hc'
        refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> rcases List.mem_append.mp hm with hm | hm
        · exact List.disjoint_of_nodup_append hnd (capAddrs_sub f _ hm) a1
        · exact h1 hm
        · exact List.disjoint_of_nodup_append hnd (capAddrs_sub f _ hm) a2
        · exact h2 hm

/-- The two words of a coupon of a recipe with distinct addresses are distinct. -/
theorem coupon_nodup : ∀ (r : Recipe), r.addresses.Nodup → ∀ c ∈ recipeTriples r,
    (Expr.coupon c.1 c.2.1 c.2.2).addresses.Nodup
  | .coupon _ _ _, hnd, c, hc => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact hnd
  | .identity _, _, c, hc => by simp [recipeTriples] at hc
  | .cup _, _, c, hc => by simp [recipeTriples] at hc
  | .cap _, _, c, hc => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc => by
      rcases List.mem_append.mp hc with hc' | hc'
      · exact coupon_nodup f (List.nodup_append.mp hnd).1 c hc'
      · exact coupon_nodup g (List.nodup_append.mp hnd).2.1 c hc'
  | .tensor f g, hnd, c, hc => by
      rcases List.mem_append.mp hc with hc' | hc'
      · exact coupon_nodup f (List.nodup_append.mp hnd).1 c hc'
      · exact coupon_nodup g (List.nodup_append.mp hnd).2.1 c hc'

/-- A join inside a coupon starts at an end of a letter inside it. -/
theorem insideEnd_of_coupon_join {l s t : ℕ} {e e' : (ℕ × ℕ) × Bool}
    (h : joinPartner ws0 listOne tsrc (.coupon l s t) e = some e') : InsideEnd (l, s, t) e := by
  simp only [joinPartner] at h
  split_ifs at h with hl h1 h2
  · exact Or.inl ⟨h1.1, h1.2.1⟩
  · exact Or.inr ⟨h2.1, h2.2.1⟩

/-- **The letters of a table piece are equal or letters of coupons.** -/
theorem tableLinked_cases {r : Recipe} {x y : ℕ × ℕ} (h : TableLinked listOne tsrc ws0 r x y) :
    x = y ∨ ((∃ c ∈ recipeTriples r, x.1 = c.2.1 ∨ x.1 = c.2.2) ∧
      ∃ c ∈ recipeTriples r, y.1 = c.2.1 ∨ y.1 = c.2.2) := by
  have hj : ∀ {c : ℕ × ℕ × ℕ} {a b : ℕ × ℕ} {φ : Bool}, (Expr.coupon c.1 c.2.1 c.2.2).Joins ws0 listOne tsrc a b φ →
      (a.1 = c.2.1 ∨ a.1 = c.2.2) ∧ (b.1 = c.2.1 ∨ b.1 = c.2.2) := by
    intro c a b φ hab
    obtain ⟨h1, h2⟩ := joins_mem ws0 listOne tsrc _ hab
    obtain ⟨u, hu, hau⟩ := List.mem_flatMap.mp h1
    obtain ⟨w, hw, hbw⟩ := List.mem_flatMap.mp h2
    simp only [addresses, List.mem_cons, List.mem_nil_iff, or_false] at hu hw
    rw [((mem_posWord ws0).mp hau).1, ((mem_posWord ws0).mp hbw).1]
    exact ⟨hu, hw⟩
  induction h with
  | rel a b hab =>
      obtain ⟨c, hc, φ, hJ⟩ := hab
      exact Or.inr ⟨⟨c, hc, (hj hJ).1⟩, c, hc, (hj hJ).2⟩
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
  | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h1'⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨-, h2⟩
        · exact Or.inr ⟨h1, h1'⟩
        · exact Or.inr ⟨h1, h2⟩

end Expr

/-! ## The owners -/

section Owner

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (NT : NodeTables R.signature)
  (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (p : MacroState)

/-- The factor of a step of the strands of an owner recipe: one across a letter, the factor of the join otherwise. -/
def ownerFac (r : Recipe) (u : Bool) (e : (ℕ × ℕ) × Bool) : AccTerm :=
  if u then .one else joinFactor NT ws ra cutsAt segs p.1.1 listOne tsrc r 0 e

/-- **The values of the ends of an owner recipe** (Lemma 14.34): the value of the anchor of the cut strand,
carried along the strand. -/
def ownerVal (anchorVal : (ℕ × ℕ) × Bool → AccTerm) (v : MacroVertex) (r : Recipe) :
    (ℕ × ℕ) × Bool → AccTerm :=
  Expr.endVal p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v)
    (ownerFac listOne tsrc NT ws ra cutsAt segs p r) anchorVal r

variable {listOne tsrc rail NT ws ra cutsAt segs p} (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
  {r : Recipe} (hr : v.1 = .inr r) (hOnce : r.TablesOnce p.1.1 listOne tsrc) (anchorVal : (ℕ × ℕ) × Bool → AccTerm)

include hF hv hr hOnce

/-- **The value of an end is carried to every partner by the factor of the step.** -/
theorem ownerVal_step {e e' : (ℕ × ℕ) × Bool} {u : Bool}
    (h : Expr.cutPartner p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r u e = some e') :
    AccSame (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r e')
      (.mul (ownerFac listOne tsrc NT ws ra cutsAt segs p r u e)
        (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r e)) := by
  have hnd := owner_nodup hF hv hr
  have hC := hF.tables v hv r hr
  unfold ownerVal
  refine Expr.endVal_partner _ _ hnd hOnce (Expr.cutPartner_ne_self p.1.1 listOne tsrc hnd hC) (fun u x y hxy => ?_)
    (Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hOnce e) h
  cases u
  · simp only [ownerFac, Bool.false_eq_true, ↓reduceIte]
    refine joinFactor_inv NT ws ra cutsAt segs p.1.1 listOne tsrc r 0 hnd hOnce ?_
    simpa only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] using hxy
  · intro _ _ leaf fr
    simp [ownerFac, AccTerm.eval]

/-- **The value is carried across a join by its factor.** -/
theorem ownerVal_join {e e' : (ℕ × ℕ) × Bool} (h : Expr.joinPartner p.1.1 listOne tsrc r e = some e') :
    AccSame (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r e')
      (.mul (joinFactor NT ws ra cutsAt segs p.1.1 listOne tsrc r 0 e)
        (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r e)) := by
  have h' := ownerVal_step (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) (rail := rail) hF hv hr
    hOnce anchorVal
    (u := false) (by simpa only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] using h)
  simpa only [ownerFac, Bool.false_eq_true, ↓reduceIte] using h'

/-- **The value is one on the two ends of a letter that is not cut.** -/
theorem ownerVal_letter {x : ℕ × ℕ} (hc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x) (b b' : Bool) :
    AccSame (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r (x, b))
      (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r (x, b')) := by
  by_cases hbb : b = b'
  · rw [hbb]
    exact AccSame.refl _
  · have hb : b = !b' := by cases b <;> cases b' <;> simp_all
    subst hb
    have h := ownerVal_step (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) (rail := rail) hF hv hr
      hOnce anchorVal
      (e := (x, b')) (e' := (x, !b')) (u := true) (by simp [Expr.cutPartner, hc])
    intro _ _ leaf fr
    rw [h _ leaf fr]
    simp [ownerFac, AccTerm.eval]

/-- **At an end where a strand starts the value is the anchor value.** -/
theorem ownerVal_start {a : (ℕ × ℕ) × Bool}
    (ha : Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r a)
    (hs : Expr.StartEnd (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) a) :
    ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r a = anchorVal a := by
  have hnd := owner_nodup hF hv hr
  obtain ⟨hLT, -, -⟩ := ownerLab_spec hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  exact Expr.endVal_of_anchor _ _ (Expr.anchorOf_startEnd hnd hOnce hLT hTy (hF.tables v hv r hr) ha hs)

omit hOnce in
/-- The letters of a coupon of an owner recipe are not cut. -/
theorem not_ownerCut_of_coupon {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {x : ℕ × ℕ}
    (hx : x.1 = c.2.1 ∨ x.1 = c.2.2) : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x := by
  have hnd := owner_nodup hF hv hr
  obtain ⟨h1, h2⟩ := Expr.coupon_not_capAddrs r hnd c hc
  rintro ⟨hcap, -⟩
  rcases hx with hx | hx
  · exact h1 (hx ▸ hcap)
  · exact h2 (hx ▸ hcap)

/-- **The value is one on a table piece** of letters off the cuts: the joins inside a table and the letters of its
coupons carry it unchanged. -/
theorem ownerVal_piece {x y : ℕ × ℕ} (hc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x)
    (h : Expr.TableLinked listOne tsrc p.1.1 r x y) (b b' : Bool) :
    AccSame (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r (x, b))
      (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r (y, b')) := by
  have hnd := owner_nodup hF hv hr
  -- the other letter of a step of the piece is off the cuts
  have hcut : ∀ {x y : ℕ × ℕ}, Expr.TableLinked listOne tsrc p.1.1 r x y →
      ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x → ¬ Expr.ownerCut p.1.1 listOne tsrc rail r y := by
    intro x y hxy hx
    rcases Expr.tableLinked_cases p.1.1 listOne tsrc hxy with rfl | ⟨-, c, hc, hy⟩
    · exact hx
    · exact not_ownerCut_of_coupon hF hv hr hc hy
  have key : ∀ x y, Expr.TableLinked listOne tsrc p.1.1 r x y → ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x →
      ∀ b b', AccSame (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r (x, b))
        (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r (y, b')) := by
    intro x y h
    induction h with
    | rel a d had =>
        intro hc b b'
        obtain ⟨c, hc', φ, hJ⟩ := had
        obtain ⟨a0, d0, hj⟩ := Expr.joins_joinPartner p.1.1 listOne tsrc _ (Expr.coupon_nodup r hnd c hc') hJ
        have hin := Expr.insideEnd_of_coupon_join p.1.1 listOne tsrc hj
        have hj' : Expr.joinPartner p.1.1 listOne tsrc r (a, a0) = some (d, d0) := by
          rw [Expr.joinPartner_insideEnd p.1.1 listOne tsrc r hnd c hc' _ hin]
          exact hj
        have hone := Expr.joinFactor_insideEnd p.1.1 listOne tsrc NT ws ra cutsAt segs r 0 hnd c hc' _ _ hin hj'
        have hstep := ownerVal_join (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) (rail := rail) hF
          hv hr hOnce
          anchorVal hj'
        have hd : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r d := hcut (Relation.EqvGen.rel _ _ ⟨c, hc', φ, hJ⟩) hc
        have h1 := ownerVal_letter (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) hF hv hr hOnce
          anchorVal hc b a0
        have h2 := ownerVal_letter (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) hF hv hr hOnce
          anchorVal hd b' d0
        intro _ _ leaf fr
        rw [h1 _ leaf fr, h2 _ leaf fr, hstep _ leaf fr, hone]
        simp [AccTerm.eval]
    | refl a =>
        intro hc b b'
        exact ownerVal_letter hF hv hr hOnce anchorVal hc b b'
    | symm a d had ih =>
        intro hc b b'
        exact (ih (hcut (Relation.EqvGen.symm _ _ had) hc) b' b).symm
    | trans a d f had _ ih1 ih2 =>
        intro hc b b'
        exact (ih1 hc b false).trans (ih2 (hcut had hc) false b')
  exact key x y h hc b b'

end Owner

end SymPlGH.Record.Direct
