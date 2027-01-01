module

public import SymPlGH.Even.Direct.OrbitKeysExt
public import SymPlGH.Even.Direct.OwnerCircleCuts
public import SymPlGH.Even.Direct.TerminalCuts
public import SymPlGH.Even.Direct.TerminalSegs
public import SymPlGH.Even.Direct.CircleOrbits
public import SymPlGH.Even.Direct.CircleCutsRename
public import SymPlGH.Even.Direct.EndBands

/-!
# The circles cut once, and one orbit per strand

Lemma 14.34 (the interval calculation on the doubled ends; the start of a strand is
read at its first port, or at its first letter).

A recipe is cut at letters `Cut` (`Expr.cutPartner`: a cut letter has no partner of the kind of its letter). When
every cut lies on a circle inside the recipe and is the only cut on its strand, the walk from one end of a cut stops at
the other (`cutLinked_of_cut`), so the cut strands are the strands (`cutLinked_of_endClass`). When moreover every
circle inside the recipe meets a cut (`CutsOK`), every strand of the recipe with its target bent back (`extRecipe`) has
an end without a partner (`exists_free_ext`): its doubled ends form one orbit of the step (`stepOrbit_ext`). The cuts of
the circles of a recipe with no letter set apart are such cuts (`cutsOK_circleCutsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace OrbitKeys

open SymPlGH.Record.Direct.CutGraph (tgtBlocks tgtPos_eq_blocks)

section CutWalk

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **Both ends of a cut letter lie on one cut strand** of a recipe reading each address once, whose tables continue
their letters once, when the letter lies on a circle inside the recipe and is the only cut on its strand: the walk from
one end of the cut stops at the other. -/
theorem cutLinked_of_cut {Cut : ℕ × ℕ → Prop} {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : Expr.TablesContinue ws listOne tsrc r) {x : ℕ × ℕ} (hcx : Cut x)
    (hxp : x ∈ Expr.positions ws r) (hin : Expr.InnerLetter ws listOne tsrc r x)
    (huniq : ∀ y, Expr.Linked ws listOne tsrc r x y → Cut y → y = x) (b : Bool) :
    Expr.CutLinked ws listOne tsrc Cut r (x, b) (x, !b) := by
  classical
  have hinv := Expr.cutPartner_inv (ws := ws) (listOne := listOne) (tsrc := tsrc) (Cut := Cut) hnd hT
  have hfix := Expr.cutPartner_ne_self ws listOne tsrc (Cut := Cut) hnd hC
  set s : ((ℕ × ℕ) × Bool) × Bool := ((x, b), false) with hsdef
  have hstart : Expr.cutPartner ws listOne tsrc Cut r (!s.2) s.1 = none := by
    simp [hsdef, Expr.cutPartner, hcx]
  -- the walk stays in a finite set of states, so it stops
  set F : Finset (((ℕ × ℕ) × Bool) × Bool) := ((Expr.positions ws r).toFinset ×ˢ Finset.univ) ×ˢ Finset.univ with hF
  have hmemF : ∀ j t, pairSeq (Expr.cutPartner ws listOne tsrc Cut r) j s = some t → t ∈ F := by
    intro j t ht
    have := Expr.pairSeq_mem_positions ws listOne tsrc (s := s) hxp j ht
    simp only [hF, Finset.mem_product, List.mem_toFinset, Finset.mem_univ, and_true]
    exact this
  have hend : ∃ k, pairSeq (Expr.cutPartner ws listOne tsrc Cut r) (k + 1) s = none := by
    refine ⟨F.card, ?_⟩
    cases h : pairSeq (Expr.cutPartner ws listOne tsrc Cut r) (F.card + 1) s with
    | none => rfl
    | some t =>
        have := pairSeq_lt_card hinv hstart F hmemF h
        omega
  obtain ⟨K, hKnone, hKmin⟩ : ∃ K, pairSeq (Expr.cutPartner ws listOne tsrc Cut r) (K + 1) s = none ∧
      ∀ j < K, pairSeq (Expr.cutPartner ws listOne tsrc Cut r) (j + 1) s ≠ none :=
    ⟨Nat.find hend, Nat.find_spec hend, fun j hj => Nat.find_min hend hj⟩
  obtain ⟨t, htK⟩ : ∃ t, pairSeq (Expr.cutPartner ws listOne tsrc Cut r) K s = some t := by
    cases K with
    | zero => exact ⟨s, rfl⟩
    | succ K' =>
        cases h : pairSeq (Expr.cutPartner ws listOne tsrc Cut r) (K' + 1) s with
        | none => exact absurd h (hKmin K' (by omega))
        | some t => exact ⟨t, rfl⟩
  have hstep : pairStep (Expr.cutPartner ws listOne tsrc Cut r) t = none := by
    rw [pairSeq_succ', htK] at hKnone
    exact hKnone
  have hlinkT := Expr.cutLinked_of_pairSeq ws listOne tsrc K htK
  have hlinkX : Expr.Linked ws listOne tsrc r x t.1.1 := Expr.linked_of_cutLinked hlinkT
  -- the last end has no partner of the kind it leaves through: it is an end of the cut letter
  have hP : Expr.cutPartner ws listOne tsrc Cut r t.2 t.1 = none := by
    simpa [pairStep] using hstep
  have hx1 : t.1.1 = x := by
    cases hu : t.2
    · rw [hu] at hP
      simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at hP
      exact absurd hP (hin t.1.1 hlinkX t.1.2)
    · rw [hu] at hP
      simp only [Expr.cutPartner, ↓reduceIte] at hP
      split_ifs at hP with hcut
      exact huniq _ hlinkX hcut
  -- and not the end the walk left from
  have hne : t.1 ≠ (x, b) := by
    intro heq
    have hK0 := pairSeq_elem_unique hinv hfix hstart K (i := 0) (e := (x, b)) (w := false) (w' := t.2) rfl
      (by rw [Nat.zero_add, htK, ← heq])
    rw [hK0] at htK
    simp only [pairSeq, Option.some.injEq] at htK
    subst htK
    simp only [hsdef, pairStep, Expr.cutPartner, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hstep
    exact hin x (Relation.EqvGen.refl _) b hstep
  have ht1 : t.1 = (x, !b) := by
    obtain ⟨⟨y, c⟩, u⟩ := t
    simp only at hx1 hne ⊢
    subst hx1
    cases b <;> cases c <;> simp_all
  rw [← ht1]
  exact hlinkT

end CutWalk


/-! ## The cut strands are the strands -/

section Classes

variable {W : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}
  {R : SymPlGH.Record.Direct.Expr}

/-- A cut strand lies on a strand. -/
theorem endClass_of_cutLinked {e e' : (ℕ × ℕ) × Bool} (h : Expr.CutLinked W listOne tsrc Cut R e e') :
    EndClass (Expr.endPartner W listOne tsrc R) e e' := by
  induction h with
  | rel a b hab =>
      obtain ⟨u, hu⟩ := hab
      refine Relation.EqvGen.rel _ _ ⟨u, ?_⟩
      cases u
      · simpa [Expr.cutPartner, Expr.endPartner] using hu
      · simp only [Expr.cutPartner, ↓reduceIte] at hu
        split_ifs at hu
        simpa [Expr.endPartner] using hu
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The cut strands are the strands** when the two ends of every cut lie on one cut strand. -/
theorem cutLinked_of_endClass (hcut : ∀ y, Cut y → ∀ b, Expr.CutLinked W listOne tsrc Cut R (y, b) (y, !b))
    {e e' : (ℕ × ℕ) × Bool} (h : EndClass (Expr.endPartner W listOne tsrc R) e e') :
    Expr.CutLinked W listOne tsrc Cut R e e' := by
  induction h with
  | rel a b hab =>
      obtain ⟨u, hu⟩ := hab
      cases u
      · exact Relation.EqvGen.rel _ _ ⟨false, by simpa [Expr.cutPartner, Expr.endPartner] using hu⟩
      · simp only [Expr.endPartner, ↓reduceIte, Option.some.injEq] at hu
        subst hu
        by_cases hc : Cut a.1
        · exact hcut a.1 hc a.2
        · exact Relation.EqvGen.rel _ _ ⟨true, by simp [Expr.cutPartner, hc]⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Classes

/-! ## Cuts of the circles -/

/-- **Cuts of the circles of a recipe**: every cut is a letter of the recipe on a circle inside it and the only cut on
its strand, and every circle inside the recipe meets a cut. -/
structure CutsOK (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (Cut : ℕ × ℕ → Prop)
    (r : SymPlGH.Record.Direct.Expr) : Prop where
  pos : ∀ y, Cut y → y ∈ Expr.positions ws r
  inner : ∀ y, Cut y → Expr.InnerLetter ws listOne tsrc r y
  unique : ∀ y z, Cut y → Cut z → Expr.Linked ws listOne tsrc r y z → z = y
  cover : ∀ x ∈ Expr.positions ws r, Expr.InnerLetter ws listOne tsrc r x →
    ∃ y, Cut y ∧ Expr.Linked ws listOne tsrc r x y

/-- No letter set apart. -/
def noRail : Letter → Bool := fun _ => false

/-- **The cuts of the circles of a recipe with no letter set apart cut every circle once.** -/
theorem cutsOK_circleCutsOf {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) :
    CutsOK ws listOne tsrc (· ∈ Expr.circleCutsOf ws listOne tsrc noRail r) r where
  pos y hy := Expr.capLetters_positions noRail r y ((Expr.mem_circleCutsOf ws listOne tsrc noRail).mp hy).1
  inner y hy := ((Expr.mem_circleCutsOf ws listOne tsrc noRail).mp hy).2.1
  unique y z hy hz hyz := (Expr.eq_of_circleCuts_linked ws listOne tsrc noRail hy hz hyz).symm
  cover x hx hin := by
    obtain ⟨y, hxy, -, hy⟩ := Expr.inner_meets_cut ws listOne tsrc noRail hnd hx hin
    rcases hy with hy | hy
    · exact ⟨y, hy, hxy⟩
    · exact absurd hy (by simp [noRail])

/-! ## The joins of the extended recipe -/

section Ext

variable {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}

/-- **The letters of the extended recipe**: those of the cup, of the recipe, of the identity and of the cap. -/
theorem positions_extRecipe (h : AddrsIn ws r) :
    Expr.positions (extWords ws r) (extRecipe ws r) =
      Expr.posWord (extWords ws r) (tgtAddr ws r) ++ (Expr.positions ws r ++
        (Expr.posWord (extWords ws r) (tgtAddr ws r + 1) ++ Expr.posWord (extWords ws r) (tgtAddr ws r + 2))) := by
  rw [Expr.positions, addresses_extRecipe, ← Expr.positions_congr (wordsAgree_extWords h), Expr.positions]
  simp [List.flatMap_append]

/-- A position of the recipe is a position of the extended recipe over the extended words. -/
theorem mem_positions_ext (h : AddrsIn ws r) {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    x ∈ Expr.positions (extWords ws r) (extRecipe ws r) := by
  rw [positions_extRecipe h]
  exact List.mem_append_right _ (List.mem_append_left _ hx)

/-- **The joins of the recipe are joins of the extended recipe.** -/
theorem joinPartner_ext_of_some (h : AddrsIn ws r) {e e' : (ℕ × ℕ) × Bool}
    (he : Expr.joinPartner ws listOne tsrc r e = some e') :
    Expr.joinPartner (extWords ws r) listOne tsrc (extRecipe ws r) e = some e' := by
  rw [extRecipe, Expr.joinPartner_comp, Expr.joinPartner_tensor, Expr.joinPartner_congr r (wordsAgree_extWords h), he]
  rfl

/-- **An end of a letter of the recipe without a partner in it, off its target, has none in the extended recipe.** -/
theorem joinPartner_ext_eq_none (h : AddrsIn ws r) {e : (ℕ × ℕ) × Bool} (hx : e.1 ∈ Expr.positions ws r)
    (he : Expr.joinPartner ws listOne tsrc r e = none) (ht : e ∉ Expr.tgtEnds ws r) :
    Expr.joinPartner (extWords ws r) listOne tsrc (extRecipe ws r) e = none := by
  have hA := wordsAgree_extWords h
  have hlt : e.1.1 < ws.length := h _ (Expr.addr_of_mem_positions ws hx)
  have hge : ws.length ≤ tgtAddr ws r := by unfold tgtAddr; omega
  have h1 : e ∉ Expr.tgtEnds (extWords ws r) (.tensor (.cup (tgtAddr ws r)) r) := by
    intro hm
    simp only [Expr.tgtEnds, Expr.tgtPos, List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · have hp := Expr.mem_positions_of_tgtEnds (extWords ws r) (r := .cup (tgtAddr ws r))
        (by simpa [Expr.tgtEnds, Expr.tgtPos] using hm)
      have := Expr.addr_of_mem_positions _ hp
      simp [Expr.addresses] at this
      omega
    · rw [Expr.tgtPos_congr r hA] at hm
      exact ht (by simpa [Expr.tgtEnds] using hm)
  have h2 : e ∉ Expr.srcEnds (extWords ws r) (.tensor (.identity (tgtAddr ws r + 1)) (.cap (tgtAddr ws r + 2))) := by
    intro hm
    have := Expr.addr_of_mem_positions _ (Expr.mem_positions_of_srcEnds _ hm)
    simp [Expr.addresses] at this
    omega
  rw [extRecipe, Expr.joinPartner_comp, Expr.joinPartner_tensor, Expr.joinPartner_congr r hA, he]
  simp [Expr.joinPartner, h1, h2]

/-- **The letter of the cup at a place is joined to the letter of the identity at that place.** -/
theorem linked_ext_ident (h : AddrsIn ws r) {k : ℕ} (hk : k < (r.tgtPos ws).length) :
    Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) (tgtAddr ws r, k) (tgtAddr ws r + 1, k) := by
  have t : ((Expr.tensor (.cup (tgtAddr ws r)) r).tgtPos (extWords ws r))[k]? = some ((tgtAddr ws r, k), false) := by
    rw [tgtPos_middle h, List.append_assoc, List.getElem?_append_left (by simpa using hk)]
    simp [hk]
  have s : ((Expr.tensor (.identity (tgtAddr ws r + 1)) (.cap (tgtAddr ws r + 2))).srcPos (extWords ws r))[k]? =
      some ((tgtAddr ws r + 1, k), false) := by
    rw [srcPos_middle h, List.getElem?_append_left (by simpa using hk)]
    simp [hk]
  exact Relation.EqvGen.rel _ _ ⟨_, Or.inr (Or.inr ⟨k, false, false, t, s, rfl⟩)⟩

/-- **The letter of the identity at a place ends at the target of the extended recipe**, without a partner. -/
theorem joinPartner_ext_ident (h : AddrsIn ws r) (hnd : (extRecipe ws r).addresses.Nodup) {k : ℕ}
    (hk : k < (r.tgtPos ws).length) :
    Expr.joinPartner (extWords ws r) listOne tsrc (extRecipe ws r) ((tgtAddr ws r + 1, k), true) = none := by
  refine Expr.joinPartner_boundary (extWords ws r) listOne tsrc (extRecipe ws r) hnd _ (Or.inr ?_)
  simp only [Expr.tgtEnds, extRecipe, Expr.tgtPos, posWord_extWords h (Or.inr (Or.inl rfl))]
  simp [hk]

/-- The cut strands of the recipe are cut strands of the extended recipe. -/
theorem cutLinked_ext_of_cutLinked (h : AddrsIn ws r) {e e' : (ℕ × ℕ) × Bool}
    (he : Expr.CutLinked ws listOne tsrc Cut r e e') :
    Expr.CutLinked (extWords ws r) listOne tsrc Cut (extRecipe ws r) e e' := by
  induction he with
  | rel a b hab =>
      obtain ⟨u, hu⟩ := hab
      refine Relation.EqvGen.rel _ _ ⟨u, ?_⟩
      cases u
      · simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        exact joinPartner_ext_of_some h hu
      · simpa [Expr.cutPartner] using hu
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The two ends of a cut lie on one cut strand of the extended recipe.** -/
theorem cutLinked_ext_cut (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hc : CutsOK ws listOne tsrc Cut r)
    {y : ℕ × ℕ} (hy : Cut y) (b : Bool) :
    Expr.CutLinked (extWords ws r) listOne tsrc Cut (extRecipe ws r) (y, b) (y, !b) :=
  cutLinked_ext_of_cutLinked h (cutLinked_of_cut ws listOne tsrc hr.nodup hr.once hr.tables hy (hc.pos y hy)
    (hc.inner y hy) (fun z hyz hz => hc.unique y z hy hz hyz) b)

/-- **The cut strands of the extended recipe are its strands.** -/
theorem cutLinked_ext_iff (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hc : CutsOK ws listOne tsrc Cut r)
    {x z : ℕ × ℕ} (a b : Bool) :
    Expr.CutLinked (extWords ws r) listOne tsrc Cut (extRecipe ws r) (x, a) (z, b) ↔
      Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x z := by
  have hndR := (circleTyped_extRecipe h hr).nodup
  constructor
  · intro hl
    exact Expr.linked_of_endClass (endClass_of_cutLinked hl)
  · intro hl
    exact cutLinked_of_endClass (fun y hy b => cutLinked_ext_cut h hr hc hy b)
      (Expr.eqvGen_ends (extWords ws r) listOne tsrc hndR hl a b)

/-- **Every cut strand of a letter of the recipe in the extended recipe has an end without a partner**: a cut on it,
the target end of the identity at its first port, or an end without a partner in the recipe off its target. -/
theorem exists_free_ext (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hc : CutsOK ws listOne tsrc Cut r)
    {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    ∃ e u, Expr.CutLinked (extWords ws r) listOne tsrc Cut (extRecipe ws r) (x, false) e ∧
      Expr.cutPartner (extWords ws r) listOne tsrc Cut (extRecipe ws r) u e = none := by
  have hndR := (circleTyped_extRecipe h hr).nodup
  by_cases hcut : ∃ y, Cut y ∧ Expr.Linked ws listOne tsrc r x y
  · obtain ⟨y, hy, hxy⟩ := hcut
    exact ⟨(y, false), true, (cutLinked_ext_iff h hr hc false false).mpr (linked_ext_of_linked h hxy),
      by simp [Expr.cutPartner, hy]⟩
  · cases hp : portIndex listOne tsrc ws r x with
    | some k =>
        obtain ⟨y, b, hk, hxy⟩ := portIndex_some hp
        have hkL : k < (r.tgtPos ws).length := (List.getElem?_eq_some_iff.mp hk).1
        have hyk : ((r.tgtPos ws).getD k ((0, 0), false)).1 = y := by
          rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
        have l2 := linked_ext_cup (listOne := listOne) (tsrc := tsrc) h hkL
        rw [hyk] at l2
        have hl : Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x (tgtAddr ws r + 1, k) :=
          Relation.EqvGen.trans _ _ _ (linked_ext_of_linked h hxy)
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ l2) (linked_ext_ident h hkL))
        exact ⟨((tgtAddr ws r + 1, k), true), false, (cutLinked_ext_iff h hr hc false true).mpr hl,
          by simpa [Expr.cutPartner] using joinPartner_ext_ident h hndR hkL⟩
    | none =>
        -- the strand meets no cut, so it is no circle inside the recipe
        have hnin : ¬ Expr.InnerLetter ws listOne tsrc r x := fun hin => hcut (hc.cover x hx hin)
        unfold Expr.InnerLetter at hnin
        push Not at hnin
        obtain ⟨y, hxy, b, hyb⟩ := hnin
        have hyp := Expr.positions_of_linked ws listOne tsrc hxy hx
        have ht : (y, b) ∉ Expr.tgtEnds ws r := by
          intro hm
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
          exact portIndex_none hp (Expr.tgtPos_of_tgtEnds ws hk) hxy
        exact ⟨(y, b), false, (cutLinked_ext_iff h hr hc false b).mpr (linked_ext_of_linked h hxy),
          by simpa [Expr.cutPartner] using joinPartner_ext_eq_none h hyp hyb ht⟩

/-! ## One orbit per strand -/

/-- The ends of the letters of a recipe are closed under the partners cut at any letters. -/
theorem cutPartner_closed {W : WordProgram} {R : SymPlGH.Record.Direct.Expr} :
    ∀ e ∈ {e | Expr.OffRailEnd W noRail R e}, ∀ u e', Expr.cutPartner W listOne tsrc Cut R u e = some e' →
      e' ∈ {e | Expr.OffRailEnd W noRail R e} := by
  intro e he u e' he'
  refine ⟨?_, rfl⟩
  cases u
  · simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at he'
    exact (Expr.joinPartner_mem _ _ _ _ he').2
  · simp only [Expr.cutPartner, ↓reduceIte] at he'
    split_ifs at he'
    simp only [Option.some.injEq] at he'
    rw [← he']
    exact he.1

/-- **The doubled ends of a strand of the extended recipe through a letter of the recipe form one orbit** of the step
with the partners cut at the cuts. -/
theorem stepOrbit_ext (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hc : CutsOK ws listOne tsrc Cut r)
    {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) {z : ℕ × ℕ}
    (hz : Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x z) (c u : Bool) :
    StepOrbit (Expr.cutPartner (extWords ws r) listOne tsrc Cut (extRecipe ws r)) ((x, false), false) ((z, c), u) := by
  set P := Expr.cutPartner (extWords ws r) listOne tsrc Cut (extRecipe ws r) with hPdef
  have hR := circleTyped_extRecipe h hr
  have hP : PartnersInvolutive P := Expr.cutPartner_inv hR.nodup hR.once
  set S : Set ((ℕ × ℕ) × Bool) := {e | Expr.OffRailEnd (extWords ws r) noRail (extRecipe ws r) e} with hSdef
  have hfin : S.Finite := Expr.offRailEnd_finite _ _ _
  have hS : ∀ e ∈ S, ∀ u e', P u e = some e' → e' ∈ S := cutPartner_closed
  have hxS : (((x, false), false) : ((ℕ × ℕ) × Bool) × Bool).1 ∈ S := ⟨mem_positions_ext h hx, rfl⟩
  have hzS : (((z, c), u) : ((ℕ × ℕ) × Bool) × Bool).1 ∈ S :=
    ⟨Expr.positions_of_linked _ _ _ hz (mem_positions_ext h hx), rfl⟩
  obtain ⟨ef, uf, hef, hnone⟩ := exists_free_ext h hr hc hx
  obtain ⟨hsw, -⟩ := stepOrbit_swap_of_missing hP hfin hS hxS hef hnone
  have hcl : EndClass P (x, false) (z, c) := (cutLinked_ext_iff h hr hc false c).mpr hz
  rcases stepOrbit_or_swap hP hfin hS hxS hcl u with h1 | h1
  · exact h1
  · have h2 := StepOrbit.swap hP h1
    have h3 := StepOrbit.symm (endStep_returns hP hfin hS hzS) (by simpa [kindSwap] using h2)
    exact StepOrbit.trans hsw (by simpa [kindSwap] using h3)

/-- **The states on the orbit of a letter of the recipe are doubled ends of letters of its strand** in the extended
recipe. -/
theorem linked_of_stepOrbit_ext (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc)
    (hc : CutsOK ws listOne tsrc Cut r) {x : ℕ × ℕ} {t : ((ℕ × ℕ) × Bool) × Bool}
    (ht : StepOrbit (Expr.cutPartner (extWords ws r) listOne tsrc Cut (extRecipe ws r)) ((x, false), false) t) :
    Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x t.1.1 :=
  (cutLinked_ext_iff h hr hc false t.1.2).mp ht.end_class

end Ext

/-! ## The least state of an orbit -/

/-- **The least letter of the strand of a letter of a recipe in the extended recipe**: the letter of the cup at its
first port, or its first letter. -/
def leastLetter (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (ws : WordProgram)
    (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : ℕ × ℕ :=
  match portIndex listOne tsrc ws r x with
  | some k => (tgtAddr ws r, k)
  | none => strandRep listOne tsrc ws r x

/-- **The number of the least letter**: its first port, or the length of the target and the place of its first letter
among the letters of the recipe. -/
def leastIdx (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (ws : WordProgram)
    (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : ℕ :=
  match portIndex listOne tsrc ws r x with
  | some k => k
  | none => (r.tgtPos ws).length + (Expr.positions ws r).idxOf (strandRep listOne tsrc ws r x)

/-- **A first element found comes first**: an element found by a search lies before every element the search accepts. -/
theorem idxOf_le_of_find? {α : Type} [BEq α] [LawfulBEq α] {p : α → Bool} :
    ∀ {l : List α} {a b : α}, l.find? p = some a → b ∈ l → p b = true → l.idxOf a ≤ l.idxOf b
  | [], _, _, h, _, _ => by simp at h
  | c :: l, a, b, h, hb, hpb => by
      by_cases hc : p c = true
      · rw [List.find?_cons_of_pos hc] at h
        simp only [Option.some.injEq] at h
        subst h
        simp
      · rw [List.find?_cons_of_neg hc] at h
        have hac : c ≠ a := fun e => hc (e ▸ List.find?_some h)
        have hbc : c ≠ b := fun e => hc (e ▸ hpb)
        rw [List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc]
        have hb' : b ∈ l := by
          rcases List.mem_cons.mp hb with e | e
          · exact absurd e.symm hbc
          · exact e
        exact Nat.succ_le_succ (idxOf_le_of_find? h hb' hpb)

section Least

variable {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}

/-- Without rails every position is retained. -/
theorem retained_noRail (W : WordProgram) (R : SymPlGH.Record.Direct.Expr) :
    Expr.retained W noRail R = Expr.positions W R := by
  simp [Expr.retained, noRail]

/-- A position of a word of the extension is a position of the extended recipe. -/
theorem posWord_ext_mem (h : AddrsIn ws r) {a : ℕ}
    (ha : a = tgtAddr ws r ∨ a = tgtAddr ws r + 1 ∨ a = tgtAddr ws r + 2) {z : ℕ × ℕ}
    (hz : z ∈ Expr.posWord (extWords ws r) a) : z = (a, z.2) ∧ z.2 < (r.tgtPos ws).length := by
  rw [posWord_extWords h ha] at hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
  exact ⟨rfl, List.mem_range.mp hj⟩

/-- The letter of the recipe a letter of the cup, the identity or the cap projects to: the letter of the target at its
place. -/
theorem projLetter_ext {a k : ℕ} (ha : a = tgtAddr ws r ∨ a = tgtAddr ws r + 1 ∨ a = tgtAddr ws r + 2)
    (hk : k < (r.tgtPos ws).length) :
    ∃ y b, (r.tgtPos ws)[k]? = some (y, b) ∧ projLetter ws r (a, k) = y := by
  refine ⟨((r.tgtPos ws)[k]).1, ((r.tgtPos ws)[k]).2, by simp [hk], ?_⟩
  unfold projLetter
  rw [ite_eq_left ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- **The number of the letter of the cup at a place is the place.** -/
theorem idxOf_ext_cup (h : AddrsIn ws r) {k : ℕ} (hk : k < (r.tgtPos ws).length) :
    (Expr.positions (extWords ws r) (extRecipe ws r)).idxOf (tgtAddr ws r, k) = k := by
  have hmem : (tgtAddr ws r, k) ∈ Expr.posWord (extWords ws r) (tgtAddr ws r) := by
    rw [posWord_extWords h (Or.inl rfl)]
    simp [hk]
  rw [positions_extRecipe h, List.idxOf_append_of_mem hmem, posWord_extWords h (Or.inl rfl)]
  rw [idxOf_map_of_injective (f := fun j => (tgtAddr ws r, j)) (fun a b e => by simpa using e) k]
  have e := idxOf_getElem_of_nodup List.nodup_range (i := k) (by simpa using hk)
  simpa using e

/-- **The number of a letter of the recipe** follows the letters of the cup. -/
theorem idxOf_ext_rec (h : AddrsIn ws r) {z : ℕ × ℕ} (hz : z ∈ Expr.positions ws r) :
    (Expr.positions (extWords ws r) (extRecipe ws r)).idxOf z =
      (r.tgtPos ws).length + (Expr.positions ws r).idxOf z := by
  have hnot : z ∉ Expr.posWord (extWords ws r) (tgtAddr ws r) := by
    intro hm
    have e := (posWord_ext_mem h (Or.inl rfl) hm).1
    have hlt := h _ (Expr.addr_of_mem_positions ws hz)
    have : z.1 = tgtAddr ws r := by rw [e]
    unfold tgtAddr at this
    omega
  rw [positions_extRecipe h, List.idxOf_append_of_notMem hnot, List.idxOf_append_of_mem hz,
    posWord_extWords h (Or.inl rfl)]
  simp

/-- A position outside the new target word has its index at least the length of the old target. -/
theorem le_idxOf_ext (h : AddrsIn ws r) {z : ℕ × ℕ} (hz : z ∉ Expr.posWord (extWords ws r) (tgtAddr ws r)) :
    (r.tgtPos ws).length ≤ (Expr.positions (extWords ws r) (extRecipe ws r)).idxOf z := by
  rw [positions_extRecipe h, List.idxOf_append_of_notMem hz, posWord_extWords h (Or.inl rfl)]
  simp

/-- **A letter of the recipe lies on the strand of its least letter** in the extended recipe. -/
theorem linked_leastLetter (h : AddrsIn ws r) {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x (leastLetter listOne tsrc ws r x) := by
  unfold leastLetter
  cases hp : portIndex listOne tsrc ws r x with
  | some k =>
      obtain ⟨y, b, hk, hxy⟩ := portIndex_some hp
      have hkL : k < (r.tgtPos ws).length := (List.getElem?_eq_some_iff.mp hk).1
      have l2 := linked_ext_cup (listOne := listOne) (tsrc := tsrc) h hkL
      rw [show ((r.tgtPos ws).getD k ((0, 0), false)).1 = y by
        rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]] at l2
      exact Relation.EqvGen.trans _ _ _ (linked_ext_of_linked h hxy) (Relation.EqvGen.symm _ _ l2)
  | none => exact linked_ext_of_linked h (strandRep_spec hx).2

/-- The number of the least letter. -/
theorem idxOf_leastLetter (h : AddrsIn ws r) {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    (Expr.positions (extWords ws r) (extRecipe ws r)).idxOf (leastLetter listOne tsrc ws r x) =
      leastIdx listOne tsrc ws r x := by
  unfold leastLetter leastIdx
  cases hp : portIndex listOne tsrc ws r x with
  | some k =>
      obtain ⟨y, b, hk, -⟩ := portIndex_some hp
      exact idxOf_ext_cup h (List.getElem?_eq_some_iff.mp hk).1
  | none => exact idxOf_ext_rec h (strandRep_spec hx).1

open Classical in
/-- **The least letter has the least number on the strand** in the extended recipe. -/
theorem leastIdx_le (h : AddrsIn ws r) {x z : ℕ × ℕ} (hx : x ∈ Expr.positions ws r)
    (hz : z ∈ Expr.positions (extWords ws r) (extRecipe ws r))
    (hxz : Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x z) :
    leastIdx listOne tsrc ws r x ≤ (Expr.positions (extWords ws r) (extRecipe ws r)).idxOf z := by
  have hxa : x.1 < ws.length := h _ (Expr.addr_of_mem_positions ws hx)
  have hl := linked_projLetter (listOne := listOne) (tsrc := tsrc) h hxz
  rw [projLetter_of_lt hxa] at hl
  -- the letters of the cup, the identity and the cap project to letters of the target
  have hext : ∀ a, (a = tgtAddr ws r ∨ a = tgtAddr ws r + 1 ∨ a = tgtAddr ws r + 2) →
      z ∈ Expr.posWord (extWords ws r) a → ∃ y b, (r.tgtPos ws)[z.2]? = some (y, b) ∧
        Expr.Linked ws listOne tsrc r x y := by
    intro a ha hza
    obtain ⟨hz1, hz2⟩ := posWord_ext_mem h ha hza
    obtain ⟨y, b, hk, hy⟩ := projLetter_ext (ws := ws) (r := r) ha hz2
    rw [hz1, hy] at hl
    exact ⟨y, b, hk, hl⟩
  have hz' := hz
  rw [positions_extRecipe h] at hz'
  unfold leastIdx
  cases hp : portIndex listOne tsrc ws r x with
  | some k =>
      obtain ⟨y0, b0, hk0, -⟩ := portIndex_some hp
      have hkL : k < (r.tgtPos ws).length := (List.getElem?_eq_some_iff.mp hk0).1
      by_cases hz0 : z ∈ Expr.posWord (extWords ws r) (tgtAddr ws r)
      · obtain ⟨hz1, hz2⟩ := posWord_ext_mem h (Or.inl rfl) hz0
        obtain ⟨y, b, hk', hxy⟩ := hext _ (Or.inl rfl) hz0
        rw [hz1, idxOf_ext_cup h hz2]
        -- the first port of the strand comes first
        unfold portIndex at hp
        obtain ⟨-, -, hmin⟩ := List.find?_range_eq_some.mp hp
        by_contra hlt
        push Not at hlt
        have := hmin z.2 hlt
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_exists, not_and] at this
        exact this y b hk' hxy
      · exact le_trans (le_of_lt hkL) (le_idxOf_ext h hz0)
  | none =>
      rcases List.mem_append.mp hz' with hz0 | hz'
      · obtain ⟨y, b, hk, hxy⟩ := hext _ (Or.inl rfl) hz0
        exact absurd hxy (portIndex_none hp hk)
      rcases List.mem_append.mp hz' with hz1 | hz'
      · rw [idxOf_ext_rec h hz1]
        have hza : z.1 < ws.length := h _ (Expr.addr_of_mem_positions ws hz1)
        have hlz := linked_projLetter (listOne := listOne) (tsrc := tsrc) h hxz
        rw [projLetter_of_lt hxa, projLetter_of_lt hza] at hlz
        -- the first letter of the strand comes first
        unfold strandRep
        cases hf : (r.addresses.flatMap (Expr.posWord ws)).find?
            (fun y => decide (Expr.Linked ws listOne tsrc r x y)) with
        | none =>
            have := List.find?_eq_none.mp hf x hx
            simp only [decide_eq_true_eq] at this
            exact absurd (Relation.EqvGen.refl x) this
        | some y =>
            simp only [Option.getD_some]
            exact Nat.add_le_add_left (idxOf_le_of_find? hf hz1 (decide_eq_true hlz)) _
      rcases List.mem_append.mp hz' with hz2 | hz3
      · obtain ⟨y, b, hk, hxy⟩ := hext _ (Or.inr (Or.inl rfl)) hz2
        exact absurd hxy (portIndex_none hp hk)
      · obtain ⟨y, b, hk, hxy⟩ := hext _ (Or.inr (Or.inr rfl)) hz3
        exact absurd hxy (portIndex_none hp hk)

/-- **The least state of the orbit of a letter of the recipe** in the extended recipe cut at the cuts: the first end of
its least letter, of the first kind. It starts the orbit, its number is the number of the least letter, and every
state of its orbit has a number at least as large. -/
theorem orbitMin_ext (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hc : CutsOK ws listOne tsrc Cut r)
    {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    StepOrbit (Expr.cutPartner (extWords ws r) listOne tsrc Cut (extRecipe ws r))
        ((leastLetter listOne tsrc ws r x, false), false) ((x, false), false) ∧
      Expr.stateCoord (extWords ws r) noRail (extRecipe ws r) ((leastLetter listOne tsrc ws r x, false), false) =
        leastIdx listOne tsrc ws r x ∧
      ∀ j, leastIdx listOne tsrc ws r x ≤ Expr.stateCoord (extWords ws r) noRail (extRecipe ws r)
        ((endStep (Expr.cutPartner (extWords ws r) listOne tsrc Cut (extRecipe ws r)))^[j]
          ((leastLetter listOne tsrc ws r x, false), false)) := by
  set P := Expr.cutPartner (extWords ws r) listOne tsrc Cut (extRecipe ws r) with hPdef
  have hR := circleTyped_extRecipe h hr
  have hP : PartnersInvolutive P := Expr.cutPartner_inv hR.nodup hR.once
  have hxR := mem_positions_ext h hx
  have hlx := linked_leastLetter (listOne := listOne) (tsrc := tsrc) h hx
  have hμ : StepOrbit P ((x, false), false) ((leastLetter listOne tsrc ws r x, false), false) :=
    stepOrbit_ext h hr hc hx hlx false false
  have hret := endStep_returns hP (Expr.offRailEnd_finite (extWords ws r) noRail (extRecipe ws r)) cutPartner_closed
    (s := ((x, false), false)) ⟨hxR, rfl⟩
  refine ⟨StepOrbit.symm hret hμ, ?_, fun j => ?_⟩
  · simp only [Expr.stateCoord, Expr.endCoord, retained_noRail, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact idxOf_leastLetter h hx
  · set t := (endStep P)^[j] ((leastLetter listOne tsrc ws r x, false), false) with htdef
    have hot : StepOrbit P ((x, false), false) t := StepOrbit.trans hμ ⟨j, rfl⟩
    have hlt := linked_of_stepOrbit_ext h hr hc hot
    have hle := leastIdx_le h hx (Expr.positions_of_linked _ _ _ hlt hxR) hlt
    have : (Expr.positions (extWords ws r) (extRecipe ws r)).idxOf t.1.1 ≤
        Expr.stateCoord (extWords ws r) noRail (extRecipe ws r) t := by
      simp only [Expr.stateCoord, Expr.endCoord, retained_noRail]
      split_ifs <;> omega
    omega

end Least

end OrbitKeys

end SymPlGH.Record.Direct
