module

public import SymPlGH.Even.Direct.CircleCutsCount
public import SymPlGH.Even.Direct.TerminalConn
public import SymPlGH.Even.Direct.Replay.ReplayRespellTyped
public import SymPlGH.Even.Direct.FuseConnElim
public import SymPlGH.Even.Direct.CircleCutsFirsts

/-!
# The circles of a composite

Lemma 14.34 (the strands are paths and circles; a constructor joins the words of
earlier strands by continuations) and Lemma 14.34 (a circle inside a recipe is cut once).

In a recipe whose word occurrences have distinct addresses, a circle of a composite either stays in one arm, where it
is a circle of that arm with the same first read cap letter, or crosses the middle word. The places of the middle word
it crosses form a class of the strands of the two arms through the middle (`Expr.MidRel`), joined to no place of the
outside of the composite (`Expr.MidOpen`): a place of the outside on the circle would be an end without partner.
Distinct circles cross distinct classes. So a composite has at most as many circle cuts as its arms together and the
closed classes of its middle word (`Expr.length_circleCutsOf_comp_le`, `Expr.cutCount_comp_le`), and a tensor product
at most as many as its arms (`Expr.length_circleCutsOf_tensor_le`, `Expr.cutCount_tensor_le`); a circle of an arm is a
circle of the composite (`Expr.cutCount_le_comp_right`). The closed classes are few when the places of the middle word
off a short list reach the outside (`Expr.closedMiddle_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **Two places of the middle word of a composite joined by a strand of one arm.** -/
def MidRel (f g : SymPlGH.Record.Direct.Expr) (k k' : ℕ) : Prop :=
  k < tgtLen ws f ∧ k' < tgtLen ws f ∧
    (Conn ws listOne tsrc f (true, k) (true, k') ∨ Conn ws listOne tsrc g (false, k) (false, k'))

/-- **A place of the middle word joined by a strand of an arm to the outside of the composite.** -/
def MidOpen (f g : SymPlGH.Record.Direct.Expr) (k : ℕ) : Prop :=
  (∃ i, Conn ws listOne tsrc f (true, k) (false, i)) ∨ ∃ j, Conn ws listOne tsrc g (false, k) (true, j)

open Classical in
/-- **The closed classes of the middle word of a composite**: the places of the middle word first in their class of the
strands of the arms, no place of the class joined to the outside. -/
def closedMiddle (f g : SymPlGH.Record.Direct.Expr) : ℕ :=
  ((List.range (tgtLen ws f)).filter fun k =>
    decide ((∀ k', Relation.EqvGen (MidRel ws listOne tsrc f g) k k' → ¬ MidOpen ws listOne tsrc f g k') ∧
      ∀ k', Relation.EqvGen (MidRel ws listOne tsrc f g) k k' → k ≤ k')).length

/-- **The read cap letters of a recipe with distinct addresses are distinct.** -/
theorem nodup_capLetters {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) :
    (capLetters ws rail r).Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun w _ => ?_, ?_⟩)
  · exact (List.nodup_range).map (fun a b h => by simpa using h)
  · refine ((hnd.sublist (capAddrs_sublist r)).pairwise_of_forall_ne ?_)
    intro a _ b _ hab x hxa hxb
    exact hab (((mem_posWord ws).mp hxa).1.symm.trans ((mem_posWord ws).mp hxb).1)

/-- A recipe with distinct addresses has distinct circle cuts. -/
theorem nodup_circleCutsOf {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) :
    (circleCutsOf ws listOne tsrc rail r).Nodup :=
  (nodup_capLetters ws rail hnd).filter _

/-- The cap letters of a composite are those of its two factors. -/
theorem capLetters_comp (f g : SymPlGH.Record.Direct.Expr) :
    capLetters ws rail (.comp f g) = capLetters ws rail f ++ capLetters ws rail g := by
  simp [capLetters, capAddrs, List.flatMap_append, List.filter_append]

/-- The cap letters of a tensor are those of its two factors. -/
theorem capLetters_tensor (f g : SymPlGH.Record.Direct.Expr) :
    capLetters ws rail (.tensor f g) = capLetters ws rail f ++ capLetters ws rail g := by
  simp [capLetters, capAddrs, List.flatMap_append, List.filter_append]

/-- Every cap letter is a position of the recipe. -/
theorem capLetters_sub_positions {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (hx : x ∈ capLetters ws rail r) :
    x ∈ positions ws r := by
  obtain ⟨h₁, h₂, -⟩ := (mem_capLetters ws rail).mp hx
  exact List.mem_flatMap.mpr ⟨x.1, capAddrs_sub r x.1 h₁, (mem_posWord ws).mpr ⟨rfl, h₂⟩⟩

/-- Two positions linked in the left factor are linked in the composite. -/
theorem linked_comp_left {f g : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ} (h : Linked ws listOne tsrc f x y) :
    Linked ws listOne tsrc (.comp f g) x y :=
  eqvGen_image id (fun _ _ ⟨φ, hab⟩ => Relation.EqvGen.rel _ _ ⟨φ, Or.inl hab⟩) h

/-- Two positions linked in the right factor are linked in the composite. -/
theorem linked_comp_right {f g : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ} (h : Linked ws listOne tsrc g x y) :
    Linked ws listOne tsrc (.comp f g) x y :=
  eqvGen_image id (fun _ _ ⟨φ, hab⟩ => Relation.EqvGen.rel _ _ ⟨φ, Or.inr (Or.inl hab)⟩) h

/-- Two positions linked in the left factor are linked in the tensor. -/
theorem linked_tensor_left {f g : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ} (h : Linked ws listOne tsrc f x y) :
    Linked ws listOne tsrc (.tensor f g) x y :=
  eqvGen_image id (fun _ _ ⟨φ, hab⟩ => Relation.EqvGen.rel _ _ ⟨φ, Or.inl hab⟩) h

/-- Two positions linked in the right factor are linked in the tensor. -/
theorem linked_tensor_right {f g : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ} (h : Linked ws listOne tsrc g x y) :
    Linked ws listOne tsrc (.tensor f g) x y :=
  eqvGen_image id (fun _ _ ⟨φ, hab⟩ => Relation.EqvGen.rel _ _ ⟨φ, Or.inr hab⟩) h

/-- The letters of the middle word read at one place by the two arms of a composite are joined. -/
theorem linked_middle {f g : SymPlGH.Record.Direct.Expr} {k : ℕ} {y z : ℕ × ℕ} {a b : Bool}
    (hy : (tgtPos ws f)[k]? = some (y, a)) (hz : (srcPos ws g)[k]? = some (z, b)) :
    Linked ws listOne tsrc (.comp f g) y z :=
  Relation.EqvGen.rel _ _ ⟨a != b, Or.inr (Or.inr ⟨k, a, b, hy, hz, rfl⟩)⟩

/-- An index of a member of the first part of a concatenation is its index there. -/
theorem idxOf_append_left' {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} {a : α} (h : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  simp only [List.idxOf_append, h, ↓reduceIte]

/-- An index of a member of the second part only of a concatenation is moved by the first part. -/
theorem idxOf_append_right' {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} {a : α} (h : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  simp only [List.idxOf_append, h, ↓reduceIte]
  omega

/-- **A circle cut of a composite whose circle stays off the middle word is a circle cut of an arm.** -/
theorem mem_circleCutsOf_arm {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    {x : ℕ × ℕ} (hx : x ∈ circleCutsOf ws listOne tsrc rail (.comp f g))
    (hcross : ¬ ∃ (k : ℕ) (y : ℕ × ℕ) (a : Bool), (tgtPos ws f)[k]? = some (y, a) ∧
      Linked ws listOne tsrc (.comp f g) x y) :
    x ∈ circleCutsOf ws listOne tsrc rail f ∨ x ∈ circleCutsOf ws listOne tsrc rail g := by
  obtain ⟨hcap, hinner, hfirst⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hx
  rw [capLetters_comp] at hcap hfirst
  have disj : ∀ {z : ℕ × ℕ}, z ∈ positions ws f → z ∉ positions ws g := fun hf hg =>
    disjoint_positions_append ws hnd hf hg
  by_cases hxf : x ∈ capLetters ws rail f
  · left
    have hxp := capLetters_sub_positions ws rail hxf
    refine (mem_circleCutsOf ws listOne tsrc rail).mpr ⟨hxf, fun y hxy b => ?_, fun y hy hxy => ?_⟩
    · have hyp : y ∈ positions ws f := by
        rcases linked_mem ws listOne tsrc hxy with rfl | ⟨-, h⟩
        · exact hxp
        · exact h
      have hr := hinner y (linked_comp_left ws listOne tsrc hxy) b
      rw [joinPartner_comp] at hr
      intro hnone
      rw [hnone, Option.orElse_none, joinPartner_eq_none_of_not_mem ws listOne tsrc (disj hyp),
        Option.orElse_none] at hr
      split_ifs at hr with h₁ h₂
      · obtain ⟨xb, hxb, e⟩ := List.mem_map.mp h₁
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hxb
        refine hcross ⟨k, y, xb.2, ?_, linked_comp_left ws listOne tsrc hxy⟩
        rw [hk]
        obtain ⟨xb₁, xb₂⟩ := xb
        simp only [Prod.mk.injEq] at e
        rw [e.1]
      · exact disj hyp (mem_positions_of_srcEnds ws h₂)
      · exact hr rfl
    · have h := hfirst y (List.mem_append_left _ hy) (linked_comp_left ws listOne tsrc hxy)
      rwa [idxOf_append_left' hxf, idxOf_append_left' hy] at h
  · right
    have hxg : x ∈ capLetters ws rail g := (List.mem_append.mp hcap).resolve_left hxf
    have hxp := capLetters_sub_positions ws rail hxg
    refine (mem_circleCutsOf ws listOne tsrc rail).mpr ⟨hxg, fun y hxy b => ?_, fun y hy hxy => ?_⟩
    · have hyp : y ∈ positions ws g := by
        rcases linked_mem ws listOne tsrc hxy with rfl | ⟨-, h⟩
        · exact hxp
        · exact h
      have hr := hinner y (linked_comp_right ws listOne tsrc hxy) b
      rw [joinPartner_comp, joinPartner_eq_none_of_not_mem ws listOne tsrc (fun hf => disj hf hyp),
        Option.orElse_none] at hr
      intro hnone
      rw [hnone, Option.orElse_none] at hr
      split_ifs at hr with h₁ h₂
      · exact disj (mem_positions_of_tgtEnds ws h₁) hyp
      · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h₂
        cases hfk : (tgtEnds ws f)[(srcEnds ws g).idxOf (y, b)]? with
        | none => rw [hfk] at hr; exact hr rfl
        | some e =>
            have hfk' := tgtPos_of_tgtEnds ws hfk
            have hgk : (srcPos ws g)[(srcEnds ws g).idxOf (y, b)]? = some (y, b) := List.getElem?_idxOf h₂
            exact hcross ⟨_, e.1, !e.2, hfk', Relation.EqvGen.trans _ _ _ (linked_comp_right ws listOne tsrc hxy)
              (Relation.EqvGen.symm _ _ (linked_middle ws listOne tsrc hfk' hgk))⟩
      · exact hr rfl
    · have hyf : y ∉ capLetters ws rail f := fun h => disj (capLetters_sub_positions ws rail h)
        (capLetters_sub_positions ws rail hy)
      have h := hfirst y (List.mem_append_right _ hy) (linked_comp_right ws listOne tsrc hxy)
      rw [idxOf_append_right' hxf, idxOf_append_right' hyf] at h
      omega

/-- **The places of the middle word on a circle of a composite form a class of the strands of the arms.** -/
theorem midRel_linked {f g : SymPlGH.Record.Direct.Expr} (hTf : f.Typed ws) (hTg : g.Typed ws)
    (hlen : tgtLen ws f = srcLen ws g) {x : ℕ × ℕ} :
    ∀ {k k' : ℕ}, Relation.EqvGen (MidRel ws listOne tsrc f g) k k' →
      ((∃ y a, (tgtPos ws f)[k]? = some (y, a) ∧ Linked ws listOne tsrc (.comp f g) x y) ↔
        ∃ y a, (tgtPos ws f)[k']? = some (y, a) ∧ Linked ws listOne tsrc (.comp f g) x y) := by
  -- one step of the class keeps the letter on the circle
  have step : ∀ {k k'}, MidRel ws listOne tsrc f g k k' →
      (∃ y a, (tgtPos ws f)[k]? = some (y, a) ∧ Linked ws listOne tsrc (.comp f g) x y) →
        ∃ y a, (tgtPos ws f)[k']? = some (y, a) ∧ Linked ws listOne tsrc (.comp f g) x y := by
    intro k k' ⟨hk, hk', hc⟩ ⟨y, a, hy, hxy⟩
    have hkt : k' < (tgtPos ws f).length := by rw [length_tgtPos]; exact hk'
    obtain ⟨⟨y', a'⟩, hy'⟩ : ∃ p, (tgtPos ws f)[k']? = some p := ⟨_, List.getElem?_eq_getElem hkt⟩
    refine ⟨y', a', hy', ?_⟩
    rcases hc with hc | hc
    · rcases linked_of_conn ws listOne tsrc f hTf hc with e | ⟨u, v, hu, hv, huv⟩
      · obtain rfl : k = k' := congrArg Prod.snd e
        rw [hy] at hy'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hy')
        exact hxy
      · simp only [placeLetter, ↓reduceIte, hy, hy', Option.map_some, Option.some.injEq] at hu hv
        subst hu hv
        exact Relation.EqvGen.trans _ _ _ hxy (linked_comp_left ws listOne tsrc huv)
    · have hks : k < (srcPos ws g).length := by rw [length_srcPos, ← hlen]; exact hk
      have hks' : k' < (srcPos ws g).length := by rw [length_srcPos, ← hlen]; exact hk'
      obtain ⟨⟨z, b⟩, hz⟩ : ∃ p, (srcPos ws g)[k]? = some p := ⟨_, List.getElem?_eq_getElem hks⟩
      obtain ⟨⟨z', b'⟩, hz'⟩ : ∃ p, (srcPos ws g)[k']? = some p := ⟨_, List.getElem?_eq_getElem hks'⟩
      have hzz : Linked ws listOne tsrc (.comp f g) z z' := by
        rcases linked_of_conn ws listOne tsrc g hTg hc with e | ⟨u, v, hu, hv, huv⟩
        · obtain rfl : k = k' := congrArg Prod.snd e
          rw [hz] at hz'
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hz')
          exact Relation.EqvGen.refl _
        · simp only [placeLetter, Bool.false_eq_true, ↓reduceIte, hz, hz', Option.map_some,
            Option.some.injEq] at hu hv
          subst hu hv
          exact linked_comp_right ws listOne tsrc huv
      exact Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.trans _ _ _ (linked_middle ws listOne tsrc hy hz)
        (Relation.EqvGen.trans _ _ _ hzz (Relation.EqvGen.symm _ _ (linked_middle ws listOne tsrc hy' hz'))))
  have symm : ∀ {k k'}, MidRel ws listOne tsrc f g k k' → MidRel ws listOne tsrc f g k' k := by
    intro k k' ⟨hk, hk', hc⟩
    refine ⟨hk', hk, hc.imp (fun h => conn_symm ws listOne tsrc f h) (fun h => conn_symm ws listOne tsrc g h)⟩
  intro k k' h
  induction h with
  | rel a b hab => exact ⟨step hab, step (symm hab)⟩
  | refl => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A composite with distinct addresses has at most as many circle cuts as its arms together and the closed classes
of its middle word** (Section 14). -/
theorem length_circleCutsOf_comp_le {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    (hTf : f.Typed ws) (hTg : g.Typed ws) (hlen : tgtLen ws f = srcLen ws g) :
    (circleCutsOf ws listOne tsrc rail (.comp f g)).length ≤ (circleCutsOf ws listOne tsrc rail f).length +
      (circleCutsOf ws listOne tsrc rail g).length + closedMiddle ws listOne tsrc f g := by
  classical
  set C := circleCutsOf ws listOne tsrc rail (.comp f g) with hC
  have hndC : C.Nodup := nodup_circleCutsOf ws listOne tsrc rail (r := .comp f g) hnd
  let P : ℕ × ℕ → ℕ → Prop := fun x k => ∃ y a, (tgtPos ws f)[k]? = some (y, a) ∧
    Linked ws listOne tsrc (.comp f g) x y
  let cross : ℕ × ℕ → Bool := fun x => decide (∃ k, P x k)
  have split₁ := List.length_eq_length_filter_add (l := C) cross
  -- the circles off the middle word
  have off : (C.filter fun x => !cross x).length ≤ (circleCutsOf ws listOne tsrc rail f).length +
      (circleCutsOf ws listOne tsrc rail g).length := by
    set D := C.filter fun x => !cross x
    have split₂ := List.length_eq_length_filter_add (l := D) fun x => decide (x ∈ capLetters ws rail f)
    have hD : ∀ x ∈ D, x ∈ C ∧ ¬ ∃ k, P x k := fun x hx => by
      obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hx
      exact ⟨h₁, by simpa [cross] using h₂⟩
    have l₁ : (D.filter fun x => decide (x ∈ capLetters ws rail f)).length ≤
        (circleCutsOf ws listOne tsrc rail f).length := by
      refine List.Subperm.length_le (List.Nodup.subperm ((hndC.filter _).filter _) fun x hx => ?_)
      obtain ⟨hxD, hxf⟩ := List.mem_filter.mp hx
      obtain ⟨hxC, hxc⟩ := hD x hxD
      rcases mem_circleCutsOf_arm ws listOne tsrc rail hnd hxC (fun ⟨k, y, a, h⟩ => hxc ⟨k, y, a, h⟩) with h | h
      · exact h
      · exact absurd (capLetters_sub_positions ws rail (of_decide_eq_true hxf))
          (fun hp => disjoint_positions_append ws hnd hp (capLetters_sub_positions ws rail
            ((mem_circleCutsOf ws listOne tsrc rail).mp h).1))
    have l₂ : (D.filter fun x => !decide (x ∈ capLetters ws rail f)).length ≤
        (circleCutsOf ws listOne tsrc rail g).length := by
      refine List.Subperm.length_le (List.Nodup.subperm ((hndC.filter _).filter _) fun x hx => ?_)
      obtain ⟨hxD, hxf⟩ := List.mem_filter.mp hx
      obtain ⟨hxC, hxc⟩ := hD x hxD
      rcases mem_circleCutsOf_arm ws listOne tsrc rail hnd hxC (fun ⟨k, y, a, h⟩ => hxc ⟨k, y, a, h⟩) with h | h
      · exact absurd ((mem_circleCutsOf ws listOne tsrc rail).mp h).1 (by simpa using hxf)
      · exact h
    omega
  -- the circles crossing the middle word
  have across : (C.filter cross).length ≤ closedMiddle ws listOne tsrc f g := by
    have hex : ∀ x ∈ C.filter cross, ∃ k, P x k := fun x hx => by simpa [cross] using (List.mem_filter.mp hx).2
    let kmin : ℕ × ℕ → ℕ := fun x => if h : ∃ k, P x k then Nat.find h else 0
    have kspec : ∀ x ∈ C.filter cross, P x (kmin x) ∧ ∀ k, P x k → kmin x ≤ k := by
      intro x hx
      have h := hex x hx
      simp only [kmin, h, ↓reduceDIte]
      exact ⟨Nat.find_spec h, fun k hk => Nat.find_min' h hk⟩
    rw [← List.length_map (f := kmin)]
    refine List.Subperm.length_le (List.Nodup.subperm ?_ fun k hk => ?_)
    · refine List.Nodup.map_on (fun x hx x' hx' e => ?_) (hndC.filter _)
      obtain ⟨⟨y, a, hy, hxy⟩, -⟩ := kspec x hx
      obtain ⟨⟨y', a', hy', hxy'⟩, -⟩ := kspec x' hx'
      rw [e, hy'] at hy
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hy)
      exact eq_of_circleCuts_linked ws listOne tsrc rail (List.mem_filter.mp hx).1 (List.mem_filter.mp hx').1
        (Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.symm _ _ hxy'))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hP, hmin⟩ := kspec x hx
      obtain ⟨-, hinner, -⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp (List.mem_filter.mp hx).1
      obtain ⟨y, a, hy, -⟩ := id hP
      have hlt : kmin x < tgtLen ws f := by
        rw [← length_tgtPos]; exact (List.getElem?_eq_some_iff.mp hy).1
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, decide_eq_true ⟨fun k' hk' hopen => ?_, fun k' hk' => ?_⟩⟩
      · obtain ⟨y', a', hy', hxy'⟩ := (midRel_linked ws listOne tsrc hTf hTg hlen hk').mp hP
        rcases hopen with ⟨i, hc⟩ | ⟨j, hc⟩
        · rcases linked_of_conn ws listOne tsrc f hTf hc with e | ⟨u, v, hu, hv, huv⟩
          · exact absurd (congrArg Prod.fst e) (by simp)
          · simp only [placeLetter, ↓reduceIte, hy', Option.map_some, Option.some.injEq] at hu
            subst hu
            simp only [placeLetter, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hv
            obtain ⟨⟨v₁, b⟩, hvb, rfl⟩ := hv
            have hend : ((v₁, b) : (ℕ × ℕ) × Bool) ∈ srcEnds ws (.comp f g) := List.mem_of_getElem? hvb
            exact hinner v₁ (Relation.EqvGen.trans _ _ _ hxy' (linked_comp_left ws listOne tsrc huv)) b
              (joinPartner_boundary ws listOne tsrc (.comp f g) hnd _ (Or.inl hend))
        · have hks : k' < (srcPos ws g).length := by
            rw [length_srcPos, ← hlen, ← length_tgtPos]; exact (List.getElem?_eq_some_iff.mp hy').1
          obtain ⟨⟨z, b⟩, hz⟩ : ∃ p, (srcPos ws g)[k']? = some p := ⟨_, List.getElem?_eq_getElem hks⟩
          rcases linked_of_conn ws listOne tsrc g hTg hc with e | ⟨u, v, hu, hv, huv⟩
          · exact absurd (congrArg Prod.fst e) (by simp)
          · simp only [placeLetter, Bool.false_eq_true, ↓reduceIte, hz, Option.map_some, Option.some.injEq] at hu
            subst hu
            simp only [placeLetter, ↓reduceIte, Option.map_eq_some_iff] at hv
            obtain ⟨⟨v₁, c⟩, hvc, rfl⟩ := hv
            have hend : ((v₁, !c) : (ℕ × ℕ) × Bool) ∈ tgtEnds ws (.comp f g) :=
              List.mem_of_getElem? (tgtEnds_of_tgtPos ws (r := .comp f g) hvc)
            exact hinner v₁ (Relation.EqvGen.trans _ _ _ hxy' (Relation.EqvGen.trans _ _ _
              (linked_middle ws listOne tsrc hy' hz) (linked_comp_right ws listOne tsrc huv))) (!c)
              (joinPartner_boundary ws listOne tsrc (.comp f g) hnd _ (Or.inr hend))
      · exact hmin k' ((midRel_linked ws listOne tsrc hTf hTg hlen hk').mp hP)
  omega

/-- **A tensor product with distinct addresses has at most as many circle cuts as its arms together.** -/
theorem length_circleCutsOf_tensor_le {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup) :
    (circleCutsOf ws listOne tsrc rail (.tensor f g)).length ≤ (circleCutsOf ws listOne tsrc rail f).length +
      (circleCutsOf ws listOne tsrc rail g).length := by
  classical
  set C := circleCutsOf ws listOne tsrc rail (.tensor f g) with hC
  have hndC : C.Nodup := nodup_circleCutsOf ws listOne tsrc rail (r := .tensor f g) hnd
  have disj : ∀ {z : ℕ × ℕ}, z ∈ positions ws f → z ∉ positions ws g := fun hf hg =>
    disjoint_positions_append ws hnd hf hg
  have split := List.length_eq_length_filter_add (l := C) fun x => decide (x ∈ capLetters ws rail f)
  have l₁ : (C.filter fun x => decide (x ∈ capLetters ws rail f)).length ≤
      (circleCutsOf ws listOne tsrc rail f).length := by
    refine List.Subperm.length_le (List.Nodup.subperm (hndC.filter _) fun x hx => ?_)
    obtain ⟨hxC, hxf⟩ := List.mem_filter.mp hx
    have hxf' : x ∈ capLetters ws rail f := of_decide_eq_true hxf
    obtain ⟨-, hinner, hfirst⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hxC
    rw [capLetters_tensor] at hfirst
    have hxp := capLetters_sub_positions ws rail hxf'
    refine (mem_circleCutsOf ws listOne tsrc rail).mpr ⟨hxf', fun y hxy b hnone => ?_, fun y hy hxy => ?_⟩
    · have hyp : y ∈ positions ws f := by
        rcases linked_mem ws listOne tsrc hxy with rfl | ⟨-, h⟩
        · exact hxp
        · exact h
      have hr := hinner y (linked_tensor_left ws listOne tsrc hxy) b
      rw [joinPartner_tensor, hnone, Option.orElse_none,
        joinPartner_eq_none_of_not_mem ws listOne tsrc (disj hyp)] at hr
      exact hr rfl
    · have h := hfirst y (List.mem_append_left _ hy) (linked_tensor_left ws listOne tsrc hxy)
      rwa [idxOf_append_left' hxf', idxOf_append_left' hy] at h
  have l₂ : (C.filter fun x => !decide (x ∈ capLetters ws rail f)).length ≤
      (circleCutsOf ws listOne tsrc rail g).length := by
    refine List.Subperm.length_le (List.Nodup.subperm (hndC.filter _) fun x hx => ?_)
    obtain ⟨hxC, hxf⟩ := List.mem_filter.mp hx
    have hxf' : x ∉ capLetters ws rail f := by simpa using hxf
    obtain ⟨hcap, hinner, hfirst⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hxC
    rw [capLetters_tensor] at hcap hfirst
    have hxg : x ∈ capLetters ws rail g := (List.mem_append.mp hcap).resolve_left hxf'
    have hxp := capLetters_sub_positions ws rail hxg
    refine (mem_circleCutsOf ws listOne tsrc rail).mpr ⟨hxg, fun y hxy b hnone => ?_, fun y hy hxy => ?_⟩
    · have hyp : y ∈ positions ws g := by
        rcases linked_mem ws listOne tsrc hxy with rfl | ⟨-, h⟩
        · exact hxp
        · exact h
      have hr := hinner y (linked_tensor_right ws listOne tsrc hxy) b
      rw [joinPartner_tensor, joinPartner_eq_none_of_not_mem ws listOne tsrc (fun hf => disj hf hyp),
        Option.orElse_none, hnone] at hr
      exact hr rfl
    · have hyf : y ∉ capLetters ws rail f := fun h => disj (capLetters_sub_positions ws rail h)
        (capLetters_sub_positions ws rail hy)
      have h := hfirst y (List.mem_append_right _ hy) (linked_tensor_right ws listOne tsrc hxy)
      rw [idxOf_append_right' hxf', idxOf_append_right' hyf] at h
      omega
  omega

/-- **A circle of the second arm of a composite is a circle of the composite**, with the same first read cap
letter. -/
theorem circleCutsOf_comp_right_sub {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    {x : ℕ × ℕ} (hx : x ∈ circleCutsOf ws listOne tsrc rail g) : x ∈ circleCutsOf ws listOne tsrc rail (.comp f g) := by
  obtain ⟨hcap, hinner, hfirst⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hx
  have disj : ∀ {z : ℕ × ℕ}, z ∈ positions ws f → z ∉ positions ws g := fun hf hg =>
    disjoint_positions_append ws hnd hf hg
  have hxp := capLetters_sub_positions ws rail hcap
  have inG : ∀ {a}, Linked ws listOne tsrc g x a → a ∈ positions ws g := fun h => by
    rcases linked_mem ws listOne tsrc h with rfl | ⟨-, h'⟩
    · exact hxp
    · exact h'
  -- a letter of an inner class of the second arm is no letter of its source
  have noSrc : ∀ {y : ℕ × ℕ}, Linked ws listOne tsrc g x y → ∀ (k : ℕ) (z : ℕ × ℕ) (b : Bool),
      (srcPos ws g)[k]? = some (z, b) → z ≠ y := by
    intro y hxy k z b hz e
    subst e
    have hend : ((z, b) : (ℕ × ℕ) × Bool) ∈ srcEnds ws g := List.mem_of_getElem? hz
    exact hinner z hxy b (joinPartner_boundary ws listOne tsrc g ((List.nodup_append.mp hnd).2.1) _ (Or.inl hend))
  -- the class of the letter in the composite is its class in the arm
  have closed : ∀ a b, Linked ws listOne tsrc (.comp f g) a b →
      (Linked ws listOne tsrc g x a ↔ Linked ws listOne tsrc g x b) := by
    intro a b h
    induction h with
    | rel a b hab =>
        obtain ⟨φ, hJ⟩ := hab
        rcases hJ with hJ | hJ | ⟨k, c, d, hk, hk', -⟩
        · have ha : a ∈ positions ws f := (joins_mem ws listOne tsrc f hJ).1
          have hb : b ∈ positions ws f := (joins_mem ws listOne tsrc f hJ).2
          exact ⟨fun h => absurd (inG h) (disj ha), fun h => absurd (inG h) (disj hb)⟩
        · exact ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩),
            fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩))⟩
        · have ha : a ∈ positions ws f := mem_positions_of_tgtPos ws (xb := (a, c)) (List.mem_of_getElem? hk)
          exact ⟨fun h => absurd (inG h) (disj ha), fun h => absurd rfl (noSrc h k b d hk')⟩
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have back : ∀ {y : ℕ × ℕ}, Linked ws listOne tsrc (.comp f g) x y → Linked ws listOne tsrc g x y := fun hxy =>
    (closed _ _ hxy).mp (Relation.EqvGen.refl _)
  have hxf : x ∉ capLetters ws rail f := fun h => disj (capLetters_sub_positions ws rail h) hxp
  refine (mem_circleCutsOf ws listOne tsrc rail).mpr ⟨by rw [capLetters_comp]; exact List.mem_append_right _ hcap,
    fun y hxy b => ?_, fun z hz hxz => ?_⟩
  · have hyg := back hxy
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hinner y hyg b)
    rw [joinPartner_comp, joinPartner_eq_none_of_not_mem ws listOne tsrc (fun hf => disj hf (inG hyg)),
      Option.orElse_none, he, Option.orElse_some]
    exact Option.some_ne_none _
  · have hzg := back hxz
    have hzf : z ∉ capLetters ws rail f := fun h => disj (capLetters_sub_positions ws rail h) (inG hzg)
    rw [capLetters_comp] at hz ⊢
    have hzg' : z ∈ capLetters ws rail g := (List.mem_append.mp hz).resolve_left hzf
    rw [idxOf_append_right' hxf, idxOf_append_right' hzf]
    have := hfirst z hzg' hzg
    omega

/-- A composite with distinct addresses has at least as many circle cuts as its right factor. -/
theorem length_circleCutsOf_le_comp_right {f g : SymPlGH.Record.Direct.Expr}
    (hnd : (f.addresses ++ g.addresses).Nodup) :
    (circleCutsOf ws listOne tsrc rail g).length ≤ (circleCutsOf ws listOne tsrc rail (.comp f g)).length :=
  List.Subperm.length_le (List.Nodup.subperm (nodup_circleCutsOf ws listOne tsrc rail (List.nodup_append.mp hnd).2.1)
    fun _ hx => circleCutsOf_comp_right_sub ws listOne tsrc rail hnd hx)

/-- **Few closed classes**: when every place of the middle word off a list is joined through the arms to a place
joined to the outside, the closed classes are at most as many as the members of the list. -/
theorem closedMiddle_le {f g : SymPlGH.Record.Direct.Expr} (S : List ℕ)
    (hopen : ∀ k < tgtLen ws f, k ∉ S → ∃ k', Relation.EqvGen (MidRel ws listOne tsrc f g) k k' ∧
      MidOpen ws listOne tsrc f g k') :
    closedMiddle ws listOne tsrc f g ≤ S.length := by
  classical
  unfold closedMiddle
  refine List.Subperm.length_le (List.Nodup.subperm (List.nodup_range.filter _) fun k hk => ?_)
  obtain ⟨hk₁, hk₂⟩ := List.mem_filter.mp hk
  obtain ⟨hcl, -⟩ := of_decide_eq_true hk₂
  by_contra hkS
  obtain ⟨k', hkk', hop⟩ := hopen k (List.mem_range.mp hk₁) hkS
  exact hcl k' hkk' hop

end Expr

namespace Expr

variable {ws ws' : WordProgram} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The closed classes of the middle word of a composite read only the strands of its arms and its lengths.** -/
theorem closedMiddle_respell {f g f' g' : SymPlGH.Record.Direct.Expr} (hf : RespellRel ws ws' f f')
    (hg : RespellRel ws ws' g g') : closedMiddle ws' listOne tsrc f' g' = closedMiddle ws listOne tsrc f g := by
  classical
  have hl : tgtLen ws' f' = tgtLen ws f := (RespellRel.lens hf).2
  have hrel : ∀ k k', MidRel ws' listOne tsrc f' g' k k' ↔ MidRel ws listOne tsrc f g k k' := by
    intro k k'
    simp only [MidRel, hl, RespellRel.conn listOne tsrc hf, RespellRel.conn listOne tsrc hg]
  have hopen : ∀ k, MidOpen ws' listOne tsrc f' g' k ↔ MidOpen ws listOne tsrc f g k := by
    intro k
    simp only [MidOpen, RespellRel.conn listOne tsrc hf, RespellRel.conn listOne tsrc hg]
  have heq : ∀ k k', Relation.EqvGen (MidRel ws' listOne tsrc f' g') k k' ↔
      Relation.EqvGen (MidRel ws listOne tsrc f g) k k' := fun k k' =>
    ⟨fun h => eqvGen_image id (fun a b hab => Relation.EqvGen.rel _ _ ((hrel a b).mp hab)) h,
      fun h => eqvGen_image id (fun a b hab => Relation.EqvGen.rel _ _ ((hrel a b).mpr hab)) h⟩
  unfold closedMiddle
  rw [hl]
  congr 1
  refine List.filter_congr fun k _ => ?_
  simp only [heq, hopen]

end Expr

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **The occurrences of a respelled recipe read distinct addresses.** -/
theorem nodup_addresses_respellFrom {N : ℕ} {r : SymPlGH.Record.Direct.Expr} (hw : r.Within N) (k : ℕ) :
    (respellFrom N k r).2.addresses.Nodup := by
  rw [addresses_respellFrom]
  refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_).imp ne_of_lt
  simp only [List.length_mapIdx] at hi hj
  simp only [List.getElem_mapIdx]
  have ha : r.addresses[i] < N := addresses_lt r hw _ (List.getElem_mem hi)
  have h₁ : (k + i + 1) * N + r.addresses[i] < (k + i + 2) * N := by nlinarith
  have h₂ : (k + i + 2) * N ≤ (k + j + 1) * N := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The circle cuts of a composite are at most those of its arms and the closed classes of its middle word**
(Section 14). -/
theorem cutCount_comp_le {f g : SymPlGH.Record.Direct.Expr} (hw : (Expr.comp f g).Within ws.length)
    (hT : (Expr.comp f g).Typed ws) :
    cutCount ws listOne tsrc rail (.comp f g) ≤ cutCount ws listOne tsrc rail f + cutCount ws listOne tsrc rail g +
      closedMiddle ws listOne tsrc f g := by
  have hM : f.addresses.length + g.addresses.length = (Expr.comp f g).addresses.length := by
    simp [addresses]
  have rf := respellRel_respellFrom ws (Expr.comp f g).addresses.length f 0 hw.1 (by omega)
  have rg := respellRel_respellFrom ws (Expr.comp f g).addresses.length g (0 + f.addresses.length) hw.2 (by omega)
  have hnd := nodup_addresses_respellFrom (r := .comp f g) hw 0
  have hlen : tgtLen ws f = srcLen ws g := by
    rw [tgtLen_eq_length, srcLen_eq_length, hT.2.2]
  unfold cutCount
  have e : (respellFrom ws.length 0 (Expr.comp f g)).2 =
      .comp (respellFrom ws.length 0 f).2 (respellFrom ws.length (0 + f.addresses.length) g).2 := by
    simp only [respellFrom, respellFrom_fst]
  rw [e] at hnd ⊢
  have h := length_circleCutsOf_comp_le (respellWords ws (Expr.comp f g).addresses.length) listOne tsrc rail
    hnd (RespellRel.typed rf hT.1) (RespellRel.typed rg hT.2.1)
    (by rw [(RespellRel.lens rf).2, (RespellRel.lens rg).1, hlen])
  rw [length_circleCutsOf_respellFrom ws listOne tsrc rail hw.1 (by omega),
    length_circleCutsOf_respellFrom ws listOne tsrc rail hw.2 (by omega), closedMiddle_respell listOne tsrc rf rg] at h
  exact h

/-- **The circle cuts of a tensor product are at most those of its arms.** -/
theorem cutCount_tensor_le {f g : SymPlGH.Record.Direct.Expr} (hw : (Expr.tensor f g).Within ws.length) :
    cutCount ws listOne tsrc rail (.tensor f g) ≤
      cutCount ws listOne tsrc rail f + cutCount ws listOne tsrc rail g := by
  have hM : f.addresses.length + g.addresses.length = (Expr.tensor f g).addresses.length := by
    simp [addresses]
  have hnd := nodup_addresses_respellFrom (r := .tensor f g) hw 0
  unfold cutCount
  have e : (respellFrom ws.length 0 (Expr.tensor f g)).2 =
      .tensor (respellFrom ws.length 0 f).2 (respellFrom ws.length (0 + f.addresses.length) g).2 := by
    simp only [respellFrom, respellFrom_fst]
  rw [e] at hnd ⊢
  have h := length_circleCutsOf_tensor_le (respellWords ws (Expr.tensor f g).addresses.length) listOne tsrc rail hnd
  rw [length_circleCutsOf_respellFrom ws listOne tsrc rail hw.1 (by omega),
    length_circleCutsOf_respellFrom ws listOne tsrc rail hw.2 (by omega)] at h
  exact h

/-- **The circle cuts of the second arm of a composite are circle cuts of the composite.** -/
theorem cutCount_le_comp_right {f g : SymPlGH.Record.Direct.Expr} (hw : (Expr.comp f g).Within ws.length) :
    cutCount ws listOne tsrc rail g ≤ cutCount ws listOne tsrc rail (.comp f g) := by
  have hM : f.addresses.length + g.addresses.length = (Expr.comp f g).addresses.length := by
    simp [addresses]
  have hnd := nodup_addresses_respellFrom (r := .comp f g) hw 0
  unfold cutCount
  have e : (respellFrom ws.length 0 (Expr.comp f g)).2 =
      .comp (respellFrom ws.length 0 f).2 (respellFrom ws.length (0 + f.addresses.length) g).2 := by
    simp only [respellFrom, respellFrom_fst]
  rw [e] at hnd ⊢
  have h := length_circleCutsOf_le_comp_right (respellWords ws (Expr.comp f g).addresses.length) listOne tsrc rail
    hnd (f := (respellFrom ws.length 0 f).2) (g := (respellFrom ws.length (0 + f.addresses.length) g).2)
  rw [length_circleCutsOf_respellFrom ws listOne tsrc rail hw.2 (by omega)] at h
  exact h

end Expr

end SymPlGH.Record.Direct
