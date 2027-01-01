module

public import SymPlGH.Even.Direct.CircleCutsComp

/-!
# The strands enclosed by a recipe

Lemma 14.23 (the strands are paths and circles; a strand ends at a leg of a
bounded coupon that is not a continuation, at a current argument, or it is a circle) and Lemmas 14.34 and 14.37
(Lemma 14.34: every strand has a chosen start, at an end or at a cut of a circle).

A strand of a recipe is **enclosed** when no letter of it is read at a place of the source or of the target of the
recipe (`Expr.EnclosedLetter`). At an owner, whose source is empty, these are the strands meeting no port: the circles
inside the owner and the paths between two ends inside it. Every enclosed strand is started at its first letter in the
order of the words of the recipe (`Expr.enclosedStarts`), so a recipe has one start for each enclosed strand
(`Expr.eq_of_enclosedStarts_linked`, `Expr.exists_enclosedStart`).

* An atom (an identity, a cup, a cap, a coupon) reads every letter at its source or its target, so it encloses no
  strand (`Expr.enclosedStarts_eq_nil_of_boundary`).
* An enclosed strand of a composite either stays in one arm, where it is an enclosed strand of that arm, or crosses the
  middle word in a closed class of the middle word, and distinct strands cross distinct classes. So a composite has at
  most as many enclosed strands as its arms together and the closed classes of its middle word
  (`Expr.length_enclosedStarts_comp_le`), and a tensor product at most as many as its arms
  (`Expr.length_enclosedStarts_tensor_le`).
* A circle inside a recipe is enclosed, and two cuts of circles on one strand are equal, so a recipe with distinct
  addresses has at most as many circle cuts as enclosed strands (`Expr.length_circleCutsOf_le_enclosedStarts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-! ## Enclosed strands and their starts -/

/-- **A letter on a strand enclosed by a recipe** (Section 14): no letter of its strand is read at a place of the
source or of the target of the recipe. -/
def EnclosedLetter (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : Prop :=
  ∀ y, Linked ws listOne tsrc r x y → ∀ b : Bool, (y, b) ∉ srcEnds ws r ∧ (y, b) ∉ tgtEnds ws r

/-- **The letters of a strand are enclosed together.** -/
theorem EnclosedLetter.of_linked {r : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ}
    (h : EnclosedLetter ws listOne tsrc r x) (hxy : Linked ws listOne tsrc r x y) :
    EnclosedLetter ws listOne tsrc r y :=
  fun z hz => h z (Relation.EqvGen.trans _ _ _ hxy hz)

open Classical in
/-- **The starts of the enclosed strands of a recipe** (Lemma 14.34): the letters of the recipe on enclosed strands
before which no letter of their strand lies, in the order of the words of the recipe. -/
def enclosedStarts (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ) :=
  (positions ws r).filter fun x => decide (EnclosedLetter ws listOne tsrc r x ∧
    ∀ y ∈ positions ws r, Linked ws listOne tsrc r x y → (positions ws r).idxOf x ≤ (positions ws r).idxOf y)

open Classical in
/-- **An enclosed start is a letter of the recipe on an enclosed strand, first on its strand.** -/
theorem mem_enclosedStarts {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} :
    x ∈ enclosedStarts ws listOne tsrc r ↔ x ∈ positions ws r ∧ EnclosedLetter ws listOne tsrc r x ∧
      ∀ y ∈ positions ws r, Linked ws listOne tsrc r x y → (positions ws r).idxOf x ≤ (positions ws r).idxOf y := by
  unfold enclosedStarts
  rw [List.mem_filter, decide_eq_true_iff]

/-- **Two enclosed starts on one strand are equal.** -/
theorem eq_of_enclosedStarts_linked {r : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ}
    (hx : x ∈ enclosedStarts ws listOne tsrc r) (hy : y ∈ enclosedStarts ws listOne tsrc r)
    (hxy : Linked ws listOne tsrc r x y) : x = y := by
  obtain ⟨mx, -, fx⟩ := (mem_enclosedStarts ws listOne tsrc).mp hx
  obtain ⟨my, -, fy⟩ := (mem_enclosedStarts ws listOne tsrc).mp hy
  have h1 := fx y my hxy
  have h2 := fy x mx (Relation.EqvGen.symm _ _ hxy)
  exact (List.idxOf_inj mx).mp (le_antisymm h1 h2)

/-- **Every enclosed strand through a letter of the recipe has a start**: its letter first in the order of the words
of the recipe. -/
theorem exists_enclosedStart {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (hx : x ∈ positions ws r)
    (hencl : EnclosedLetter ws listOne tsrc r x) :
    ∃ y ∈ enclosedStarts ws listOne tsrc r, Linked ws listOne tsrc r x y := by
  classical
  have hex : ∃ n, ∃ y ∈ positions ws r, Linked ws listOne tsrc r x y ∧ (positions ws r).idxOf y = n :=
    ⟨_, x, hx, Relation.EqvGen.refl _, rfl⟩
  obtain ⟨y, hy, hxy, hn⟩ := Nat.find_spec hex
  refine ⟨y, (mem_enclosedStarts ws listOne tsrc).mpr ⟨hy, hencl.of_linked ws listOne tsrc hxy, ?_⟩, hxy⟩
  intro z hz hyz
  rw [hn]
  exact Nat.find_min' hex ⟨z, hz, Relation.EqvGen.trans _ _ _ hxy hyz, rfl⟩

/-- The letters of a recipe with distinct addresses are distinct. -/
theorem nodup_positions {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) : (positions ws r).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun w _ => ?_, ?_⟩
  · exact (List.nodup_range).map (fun a b h => by simpa using h)
  · refine hnd.pairwise_of_forall_ne ?_
    intro a _ b _ hab x hxa hxb
    exact hab (((mem_posWord ws).mp hxa).1.symm.trans ((mem_posWord ws).mp hxb).1)

/-- The enclosed starts of a recipe with distinct addresses are distinct. -/
theorem nodup_enclosedStarts {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) :
    (enclosedStarts ws listOne tsrc r).Nodup :=
  (nodup_positions ws hnd).filter _

/-- An enclosed start is a letter of the recipe. -/
theorem positions_of_mem_enclosedStarts {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ}
    (hx : x ∈ enclosedStarts ws listOne tsrc r) : x ∈ positions ws r :=
  ((mem_enclosedStarts ws listOne tsrc).mp hx).1

/-! ## Atoms enclose no strand -/

/-- **A recipe reading every letter at its source or its target encloses no strand.** -/
theorem enclosedStarts_eq_nil_of_boundary {r : SymPlGH.Record.Direct.Expr}
    (h : ∀ x ∈ positions ws r, ∃ b, (x, b) ∈ srcEnds ws r ∨ (x, b) ∈ tgtEnds ws r) :
    enclosedStarts ws listOne tsrc r = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  obtain ⟨hp, hencl, -⟩ := (mem_enclosedStarts ws listOne tsrc).mp hx
  obtain ⟨b, hb⟩ := h x hp
  rcases hb with hb | hb
  · exact (hencl x (Relation.EqvGen.refl _) b).1 hb
  · exact (hencl x (Relation.EqvGen.refl _) b).2 hb

/-- A coupon encloses no strands. -/
theorem enclosedStarts_coupon (l s t : ℕ) : enclosedStarts ws listOne tsrc (.coupon l s t) = [] := by
  refine enclosedStarts_eq_nil_of_boundary ws listOne tsrc fun x hx => ?_
  simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  rcases hx with hx | hx
  · exact ⟨false, Or.inl (by simp only [srcEnds, srcPos, List.mem_map]; exact ⟨x, hx, rfl⟩)⟩
  · exact ⟨true, Or.inr (by simp only [tgtEnds, tgtPos, List.map_map, List.mem_map]; exact ⟨x, hx, rfl⟩)⟩

/-- An identity encloses no strands. -/
theorem enclosedStarts_identity (w : ℕ) : enclosedStarts ws listOne tsrc (.identity w) = [] := by
  refine enclosedStarts_eq_nil_of_boundary ws listOne tsrc fun x hx => ?_
  simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  exact ⟨false, Or.inl (by simp only [srcEnds, srcPos, List.mem_map]; exact ⟨x, hx, rfl⟩)⟩

/-- A cup encloses no strands. -/
theorem enclosedStarts_cup (w : ℕ) : enclosedStarts ws listOne tsrc (.cup w) = [] := by
  refine enclosedStarts_eq_nil_of_boundary ws listOne tsrc fun x hx => ?_
  simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  refine ⟨true, Or.inr ?_⟩
  simp only [tgtEnds, tgtPos, List.map_append, List.mem_append, List.map_map, List.mem_map]
  exact Or.inl ⟨x, hx, rfl⟩

/-- A cap encloses no strands. -/
theorem enclosedStarts_cap (w : ℕ) : enclosedStarts ws listOne tsrc (.cap w) = [] := by
  refine enclosedStarts_eq_nil_of_boundary ws listOne tsrc fun x hx => ?_
  simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
  refine ⟨false, Or.inl ?_⟩
  simp only [srcEnds, srcPos, List.mem_append, List.mem_map]
  exact Or.inr ⟨x, hx, rfl⟩

/-! ## Composites and tensor products -/

/-- The positions of a composite are those of its factors. -/
theorem positions_comp_append (f g : SymPlGH.Record.Direct.Expr) :
    positions ws (.comp f g) = positions ws f ++ positions ws g := by
  simp [positions, addresses, List.flatMap_append]

/-- The positions of a tensor are those of its factors. -/
theorem positions_tensor_append (f g : SymPlGH.Record.Direct.Expr) :
    positions ws (.tensor f g) = positions ws f ++ positions ws g := by
  simp [positions, addresses, List.flatMap_append]

/-- **An enclosed start of a composite whose strand stays off the middle word is an enclosed start of an arm.** -/
theorem mem_enclosedStarts_arm {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    (hlen : tgtLen ws f = srcLen ws g) {x : ℕ × ℕ} (hx : x ∈ enclosedStarts ws listOne tsrc (.comp f g))
    (hcross : ¬ ∃ (k : ℕ) (y : ℕ × ℕ) (a : Bool), (tgtPos ws f)[k]? = some (y, a) ∧
      Linked ws listOne tsrc (.comp f g) x y) :
    x ∈ enclosedStarts ws listOne tsrc f ∨ x ∈ enclosedStarts ws listOne tsrc g := by
  obtain ⟨hpos, hencl, hfirst⟩ := (mem_enclosedStarts ws listOne tsrc).mp hx
  rw [positions_comp_append] at hpos hfirst
  have disj : ∀ {z : ℕ × ℕ}, z ∈ positions ws f → z ∉ positions ws g := fun hf hg =>
    disjoint_positions_append ws hnd hf hg
  by_cases hxf : x ∈ positions ws f
  · left
    refine (mem_enclosedStarts ws listOne tsrc).mpr ⟨hxf, fun y hxy b => ⟨fun hs => ?_, fun ht => ?_⟩,
      fun y hy hxy => ?_⟩
    · exact (hencl y (linked_comp_left ws listOne tsrc hxy) b).1 hs
    · obtain ⟨xb, hxb, e⟩ := List.mem_map.mp ht
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hxb
      refine hcross ⟨k, y, xb.2, ?_, linked_comp_left ws listOne tsrc hxy⟩
      rw [hk]
      obtain ⟨xb₁, xb₂⟩ := xb
      simp only [Prod.mk.injEq] at e
      rw [e.1]
    · have h := hfirst y (List.mem_append_left _ hy) (linked_comp_left ws listOne tsrc hxy)
      rwa [idxOf_append_left' hxf, idxOf_append_left' hy] at h
  · right
    have hxg : x ∈ positions ws g := (List.mem_append.mp hpos).resolve_left hxf
    refine (mem_enclosedStarts ws listOne tsrc).mpr ⟨hxg, fun y hxy b => ⟨fun hs => ?_, fun ht => ?_⟩,
      fun y hy hxy => ?_⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
      have hks : k < srcLen ws g := by
        rw [← length_srcPos]
        exact (List.getElem?_eq_some_iff.mp hk).1
      have hkt : k < (tgtPos ws f).length := by rw [length_tgtPos, hlen]; exact hks
      obtain ⟨⟨z, a⟩, hz⟩ : ∃ p, (tgtPos ws f)[k]? = some p := ⟨_, List.getElem?_eq_getElem hkt⟩
      exact hcross ⟨k, z, a, hz, Relation.EqvGen.trans _ _ _ (linked_comp_right ws listOne tsrc hxy)
        (Relation.EqvGen.symm _ _ (linked_middle ws listOne tsrc hz hk))⟩
    · exact (hencl y (linked_comp_right ws listOne tsrc hxy) b).2 ht
    · have hyf : y ∉ positions ws f := fun h => disj h hy
      have h := hfirst y (List.mem_append_right _ hy) (linked_comp_right ws listOne tsrc hxy)
      rw [idxOf_append_right' hxf, idxOf_append_right' hyf] at h
      omega

/-- **A composite with distinct addresses encloses at most the strands of its arms and one for each closed class of
its middle word** (Section 14). -/
theorem length_enclosedStarts_comp_le {f g : SymPlGH.Record.Direct.Expr} (hnd : (f.addresses ++ g.addresses).Nodup)
    (hTf : f.Typed ws) (hTg : g.Typed ws) (hlen : tgtLen ws f = srcLen ws g) :
    (enclosedStarts ws listOne tsrc (.comp f g)).length ≤ (enclosedStarts ws listOne tsrc f).length +
      (enclosedStarts ws listOne tsrc g).length + closedMiddle ws listOne tsrc f g := by
  classical
  set C := enclosedStarts ws listOne tsrc (.comp f g) with hC
  have hndC : C.Nodup := nodup_enclosedStarts ws listOne tsrc (r := .comp f g) hnd
  let P : ℕ × ℕ → ℕ → Prop := fun x k => ∃ y a, (tgtPos ws f)[k]? = some (y, a) ∧
    Linked ws listOne tsrc (.comp f g) x y
  let cross : ℕ × ℕ → Bool := fun x => decide (∃ k, P x k)
  have split₁ := List.length_eq_length_filter_add (l := C) cross
  -- the strands off the middle word
  have off : (C.filter fun x => !cross x).length ≤ (enclosedStarts ws listOne tsrc f).length +
      (enclosedStarts ws listOne tsrc g).length := by
    set D := C.filter fun x => !cross x
    have split₂ := List.length_eq_length_filter_add (l := D) fun x => decide (x ∈ positions ws f)
    have hD : ∀ x ∈ D, x ∈ C ∧ ¬ ∃ k, P x k := fun x hx => by
      obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hx
      exact ⟨h₁, by simpa [cross] using h₂⟩
    have l₁ : (D.filter fun x => decide (x ∈ positions ws f)).length ≤ (enclosedStarts ws listOne tsrc f).length := by
      refine List.Subperm.length_le (List.Nodup.subperm ((hndC.filter _).filter _) fun x hx => ?_)
      obtain ⟨hxD, hxf⟩ := List.mem_filter.mp hx
      obtain ⟨hxC, hxc⟩ := hD x hxD
      rcases mem_enclosedStarts_arm ws listOne tsrc hnd hlen hxC (fun ⟨k, y, a, h⟩ => hxc ⟨k, y, a, h⟩) with h | h
      · exact h
      · exact absurd (positions_of_mem_enclosedStarts ws listOne tsrc h)
          (fun hp => disjoint_positions_append ws hnd (of_decide_eq_true hxf) hp)
    have l₂ : (D.filter fun x => !decide (x ∈ positions ws f)).length ≤
        (enclosedStarts ws listOne tsrc g).length := by
      refine List.Subperm.length_le (List.Nodup.subperm ((hndC.filter _).filter _) fun x hx => ?_)
      obtain ⟨hxD, hxf⟩ := List.mem_filter.mp hx
      obtain ⟨hxC, hxc⟩ := hD x hxD
      rcases mem_enclosedStarts_arm ws listOne tsrc hnd hlen hxC (fun ⟨k, y, a, h⟩ => hxc ⟨k, y, a, h⟩) with h | h
      · exact absurd (positions_of_mem_enclosedStarts ws listOne tsrc h) (by simpa using hxf)
      · exact h
    omega
  -- the strands crossing the middle word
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
      exact eq_of_enclosedStarts_linked ws listOne tsrc (List.mem_filter.mp hx).1 (List.mem_filter.mp hx').1
        (Relation.EqvGen.trans _ _ _ hxy (Relation.EqvGen.symm _ _ hxy'))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hP, hmin⟩ := kspec x hx
      obtain ⟨-, hencl, -⟩ := (mem_enclosedStarts ws listOne tsrc).mp (List.mem_filter.mp hx).1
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
            exact (hencl v₁ (Relation.EqvGen.trans _ _ _ hxy' (linked_comp_left ws listOne tsrc huv)) b).1 hend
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
            exact (hencl v₁ (Relation.EqvGen.trans _ _ _ hxy' (Relation.EqvGen.trans _ _ _
              (linked_middle ws listOne tsrc hy' hz) (linked_comp_right ws listOne tsrc huv))) (!c)).2 hend
      · exact hmin k' ((midRel_linked ws listOne tsrc hTf hTg hlen hk').mp hP)
  omega

/-- **A tensor product with distinct addresses encloses at most the strands of its arms.** -/
theorem length_enclosedStarts_tensor_le {f g : SymPlGH.Record.Direct.Expr}
    (hnd : (f.addresses ++ g.addresses).Nodup) :
    (enclosedStarts ws listOne tsrc (.tensor f g)).length ≤ (enclosedStarts ws listOne tsrc f).length +
      (enclosedStarts ws listOne tsrc g).length := by
  classical
  set C := enclosedStarts ws listOne tsrc (.tensor f g) with hC
  have hndC : C.Nodup := nodup_enclosedStarts ws listOne tsrc (r := .tensor f g) hnd
  have disj : ∀ {z : ℕ × ℕ}, z ∈ positions ws f → z ∉ positions ws g := fun hf hg =>
    disjoint_positions_append ws hnd hf hg
  have split := List.length_eq_length_filter_add (l := C) fun x => decide (x ∈ positions ws f)
  have l₁ : (C.filter fun x => decide (x ∈ positions ws f)).length ≤ (enclosedStarts ws listOne tsrc f).length := by
    refine List.Subperm.length_le (List.Nodup.subperm (hndC.filter _) fun x hx => ?_)
    obtain ⟨hxC, hxf⟩ := List.mem_filter.mp hx
    have hxf' : x ∈ positions ws f := of_decide_eq_true hxf
    obtain ⟨-, hencl, hfirst⟩ := (mem_enclosedStarts ws listOne tsrc).mp hxC
    rw [positions_tensor_append] at hfirst
    refine (mem_enclosedStarts ws listOne tsrc).mpr ⟨hxf', fun y hxy b => ⟨fun hs => ?_, fun ht => ?_⟩,
      fun y hy hxy => ?_⟩
    · have h := (hencl y (linked_tensor_left ws listOne tsrc hxy) b).1
      exact h (by simp only [srcEnds, srcPos, List.mem_append]; exact Or.inl hs)
    · have h := (hencl y (linked_tensor_left ws listOne tsrc hxy) b).2
      exact h (by simp only [tgtEnds, tgtPos, List.map_append, List.mem_append]; exact Or.inl ht)
    · have h := hfirst y (List.mem_append_left _ hy) (linked_tensor_left ws listOne tsrc hxy)
      rwa [idxOf_append_left' hxf', idxOf_append_left' hy] at h
  have l₂ : (C.filter fun x => !decide (x ∈ positions ws f)).length ≤ (enclosedStarts ws listOne tsrc g).length := by
    refine List.Subperm.length_le (List.Nodup.subperm (hndC.filter _) fun x hx => ?_)
    obtain ⟨hxC, hxf⟩ := List.mem_filter.mp hx
    have hxf' : x ∉ positions ws f := by simpa using hxf
    obtain ⟨hpos, hencl, hfirst⟩ := (mem_enclosedStarts ws listOne tsrc).mp hxC
    rw [positions_tensor_append] at hpos hfirst
    have hxg : x ∈ positions ws g := (List.mem_append.mp hpos).resolve_left hxf'
    refine (mem_enclosedStarts ws listOne tsrc).mpr ⟨hxg, fun y hxy b => ⟨fun hs => ?_, fun ht => ?_⟩,
      fun y hy hxy => ?_⟩
    · have h := (hencl y (linked_tensor_right ws listOne tsrc hxy) b).1
      exact h (by simp only [srcEnds, srcPos, List.mem_append]; exact Or.inr hs)
    · have h := (hencl y (linked_tensor_right ws listOne tsrc hxy) b).2
      exact h (by simp only [tgtEnds, tgtPos, List.map_append, List.mem_append]; exact Or.inr ht)
    · have hyf : y ∉ positions ws f := fun h => disj h hy
      have h := hfirst y (List.mem_append_right _ hy) (linked_tensor_right ws listOne tsrc hxy)
      rw [idxOf_append_right' hxf', idxOf_append_right' hyf] at h
      omega
  omega

/-! ## Circles are enclosed -/

variable (rail : Letter → Bool)

/-- **A recipe with distinct addresses has at most as many circle cuts as enclosed strands** (Lemma 14.34): a cut is a
letter on a circle inside the recipe, every end of whose letters has a partner, while the ends at the source and the
target have none; two cuts on one strand are equal. -/
theorem length_circleCutsOf_le_enclosedStarts {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) :
    (circleCutsOf ws listOne tsrc rail r).length ≤ (enclosedStarts ws listOne tsrc r).length := by
  classical
  have hpos : ∀ x ∈ circleCutsOf ws listOne tsrc rail r, x ∈ positions ws r := fun x hx => by
    obtain ⟨hc, hlt, -⟩ := (mem_capLetters ws rail).mp ((mem_circleCutsOf ws listOne tsrc rail).mp hx).1
    exact List.mem_flatMap.mpr ⟨x.1, capAddrs_sub r _ hc, (mem_posWord ws).mpr ⟨rfl, hlt⟩⟩
  have hencl : ∀ x ∈ circleCutsOf ws listOne tsrc rail r, EnclosedLetter ws listOne tsrc r x := by
    intro x hx y hxy b
    obtain ⟨-, hinner, -⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hx
    refine ⟨fun hs => hinner y hxy b (joinPartner_boundary ws listOne tsrc r hnd _ (Or.inl hs)),
      fun ht => hinner y hxy b (joinPartner_boundary ws listOne tsrc r hnd _ (Or.inr ht))⟩
  have hst : ∀ x ∈ circleCutsOf ws listOne tsrc rail r, ∃ y ∈ enclosedStarts ws listOne tsrc r,
      Linked ws listOne tsrc r x y := fun x hx => exists_enclosedStart ws listOne tsrc (hpos x hx) (hencl x hx)
  let s : ℕ × ℕ → ℕ × ℕ := fun x =>
    if h : ∃ y ∈ enclosedStarts ws listOne tsrc r, Linked ws listOne tsrc r x y then Classical.choose h else x
  have sspec : ∀ x ∈ circleCutsOf ws listOne tsrc rail r,
      s x ∈ enclosedStarts ws listOne tsrc r ∧ Linked ws listOne tsrc r x (s x) := by
    intro x hx
    have h := hst x hx
    simp only [s, h, ↓reduceDIte]
    exact Classical.choose_spec h
  rw [← List.length_map (f := s)]
  refine List.Subperm.length_le (List.Nodup.subperm ?_ fun y hy => ?_)
  · refine List.Nodup.map_on (fun x hx x' hx' e => ?_) (nodup_circleCutsOf ws listOne tsrc rail hnd)
    obtain ⟨-, hxs⟩ := sspec x hx
    obtain ⟨-, hxs'⟩ := sspec x' hx'
    rw [e] at hxs
    exact eq_of_circleCuts_linked ws listOne tsrc rail hx hx'
      (Relation.EqvGen.trans _ _ _ hxs (Relation.EqvGen.symm _ _ hxs'))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (sspec x hx).1

end Expr

end SymPlGH.Record.Direct
