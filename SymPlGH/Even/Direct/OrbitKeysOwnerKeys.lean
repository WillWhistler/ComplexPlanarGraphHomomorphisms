module

public import SymPlGH.Even.Direct.OrbitKeysOwner

/-!
# The least points of the cut band system of an owner

Lemma 14.34 (the start of a strand is read at its first port, or at its first letter).

Every letter of the recipe with its target bent back lies on the strand of a letter of the recipe
(`exists_rec_linked`), and the number of the least letter of such a strand is below the length of the target and the
number of letters (`leastIdx_lt`). So on the band system of the doubled ends cut at the cuts of the circles, the least
point of every orbit is the number of the least letter of a letter of the recipe (`orbitMin_eq_leastIdx`), below that
bound.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands

variable {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The letter of the cap at a place joins the letter of the cup there.** -/
theorem linked_ext_capLetter (h : AddrsIn ws r) {k : ℕ} (hk : k < (r.tgtPos ws).length) :
    Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) (tgtAddr ws r, k) (tgtAddr ws r + 2, k) := by
  obtain ⟨L, hL⟩ : ∃ L, (r.tgtPos ws).length = L := ⟨_, rfl⟩
  have hf := tgtPos_middle h
  have hg := srcPos_middle h
  rw [hL] at hf hg hk
  have t1 : ((Expr.tensor (.cup (tgtAddr ws r)) r).tgtPos (extWords ws r))[2 * L - 1 - k]? =
      some ((tgtAddr ws r, k), true) := by
    rw [hf, List.append_assoc, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by simp; omega), List.getElem?_map, List.getElem?_range (by simp; omega)]
    simp only [List.length_map, List.length_range, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true,
      true_and]
    omega
  have s1 : ((Expr.tensor (.identity (tgtAddr ws r + 1)) (.cap (tgtAddr ws r + 2))).srcPos
      (extWords ws r))[2 * L - 1 - k]? = some ((tgtAddr ws r + 2, k), true) := by
    rw [hg, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by simp; omega), List.getElem?_map, List.getElem?_range (by simp; omega)]
    simp only [List.length_map, List.length_range, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true,
      true_and]
    omega
  exact Relation.EqvGen.rel _ _ ⟨_, Or.inr (Or.inr ⟨_, true, true, t1, s1, rfl⟩)⟩

/-- **Every letter of the extended recipe lies on the strand of a letter of the recipe.** -/
theorem exists_rec_linked (h : AddrsIn ws r) {z : ℕ × ℕ}
    (hz : z ∈ Expr.positions (extWords ws r) (extRecipe ws r)) :
    ∃ x ∈ Expr.positions ws r, Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x z := by
  have hcup : ∀ j < (r.tgtPos ws).length, ∃ x ∈ Expr.positions ws r,
      Expr.Linked (extWords ws r) listOne tsrc (extRecipe ws r) x (tgtAddr ws r, j) := by
    intro j hj
    have hl := linked_ext_cup (listOne := listOne) (tsrc := tsrc) h hj
    refine ⟨((r.tgtPos ws).getD j ((0, 0), false)).1, ?_, Relation.EqvGen.symm _ _ hl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact Expr.tgtPos_mem ws r _ (List.getElem_mem hj)
  rw [positions_extRecipe h] at hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨hz1, hz2⟩ := posWord_ext_mem h (Or.inl rfl) hz
    rw [hz1]
    exact hcup _ hz2
  rcases List.mem_append.mp hz with hz | hz
  · exact ⟨z, hz, Relation.EqvGen.refl _⟩
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨hz1, hz2⟩ := posWord_ext_mem h (Or.inr (Or.inl rfl)) hz
    obtain ⟨x, hx, hl⟩ := hcup _ hz2
    rw [hz1]
    exact ⟨x, hx, Relation.EqvGen.trans _ _ _ hl (linked_ext_ident h hz2)⟩
  · obtain ⟨hz1, hz2⟩ := posWord_ext_mem h (Or.inr (Or.inr rfl)) hz
    obtain ⟨x, hx, hl⟩ := hcup _ hz2
    rw [hz1]
    exact ⟨x, hx, Relation.EqvGen.trans _ _ _ hl (linked_ext_capLetter h hz2)⟩

/-- **The number of the least letter is below the length of the target and the number of letters.** -/
theorem leastIdx_lt {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    leastIdx listOne tsrc ws r x < (r.tgtPos ws).length + (Expr.positions ws r).length := by
  unfold leastIdx
  cases hp : portIndex listOne tsrc ws r x with
  | some k =>
      obtain ⟨y, b, hk, -⟩ := portIndex_some hp
      have := (List.getElem?_eq_some_iff.mp hk).1
      dsimp only
      omega
  | none =>
      have := List.idxOf_lt_length_iff.mpr (strandRep_spec (listOne := listOne) (tsrc := tsrc) hx).1
      simp only [Expr.positions] at this ⊢
      omega

/-! ## The least points of the cut band system -/

section Least

variable (TP : TablePieces listOne tsrc) {cuts : List (ℕ × ℕ)}

/-- **The cut band system conjugate to the step**, in the form of the facts on the doubled ends. -/
theorem cutSys_conj (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hnd : cuts.Nodup)
    (hpos : ∀ c ∈ cuts, c ∈ Expr.positions ws r) :
    (cutSys (extWords ws r) TP (extRecipe ws r) cuts).WF ∧
      (cutSys (extWords ws r) TP (extRecipe ws r) cuts).size =
        4 * (Expr.retained (extWords ws r) noRail (extRecipe ws r)).length ∧
      (∀ s : ((ℕ × ℕ) × Bool) × Bool, s.1 ∈ {e | Expr.OffRailEnd (extWords ws r) noRail (extRecipe ws r) e} →
        (cutSys (extWords ws r) TP (extRecipe ws r) cuts).perm
            (Expr.stateCoord (extWords ws r) noRail (extRecipe ws r) s) =
          Expr.stateCoord (extWords ws r) noRail (extRecipe ws r)
            (endStep (Expr.cutPartner (extWords ws r) listOne tsrc (· ∈ cuts) (extRecipe ws r)) s)) ∧
      (∀ s : ((ℕ × ℕ) × Bool) × Bool, s.1 ∈ {e | Expr.OffRailEnd (extWords ws r) noRail (extRecipe ws r) e} →
        ((cutSys (extWords ws r) TP (extRecipe ws r) cuts).markAt
            (Expr.stateCoord (extWords ws r) noRail (extRecipe ws r) s) = true ↔
          Expr.cutPartner (extWords ws r) listOne tsrc (· ∈ cuts) (extRecipe ws r) s.2 s.1 = none)) := by
  obtain ⟨h1, h2, h3⟩ := cutSys_spec TP (circleTyped_extRecipe h hr) cuts hnd
    (fun c hc => mem_positions_ext h (hpos c hc))
  exact ⟨h1, h2, fun s hs => (h3 s hs).1, fun s hs => (h3 s hs).2⟩

/-- **The least number of a letter of the recipe is a least point of the cut band system**, below its size, on the
orbit of the state of the letter. -/
theorem isOrbMin_leastIdx (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hnd : cuts.Nodup)
    (hc : CutsOK ws listOne tsrc (· ∈ cuts) r) {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    IsOrbMin (cutSys (extWords ws r) TP (extRecipe ws r) cuts).perm (leastIdx listOne tsrc ws r x) ∧
      leastIdx listOne tsrc ws r x < (cutSys (extWords ws r) TP (extRecipe ws r) cuts).size ∧
      Orbit (cutSys (extWords ws r) TP (extRecipe ws r) cuts).perm (leastIdx listOne tsrc ws r x)
        (Expr.stateCoord (extWords ws r) noRail (extRecipe ws r) ((x, false), false)) := by
  obtain ⟨-, s2, s3, -⟩ := cutSys_conj TP h hr hnd hc.pos
  obtain ⟨hμ, hcoord, hmin⟩ := orbitMin_ext h hr hc hx
  have hxR := mem_positions_ext h hx
  have hlR : leastLetter listOne tsrc ws r x ∈ Expr.positions (extWords ws r) (extRecipe ws r) :=
    Expr.positions_of_linked _ _ _ (linked_leastLetter h hx) hxR
  have hit := iterate_conj cutPartner_closed s3
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have e := hit k ((leastLetter listOne tsrc ws r x, false), false) ⟨hlR, rfl⟩
    rw [hcoord] at e
    rw [e]
    exact hmin k
  · rw [← hcoord, s2]
    exact Expr.stateCoord_lt (by rw [retained_noRail]; exact hlR)
  · obtain ⟨n, hn⟩ := hμ
    exact ⟨n, by rw [← hcoord, hit n _ ⟨hlR, rfl⟩, hn]⟩

/-- **Every least point of the cut band system is the least number of a letter of the recipe**, so it is below the
length of the target and the number of letters. -/
theorem orbitMin_lt (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hnd : cuts.Nodup)
    (hc : CutsOK ws listOne tsrc (· ∈ cuts) r) {y : ℕ} (hy : y < (cutSys (extWords ws r) TP (extRecipe ws r) cuts).size)
    (hmin : IsOrbMin (cutSys (extWords ws r) TP (extRecipe ws r) cuts).perm y) :
    y < (r.tgtPos ws).length + (Expr.positions ws r).length := by
  obtain ⟨s1, s2, s3, -⟩ := cutSys_conj TP h hr hnd hc.pos
  have hR := circleTyped_extRecipe h hr
  rw [s2] at hy
  obtain ⟨⟨⟨z, c⟩, u⟩, hs, rfl⟩ := Expr.exists_stateCoord hR.nodup hy
  rw [retained_noRail] at hs
  obtain ⟨x, hx, hl⟩ := exists_rec_linked h hs
  obtain ⟨k, hk⟩ := stepOrbit_ext h hr hc hx hl c u
  have hit := iterate_conj cutPartner_closed s3
  obtain ⟨hm, hlt, n, hn⟩ := isOrbMin_leastIdx TP h hr hnd hc hx
  have hxR := mem_positions_ext h hx
  have horb : (cutSys (extWords ws r) TP (extRecipe ws r) cuts).perm^[k + n] (leastIdx listOne tsrc ws r x) =
      Expr.stateCoord (extWords ws r) noRail (extRecipe ws r) ((z, c), u) := by
    rw [Function.iterate_add_apply, hn, hit k _ ⟨hxR, rfl⟩, hk]
  rw [eq_of_isOrbMin (System.perm_on s1) hlt hm hmin horb]
  exact leastIdx_lt hx

end Least

end SymPlGH.Record.Direct.OrbitKeys
