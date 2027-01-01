module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreVerts
public import SymPlGH.Paper.Section14RecordMoveClearVertexDec
public import SymPlGH.Paper.Section14OpenUnmarkedCleanDrop

/-!
# The entries of the faces after the clearing of a vertex (proof of Theorem 14.10, `Clearing`)

The corners of the vertex after its root `x` are `L⁻¹ x, L⁻² x, …` (`Linv_iter_enum`); the white ones are the sectors
of the cleared tree in order (`sectorOf_evens`). The entry of a dart whose sector is a white corner of the vertex
reads, after the legs of the fringes on its edge, the legs of the cleared tree in that corner
(`readingLegs_secItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Source SymPlGH.Source.Permutation

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Enum

variable {S : PermutationSystem Dt} {c : DartCode} (e : Dt ≃ Fin c.count)

/-- The inverse rotation of the code is read through an enumeration that carries the rotation. -/
theorem Linv_enum_cv (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (x : Dt) :
    c.Linv (e x).val = (e (S.left⁻¹ x)).val := by
  have hj₀ : c.L (e (S.left⁻¹ x)).val = (e x).val := by
    show c.left.getD (e (S.left⁻¹ x)) 0 = _
    rw [← hL]
    simp
  have hmem : (e (S.left⁻¹ x)).val ∈ List.range c.count := List.mem_range.mpr (e _).isLt
  unfold DartCode.Linv
  cases hf : (List.range c.count).find? (fun j => decide (c.L j = (e x).val)) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using hj₀) (hf _ hmem)
  | some j =>
      have hjL : c.L j = (e x).val := by simpa using List.find?_some hf
      have hjr : j < c.count := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Option.getD_some]
      set z := e.symm ⟨j, hjr⟩ with hz
      have hez : (e z).val = j := by rw [hz]; simp
      have hlz : (e (S.left z)).val = (e x).val := by
        rw [hL, hez]
        exact hjL
      have hzx : S.left z = x := e.injective (Fin.ext hlz)
      rw [← hez, ← hzx]
      simp

theorem Linv_iter_enum (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) :
    ∀ (k : ℕ) (x : Dt), c.Linv^[k] (e x).val = (e ((S.left⁻¹ ^ k) x)).val
  | 0, x => by simp
  | k + 1, x => by
    rw [Function.iterate_succ_apply, Linv_enum_cv e hL, Linv_iter_enum hL k, pow_succ, Equiv.Perm.mul_apply]

end Enum

/-- The entries at the even places of a list are its entries at twice their places. -/
theorem evens_getElem? {α : Type} : ∀ (l : List α) (j : ℕ), (evens l)[j]? = l[2 * j]?
  | [], j => by simp [evens]
  | [a], 0 => by simp [evens]
  | [a], j + 1 => by simp [evens]
  | a :: b :: rest, 0 => by simp [evens]
  | a :: b :: rest, j + 1 => by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [evens, List.getElem?_cons_succ]
    exact evens_getElem? rest j

theorem length_evens_le {α : Type} : ∀ l : List α, 2 * (evens l).length ≤ l.length + 1
  | [] => by simp [evens]
  | [a] => by simp [evens]
  | a :: b :: rest => by
    have := length_evens_le rest
    simp only [evens, List.length_cons]
    omega

/-- The darts of a vertex listed from its root `x` along `L⁻¹`. -/
theorem cycle_getElem? {x : Dt} {dsx : List Dt} {S : PermutationSystem Dt} (h : IsCycleList S.left⁻¹ (x :: dsx))
    (k : ℕ) (hk : k < dsx.length) : dsx[k]? = some ((S.left⁻¹ ^ (k + 1)) x) := by
  have := h.getElem_add 0 (by simp) (k + 1)
  simp only [List.getElem_cons_zero, Nat.zero_add] at this
  rw [this]
  have hlt : (k + 1) % (x :: dsx).length = k + 1 := Nat.mod_eq_of_lt (by simp; omega)
  simp only [hlt, List.getElem_cons_succ]
  exact List.getElem?_eq_getElem hk

theorem evens_get_eq {x : Dt} {dsx : List Dt} {S : PermutationSystem Dt} (h : IsCycleList S.left⁻¹ (x :: dsx))
    {j : ℕ} {y : Dt} (hy : (evens dsx)[j]? = some y) : y = (S.left⁻¹ ^ (2 * j + 1)) x ∧ 2 * j < dsx.length := by
  rw [evens_getElem?] at hy
  have hlt : 2 * j < dsx.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hy
    cases hy
  rw [cycle_getElem? h (2 * j) hlt] at hy
  exact ⟨(Option.some.inj hy).symm, hlt⟩

/-- **The white corners of the vertex are its sectors in order**: the white corner at the place `j` of the even
places is the sector `j`, and a dart read as the sector `j` is that corner. -/
theorem sectorOf_evens {r : Record} {e : Dt ≃ Fin r.graph.count} {S : PermutationSystem Dt}
    (hL : ∀ d, (e (S.left d)).val = r.graph.left.getD (e d) 0) {x : Dt} {dsx : List Dt}
    (h : IsCycleList S.left⁻¹ (x :: dsx)) (y : Dt) (j : ℕ) :
    r.graph.sectorOf (e x).val (evens dsx).length (e y).val = some j ↔ (evens dsx)[j]? = some y := by
  have hnd := h.nodup
  have key : ∀ j', 2 * j' < dsx.length → (r.graph.Linv^[2 * j' + 1] (e x).val == (e y).val) =
      decide ((S.left⁻¹ ^ (2 * j' + 1)) x = y) := by
    intro j' _
    rw [Linv_iter_enum e hL]
    by_cases hc : (S.left⁻¹ ^ (2 * j' + 1)) x = y
    · rw [hc, decide_eq_true rfl]
      exact beq_self_eq_true _
    · have : (e ((S.left⁻¹ ^ (2 * j' + 1)) x)).val ≠ (e y).val := fun h' => hc (e.injective (Fin.ext h'))
      rw [decide_eq_false hc]
      exact beq_false_of_ne this
  unfold DartCode.sectorOf
  rw [List.find?_range_eq_some]
  constructor
  · rintro ⟨h₁, h₂, -⟩
    have hj : j < (evens dsx).length := List.mem_range.mp h₂
    have hlt : 2 * j < dsx.length := by have := length_evens_le dsx; omega
    rw [key j hlt] at h₁
    have hy : (S.left⁻¹ ^ (2 * j + 1)) x = y := by simpa using h₁
    rw [evens_getElem?, cycle_getElem? h _ hlt, hy]
  · intro hy
    obtain ⟨rfl, hlt⟩ := evens_get_eq h hy
    have hj : j < (evens dsx).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hy
      cases hy
    refine ⟨by rw [key j hlt]; simp, List.mem_range.mpr hj, fun j' hj' => ?_⟩
    have hlt' : 2 * j' < dsx.length := by omega
    rw [key j' hlt']
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro heq
    have e₁ := cycle_getElem? h _ hlt'
    have e₂ := cycle_getElem? h _ hlt
    rw [heq] at e₁
    have := (List.nodup_iff_getElem?_ne_getElem?.mp (List.nodup_cons.mp hnd).2) (2 * j') (2 * j) (by omega) hlt
    exact this (by rw [e₁, e₂])

/-- The legs of the items of a sector are the legs of its tokens. -/
theorem readingLegs_secItems (ws : WordProgram) (g : Naming) : ∀ s : List CTok,
    readingLegs ws g (secItems s) = itemLegs (s.flatMap (tokLegs ws g))
  | [] => rfl
  | .item it :: s => by
    simp only [secItems, List.filterMap_cons, List.flatMap_cons, tokLegs, Decision.Even.Open.itemLegs_append, itemLegs_map_inl]
    rw [← readingLegs_secItems ws g s]
    simp [readingLegs, secItems]
  | .corner c :: s => by
    simp only [secItems, List.filterMap_cons, List.flatMap_cons, tokLegs, Decision.Even.Open.itemLegs_append]
    rw [← readingLegs_secItems ws g s]
    simp [itemLegs, secItems]
  | .gap o :: s => by
    simp only [secItems, List.filterMap_cons, List.flatMap_cons, tokLegs, List.nil_append]
    exact readingLegs_secItems ws g s

/-- The corners of a vertex listed from a black root alternate: the odd places are black. -/
theorem black_cycle {S : OState Dt} {x : Dt} {dsx : List Dt} (h : IsCycleList S.S.left⁻¹ (x :: dsx))
    (hx : S.black x = true) (k : ℕ) (hk : k < dsx.length) : S.black dsx[k] = decide (k % 2 = 1) := by
  have e := cycle_getElem? h k hk
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e
  rw [e]
  clear e hk
  induction k with
  | zero => rw [pow_one, OState.black_leftInv, hx]; rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, OState.black_leftInv, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h₀ | h₀
    · rw [show (k + 1) % 2 = 1 by omega, show k % 2 = 0 from h₀] at *; simp
    · rw [show (k + 1) % 2 = 0 by omega, h₀]; simp

/-- A white corner of a vertex listed from a black root lies at an even place. -/
theorem white_mem_evens {S : OState Dt} {x : Dt} {dsx : List Dt} (h : IsCycleList S.S.left⁻¹ (x :: dsx))
    (hx : S.black x = true) {y : Dt} (hy : y ∈ dsx) (hw : S.black y = false) : ∃ j : ℕ, (evens dsx)[j]? = some y := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hb := black_cycle h hx k hk
  rw [hw] at hb
  have hk2 : k % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h₀ | h₀
    · exact h₀
    · rw [h₀] at hb; simp at hb
  refine ⟨k / 2, ?_⟩
  rw [evens_getElem?, show 2 * (k / 2) = k by omega, List.getElem?_eq_getElem hk]

theorem itemLegs_map_inl_of_legs : ∀ {P : List Decision.Even.Open.Item}, (∀ y ∈ P, IsLeg y) →
    (itemLegs P).map Sum.inl = P
  | [], _ => rfl
  | y :: P, h => by
    obtain ⟨n, rfl⟩ := h y List.mem_cons_self
    have := itemLegs_map_inl_of_legs (P := P) fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons] at this ⊢
    rw [this]

theorem splitInr_head_legs {G R : List Decision.Even.Open.Item} (hG : ∀ y ∈ G, IsLeg y) :
    ∃ s ss, splitInr R = s :: ss ∧ splitInr (G ++ R) = (G ++ s) :: ss :=
  splitInr_append_inl G R hG

/-- **The entry of a dart after the clearing.** For a dart `w` whose sector is the white corner `y = right w'`, the
entry in the cleared state is the list of legs of the cleared entry of the record. -/
theorem VertexClearedAt.entry_match {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) (hu : UInv Kt letters decs PM S)
    (hB : Backward r.program)
    (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length) (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program)
    (hL : ∀ d, (e (S.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (S.S.right d)).val = r.graph.right.getD (e d) 0)
    (hn : (splitCorners (chainToks chR gpR)).length = (evens dsx).length)
    (hsecs : (splitCorners (chainToks chR gpR)).map (fun s => s.flatMap (tokLegs ws g)) =
      splitInr (chS.flatMap CTree.items))
    (hgraft : ∀ y ∈ (chS.take (graftCount chR)).flatMap CTree.items, IsLeg y)
    (hpieces : ∀ P ∈ splitInr (chS.flatMap CTree.items), ∀ y ∈ P, IsLeg y)
    (w w' : Dt) (hw' : S.black (S.S.right w') = false) (hfw : S.S.left (S.S.right w') = w)
    (hwb : S.S.right w ∈ S.blacks.flatten) (en : List RItem) (hen : S.deco.entry w w' = (readingLegs r.program nm en).map Sum.inl)
    (hstart : r.stretchItems (r.graph.R (e w).val) <+: en)
    (hstretch : readingLegs r.program nm (r.stretchItems (r.graph.R (e w).val)) = S.deco.fringeLegs (S.S.right w))
    (hitems : ∀ it ∈ en, it.node < r.program.length ∧ it.key < r.freshKey) :
    S₃.deco.entry w w' = (readingLegs ws g (clearEntry r (e x).val (splitCorners (chainToks chR gpR))
      (e w).val (e w').val en)).map Sum.inl := by
  obtain ⟨hBw, more, hmore⟩ := clearData_program h.data hB hbelow hfit
  have hS₃ : S₃.S = S.S := OState.S_of_base h.base
  have hlegs_keep : ∀ l : List RItem, (∀ it ∈ l, it.node < r.program.length ∧ it.key < r.freshKey) →
      (∀ n ∈ readingLegs r.program nm l, σ n = n) → readingLegs ws g l = readingLegs r.program nm l := by
    intro l hl hfx
    rw [hmore]
    exact readingLegs_ren _ _ l (fun it hit => (hl it hit).1) (fun it hit => h.naming _ (hl it hit).2) hfx
  have hfix_fringe : ∀ n ∈ S.deco.fringeLegs (S.S.right w), σ n = n := fun n hn' =>
    h.ren_id n fun y _ hy hny => uinv_seg_leg_not_fringe hu hy (mem_itemLegs.mp hny) hwb hn'
  have hentry₀ : S.deco.entry w w' = (S.deco.fringeLegs (S.S.right w)).map Sum.inl ++ S.seg (S.S.right w') := rfl
  have hold_legs : readingLegs r.program nm en = S.deco.fringeLegs (S.S.right w) ++ itemLegs (S.seg (S.S.right w')) := by
    have := congrArg itemLegs hen
    rw [hentry₀, itemLegs_map_inl, Decision.Even.Open.itemLegs_append, itemLegs_map_inl] at this
    exact this.symm
  have hRw' : r.graph.R (e w').val = (e (S.S.right w')).val := (hR w').symm
  have hRw : r.graph.R (e w).val = (e (S.S.right w)).val := (hR w).symm
  unfold clearEntry
  rw [hRw', hn]
  have hentry₃ : S₃.deco.entry w w' = (S₃.deco.fringeLegs (S.S.right w)).map Sum.inl ++ S₃.seg (S.S.right w') := by
    show (S₃.deco.fringeLegs (S₃.S.right w)).map Sum.inl ++ S₃.seg (S₃.S.right w') = _
    rw [hS₃]
  have hfl : ∀ d, d ≠ S.S.right x → S₃.deco.fringeLegs d = S.deco.fringeLegs d := by
    intro d hd
    show (S₃.fringes d).flatMap _ = (S.fringes d).flatMap _
    rw [h.fringes, Function.update_of_ne hd]
  rw [hentry₃]
  have hx_in : ∀ z, S.S.left z = x → S.black z = false → z ∈ dsx := by
    intro z hz hzw
    have hz' : z = S.S.left⁻¹ x := by rw [← hz]; simp
    have hmem : z ∈ x :: dsx := by rw [hz']; exact h.cycle.apply_mem List.mem_cons_self
    rcases List.mem_cons.mp hmem with e | e
    · rw [e, h.black] at hzw; cases hzw
    · exact e
  have hright_ne : ∀ w₁, w₁ ≠ x → S.S.right w₁ ≠ S.S.right x := fun w₁ hw₁ e => hw₁ (S.S.right.injective e)
  cases hsec : r.graph.sectorOf (e x).val (evens dsx).length (e (S.S.right w')).val with
  | none =>
    simp only
    have hnot : S.S.right w' ∉ dsx := by
      intro hm
      obtain ⟨j, hj⟩ := white_mem_evens h.cycle h.black hm hw'
      rw [(sectorOf_evens hL h.cycle _ j).mpr hj] at hsec
      cases hsec
    have hwx : w ≠ x := by
      rintro rfl
      exact hnot (hx_in _ hfw hw')
    have hfix : ∀ n ∈ readingLegs r.program nm en, σ n = n := by
      intro n hn'
      rw [hold_legs, List.mem_append] at hn'
      rcases hn' with hn' | hn'
      · exact hfix_fringe n hn'
      · refine h.ren_id n fun y hy hyw hny => hnot ?_
        rw [← uinv_seg_leg_unique hu hyw hw' (mem_itemLegs.mp hny) (mem_itemLegs.mp hn')]
        exact hy
    rw [h.seg_other _ hw' hnot, hfl _ (hright_ne w hwx), hlegs_keep en hitems hfix]
    exact hen
  | some j =>
    simp only
    have hj := (sectorOf_evens hL h.cycle _ j).mp hsec
    obtain ⟨hyj, hlt⟩ := evens_get_eq h.cycle hj
    obtain ⟨rest, hrest⟩ := hstart
    have htake : en.take (r.stretchItems (r.graph.R (e w).val)).length = r.stretchItems (r.graph.R (e w).val) := by
      rw [← hrest, List.take_left]
    have hpre : ∀ it ∈ r.stretchItems (r.graph.R (e w).val), it.node < r.program.length ∧ it.key < r.freshKey :=
      fun it hit => hitems it (by rw [← hrest]; exact List.mem_append_left _ hit)
    rw [htake, readingLegs_append, hlegs_keep _ hpre (by rw [hstretch]; exact hfix_fringe), hstretch,
      readingLegs_secItems]
    have hgetD : ((splitCorners (chainToks chR gpR)).getD j []).flatMap (tokLegs ws g) =
        (splitInr (chS.flatMap CTree.items)).getD j [] := by
      have := List.getD_map (f := fun s : List CTok => s.flatMap (tokLegs ws g)) (l := splitCorners (chainToks chR gpR))
        (n := j) (d := [])
      simp only [List.flatMap_nil] at this
      rw [← this, hsecs]
    rw [hgetD, h.seg_hub j _ hj]
    have hPl : ∀ y ∈ (splitInr (chS.flatMap CTree.items)).getD j [], IsLeg y := by
      intro y hy
      rw [List.getD_eq_getElem?_getD] at hy
      cases hq : (splitInr (chS.flatMap CTree.items))[j]? with
      | none => rw [hq] at hy; simp at hy
      | some P => rw [hq] at hy; exact hpieces P (List.mem_of_getElem? hq) y hy
    have hxw : (w = x) ↔ j = 0 := by
      have hw : w = (S.S.left⁻¹ ^ (2 * j)) x := by
        rw [← hfw, hyj, pow_succ', Equiv.Perm.mul_apply]
        simp
      constructor
      · intro hwx
        by_contra hj0
        have hk : 2 * j - 1 < dsx.length := by omega
        have e₁ := cycle_getElem? h.cycle (2 * j - 1) hk
        rw [show 2 * j - 1 + 1 = 2 * j by omega, ← hw, hwx] at e₁
        exact (List.nodup_cons.mp h.cycle.nodup).1 (List.mem_of_getElem? e₁)
      · intro hj0
        rw [hw, hj0]
        simp
    by_cases hj0 : j = 0
    · have hwx : w = x := hxw.mpr hj0
      subst hwx hj0
      simp only [↓reduceIte]
      have hfl₃ : S₃.deco.fringeLegs (S.S.right w) = S.deco.fringeLegs (S.S.right w) ++
          (chS.take (graftCount chR)).flatMap CTree.legs := by
        show (S₃.fringes _).flatMap _ = _
        rw [h.fringes, Function.update_self, List.flatMap_append, List.flatMap_map]
        rfl
      rw [hfl₃]
      have hsplit : chS.flatMap CTree.items = (chS.take (graftCount chR)).flatMap CTree.items ++
          (chS.drop (graftCount chR)).flatMap CTree.items := by
        rw [← List.flatMap_append, List.take_append_drop]
      obtain ⟨s₀, ss, hs₁, hs₂⟩ := splitInr_head_legs (R := (chS.drop (graftCount chR)).flatMap CTree.items) hgraft
      have hP : (splitInr (chS.flatMap CTree.items)).getD 0 [] =
          (chS.take (graftCount chR)).flatMap CTree.items ++ s₀ := by
        rw [hsplit, hs₂]; rfl
      rw [hP] at hPl ⊢
      have hGl : ((chS.take (graftCount chR)).flatMap CTree.legs).map Sum.inl =
          (chS.take (graftCount chR)).flatMap CTree.items := by
        rw [← itemLegs_map_inl_of_legs hgraft]
        congr 1
        unfold itemLegs
        rw [List.filterMap_flatMap]
        exact List.flatMap_congr fun c _ => (CTree.legs_eq_items c)
      rw [List.drop_left, Decision.Even.Open.itemLegs_append, List.map_append, List.map_append, List.map_append,
        ← hGl, itemLegs_map_inl_of_legs (fun y hy => hPl y (List.mem_append_right _ hy)), hGl,
        itemLegs_map_inl_of_legs hgraft, List.append_assoc]
    · have hwx : w ≠ x := fun e' => hj0 (hxw.mp e')
      simp only [hj0, ↓reduceIte, List.drop_zero]
      rw [hfl _ (hright_ne w hwx), List.map_append, itemLegs_map_inl_of_legs hPl]

end SymPlGH.Paper.Section14Record
