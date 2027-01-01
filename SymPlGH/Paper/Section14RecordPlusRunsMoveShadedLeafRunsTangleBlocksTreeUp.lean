module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksTreePorts

/-!
# The occurrences in the ports of the items of a tree, back at the map of the tree (Lemma 14.40, (R3); Lemma 14.22)

**The fine ports `A` receive the occurrences of the coarse ports `A'` away from the places that `part` leaves
unpaired** (`UpOn`): every occurrence of a port of `A'` is an occurrence of a port of `A` at the same letters, or all
its letters stand at places that `part` pairs with none. The property concatenates (`UpOn.append`).

At a listed readout with absorbed crossings of the shape `cat (cat X^∨ Z) X` whose concatenations and first part are
not the node `q` (`ReadoutAvoid`), every occurrence of `q` in the dual port of the readout node is one in a port of the
target of its map, or stands at letters of the listed readout itself (`readout_outside`). So the ports of the target of
the map of a tree receive the occurrences of the ports of the duals of its items away from the places that
`mapTreePart` leaves unpaired (`upOn_mapTree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **The fine ports receive the occurrences of the coarse ports away from the unpaired places** (see the head of the
file). -/
def UpOn (Q : ℕ) (A A' : List (ℕ × Bool)) (part : ℕ → Option ℕ) : Prop :=
  ∀ L' w' R' kd', A' = L' ++ w' :: R' → kd' ∈ portOccs (Cat.plusProgram ws) Q w' →
    (∃ L w R kd, A = L ++ w :: R ∧ kd ∈ portOccs (Cat.plusProgram ws) Q w ∧
      ∀ p < Cat.qLen ws Q, Cat.pLen ws L + Cat.occPos ws Q kd p = Cat.pLen ws L' + Cat.occPos ws Q kd' p) ∨
    ∀ p < Cat.qLen ws Q, part (Cat.pLen ws L' + Cat.occPos ws Q kd' p) = none

theorem UpOn.refl (Q : ℕ) (A : List (ℕ × Bool)) (part : ℕ → Option ℕ) : UpOn Cat ws Q A A part :=
  fun L' w' R' kd' h hk => .inl ⟨L', w', R', kd', h, hk, fun _ _ => rfl⟩

theorem UpOn.append {Q : ℕ} {A₁ A₁' A₂ A₂' : List (ℕ × Bool)} {part₁ part₂ part : ℕ → Option ℕ}
    (h₁ : UpOn Cat ws Q A₁ A₁' part₁) (h₂ : UpOn Cat ws Q A₂ A₂' part₂) (hl : Cat.pLen ws A₁ = Cat.pLen ws A₁')
    (hp₁ : ∀ k, k < Cat.pLen ws A₁' → part₁ k = none → part k = none)
    (hp₂ : ∀ k, part₂ k = none → part (Cat.pLen ws A₁' + k) = none) :
    UpOn Cat ws Q (A₁ ++ A₂) (A₁' ++ A₂') part := by
  intro L' w' R' kd' h hk
  rcases List.append_eq_append_iff.mp h with ⟨a', hL, hB'⟩ | ⟨c', hA', hR⟩
  · rcases h₂ a' w' R' kd' hB' hk with ⟨L, w, R, kd, hA, hkd, hpos⟩ | hno
    · refine .inl ⟨A₁ ++ L, w, R, kd, by rw [hA]; simp, hkd, fun p hp => ?_⟩
      rw [hL, pLen_append, pLen_append, Nat.add_assoc, hpos p hp, hl, Nat.add_assoc]
    · refine .inr fun p hp => ?_
      rw [hL, pLen_append, Nat.add_assoc]; exact hp₂ _ (hno p hp)
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hA' hR
      rcases h₂ [] w' R' kd' hR.symm hk with ⟨L, w, R, kd, hA, hkd, hpos⟩ | hno
      · refine .inl ⟨A₁ ++ L, w, R, kd, by rw [hA]; simp, hkd, fun p hp => ?_⟩
        have := hpos p hp
        simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add] at this
        rw [pLen_append, Nat.add_assoc, ← hA', hl]
        simp only [PlusCatalogue.pLen] at this ⊢
        omega
      · refine .inr fun p hp => ?_
        have := hp₂ _ (hno p hp)
        simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add] at this
        rw [← hA']; exact this
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, -⟩ := hR
      rcases h₁ L' _ c'' kd' hA' hk with ⟨L, w, R, kd, hA, hkd, hpos⟩ | hno
      · exact .inl ⟨L, w, R ++ A₂, kd, by rw [hA]; simp, hkd, hpos⟩
      · refine .inr fun p hp => hp₁ _ ?_ (hno p hp)
        have hlt := runOccPos_lt Cat ws Q hk hp
        have e : Cat.pLen ws A₁' = Cat.pLen ws L' + Cat.plen ws w' + Cat.pLen ws c'' := by
          rw [hA', pLen_append, pLen_cons]; omega
        omega

theorem UpOn.mono {Q : ℕ} {A A' : List (ℕ × Bool)} {part part' : ℕ → Option ℕ} (h : UpOn Cat ws Q A A' part)
    (hp : ∀ k, part k = none → part' k = none) : UpOn Cat ws Q A A' part' := by
  intro L' w' R' kd' hW hk
  rcases h L' w' R' kd' hW hk with h1 | h2
  · exact .inl h1
  · exact .inr fun p hp' => hp _ (h2 p hp')

/-! ## The readouts -/

/-- **The concatenations and the first part of a readout with absorbed crossings are not the node `q`.** -/
def ReadoutAvoid (ws : WordProgram) (q : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | d + 1, p => p ≠ q ∧ ∀ a l x z, ws.getD p .empty = .cat a x → ws.getD a .empty = .cat l z →
      a ≠ q ∧ l ≠ q ∧ ReadoutAvoid ws q d z

variable (hFC : Cat.FlatCat) (hB : Backward ws) {q : ℕ} (hq : q < ws.length)
include hFC hB hq

theorem flat_mem_cat_cases {i a b : ℕ} (hi : i < ws.length) (h : ws.getD i .empty = .cat a b) (hiq : i ≠ q)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false)) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) ∨
    ∃ k₁ ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws b, false),
      kd = (k₁.1 + flen' Cat ws a, k₁.2) := by
  rw [(hFC ws hB i hi q hq).1 a b h, if_neg hiq] at hk
  simp only [List.nil_append, List.mem_append, List.mem_map] at hk
  rcases hk with hk | ⟨k₁, hk₁, rfl⟩
  · exact .inl hk
  · exact .inr ⟨k₁, hk₁, rfl⟩

theorem flat_mem_dual_cases {i j : ℕ} (hi : i < ws.length) (h : ws.getD i .empty = .dual j) (hiq : i ≠ q)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false)) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws j, true) := by
  rw [(hFC ws hB i hi q hq).2.1 j h, if_neg hiq] at hk
  simpa using hk

/-- **An occurrence in the dual port of a readout with absorbed crossings** is one in a port of the target of its map,
or stands at letters of the listed readout itself (see the head of the file). -/
theorem readout_outside (s : Bool) (k : ℕ) : ∀ (d p : ℕ), ReadoutCatShape ws d p → MapReadoutOK Cat ws s k d p →
    ReadoutAvoid ws q d p → UpOn Cat ws (Cat.flatAddr ws q) (readoutPorts Cat ws s k d p) [(Cat.flatAddr ws p, true)]
      (readoutPart Cat ws d p)
  | 0, p, _, _, _ => fun _ _ _ _ _ _ => .inr fun _ _ => rfl
  | d + 1, p, hsh, hok, hav => by
    intro L' w' R' kd' hW hk
    cases L' with
    | cons _ _ => simp at hW
    | nil =>
    simp only [List.nil_append, List.cons.injEq] at hW
    obtain ⟨rfl, -⟩ := hW
    obtain ⟨hp, a, l, x, z, h1, h2, h3, hsh'⟩ := hsh
    obtain ⟨x', z', hxz, hx, hok'⟩ := hok
    rw [readoutSplit_of_shape h1 h2] at hxz
    simp only [Option.some.injEq, Prod.mk.injEq] at hxz
    obtain ⟨rfl, rfl⟩ := hxz
    obtain ⟨hpq, hav'⟩ := hav
    obtain ⟨haq, hlq, hav''⟩ := hav' a l x z h1 h2
    obtain ⟨hap, hxp⟩ := backward_cat_getD hB hp h1
    have ha : a < ws.length := by omega
    obtain ⟨hla, hza⟩ := backward_cat_getD hB ha h2
    have hl : l < ws.length := by omega
    have hz : z < ws.length := by omega
    have ep : flen' Cat ws p = flen' Cat ws a + flen' Cat ws x := flen'_cat hB hp h1
    have ea : flen' Cat ws a = flen' Cat ws l + flen' Cat ws z := flen'_cat hB ha h2
    have el : flen' Cat ws l = flen' Cat ws x := by
      rcases h3 with h3 | h3
      · exact flen'_dual hB hl h3
      · exact (flen'_dual hB (by omega) h3).symm
    have hpx : ∀ b, Cat.plen ws (Cat.flatAddr ws x, b) = flen' Cat ws x := fun b => plen_flat_bLam x b
    have hports : readoutPorts Cat ws s k (d + 1) p = (Cat.flatAddr ws x, true) ::
        (readoutPorts Cat ws s k d z ++ [(Cat.flatAddr ws x, false)]) := by
      simp only [readoutPorts, readoutSplit_of_shape h1 h2]
    have hiL := readoutLen_eq_bLam s k hB d z hsh' hok'
    have hrl : readoutLen Cat ws d z = flen' Cat ws z := by rw [← pLen_readoutPorts s k d z hok', hiL]; rfl
    have hQx : ∀ {w'' : ℕ} {k₀ : ℕ × Bool},
        k₀ ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (w'', false) →
        k₀.1 + ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length ≤ ((Cat.plusProgram ws).word w'').length :=
      fun h => by
        have := occ_le Cat ws h
        simpa [PlusCatalogue.qLen, plen_eq] using this
    have hp0 : Cat.pLen ws ([] : List (ℕ × Bool)) = 0 := rfl
    rw [hp0]
    obtain ⟨k₀, hk₀, rfl⟩ := portOccs_unflip hk
    have hb0 := hQx hk₀
    rw [hports]
    rcases flat_mem_cat_cases hFC hB hq hp h1 hpq hk₀ with hka | ⟨k₁, hk₁, rfl⟩
    · rcases flat_mem_cat_cases hFC hB hq ha h2 haq hka with hkl | ⟨k₃, hk₃, rfl⟩
      · -- in the dual of the last crossing at the front of the node: the last crossing
        obtain ⟨k₂, hk₂, rfl⟩ : ∃ k₂ ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws x, false),
            k₀ = (((Cat.plusProgram ws).word (Cat.flatAddr ws x)).length - k₂.1 -
              ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length, !k₂.2) := by
          rcases h3 with h3 | h3
          · exact portOccs_unflip (flat_mem_dual_cases hFC hB hq hl h3 hlq hkl)
          · have hbl := hQx hkl
            refine ⟨_, flat_mem_dual hFC hB hq (by omega) h3 (portOccs_flip_true hkl), ?_⟩
            simp only [flen'] at el hbl ⊢
            ext
            · simp only; omega
            · simp
        have hb2 := hQx hk₂
        refine .inl ⟨(Cat.flatAddr ws x, true) :: readoutPorts Cat ws s k d z, (Cat.flatAddr ws x, false), [], k₂,
          by simp, hk₂, fun p' hp' => ?_⟩
        have hbz : Cat.bLam ws z = flen' Cat ws z := rfl
        rw [pLen_cons, hiL, hpx, hbz]
        simp only [flen'] at ep ea el hb0 hb2 ⊢
        unfold PlusCatalogue.occPos PlusCatalogue.qLen at *
        cases hr : k₂.2 <;> simp [hr] <;> omega
      · -- in the readout with the other crossings
        have hb3 := hQx hk₃
        have hin := portOccs_flip_true hk₃
        rcases readout_outside s k d z hsh' hok' hav'' [] _ [] _ rfl hin with ⟨L, w, R, kd, hA, hkd, hpos⟩ | hno
        · refine .inl ⟨(Cat.flatAddr ws x, true) :: L, w, R ++ [(Cat.flatAddr ws x, false)], kd,
            by rw [hA]; simp, hkd, fun p' hp' => ?_⟩
          have := hpos p' hp'
          rw [pLen_cons, hpx, Nat.add_assoc, this]
          simp only [flen'] at ep ea el hb0 hb3 ⊢
          unfold PlusCatalogue.occPos PlusCatalogue.qLen at *
          simp only [hp0, Nat.zero_add] at this ⊢
          cases hr : k₃.2 <;> simp [hr] <;> omega
        · refine .inr fun p' hp' => ?_
          have h' := hno p' hp'
          simp only [hp0, Nat.zero_add] at h' ⊢
          have hlt : Cat.occPos ws (Cat.flatAddr ws q)
              (((Cat.plusProgram ws).word (Cat.flatAddr ws z)).length - k₃.1 -
                ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length, !k₃.2) p' < flen' Cat ws z := by
            unfold PlusCatalogue.occPos PlusCatalogue.qLen at *; simp only [flen'] at hb3 ⊢
            cases hr : k₃.2 <;> simp [hr] <;> omega
          have e : Cat.occPos ws (Cat.flatAddr ws q)
              (((Cat.plusProgram ws).word (Cat.flatAddr ws p)).length - (k₃.1 + flen' Cat ws l) -
                ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length, !k₃.2) p' =
              Cat.bLam ws x + Cat.occPos ws (Cat.flatAddr ws q)
                (((Cat.plusProgram ws).word (Cat.flatAddr ws z)).length - k₃.1 -
                  ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length, !k₃.2) p' := by
            have hbx : Cat.bLam ws x = flen' Cat ws x := rfl
            rw [hbx]
            simp only [flen'] at ep ea el hb0 hb3 ⊢
            unfold PlusCatalogue.occPos PlusCatalogue.qLen at *
            cases hr : k₃.2 <;> simp [hr] <;> omega
          rw [e]
          simp only [readoutPart, readoutSplit_of_shape h1 h2]
          have hbx : Cat.bLam ws x = flen' Cat ws x := rfl
          rw [if_neg (by omega), if_pos (by rw [hrl]; omega), Nat.add_sub_cancel_left, h']
          rfl
    · -- in the last crossing at the end of the node: the dual of the last crossing, first
      have hb1 := hQx hk₁
      refine .inl ⟨[], (Cat.flatAddr ws x, true), readoutPorts Cat ws s k d z ++ [(Cat.flatAddr ws x, false)],
        _, rfl, portOccs_flip_true hk₁, fun p' hp' => ?_⟩
      rw [hp0]
      simp only [flen'] at ep ea el hb0 hb1 ⊢
      unfold PlusCatalogue.occPos PlusCatalogue.qLen at *
      cases hr : k₁.2 <;> simp [hr] <;> omega

mutual
/-- **The concatenations and first parts of the readouts of a tree are not the node `q`.** -/
def TreeAvoid (ws : WordProgram) (q : ℕ) : RTree → Prop
  | .equality cs => ForestAvoid ws q cs
  | .crossing _ _ _ c => TreeAvoid ws q c
  | .readout _ _ p d => ReadoutAvoid ws q d p
  | .corner _ => True

/-- The concatenations and first parts of the readouts of a forest are not the node `q`. -/
def ForestAvoid (ws : WordProgram) (q : ℕ) : RForest → Prop
  | .nil => True
  | .cons t rest => TreeAvoid ws q t ∧ ForestAvoid ws q rest
end

mutual
/-- **The ports of the target of the map of a tree receive the occurrences of the ports of the duals of its items away
from the places that `mapTreePart` leaves unpaired.** -/
theorem upOn_mapTree (s : Bool) : ∀ (t : RTree) (l : List Item), t.items = some l → TreeOK Cat ws s t →
    TreeCatShape ws t → TreeAvoid ws q t →
    UpOn Cat ws (Cat.flatAddr ws q) (mapTreePorts Cat ws s t) (Cat.ports ws (dualItems l)) (mapTreePart Cat ws t)
  | .equality cs, l, h, hok, hsh, hav => upOn_mapForest s cs l h hok hsh hav
  | .crossing _ p inv c, l, h, hok, hsh, hav => by
    simp only [RTree.items, Option.map_eq_some_iff] at h
    obtain ⟨lc, hlc, rfl⟩ := h
    have ih := upOn_mapTree s c lc hlc hok.2 hsh hav
    have hL := (portMap_mapTree hFC hB hq s c lc hlc hok.2 hsh).2
    have hLc := pLen_mapTreePorts s c hok.2
    have key : ∀ (Y Yd : ℕ × Bool), Cat.plen ws Y = Cat.bLam ws p →
        UpOn Cat ws (Cat.flatAddr ws q) ([Y] ++ (mapTreePorts Cat ws s c ++ [Yd]))
          ([Y] ++ (Cat.ports ws (dualItems lc) ++ [Yd])) (mapTreePart Cat ws (.crossing 0 p inv c)) := by
      intro Y Yd hY
      refine UpOn.append (part₁ := fun _ => some 0) (part₂ := fun k => mapTreePart Cat ws (.crossing 0 p inv c)
        (Cat.pLen ws [Y] + k)) (UpOn.refl _ _ _) ?_ rfl (fun _ _ h => by simp at h) (fun _ h => h)
      refine UpOn.append (part₂ := fun _ => some 0) ih (UpOn.refl _ _ _) hL (fun k hk hn => ?_)
        (fun _ h => by simp at h)
      have hp1 : Cat.pLen ws [Y] = Cat.bLam ws p := by simp [PlusCatalogue.pLen, hY]
      simp only [mapTreePart, crossPart, hp1]
      rw [← hL, hLc] at hk
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hn]; rfl
    cases inv
    · have e : Cat.ports ws (dualItems (Item.node p true :: lc ++ [Item.node p false])) =
          [(Cat.flatAddr ws p, true)] ++ (Cat.ports ws (dualItems lc) ++ [(Cat.flatAddr ws p, false)]) := by
        simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_append]
      simp only [Bool.false_eq_true, ↓reduceIte, mapTreePorts, e]
      exact (key _ _ (plen_flat_bLam p true)).mono fun k h => by simpa [mapTreePart] using h
    · have e : Cat.ports ws (dualItems (Item.node p false :: lc ++ [Item.node p true])) =
          [(Cat.flatAddr ws p, false)] ++ (Cat.ports ws (dualItems lc) ++ [(Cat.flatAddr ws p, true)]) := by
        simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_append]
      simp only [↓reduceIte, mapTreePorts, e]
      exact (key _ _ (plen_flat_bLam p false)).mono fun k h => by simpa [mapTreePart] using h
  | .readout _ k p d, l, h, hok, hsh, hav => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h
    have e : Cat.ports ws (dualItems [Item.node p false]) = [(Cat.flatAddr ws p, true)] := by
      simp [dualItems, Item.dual, PlusCatalogue.ports, PlusCatalogue.itemPorts]
    simp only [mapTreePorts, e]
    exact (readout_outside hFC hB hq s k d p hsh hok hav).mono fun _ h => by simpa [mapTreePart] using h
  | .corner _, l, h, _, _, _ => by simp [RTree.items] at h

theorem upOn_mapForest (s : Bool) : ∀ (cs : RForest) (l : List Item), cs.items = some l → ForestOK Cat ws s cs →
    ForestCatShape ws cs → ForestAvoid ws q cs →
    UpOn Cat ws (Cat.flatAddr ws q) (mapForestPorts Cat ws s cs) (Cat.ports ws (dualItems l)) (mapForestPart Cat ws cs)
  | .nil, l, h, _, _, _ => by
    simp only [RForest.items, Option.some.injEq] at h
    subst h
    exact UpOn.refl _ _ _
  | .cons t .nil, l, h, hok, hsh, hav => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at h
    obtain ⟨lt, hlt, rfl⟩ := h
    rw [List.append_nil]
    refine (upOn_mapTree s t lt hlt hok.1 hsh.1 hav.1).mono fun k h => ?_
    simp [mapForestPart, mapForestLen, h]
  | .cons t (.cons t' r'), l, h, hok, hsh, hav => by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨lt, hlt, lr, hlr, rfl⟩ := h
    have hlr' : (RForest.cons t' r').items = some lr := by
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]; exact hlr
    have hR := upOn_mapForest s (.cons t' r') lr hlr' hok.2 hsh.2 hav.2
    have hT := upOn_mapTree s t lt hlt hok.1 hsh.1 hav.1
    have hRl := (portMap_mapForest hFC hB hq s (.cons t' r') lr hlr' hok.2 hsh.2).2
    have hRL := pLen_mapForestPorts s (.cons t' r') hok.2
    have e : Cat.ports ws (dualItems (lt ++ lr)) = Cat.ports ws (dualItems lr) ++ Cat.ports ws (dualItems lt) := by
      simp [dualItems, PlusCatalogue.ports, List.flatMap_append]
    simp only [mapForestPorts, e]
    refine UpOn.append hR hT hRl (fun k hk hn => ?_) (fun k hn => ?_)
    · rw [← hRl, hRL] at hk
      simp only [mapForestPart] at hn ⊢
      rw [if_pos hk]; exact hn
    · simp only [mapForestPart]
      rw [← hRl, hRL, if_neg (by omega), Nat.add_sub_cancel_left, hn]; rfl
end

end SymPlGH.Paper.Section14Record
