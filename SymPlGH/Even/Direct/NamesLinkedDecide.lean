module

public import SymPlGH.Even.Direct.DrawingDisk

/-!
# Deciding whether two names are joined through nodes, and the split of an interior into disks

See Theorem 14.10 and Lemma 14.23. Whether a name `b` is joined to a name `a`
through the nodes `O` (`NamesLinked`) is decided by closing `{a}` under the nodes of `O` (`linkRound`, `linkReach`):
every round stays among the names of `O` and `a`, so the closure is stable after as many rounds as there are such
names (`linkReach_stable`), and a stable set of names reached from `a` holds every name joined to `a`
(`namesLinked_iff`). This gives `NamesLinked` a decision procedure (an instance of `DecidableRel`), so the parts of
the interior of a chord joined to a lead, `linkedPart`, `unlinkedPart`, `linkedNames`, `unlinkedNames`, are functions
of the nodes. Nodes attached to two leads form one disk on both, the leads joined through them, or the disk
`linkedPart` on the first lead beside the disk `unlinkedPart` on the second (`Macro.disks_of_attached_ports`,
`Macro.disks_of_attached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-! ## The decision -/

/-- **One round of the closure of a set of names through the nodes `O`**: the names read by a node that reads a name
of the set. -/
def linkRound (O : List MacroVertex) (S : Finset ℕ) : Finset ℕ :=
  S ∪ ((O.filter fun v => v.2.any fun p => decide (p.1 ∈ S)).flatMap fun v => v.2.map Prod.fst).toFinset

/-- The names reached from `a` through the nodes `O` in `k` rounds. -/
def linkReach (O : List MacroVertex) (a : ℕ) : ℕ → Finset ℕ
  | 0 => {a}
  | k + 1 => linkRound O (linkReach O a k)

/-- The names of the nodes `O` and the name `a`. -/
def linkUniverse (O : List MacroVertex) (a : ℕ) : Finset ℕ :=
  insert a (O.flatMap fun v => v.2.map Prod.fst).toFinset

/-- A name is reached in one link round when it is in `S` or on a node meeting `S`. -/
theorem mem_linkRound {O : List MacroVertex} {S : Finset ℕ} {n : ℕ} :
    n ∈ linkRound O S ↔ n ∈ S ∨ ∃ v ∈ O, (∃ p ∈ v.2, p.1 ∈ S) ∧ n ∈ v.2.map Prod.fst := by
  unfold linkRound
  rw [Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro (h | ⟨v, hv, hn⟩)
    · exact Or.inl h
    · obtain ⟨hvO, hany⟩ := List.mem_filter.mp hv
      obtain ⟨p, hp, hpS⟩ := List.any_eq_true.mp hany
      exact Or.inr ⟨v, hvO, ⟨p, hp, of_decide_eq_true hpS⟩, hn⟩
  · rintro (h | ⟨v, hvO, ⟨p, hp, hpS⟩, hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, List.mem_filter.mpr ⟨hvO, List.any_eq_true.mpr ⟨p, hp, decide_eq_true hpS⟩⟩, hn⟩

/-- Every name reached from `a` is joined to `a`. -/
theorem linkReach_sound (O : List MacroVertex) (a : ℕ) : ∀ k n, n ∈ linkReach O a k → NamesLinked O a n
  | 0, n, h => by
    rw [linkReach, Finset.mem_singleton] at h
    subst h
    exact .refl
  | k + 1, n, h => by
    rcases mem_linkRound.mp h with h | ⟨v, hv, ⟨p, hp, hpS⟩, hn⟩
    · exact linkReach_sound O a k n h
    · exact (linkReach_sound O a k p.1 hpS).tail ⟨v, hv, List.mem_map_of_mem hp, hn⟩

/-- The reached names lie in the link universe. -/
theorem linkReach_sub (O : List MacroVertex) (a : ℕ) : ∀ k, linkReach O a k ⊆ linkUniverse O a
  | 0 => Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  | k + 1 => by
    intro n hn
    rcases mem_linkRound.mp hn with h | ⟨v, hv, -, hn⟩
    · exact linkReach_sub O a k h
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, hn⟩))

/-- The reached names grow with the rounds. -/
theorem linkReach_mono (O : List MacroVertex) (a k : ℕ) : linkReach O a k ⊆ linkReach O a (k + 1) := by
  show linkReach O a k ⊆ linkReach O a k ∪ _
  exact Finset.subset_union_left

/-- **The closure is stable within as many rounds as there are names.** -/
theorem linkReach_stable (O : List MacroVertex) (a : ℕ) :
    ∃ k ≤ (linkUniverse O a).card, linkReach O a (k + 1) = linkReach O a k := by
  by_contra h₀
  have h : ∀ k ≤ (linkUniverse O a).card, linkReach O a (k + 1) ≠ linkReach O a k :=
    fun k hk e => h₀ ⟨k, hk, e⟩
  have grow : ∀ k, k ≤ (linkUniverse O a).card + 1 → k + 1 ≤ (linkReach O a k).card := by
    intro k
    induction k with
    | zero => intro _; simp [linkReach]
    | succ k ih =>
      intro hk
      have lt : (linkReach O a k).card < (linkReach O a (k + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨linkReach_mono O a k, (h k (by omega)).symm⟩)
      have := ih (by omega)
      omega
  have big := grow ((linkUniverse O a).card + 1) le_rfl
  have small := Finset.card_le_card (linkReach_sub O a ((linkUniverse O a).card + 1))
  omega

/-- **A name is joined to `a` through `O` exactly when the closure of `{a}` reaches it.** -/
theorem namesLinked_iff (O : List MacroVertex) (a b : ℕ) :
    NamesLinked O a b ↔ b ∈ linkReach O a (linkUniverse O a).card := by
  refine ⟨fun h => ?_, linkReach_sound O a _ b⟩
  obtain ⟨k, hk, fix⟩ := linkReach_stable O a
  have stay : ∀ i, linkReach O a (k + i) = linkReach O a k := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      show linkRound O (linkReach O a (k + i)) = linkReach O a k
      rw [ih]
      exact fix
  have fixN : linkRound O (linkReach O a (linkUniverse O a).card) = linkReach O a (linkUniverse O a).card := by
    show linkReach O a ((linkUniverse O a).card + 1) = linkReach O a (linkUniverse O a).card
    have e₁ := stay ((linkUniverse O a).card + 1 - k)
    have e₂ := stay ((linkUniverse O a).card - k)
    rw [show k + ((linkUniverse O a).card + 1 - k) = (linkUniverse O a).card + 1 by omega] at e₁
    rw [show k + ((linkUniverse O a).card - k) = (linkUniverse O a).card by omega] at e₂
    rw [e₁, e₂]
  have aIn : ∀ j, a ∈ linkReach O a j := by
    intro j
    induction j with
    | zero => exact Finset.mem_singleton_self a
    | succ j ih => exact linkReach_mono O a j ih
  induction h with
  | refl => exact aIn _
  | tail _ hstep ih =>
    obtain ⟨v, hv, hn, hn'⟩ := hstep
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    rw [← fixN]
    exact mem_linkRound.mpr (Or.inr ⟨v, hv, ⟨p, hp, ih⟩, hn'⟩)

/-- **Whether two names are joined through the nodes `O` is decided by the closure of the first.** -/
instance (O : List MacroVertex) : DecidableRel (NamesLinked O) := fun a b =>
  decidable_of_iff _ (namesLinked_iff O a b).symm

/-! ## The parts of an interior joined to a lead -/

/-- The nodes of `O` with a ribbon joined to `u` through `O`. -/
def linkedPart (O : List MacroVertex) (u : ℕ) : List MacroVertex :=
  O.filter fun v => decide (∃ q ∈ v.2, NamesLinked O u q.1)

/-- The other nodes of `O`. -/
def unlinkedPart (O : List MacroVertex) (u : ℕ) : List MacroVertex :=
  O.filter fun v => !decide (∃ q ∈ v.2, NamesLinked O u q.1)

/-- The names of `IO` joined to `u` through `O`. -/
def linkedNames (IO : List ℕ) (O : List MacroVertex) (u : ℕ) : List ℕ :=
  IO.filter fun e => decide (NamesLinked O u e)

/-- The other names of `IO`. -/
def unlinkedNames (IO : List ℕ) (O : List MacroVertex) (u : ℕ) : List ℕ :=
  IO.filter fun e => !decide (NamesLinked O u e)

/-- **The old nodes attached to two leads form one disk on both or two disks, one on each**
(Theorem 14.10 and Lemma 14.23).
Nodes `O` of a plane drawing whose ribbons are the internal ribbons `IO` (twice) and the leads `u`, `w` (once),
every node joined to `u` or to `w` through the ribbons of `O`, with `w` joined to `u` through the other nodes `C`:
when `w` is joined to `u` through `O` the nodes are a disk on `u`, `w`; otherwise the nodes joined to `u`
(`linkedPart`) are a disk on `u` and the others (`unlinkedPart`) a disk on `w`, the internal ribbons joined to `u`
(`linkedNames`) read twice by the first and the others (`unlinkedNames`) by the second. -/
theorem Macro.disks_of_attached_ports (m : Macro) (wf : m.WellFormed) (planar : m.toMap.IsPlanar)
    {O C : List MacroVertex} (hn : m.2.2.Perm (O ++ C)) {IO : List ℕ} {u w : ℕ}
    (ports : (Direct.portList O).Perm (IO ++ (IO ++ [u, w]))) (nd : (IO ++ [u, w]).Nodup)
    (attached : ∀ v ∈ O, ∃ q ∈ v.2, NamesLinked O u q.1 ∨ NamesLinked O w q.1) (outside : NamesLinked C u w) :
    (NamesLinked O u w ∧ DiskOn O [u, w]) ∨
      (¬ NamesLinked O u w ∧ O.Perm (linkedPart O u ++ unlinkedPart O u) ∧
        IO.Perm (linkedNames IO O u ++ unlinkedNames IO O u) ∧
        (Direct.portList (linkedPart O u)).Perm (linkedNames IO O u ++ (linkedNames IO O u ++ [u])) ∧
        (Direct.portList (unlinkedPart O u)).Perm (unlinkedNames IO O u ++ (unlinkedNames IO O u ++ [w])) ∧
        DiskOn (linkedPart O u) [u] ∧ DiskOn (unlinkedPart O u) [w]) := by
  have step : ∀ v ∈ O, ∀ q ∈ v.2, ∀ q' ∈ v.2, ∀ a, NamesLinked O a q.1 → NamesLinked O a q'.1 :=
    fun v hv q hq q' hq' a h => h.tail ⟨v, hv, List.mem_map_of_mem hq, List.mem_map_of_mem hq'⟩
  by_cases hl : NamesLinked O u w
  · left
    refine ⟨hl, Macro.diskOn_of_isPlanar m wf planar hn (bs := [w]) ports nd (by simp) (fun v hv => ?_)
      (fun b hb => by rw [List.mem_singleton.mp hb]; exact outside)⟩
    obtain ⟨q, hq, hu | hw⟩ := attached v hv
    · exact ⟨q, hq, hu⟩
    · exact ⟨q, hq, hl.trans hw⟩
  · right
    have uNotW : ∀ e, NamesLinked O u e → NamesLinked O w e → False := fun e h₁ h₂ => hl (h₁.trans h₂.symm)
    set Ou := linkedPart O u with hOu
    set Ow := unlinkedPart O u with hOw
    have split : (Ou ++ Ow).Perm O := List.filter_append_perm _ _
    have memU : ∀ v, v ∈ Ou ↔ v ∈ O ∧ ∃ q ∈ v.2, NamesLinked O u q.1 := fun v => by simp [hOu, linkedPart]
    have memW : ∀ v, v ∈ Ow ↔ v ∈ O ∧ ¬ ∃ q ∈ v.2, NamesLinked O u q.1 := fun v => by simp [hOw, unlinkedPart]
    -- the names read in the two parts
    have cntU : ∀ e, (Direct.portList Ou).count e = if NamesLinked O u e then (Direct.portList O).count e else 0 := by
      intro e
      have total : (Direct.portList O).count e = (Direct.portList Ou).count e + (Direct.portList Ow).count e := by
        rw [← List.count_append]
        unfold Direct.portList
        rw [← List.flatMap_append]
        exact (split.flatMap_right _).count_eq e |>.symm
      split_ifs with he
      · have : (Direct.portList Ow).count e = 0 := by
          refine List.count_eq_zero.mpr fun h => ?_
          obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp h
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hev
          exact ((memW v).mp hv).2 ⟨q, hq, he⟩
        omega
      · refine List.count_eq_zero.mpr fun h => ?_
        obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp h
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hev
        obtain ⟨hvO, q', hq', hl'⟩ := (memU v).mp hv
        exact he (step v hvO q' hq' q hq u hl')
    have cntW : ∀ e, (Direct.portList Ow).count e = if NamesLinked O u e then 0 else (Direct.portList O).count e := by
      intro e
      have total : (Direct.portList O).count e = (Direct.portList Ou).count e + (Direct.portList Ow).count e := by
        rw [← List.count_append]
        unfold Direct.portList
        rw [← List.flatMap_append]
        exact (split.flatMap_right _).count_eq e |>.symm
      have := cntU e
      split_ifs at this ⊢ <;> omega
    have ndIO := (List.nodup_append.mp nd).1
    have disIO : ∀ e ∈ IO, e ∉ [u, w] := fun e h h' => (List.nodup_append.mp nd).2.2 e h e h' rfl
    have uw : u ≠ w := fun e => hl (e ▸ .refl)
    set IOu := linkedNames IO O u with hIOu
    set IOw := unlinkedNames IO O u with hIOw
    have cIO : ∀ e, (IO ++ (IO ++ [u, w])).count e = 2 * IO.count e + (if e = u then 1 else 0) +
        (if e = w then 1 else 0) := by
      intro e; simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have cL : ∀ (L : List ℕ) (x e : ℕ), (L ++ (L ++ [x])).count e = 2 * L.count e + (if e = x then 1 else 0) := by
      intro L x e; simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have portsU : (Direct.portList Ou).Perm (IOu ++ (IOu ++ [u])) := by
      rw [List.perm_iff_count]; intro e
      rw [cntU, List.perm_iff_count.mp ports e, cIO, cL]
      by_cases he : NamesLinked O u e
      · have ew : e ≠ w := fun h => uNotW e he (h ▸ .refl)
        have c₁ : IOu.count e = IO.count e := by rw [hIOu, linkedNames, List.count_filter]; simp [he]
        simp only [he, ew, c₁, ↓reduceIte]
        omega
      · have eu : e ≠ u := fun h => he (h ▸ .refl)
        have c₁ : IOu.count e = 0 := by rw [List.count_eq_zero, hIOu, linkedNames, List.mem_filter]; simp [he]
        simp only [he, eu, c₁, ↓reduceIte]
    have portsW : (Direct.portList Ow).Perm (IOw ++ (IOw ++ [w])) := by
      rw [List.perm_iff_count]; intro e
      rw [cntW, List.perm_iff_count.mp ports e, cIO, cL]
      by_cases he : NamesLinked O u e
      · have ew : e ≠ w := fun h => uNotW e he (h ▸ .refl)
        have c₁ : IOw.count e = 0 := by rw [List.count_eq_zero, hIOw, unlinkedNames, List.mem_filter]; simp [he]
        simp only [he, ew, c₁, ↓reduceIte]
      · have eu : e ≠ u := fun h => he (h ▸ .refl)
        have c₁ : IOw.count e = IO.count e := by rw [hIOw, unlinkedNames, List.count_filter]; simp [he]
        simp only [he, eu, c₁, ↓reduceIte]
        omega
    refine ⟨hl, split.symm, (List.filter_append_perm _ _).symm, portsU, portsW, ?_, ?_⟩
    · refine Macro.diskOn_of_isPlanar m wf planar (C := Ow ++ C) (bs := []) ?_ portsU ?_ (by simp) ?_
        (fun b hb => absurd hb List.not_mem_nil)
      · exact hn.trans ((split.symm.append_right C).trans (by simp))
      · refine List.nodup_append.mpr ⟨ndIO.filter _, by simp, fun e he e' he' ee => ?_⟩
        subst ee
        rw [List.mem_singleton] at he'
        exact disIO e (List.mem_filter.mp he).1 (by simp [he'])
      · intro v hv
        obtain ⟨hvO, q, hq, hlq⟩ := (memU v).mp hv
        refine ⟨q, hq, (NamesLinked.restrict (NamesLinked O u) .refl (fun v' hv' q₁ hq₁ q₂ hq₂ h₁ =>
          step v' hv' q₁ hq₁ q₂ hq₂ u h₁) (fun v' hv' h => (memU v').mpr ⟨hv', h⟩) hlq).1⟩
    · refine Macro.diskOn_of_isPlanar m wf planar (C := Ou ++ C) (bs := []) ?_ portsW ?_ (by simp) ?_
        (fun b hb => absurd hb List.not_mem_nil)
      · refine hn.trans ((split.symm.append_right C).trans ?_)
        rw [List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _
      · refine List.nodup_append.mpr ⟨ndIO.filter _, by simp, fun e he e' he' ee => ?_⟩
        subst ee
        rw [List.mem_singleton] at he'
        exact disIO e (List.mem_filter.mp he).1 (by simp [he'])
      · intro v hv
        obtain ⟨hvO, hnot⟩ := (memW v).mp hv
        obtain ⟨q, hq, hu | hw⟩ := attached v hvO
        · exact absurd ⟨q, hq, hu⟩ hnot
        · refine ⟨q, hq, (NamesLinked.restrict (fun e => NamesLinked O w e) .refl
            (fun v' hv' q₁ hq₁ q₂ hq₂ h₁ => step v' hv' q₁ hq₁ q₂ hq₂ w h₁) (fun v' hv' h => ?_) hw).1⟩
          refine (memW v').mpr ⟨hv', fun ⟨q', hq', hu'⟩ => ?_⟩
          obtain ⟨q₀, hq₀, hw₀⟩ := h
          exact uNotW q₀.1 (step v' hv' q' hq' q₀ hq₀ u hu') hw₀

end SymPlGH.Record.Direct
