module

public import SymPlGH.Paper.Section14PlusStringLayout

/-!
# The sets of the classes reached denote the layout, from the names and slots that are read (proof of Lemma 14.36)

The members of the sets of the classes reached (`clsDefs`) read the name of a leaf only at the leaves of the program
and the bijection of a slot only at the slots with a child. So they denote the relations of a family
(`clsDefs_denotesAt_read`) when the family is, at the indices of the names of the leaves and of the bijections of the
valid slots, the sets of their values, and at the member of every key the set of the classes reached.

In the layout of the list of the fold, for names of any finite type `Nm` with an injective code in the labels, the
index of the set `{a • ν_Y = x}` is that of the value `code (a⁻¹ • x)` of the label key at `posName Y`
(`layoutNameIdxC`), and the members denote the relations of the layout at the second part
(`clsDefs_denotesAt_layoutC`), when the positions and the maps of the label keys of the names and of the slots are
given at the leaves and the valid slots only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

section Read

theorem slotChild_cat_left {D : RibbonDiagram} {Y Y₁ Y₂ : ℕ} (hY : D.progNode Y = .cat Y₁ Y₂) (h : Y₁ < Y) :
    D.slotChild Y 0 = some Y₁ := by
  simp [RibbonDiagram.slotChild, hY, h]

theorem slotChild_cat_right {D : RibbonDiagram} {Y Y₁ Y₂ : ℕ} (hY : D.progNode Y = .cat Y₁ Y₂) (h : Y₂ < Y) :
    D.slotChild Y 1 = some Y₂ := by
  simp [RibbonDiagram.slotChild, hY, h]

theorem slotChild_dual {D : RibbonDiagram} {Y Y₁ : ℕ} (hY : D.progNode Y = .dual Y₁) (h : Y₁ < Y) :
    D.slotChild Y 0 = some Y₁ := by
  simp [RibbonDiagram.slotChild, hY, h]

variable {D : RibbonDiagram} {n d r : ℕ} {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [SMul G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  {F : StringReach D (Fin n → Fin d) Ω K G Nm Off} {nameIdx : ℕ → G → Nm → ℕ} {bIdx : ℕ → ℕ → ℕ → G → ℕ}

/-- **The members of the sets of the classes reached denote them** (the field `denCls`), when the family is the set of
the values of the names at the leaves `Y < N` of the program and of the bijections at their valid slots (`hname`, `hb`,
before `base`), and at the member of every key of a node `Y < N` the set of the classes reached from a reached
summand (`hrel`). -/
theorem clsDefs_denotesAt_read
    (M : F.StringMatch)
    {dom : (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin r} {rel : ℕ → (Fin n → Fin d) → Prop}
    {base N : ℕ}
    (hnameLt : ∀ Y < N, D.progNode Y = .leaf → ∀ a x, nameIdx Y a x < base)
    (hbLt : ∀ Y < N, ∀ c ch, D.slotChild Y c = some ch → ∀ a, bIdx Y c ch a < base)
    (hname : ∀ Y < N, D.progNode Y = .leaf → ∀ a x z, rel (nameIdx Y a x) z ↔ dom z ∧ a • F.nu Y z = x)
    (hb : ∀ Y < N, ∀ c ch, D.slotChild Y c = some ch → ∀ a z,
      rel (bIdx Y c ch a) z ↔ dom z ∧ D.bSlot (F.lv z) Y c ch = a)
    (hrel : ∀ Y < N, ∀ κ : ClsKey F, ∀ z, rel (clsKeyIdx F base Y κ) z ↔
      F.station κ.2.1 κ.2.2.1 ∧ F.stringSet dom Y κ.1 κ.2.1 κ.2.2.1
        κ.2.2.2 z) :
    DenotesAt dom lab base (clsDefs (r := r) F nameIdx bIdx base N) rel := by
  have hM : 0 < clsKeyCount F := clsKeyCount_pos F
  have hget : ∀ i (h : i < (clsDefs (r := r) F nameIdx bIdx base N).length),
      (clsDefs (r := r) F nameIdx bIdx base N)[i] =
        (clsPieces F nameIdx bIdx base (i / clsKeyCount F)
          ((clsKeyEquiv F).symm ⟨i % clsKeyCount F, Nat.mod_lt _ hM⟩), none) := by
    intro i h
    simp [clsDefs]
  have hlen := length_clsDefs (r := r) F nameIdx bIdx base N
  have hYlt : ∀ i (h : i < (clsDefs (r := r) F nameIdx bIdx base N).length), i / clsKeyCount F < N := fun i h => by
    rw [hlen] at h
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h _ z => ?_, fun i h ref href => ?_⟩
  · -- every piece names earlier members and no base relation
    rw [hget i h] at hpc
    set Y := i / clsKeyCount F
    set κ := (clsKeyEquiv F).symm ⟨i % clsKeyCount F, Nat.mod_lt _ hM⟩
    have hidx : clsKeyIdx F base Y κ = base + i := clsKeyIdx_of F base hM
    have child : ∀ Y' < Y, ∀ κ', clsKeyIdx F base Y' κ' < base + i := fun Y' hY' κ' =>
      hidx ▸ clsKeyIdx_lt F base hY' κ κ'
    have hYN : Y < N := hYlt i h
    unfold clsPieces at hpc
    by_cases hr : F.station κ.2.1 κ.2.2.1
    · simp only [hr, ↓reduceIte] at hpc
      cases hY : D.progNode Y with
      | leaf =>
          simp only [hY] at hpc
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp hpc
          refine ⟨rfl, fun j hj => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          subst hj; have := hnameLt Y hYN hY κ.1 x; omega
      | cat Y₁ Y₂ =>
          simp only [hY] at hpc
          by_cases hl : Y₁ < Y ∧ Y₂ < Y
          · simp only [hl, and_self, ↓reduceIte] at hpc
            obtain ⟨t, -, rfl⟩ := List.mem_map.mp hpc
            refine ⟨rfl, fun j hj => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl
            · have := hbLt Y hYN 0 Y₁ (slotChild_cat_left hY hl.1) t.1; omega
            · have := hbLt Y hYN 1 Y₂ (slotChild_cat_right hY hl.2) t.2.1; omega
            · exact child Y₂ hl.2 _
            · exact child Y₁ hl.1 _
          · simp only [hl, ↓reduceIte] at hpc
            by_cases hd : Y₁ < Y ∧ Y₂ = Y
            · simp only [hd, and_self, ↓reduceIte] at hpc
              obtain ⟨a₁, -, rfl⟩ := List.mem_map.mp hpc
              refine ⟨rfl, fun j hj => ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl
              · have := hbLt Y hYN 0 Y₁ (slotChild_cat_left hY hd.1) a₁; omega
              · exact child Y₁ hd.1 _
            simp only [hd, ↓reduceIte] at hpc
            split_ifs at hpc
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc; subst hpc; exact ⟨rfl, by simp⟩
            · simp at hpc
      | dual Y₁ =>
          simp only [hY] at hpc
          by_cases hl : Y₁ < Y
          · simp only [hl, ↓reduceIte] at hpc
            split_ifs at hpc
            swap
            · simp at hpc
            obtain ⟨a', -, rfl⟩ := List.mem_map.mp hpc
            refine ⟨rfl, fun j hj => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl
            · have := hbLt Y hYN 0 Y₁ (slotChild_dual hY hl) a'; omega
            · exact child Y₁ hl _
          · simp only [hl, ↓reduceIte] at hpc
            split_ifs at hpc
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc; subst hpc; exact ⟨rfl, by simp⟩
            · simp at hpc
      | empty =>
          simp only [hY] at hpc
          split_ifs at hpc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc; subst hpc; exact ⟨rfl, by simp⟩
          · simp at hpc
    · simp [hr] at hpc
  · rw [hget i h] at href
    simp at href
  · -- the union identity
    rw [hget i h]
    set Y := i / clsKeyCount F
    set κ := (clsKeyEquiv F).symm ⟨i % clsKeyCount F, Nat.mod_lt _ hM⟩
    have hidx : clsKeyIdx F base Y κ = base + i := clsKeyIdx_of F base hM
    have hYN : Y < N := by
      rw [hlen] at h
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    rw [← hidx, hrel Y hYN κ z]
    obtain ⟨a, ς, ω, H⟩ := κ
    simp only
    have hrelR : ∀ Y' < N, ∀ κ' : ClsKey F, F.station κ'.2.1 κ'.2.2.1 →
        (rel (clsKeyIdx F base Y' κ') z ↔
          F.stringSet dom Y' κ'.1 κ'.2.1 κ'.2.2.1 κ'.2.2.2 z) := fun Y' hY' κ' hr' =>
      (hrel Y' hY' κ' z).trans ⟨fun h => h.2, fun h => ⟨hr', h⟩⟩
    by_cases hr : F.station ς ω
    · unfold clsPieces
      simp only [hr, ↓reduceIte, true_and]
      cases hY : D.progNode Y with
      | leaf =>
          rw [StringReach.stringSet_leaf dom hY]
          constructor
          · rintro ⟨hd, x, hx, hxe⟩
            refine ⟨hd, _, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
              decide_eq_true hx⟩, rfl⟩, fun j hj => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            subst hj
            exact (hname Y hYN hY _ _ z).mpr ⟨hd, hxe⟩
          · rintro ⟨hd, pc, hpc, hall⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpc
            have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hall
            exact ⟨hd, x, hx', ((hname Y hYN hY _ _ z).mp hall).2⟩
      | cat Y₁ Y₂ =>
          by_cases hl : Y₁ < Y ∧ Y₂ < Y
          · simp only [hl, and_self, ↓reduceIte]
            rw [StringReach.stringSet_cat dom hY hl.1 hl.2]
            have h₁N : Y₁ < N := lt_trans hl.1 hYN
            have h₂N : Y₂ < N := lt_trans hl.2 hYN
            have hrep : ∀ H', F.Attained (F.offR Y₂ ς) H' → F.station (F.offR Y₂ ς) (F.rep (F.offR Y₂ ς) H') := by
              rintro H' ⟨ω', hω', rfl⟩
              exact (M.rep _ _ hω').1
            constructor
            · rintro ⟨a₁, a₂, H', e₁, e₂, hs₂, hs₁⟩
              have hat : F.Attained (F.offR Y₂ ς) H' := by
                refine ⟨_, M.staCat Y Y₁ Y₂ a z ς ω hY hl.1 hl.2 hr, ?_⟩
                rw [← hs₂.2, StringReach.reach_spec M Y₂ _ z ς ω hr, e₂]
              refine ⟨hs₂.1, _, List.mem_map.mpr ⟨(a₁, a₂, H'), List.mem_filter.mpr
                ⟨Finset.mem_toList.mpr (Finset.mem_univ _), decide_eq_true hat⟩, rfl⟩, fun j hj => ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl | rfl | rfl
              · exact (hb Y hYN 0 Y₁ (slotChild_cat_left hY hl.1) _ z).mpr ⟨hs₂.1, e₁⟩
              · exact (hb Y hYN 1 Y₂ (slotChild_cat_right hY hl.2) _ z).mpr ⟨hs₂.1, e₂⟩
              · exact (hrelR Y₂ h₂N _ hr).mpr hs₂
              · exact (hrelR Y₁ h₁N _ (hrep H' hat)).mpr hs₁
            · rintro ⟨hd, pc, hpc, hall⟩
              obtain ⟨⟨a₁, a₂, H'⟩, hm, rfl⟩ := List.mem_map.mp hpc
              have hat := of_decide_eq_true (List.mem_filter.mp hm).2
              simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall
              obtain ⟨h1, h2, h3, h4⟩ := hall
              exact ⟨a₁, a₂, H', ((hb Y hYN 0 Y₁ (slotChild_cat_left hY hl.1) _ z).mp h1).2,
                ((hb Y hYN 1 Y₂ (slotChild_cat_right hY hl.2) _ z).mp h2).2, (hrelR Y₂ h₂N _ hr).mp h3,
                (hrelR Y₁ h₁N _ (hrep H' hat)).mp h4⟩
          · simp only [hl, ↓reduceIte]
            by_cases hd : Y₁ < Y ∧ Y₂ = Y
            · have hd1 := hd.1
              simp only [hd, and_self, ↓reduceIte]
              have hY' : D.progNode Y = .cat Y₁ Y := hd.2 ▸ hY
              have h₁N : Y₁ < N := lt_trans hd1 hYN
              unfold StringReach.stringSet
              rw [StringReach.reach_deco F hY' hd1]
              constructor
              · rintro ⟨hdm, he⟩
                refine ⟨hdm, _, List.mem_map.mpr ⟨D.bSlot (F.lv z) Y 0 Y₁, Finset.mem_toList.mpr (Finset.mem_univ _),
                  rfl⟩, fun j hj => ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
                rcases hj with rfl | rfl
                · exact (hb Y hYN 0 Y₁ (slotChild_cat_left hY hd1) _ z).mpr ⟨hdm, rfl⟩
                · exact (hrelR Y₁ h₁N _ hr).mpr ⟨hdm, he⟩
              · rintro ⟨hdm, pc, hpc, hall⟩
                obtain ⟨a₁, -, rfl⟩ := List.mem_map.mp hpc
                simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall
                obtain ⟨h1, h2⟩ := hall
                have e := ((hb Y hYN 0 Y₁ (slotChild_cat_left hY hd1) _ z).mp h1).2
                rw [e]
                exact ⟨hdm, ((hrelR Y₁ h₁N _ hr).mp h2).2⟩
            simp only [hd, ↓reduceIte]
            unfold StringReach.stringSet
            rw [StringReach.reach]
            simp only [hY, hl, hd, ↓reduceDIte]
            split_ifs with hc
            · exact ⟨fun h' => ⟨h'.1, _, List.mem_singleton_self _, by simp⟩, fun h' => ⟨h'.1, hc⟩⟩
            · simp only [List.not_mem_nil, false_and, exists_false, and_false, iff_false, not_and]
              exact fun _ h' => hc h'
      | dual Y₁ =>
          by_cases hl : Y₁ < Y
          · simp only [hl, ↓reduceIte]
            rw [StringReach.stringSet_dual M dom hY hl _ hr]
            have h₁N : Y₁ < N := lt_trans hl hYN
            by_cases hat : F.Attained (F.offD Y₁ ς) H
            · simp only [hat, ↓reduceIte]
              have hrep : F.station (F.offD Y₁ ς) (F.rep (F.offD Y₁ ς) H) := by
                obtain ⟨ω', hω', rfl⟩ := hat
                exact (M.rep _ _ hω').1
              constructor
              · rintro ⟨a', e', -, hs⟩
                refine ⟨hs.1, _, List.mem_map.mpr ⟨a', Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
                  fun j hj => ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
                rcases hj with rfl | rfl
                · exact (hb Y hYN 0 Y₁ (slotChild_dual hY hl) _ z).mpr ⟨hs.1, e'⟩
                · exact (hrelR Y₁ h₁N _ hrep).mpr hs
              · rintro ⟨hd, pc, hpc, hall⟩
                obtain ⟨a', -, rfl⟩ := List.mem_map.mp hpc
                simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall
                obtain ⟨h1, h2⟩ := hall
                exact ⟨a', ((hb Y hYN 0 Y₁ (slotChild_dual hY hl) _ z).mp h1).2, hat, (hrelR Y₁ h₁N _ hrep).mp h2⟩
            · simp only [hat, ↓reduceIte, List.not_mem_nil, false_and, exists_false, and_false, iff_false]
              rintro ⟨a', -, hat', -⟩
              exact hat hat'
          · simp only [hl, ↓reduceIte]
            unfold StringReach.stringSet
            rw [StringReach.reach]
            simp only [hY, hl, ↓reduceDIte]
            split_ifs with hc
            · exact ⟨fun h' => ⟨h'.1, _, List.mem_singleton_self _, by simp⟩, fun h' => ⟨h'.1, hc⟩⟩
            · simp only [List.not_mem_nil, false_and, exists_false, and_false, iff_false, not_and]
              exact fun _ h' => hc h'
      | empty =>
          unfold StringReach.stringSet
          rw [StringReach.reach]
          simp only [hY]
          split_ifs with hc
          · exact ⟨fun h' => ⟨h'.1, _, List.mem_singleton_self _, by simp⟩, fun h' => ⟨h'.1, hc⟩⟩
          · simp only [List.not_mem_nil, false_and, exists_false, and_false, iff_false, not_and]
            exact fun _ h' => hc h'
    · unfold clsPieces
      simp [hr]
  · rw [hget i h] at href
    simp at href

end Read

section Layout

variable {D : RibbonDiagram} {d r : ℕ} {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [MulAction G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  {Context : Type} (Ly : PlusFoldLayout Context) {arity : Context → ℕ}

/-- The index of the set `{ν_Y = v}` in the first part, at `{a • ν_Y = x}`: the value `code (a⁻¹ • x)` of the label
key at `posName Y`. -/
def layoutNameIdxC (x : Context) (posName : ℕ → ℕ) (codeN : Nm → Fin r) (Y : ℕ) (a : G) (v : Nm) : ℕ :=
  Ly.labIdx r x (posName Y) (codeN (a⁻¹ • v)).val

variable {Ly}

/-- **The relation of the layout at the member of a node and a key** is the set of the classes reached from a
reached summand, when the keys of the second part are those of `clsDefs` in their order (names of any type). -/
theorem layoutRel_clsKeyIdxC (x : Context) {dom : (xx : Context) → (Fin (arity xx) → Fin d) → Prop}
    {labMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {clsSet : (xx : Context) → Ly.ClsKey → (Fin (arity xx) → Fin d) → Prop}
    {discSet : (xx : Context) → Ly.DiscKey → (Fin (arity xx) → Fin d) → Prop}
    {dirMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {F : StringReach D (Fin (arity x) → Fin d) Ω K G Nm Off} {N : ℕ}
    (kc : Ly.ClsKey → ℕ × ClsKey F)
    (hkeys : (Ly.clsKeys x).map kc = List.ofFn fun i : Fin (N * clsKeyCount F) =>
      (i.val / clsKeyCount F,
        (clsKeyEquiv F).symm ⟨i.val % clsKeyCount F, Nat.mod_lt _ (clsKeyCount_pos F)⟩))
    (hset : ∀ k z, clsSet x k z ↔ F.station (kc k).2.2.1 (kc k).2.2.2.1 ∧
      F.stringSet (dom x) (kc k).1 (kc k).2.1 (kc k).2.2.1
        (kc k).2.2.2.1 (kc k).2.2.2.2 z) :
    ∀ Y < N, ∀ κ : ClsKey F, ∀ z,
      Ly.layoutRel r dom labMap clsSet discSet dirMap x (clsKeyIdx F (Ly.clsBase r x) Y κ) z ↔
        F.station κ.2.1 κ.2.2.1 ∧ F.stringSet (dom x) Y κ.1 κ.2.1
          κ.2.2.1 κ.2.2.2 z := by
  intro Y hY κ z
  set M' := clsKeyCount F
  have hM : 0 < M' := clsKeyCount_pos F
  set i := Y * M' + (clsKeyEquiv F κ).val with hi
  have hlt : i < N * M' := by
    have h1 := (clsKeyEquiv F κ).isLt
    have : (Y + 1) * M' ≤ N * M' := Nat.mul_le_mul_right _ hY
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hlen : (Ly.clsKeys x).length = N * M' := by
    rw [← List.length_map kc, hkeys, List.length_ofFn]
  have hik : i < (Ly.clsKeys x).length := hlen ▸ hlt
  have hkey : kc (Ly.clsKeys x)[i] = (Y, κ) := by
    have e1 : kc (Ly.clsKeys x)[i] = ((Ly.clsKeys x).map kc)[i]'(by simpa using hik) :=
      (List.getElem_map kc).symm
    rw [e1, List.getElem_of_eq hkeys, List.getElem_ofFn]
    have hdiv : i / M' = Y := by
      rw [hi, Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (clsKeyEquiv F κ).isLt, Nat.zero_add]
    have hmod : i % M' = (clsKeyEquiv F κ).val := by
      rw [hi, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (clsKeyEquiv F κ).isLt]
    simp only [Prod.mk.injEq]
    refine ⟨hdiv, ?_⟩
    rw [Equiv.symm_apply_eq]
    exact Fin.ext hmod
  have hidx : clsKeyIdx F (Ly.clsBase r x) Y κ = Ly.clsIdx r x i := by
    unfold clsKeyIdx PlusFoldLayout.clsIdx
    rfl
  rw [hidx, Ly.layoutRel_cls r x hik, hset, hkey]

/-- **The members of the sets of the classes reached are preserved in the layout** where the sets of the classes
reached from the reached summands are (names of any type). -/
theorem clsDefs_closed_layoutC (x : Context) {op : Fin d → Fin d → Fin d → Fin d}
    {dom : (xx : Context) → (Fin (arity xx) → Fin d) → Prop}
    {labMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {clsSet : (xx : Context) → Ly.ClsKey → (Fin (arity xx) → Fin d) → Prop}
    {discSet : (xx : Context) → Ly.DiscKey → (Fin (arity xx) → Fin d) → Prop}
    {dirMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {F : StringReach D (Fin (arity x) → Fin d) Ω K G Nm Off} {N : ℕ}
    (kc : Ly.ClsKey → ℕ × ClsKey F)
    (hkeys : (Ly.clsKeys x).map kc = List.ofFn fun i : Fin (N * clsKeyCount F) =>
      (i.val / clsKeyCount F,
        (clsKeyEquiv F).symm ⟨i.val % clsKeyCount F, Nat.mod_lt _ (clsKeyCount_pos F)⟩))
    (hset : ∀ k z, clsSet x k z ↔ F.station (kc k).2.2.1 (kc k).2.2.2.1 ∧
      F.stringSet (dom x) (kc k).1 (kc k).2.1 (kc k).2.2.1
        (kc k).2.2.2.1 (kc k).2.2.2.2 z)
    (nameIdx : ℕ → G → Nm → ℕ) (bIdx : ℕ → ℕ → ℕ → G → ℕ)
    (hpres : ∀ Y < N, ∀ (a : G) (ς : Off) (ω : Ω), F.station ς ω → ∀ H : K,
      PreservesRelation op (F.stringSet (dom x) Y a ς ω H)) :
    ∀ i (_h : i < (clsDefs (r := r) F nameIdx bIdx (Ly.clsBase r x) N).length),
      PreservesRelation op (Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.clsBase r x + i)) :=
  clsDefs_closed (layoutRel_clsKeyIdxC x kc hkeys hset) hpres

/-- **The members of the sets of the classes reached denote the relations of the layout at the second part** (the
field `denCls`), for names of any type with an injective code in the labels, when the keys of the second part are
those of `clsDefs` in their order, the set of every key is the set of the classes reached from a reached summand, and at
the leaves `Y < N` the names and at the valid slots the codes of the bijections are the maps of the first part at the
label keys `posName Y`, `posB Y c ch`. -/
theorem clsDefs_denotesAt_layoutC (x : Context) (hr : 0 < r) {dom : (xx : Context) → (Fin (arity xx) → Fin d) → Prop}
    {labMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r}
    {clsSet : (xx : Context) → Ly.ClsKey → (Fin (arity xx) → Fin d) → Prop}
    {discSet : (xx : Context) → Ly.DiscKey → (Fin (arity xx) → Fin d) → Prop}
    {dirMap : (xx : Context) → ℕ → (Fin (arity xx) → Fin d) → Fin r} {lab : ℕ → (Fin (arity x) → Fin d) → Fin r}
    {F : StringReach D (Fin (arity x) → Fin d) Ω K G Nm Off} (M : F.StringMatch) {N : ℕ}
    (kc : Ly.ClsKey → ℕ × ClsKey F)
    (hkeys : (Ly.clsKeys x).map kc = List.ofFn fun i : Fin (N * clsKeyCount F) =>
      (i.val / clsKeyCount F,
        (clsKeyEquiv F).symm ⟨i.val % clsKeyCount F, Nat.mod_lt _ (clsKeyCount_pos F)⟩))
    (hset : ∀ k z, clsSet x k z ↔ F.station (kc k).2.2.1 (kc k).2.2.2.1 ∧
      F.stringSet (dom x) (kc k).1 (kc k).2.1 (kc k).2.2.1
        (kc k).2.2.2.1 (kc k).2.2.2.2 z)
    (codeN : Nm → Fin r) (hcodeN : Function.Injective codeN)
    (posName : ℕ → ℕ) (hposName : ∀ Y < N, D.progNode Y = .leaf → posName Y < (Ly.labKeys x).length)
    (hnu : ∀ Y < N, D.progNode Y = .leaf → ∀ z, dom x z → ∀ h : posName Y < (Ly.labKeys x).length,
      labMap x (Ly.labCode (Ly.labKeys x)[posName Y]) z = codeN (F.nu Y z))
    (codeG : G → Fin r) (hcode : Function.Injective codeG) (posB : ℕ → ℕ → ℕ → ℕ)
    (hposB : ∀ Y < N, ∀ c ch, D.slotChild Y c = some ch → posB Y c ch < (Ly.labKeys x).length)
    (hbv : ∀ Y < N, ∀ c ch, D.slotChild Y c = some ch → ∀ z, dom x z →
      ∀ h : posB Y c ch < (Ly.labKeys x).length,
      labMap x (Ly.labCode (Ly.labKeys x)[posB Y c ch]) z = codeG (D.bSlot (F.lv z) Y c ch)) :
    DenotesAt (dom x) lab (Ly.clsBase r x)
      (clsDefs (r := r) F (layoutNameIdxC Ly x posName codeN) (layoutBIdx Ly x codeG posB) (Ly.clsBase r x) N)
      (Ly.layoutRel r dom labMap clsSet discSet dirMap x) := by
  refine clsDefs_denotesAt_read M
    (fun Y hY hl a v => labIdx_lt_clsBase Ly x (hposName Y hY hl) (codeN (a⁻¹ • v)).isLt)
    (fun Y hY c ch hch a => labIdx_lt_clsBase Ly x (hposB Y hY c ch hch) (codeG a).isLt)
    (fun Y hY hl a v z => ?_) (fun Y hY c ch hch a z => ?_) (layoutRel_clsKeyIdxC x kc hkeys hset)
  · unfold layoutNameIdxC
    rw [Ly.layoutRel_lab r hr x (hposName Y hY hl) (codeN (a⁻¹ • v)).isLt]
    refine and_congr_right fun hd => ?_
    rw [hnu Y hY hl z hd (hposName Y hY hl), Fin.val_inj, hcodeN.eq_iff]
    exact ⟨fun h => by rw [h, smul_inv_smul], fun h => by rw [← h, inv_smul_smul]⟩
  · unfold layoutBIdx
    rw [Ly.layoutRel_lab r hr x (hposB Y hY c ch hch) (codeG a).isLt]
    refine and_congr_right fun hd => ?_
    rw [hbv Y hY c ch hch z hd (hposB Y hY c ch hch), Fin.val_inj]
    exact hcode.eq_iff

end Layout

end SymPlGH.Paper.Section14Record
