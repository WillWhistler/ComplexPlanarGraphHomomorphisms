module

public import SymPlGH.Paper.Section14PlusStringClasses
public import SymPlGH.Evaluation.Summation.FoldDenote

/-!
# The sets of the classes reached by the strings as members of the list of the fold (proof of Lemma 14.36)

The sets `S_{Y,a,ς,ω,𝓗}` enter the fold of Lemma 12.9 as members of its list of the first kind, unions of
intersections of earlier members, placed after the first part of the list (`Inv` and the sets of the values of the
maps on it). One member per node `Y` of the program, from the first node on, and per key `(a, ς, ω, 𝓗)` of a
bijection, an offset, a summand and a visible class (`clsKeyIdx`, the keys numbered by `clsKeyEquiv`); the pieces of a
member are read off the rule of its node (`clsPieces`):

* a letter: one piece `{name = x}` for every name `x` whose matching takes `ω` into `𝓗`;
* a concatenation `Y₁ Y₂`: one piece `{b₁ = a₁} ∩ {b₂ = a₂} ∩ S_{Y₂, a a₂, ς, ω, 𝓗'} ∩ S_{Y₁, a a₁, Y₂⁻¹ς, ω', 𝓗}` for
  every `a₁`, `a₂` and class `𝓗'` occurring at the offset `Y₂⁻¹ς` (`StringReach.Attained`), `ω'` the chosen summand
  of `𝓗'` there;
* a dual of `Y₁`: one piece `{b = a'} ∩ S_{Y₁, a a', Y₁ς, ω', 𝓗''}` for every `a'`, `ω'` the chosen summand of `𝓗` at
  the offset `Y₁ς` and `𝓗''` the class of `ω`; no piece if `𝓗` does not occur there;
* the other nodes: the whole of `Inv` where `ω` lies in `𝓗`;
* a key whose summand is no station of its offset: no piece.

`clsDefs_denotesAt`: **the list denotes the sets of the classes reached** at the indices after the first part, when
the first part denotes the sets `{name = x}` and `{b = a}` at the indices `nameIdx`, `bIdx` and the family `rel` is
the set of the classes reached at the member of every key (`denCls`). `clsDefs_closed`: the members are preserved
when the sets of the classes reached are (`closedCls`). `clsDefs_noFibre`: no member is a fibre (`congCls`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

variable {D : RibbonDiagram} {n d r : ℕ} {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [SMul G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  (F : StringReach D (Fin n → Fin d) Ω K G Nm Off)

/-- A class occurs at an offset: it is the class of a station of the offset. -/
def _root_.SymPlGH.Paper.Section14Record.StringReach.Attained (o : Off) (H : K) : Prop :=
  ∃ ω, F.station o ω ∧ F.cls ω = H

/-- The keys of the members of a node: a bijection, an offset, a summand and a visible class. -/
abbrev ClsKey (_F : StringReach D (Fin n → Fin d) Ω K G Nm Off) := G × Off × Ω × K

/-- The number of keys of a node. -/
abbrev clsKeyCount : ℕ := Fintype.card (ClsKey F)

theorem clsKeyCount_pos : 0 < clsKeyCount F :=
  Fintype.card_pos_iff.mpr ⟨(1, Classical.arbitrary Off, Classical.arbitrary Ω, Classical.arbitrary K)⟩

/-- The numbering of the keys of a node. -/
def clsKeyEquiv : ClsKey F ≃ Fin (clsKeyCount F) := Fintype.equivFin _

/-- **The index of the member of a node at a key**, the members of a node after those of the earlier nodes, all
after the first part of the list. -/
def clsKeyIdx (base Y : ℕ) (κ : ClsKey F) : ℕ :=
  base + (Y * clsKeyCount F + (clsKeyEquiv F κ).val)

variable (nameIdx : ℕ → G → Nm → ℕ) (bIdx : ℕ → ℕ → ℕ → G → ℕ)

/-- **The pieces of the member of a node at a key**, read off the rule of the node (the three rules of the proof of
Lemma 14.36). -/
def clsPieces (base Y : ℕ) (κ : ClsKey F) : List FramePiece :=
  if F.station κ.2.1 κ.2.2.1 then
    match D.progNode Y with
    | .leaf => ((Finset.univ : Finset Nm).toList.filter fun x =>
        decide (F.cls (F.lm Y x κ.2.1 κ.2.2.1) = κ.2.2.2)).map fun x => ([], [nameIdx Y κ.1 x])
    | .cat Y₁ Y₂ =>
        if Y₁ < Y ∧ Y₂ < Y then
          (((Finset.univ : Finset (G × G × K)).toList).filter fun t =>
              decide (F.Attained (F.offR Y₂ κ.2.1) t.2.2)).map fun t =>
            ([], [bIdx Y 0 Y₁ t.1, bIdx Y 1 Y₂ t.2.1,
              clsKeyIdx F base Y₂ (κ.1 * t.2.1, κ.2.1, κ.2.2.1, t.2.2),
              clsKeyIdx F base Y₁ (κ.1 * t.1, F.offR Y₂ κ.2.1, F.rep (F.offR Y₂ κ.2.1) t.2.2, κ.2.2.2)])
        else if Y₁ < Y ∧ Y₂ = Y then
          ((Finset.univ : Finset G).toList).map fun a₁ =>
            ([], [bIdx Y 0 Y₁ a₁, clsKeyIdx F base Y₁ (κ.1 * a₁, κ.2.1, κ.2.2.1, κ.2.2.2)])
        else if F.cls κ.2.2.1 = κ.2.2.2 then [([], [])] else []
    | .dual Y₁ =>
        if Y₁ < Y then
          if F.Attained (F.offD Y₁ κ.2.1) κ.2.2.2 then
            ((Finset.univ : Finset G).toList).map fun a' =>
              ([], [bIdx Y 0 Y₁ a', clsKeyIdx F base Y₁ (κ.1 * a', F.offD Y₁ κ.2.1,
                F.rep (F.offD Y₁ κ.2.1) κ.2.2.2, F.cls κ.2.2.1)])
          else []
        else if F.cls κ.2.2.1 = κ.2.2.2 then [([], [])] else []
    | .empty => if F.cls κ.2.2.1 = κ.2.2.2 then [([], [])] else []
  else []

/-- **The members of the sets of the classes reached**, for the nodes `Y < N`, node by node, each a union. -/
def clsDefs (base N : ℕ) : FoldDefs r :=
  List.ofFn fun i : Fin (N * clsKeyCount F) =>
    (clsPieces F nameIdx bIdx base (i.val / clsKeyCount F)
      ((clsKeyEquiv F).symm ⟨i.val % clsKeyCount F,
        Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simp [h] at i; exact i.elim0)⟩), none)

theorem length_clsDefs (base N : ℕ) :
    (clsDefs (r := r) F nameIdx bIdx base N).length = N * clsKeyCount F :=
  List.length_ofFn

/-- **No member of the sets of the classes reached is a fibre** (the field `congCls`). -/
theorem clsDefs_noFibre (base N : ℕ) :
    ∀ i (h : i < (clsDefs (r := r) F nameIdx bIdx base N).length),
      (clsDefs (r := r) F nameIdx bIdx base N)[i].2 = none := by
  intro i h
  simp [clsDefs]

/-- The key and node of the member at an index. -/
theorem clsKeyIdx_of (base : ℕ) {i : ℕ}
    (hM : 0 < clsKeyCount F) :
    clsKeyIdx F base (i / clsKeyCount F)
      ((clsKeyEquiv F).symm ⟨i % clsKeyCount F, Nat.mod_lt _ hM⟩) = base + i := by
  unfold clsKeyIdx
  rw [Equiv.apply_symm_apply]
  simp only
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- The member of an earlier node lies before the member of a later node. -/
theorem clsKeyIdx_lt (base : ℕ) {Y Y' : ℕ} (h : Y' < Y) (κ κ' : ClsKey F) :
    clsKeyIdx F base Y' κ' < clsKeyIdx F base Y κ := by
  unfold clsKeyIdx
  have h1 := (clsKeyEquiv F κ').isLt
  have h2 : (Y' + 1) * clsKeyCount F ≤ Y * clsKeyCount F :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

variable {F nameIdx bIdx}

/-- **The members of the sets of the classes reached denote them** (the field `denCls`): at the indices after the
first part, when the first part denotes the sets on which the names of the leaves and the bijections of the slots take
given values (`hname`, `hb`, before `base`), and the family `rel` is, at the member of every key of a node `Y < N`, the
set of the classes that the node reaches from a reached summand (`hrel`), empty at a summand that is not reached. -/
theorem clsDefs_denotesAt
    (M : F.StringMatch)
    {dom : (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin r} {rel : ℕ → (Fin n → Fin d) → Prop}
    {base N : ℕ}
    (hnameLt : ∀ Y a x, nameIdx Y a x < base) (hbLt : ∀ Y c ch a, bIdx Y c ch a < base)
    (hname : ∀ Y a x z, rel (nameIdx Y a x) z ↔ dom z ∧ a • F.nu Y z = x)
    (hb : ∀ Y c ch a z, rel (bIdx Y c ch a) z ↔ dom z ∧ D.bSlot (F.lv z) Y c ch = a)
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
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h _ z => ?_, fun i h ref href => ?_⟩
  · -- every piece names earlier members and no base relation
    rw [hget i h] at hpc
    set Y := i / clsKeyCount F
    set κ := (clsKeyEquiv F).symm ⟨i % clsKeyCount F, Nat.mod_lt _ hM⟩
    have hidx : clsKeyIdx F base Y κ = base + i := clsKeyIdx_of F base hM
    have child : ∀ Y' < Y, ∀ κ', clsKeyIdx F base Y' κ' < base + i := fun Y' hY' κ' =>
      hidx ▸ clsKeyIdx_lt F base hY' κ κ'
    unfold clsPieces at hpc
    by_cases hr : F.station κ.2.1 κ.2.2.1
    · simp only [hr, ↓reduceIte] at hpc
      cases hY : D.progNode Y with
      | leaf =>
          simp only [hY] at hpc
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp hpc
          refine ⟨rfl, fun j hj => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          subst hj; have := hnameLt Y κ.1 x; omega
      | cat Y₁ Y₂ =>
          simp only [hY] at hpc
          by_cases hl : Y₁ < Y ∧ Y₂ < Y
          · simp only [hl, and_self, ↓reduceIte] at hpc
            obtain ⟨t, -, rfl⟩ := List.mem_map.mp hpc
            refine ⟨rfl, fun j hj => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl
            · have := hbLt Y 0 Y₁ t.1; omega
            · have := hbLt Y 1 Y₂ t.2.1; omega
            · exact child Y₂ hl.2 _
            · exact child Y₁ hl.1 _
          · simp only [hl, ↓reduceIte] at hpc
            by_cases hd : Y₁ < Y ∧ Y₂ = Y
            · simp only [hd, and_self, ↓reduceIte] at hpc
              obtain ⟨a₁, -, rfl⟩ := List.mem_map.mp hpc
              refine ⟨rfl, fun j hj => ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl
              · have := hbLt Y 0 Y₁ a₁; omega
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
            · have := hbLt Y 0 Y₁ a'; omega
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
            exact (hname _ _ _ z).mpr ⟨hd, hxe⟩
          · rintro ⟨hd, pc, hpc, hall⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpc
            have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hall
            exact ⟨hd, x, hx', ((hname _ _ _ z).mp hall).2⟩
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
              · exact (hb _ _ _ _ z).mpr ⟨hs₂.1, e₁⟩
              · exact (hb _ _ _ _ z).mpr ⟨hs₂.1, e₂⟩
              · exact (hrelR Y₂ h₂N _ hr).mpr hs₂
              · exact (hrelR Y₁ h₁N _ (hrep H' hat)).mpr hs₁
            · rintro ⟨hd, pc, hpc, hall⟩
              obtain ⟨⟨a₁, a₂, H'⟩, hm, rfl⟩ := List.mem_map.mp hpc
              have hat := of_decide_eq_true (List.mem_filter.mp hm).2
              simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall
              obtain ⟨h1, h2, h3, h4⟩ := hall
              exact ⟨a₁, a₂, H', ((hb _ _ _ _ z).mp h1).2, ((hb _ _ _ _ z).mp h2).2, (hrelR Y₂ h₂N _ hr).mp h3,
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
                · exact (hb _ _ _ _ z).mpr ⟨hdm, rfl⟩
                · exact (hrelR Y₁ h₁N _ hr).mpr ⟨hdm, he⟩
              · rintro ⟨hdm, pc, hpc, hall⟩
                obtain ⟨a₁, -, rfl⟩ := List.mem_map.mp hpc
                simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall
                obtain ⟨h1, h2⟩ := hall
                have e := ((hb _ _ _ _ z).mp h1).2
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
                · exact (hb _ _ _ _ z).mpr ⟨hs.1, e'⟩
                · exact (hrelR Y₁ h₁N _ hrep).mpr hs
              · rintro ⟨hd, pc, hpc, hall⟩
                obtain ⟨a', -, rfl⟩ := List.mem_map.mp hpc
                simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall
                obtain ⟨h1, h2⟩ := hall
                exact ⟨a', ((hb _ _ _ _ z).mp h1).2, hat, (hrelR Y₁ h₁N _ hrep).mp h2⟩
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

/-- **The members of the sets of the classes reached are preserved** (the field `closedCls`) when the sets of the
classes reached from the reached summands are (`hpres`, from `stringSet_preserved_chi`). -/
theorem clsDefs_closed {op : Fin d → Fin d → Fin d → Fin d} {dom : (Fin n → Fin d) → Prop}
    {rel : ℕ → (Fin n → Fin d) → Prop} {base N : ℕ}
    (hrel : ∀ Y < N, ∀ κ : ClsKey F, ∀ z, rel (clsKeyIdx F base Y κ) z ↔
      F.station κ.2.1 κ.2.2.1 ∧ F.stringSet dom Y κ.1 κ.2.1 κ.2.2.1
        κ.2.2.2 z)
    (hpres : ∀ Y < N, ∀ (a : G) (ς : Off) (ω : Ω), F.station ς ω → ∀ H : K,
      PreservesRelation op (F.stringSet dom Y a ς ω H)) :
    ∀ i (h : i < (clsDefs (r := r) F nameIdx bIdx base N).length),
      PreservesRelation op (rel (base + i)) := by
  have hM : 0 < clsKeyCount F := clsKeyCount_pos F
  intro i h
  have hlen := length_clsDefs (r := r) F nameIdx bIdx base N
  set Y := i / clsKeyCount F
  set κ := (clsKeyEquiv F).symm ⟨i % clsKeyCount F, Nat.mod_lt _ hM⟩
  have hidx : clsKeyIdx F base Y κ = base + i := clsKeyIdx_of F base hM
  have hYN : Y < N := by
    rw [hlen] at h
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
  rw [← hidx]
  have e : rel (clsKeyIdx F base Y κ) = fun z => F.station κ.2.1 κ.2.2.1 ∧
      F.stringSet dom Y κ.1 κ.2.1 κ.2.2.1 κ.2.2.2 z :=
    funext fun z => propext (hrel Y hYN κ z)
  rw [e]
  by_cases hr : F.station κ.2.1 κ.2.2.1
  · intro z₁ z₂ z₃ h₁ h₂ h₃
    exact ⟨hr, hpres Y hYN _ _ _ hr _ _ _ _ h₁.2 h₂.2 h₃.2⟩
  · intro z₁ _ _ h₁
    exact absurd h₁.1 hr

end SymPlGH.Paper.Section14Record
