module

public import SymPlGH.Paper.Section14DecorationsRibbons

/-!
# The names of the letters along the ribbons (Section 14.10, Lemma 14.47)

The names of the letters of a node at its occurrences (Lemma 14.45) are compared by a relation `J Y x x' g`: every
letter of the node `Y` has at the occurrence `x'` the name that is the image under the bijection `g` of its name at
the occurrence `x`. `St Y x g` compares in the same way the label at the start of the run of a leaf `Y` of the
program with the name of its letter at `x`. The proof of Lemma 14.47 uses these facts about them (`RibbonDiagram.Names`):

* `J` composes as a comparison of names does (`refl`, `symm`, `trans`);
* **at a joint** of the path of a node, from the last occurrence of a piece to the first of the next, the names change
  by the transition between them (Lemma 14.47, "The transitions": (NR1) and (NR2) of Lemma 14.45);
* **a part** of two occurrences of a node compares as the two occurrences do, the letters of the part being letters
  of the node;
* **a leaf** of the program: at the end of its path to which the band from the start of its run leads, the name is the
  label at that start moved by the transition along the band.

With `ν_Y` the names at the first occurrence of `Y`, its reference: every name at every occurrence `x` is the image of
`ν_Y` under the product `aOcc x` (`RibbonDiagram.names_eq`); at a slot of a node `Y` with child `Y_i` (a part of a
concatenation, or the node of a dual), `ν_Y = b ∘ ν_{Y_i}` on the letters of `Y_i` (`RibbonDiagram.nu_slot`); and for a
leaf of the program `ν_Y` is the label at the start of its run moved by a product (`RibbonDiagram.nu_leaf`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Paper.Decorations

namespace RibbonDiagram

variable {D : RibbonDiagram}

theorem slotChild_lt {P c ch : ℕ} (h : D.slotChild P c = some ch) : ch < P := by
  unfold slotChild at h
  split at h <;> (try split_ifs at h) <;> simp_all

theorem slotChild_slot {P c ch : ℕ} (h : D.slotChild P c = some ch) : c = 0 ∨ c = 1 := by
  unfold slotChild at h
  split at h <;> (try split_ifs at h) <;> simp_all

theorem mem_segPath_portion {Y P c : ℕ} {rv : Bool} {x : Occ} (h1 : Y < P) (h2 : P < D.nNodes)
    (hx : x ∈ segPath (D.gp Y) (.portion P c rv)) : ∃ xP ∈ D.path P, x = partOcc P c xP := by
  rw [segPath, gp_of h1 h2] at hx
  cases rv <;> simp at hx <;> obtain ⟨a, b, hab, rfl⟩ := hx <;> exact ⟨(a, b), hab, rfl⟩

theorem mem_path_part {P c ch : ℕ} {x : Occ} (hD : D.PathsWF) (hP : P < D.nNodes) (h : D.slotChild P c = some ch)
    (hl : 0 < D.len ch) (hx : x ∈ D.path P) : partOcc P c x ∈ D.path ch := by
  have hPd : D.descOf P ≠ [] := by intro he; rw [path_eq, he] at hx; simp at hx
  obtain ⟨rv, hrv⟩ := hD.cover P c ch hP hPd h hl
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hrv
  have hk' := hkeq
  rw [← segOf_eq hk] at hk'
  obtain ⟨h1, h2, -, -⟩ := hD.portion _ P c rv hrv
  refine mem_path.mpr ⟨k, hk, ?_⟩
  rw [hk', segPath, gp_of h1 h2]
  cases rv <;> simp <;> exact ⟨x.1, x.2, by simpa using hx, rfl⟩

theorem head?_some_of_mem {Y : ℕ} {x : Occ} (hx : x ∈ D.path Y) : ∃ x0, (D.path Y).head? = some x0 := by
  cases hl : D.path Y with
  | nil => rw [hl] at hx; simp at hx
  | cons a l => exact ⟨a, rfl⟩

theorem descOf_ne_nil_of_mem {Y : ℕ} {x : Occ} (hx : x ∈ D.path Y) : D.descOf Y ≠ [] := by
  intro he; rw [path_eq, he] at hx; simp at hx

/-! ## The comparisons of names -/

section Names

variable {M : Type*} [Group M] (lv : ℕ → M) (J : ℕ → Occ → Occ → M → Prop) (St : ℕ → Occ → M → Prop)

/-- **The facts about the names that the proof reads** (Lemma 14.45, (NR1), (NR2), and the runs of Lemma 14.40):
the comparisons compose; at a joint of the path of a node the names of its letters change by the transition there; a
part of two occurrences compares as they do; at the end of the path of a leaf of the program to which the band from
the start of its run leads, the name is the label at the start moved by the transition along the band. -/
structure Names : Prop where
  refl : ∀ Y x, x ∈ D.path Y → J Y x x 1
  symm : ∀ Y x x' g, J Y x x' g → J Y x' x g⁻¹
  trans : ∀ Y x x' x'' g h, J Y x x' g → J Y x' x'' h → J Y x x'' (h * g)
  junction : ∀ Y k, k + 1 < (D.descOf Y).length → ∀ x x',
    (segPath (D.gp Y) (D.segOf Y k)).getLast? = some x → (segPath (D.gp Y) (D.segOf Y (k + 1))).head? = some x' →
    J Y x x' (D.trV lv Y k)
  part : ∀ P c ch, D.slotChild P c = some ch → ∀ x ∈ D.path P, ∀ x' ∈ D.path P, ∀ g,
    J P x x' g → J ch (partOcc P c x) (partOcc P c x') g
  start : ∀ Y, D.progNode Y = .leaf → ∀ x,
    (if D.startEndOf Y then (D.path Y).getLast? else (D.path Y).head?) = some x → St Y x (D.stTrV lv Y)
  startJ : ∀ Y x x' g h, St Y x g → J Y x x' h → St Y x' (h * g)

variable {lv J St}

/-- The names at the occurrences of the piece `k`, from the names at its first occurrence. -/
theorem names_seg (hD : D.PathsWF) (hN : D.Names lv J St) {Y : ℕ}
    (ih : ∀ P, Y < P → P < D.nNodes → ∀ x0, (D.path P).head? = some x0 → ∀ x ∈ D.path P,
      J P x0 x (D.aOcc lv P x.1 x.2))
    {x0 : Occ} {k : ℕ} (hk : k < (D.descOf Y).length)
    (hfirst : ∀ x', (segPath (D.gp Y) (D.segOf Y k)).head? = some x' → J Y x0 x' (D.AV lv Y k)) :
    ∀ x ∈ segPath (D.gp Y) (D.segOf Y k), J Y x0 x (D.aOcc lv Y x.1 x.2) := by
  have hidx := idx_key hD hk
  have hmem := segOf_mem hk
  have hne := segPath_ne_nil hD hk
  obtain ⟨h', hh'⟩ : ∃ h', (segPath (D.gp Y) (D.segOf Y k)).head? = some h' := by
    cases hl : (segPath (D.gp Y) (D.segOf Y k)) with
    | nil => exact absurd hl hne
    | cons a l => exact ⟨a, rfl⟩
  have hah := (aOcc_seg lv hD hk).1 h' hh'
  have hh'mem : h' ∈ segPath (D.gp Y) (D.segOf Y k) := List.mem_of_mem_head? hh'
  intro x hx
  have hf := hfirst _ hh'
  cases hs : D.segOf Y k with
  | own o =>
    rw [hs] at hx hh'mem
    simp only [segPath, List.mem_singleton] at hx hh'mem
    subst hx; subst hh'mem
    rw [hah]; exact hf
  | portion P c rv =>
    rw [hs] at hx hh'mem hmem hidx
    simp only [key] at hidx
    obtain ⟨hYP, hPn, -, hch⟩ := hD.portion Y P c rv hmem
    obtain ⟨xP, hxP, rfl⟩ := mem_segPath_portion hYP hPn hx
    obtain ⟨y0, hy0, rfl⟩ := mem_segPath_portion hYP hPn hh'mem
    obtain ⟨xh, hxh⟩ := head?_some_of_mem hxP
    have e1 := ih P hYP hPn xh hxh xP hxP
    have e0 := ih P hYP hPn xh hxh y0 hy0
    have e2 := hN.trans P _ _ _ _ _ (hN.symm P _ _ _ e0) e1
    have e3 := hN.part P c Y hch y0 hy0 xP hxP _ e2
    have e4 := hN.trans Y _ _ _ _ _ hf e3
    simp only [partOcc, aOcc] at hah ⊢
    rw [hidx] at hah ⊢
    have hC : D.CV lv Y k = (D.aOcc lv P y0.1 y0.2)⁻¹ * D.AV lv Y k := by
      rw [← hah, inv_mul_cancel_left]
    rw [hC, ← mul_assoc]
    exact e4

theorem names_eq_aux (hD : D.PathsWF) (hN : D.Names lv J St) (m : ℕ) : ∀ Y, D.nNodes - Y = m →
    ∀ x0, (D.path Y).head? = some x0 → ∀ x ∈ D.path Y, J Y x0 x (D.aOcc lv Y x.1 x.2) := by
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Y hm x0 hx0
  have ih : ∀ P, Y < P → P < D.nNodes → ∀ x0, (D.path P).head? = some x0 → ∀ x ∈ D.path P,
      J P x0 x (D.aOcc lv P x.1 x.2) :=
    fun P h1 h2 => ihm (D.nNodes - P) (by omega) P rfl
  have hne : D.descOf Y ≠ [] := descOf_ne_nil_of_mem (List.mem_of_mem_head? hx0)
  have h0 : 0 < (D.descOf Y).length := List.length_pos_iff.mpr hne
  have hfirst : ∀ k (hk : k < (D.descOf Y).length), ∀ x', (segPath (D.gp Y) (D.segOf Y k)).head? = some x' →
      J Y x0 x' (D.AV lv Y k) := by
    intro k
    induction k with
    | zero =>
      intro hk x' hx'
      rw [← head?_path hD h0, hx0] at hx'
      cases hx'
      exact hN.refl Y x0 (List.mem_of_mem_head? hx0)
    | succ k ihk =>
      intro hk x' hx'
      have hk0 : k < (D.descOf Y).length := by omega
      obtain ⟨x, hlast⟩ : ∃ x, (segPath (D.gp Y) (D.segOf Y k)).getLast? = some x :=
        Option.ne_none_iff_exists'.mp (by rw [Ne, List.getLast?_eq_none_iff]; exact segPath_ne_nil hD hk0)
      have hxm := List.mem_of_getLast? hlast
      have hn := names_seg hD hN ih hk0 (ihk hk0) x hxm
      rw [(aOcc_seg lv hD hk0).2 x hlast] at hn
      exact hN.trans Y _ _ _ _ _ hn (hN.junction Y k hk x x' hlast hx')
  intro x hx
  obtain ⟨k, hk, hxk⟩ := mem_path.mp hx
  exact names_seg hD hN ih hk (hfirst k hk) x hxk

/-- **The names at every occurrence** (Lemma 14.47): the names of the letters of a node `Y` at an occurrence `x` are
the images of their names `ν_Y` at the reference occurrence `x₀` (the first of the path) under the bijection
`aOcc x` of the occurrence. -/
theorem names_eq (hD : D.PathsWF) (hN : D.Names lv J St) {Y : ℕ} {x0 : Occ} (hx0 : (D.path Y).head? = some x0)
    {x : Occ} (hx : x ∈ D.path Y) : J Y x0 x (D.aOcc lv Y x.1 x.2) :=
  names_eq_aux hD hN _ Y rfl x0 hx0 x hx

variable (lv) in
/-- The bijection of the slot `c` of `Y` with child `ch`: `1` if `Y` does not occur, otherwise the factor of the
portion of the slot in the path of the child. -/
def bSlot (Y c ch : ℕ) : M :=
  if D.descOf Y = [] then 1 else
    if D.segIdx ch (.inr (Y, c)) < (D.descOf ch).length then D.CV lv ch (D.segIdx ch (.inr (Y, c))) else 1

/-- **At a slot, the names of a node are those of its child moved by one bijection** (Lemma 14.47, `ν_Y = b ∘ ν_{Y_i}`
on the letters of `Y_i`, for both parts of a concatenation and for a dual): the part at the slot of the reference
occurrence of `Y` compares with the reference occurrence of the child by `bSlot`. -/
theorem nu_slot (hD : D.PathsWF) (hN : D.Names lv J St) {Y c ch : ℕ} (hY : Y < D.nNodes)
    (h : D.slotChild Y c = some ch) (hl : 0 < D.len ch) {x0 xc : Occ} (hx0 : (D.path Y).head? = some x0)
    (hxc : (D.path ch).head? = some xc) : J ch xc (partOcc Y c x0) (D.bSlot lv Y c ch) := by
  have hx0m := List.mem_of_mem_head? hx0
  have hd := descOf_ne_nil_of_mem hx0m
  have e := names_eq hD hN hxc (mem_path_part hD hY h hl hx0m)
  have h1 := ((endsOK lv hD Y) hd).1 x0 hx0
  simp only [partOcc, aOcc, h1, one_mul] at e
  obtain ⟨rv, hrv⟩ := hD.cover Y c ch hY hd h hl
  have hidx : D.segIdx ch (.inr (Y, c)) < (D.descOf ch).length := by
    unfold segIdx
    have := List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := key) hrv)
    simpa [key] using this
  unfold bSlot
  simp only [hidx, ↓reduceIte]
  simp only [hd, ↓reduceIte]
  exact e

variable (lv) in
/-- The bijection that moves the label at the start of the run of a leaf of the program to its name `ν`. -/
def wLeaf (Y : ℕ) : M :=
  if D.descOf Y = [] then 1 else if D.startEndOf Y then (D.r lv Y)⁻¹ * D.stTrV lv Y else D.stTrV lv Y

/-- **A leaf of the program has as its name the label at the start of its run, moved by a bijection** (Lemma 14.47):
the transition along the band from the start, followed by the inverse of the product along the path if the band leads
to its last end. -/
theorem nu_leaf (hD : D.PathsWF) (hN : D.Names lv J St) {Y : ℕ} (h : D.progNode Y = .leaf) {x0 : Occ}
    (hx0 : (D.path Y).head? = some x0) : St Y x0 (D.wLeaf lv Y) := by
  have hd := descOf_ne_nil_of_mem (List.mem_of_mem_head? hx0)
  have hp := path_ne_nil hD hd
  unfold wLeaf
  simp only [hd, ↓reduceIte]
  split_ifs with he
  · obtain ⟨x, hx⟩ : ∃ x, (D.path Y).getLast? = some x :=
      Option.ne_none_iff_exists'.mp (by rw [Ne, List.getLast?_eq_none_iff]; exact hp)
    have hs := hN.start Y h x (by simpa [he] using hx)
    have hj := names_eq hD hN hx0 (List.mem_of_getLast? hx)
    rw [((endsOK lv hD Y) hd).2 x hx] at hj
    exact hN.startJ Y x x0 _ _ hs (hN.symm Y _ _ _ hj)
  · exact hN.start Y h x0 (by simpa [he] using hx0)

end Names

end RibbonDiagram

end SymPlGH.Paper.Decorations
