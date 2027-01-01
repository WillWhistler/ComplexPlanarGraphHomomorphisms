module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords
public import SymPlGH.Paper.Section14RecordDenotes

/-!
# The program of the expansion of an extended program

A move appends nodes to the program of a record. When the flattened program of the extension starts with the old
flattened program and keeps its addresses (`PlusCatalogue.FlatExt`; for the catalogue of the datum this holds for
every program that refers backwards and every extension of it), the program of the expansion of the extension
contains the old one renamed (`plusProgram_progRename`): the flattened nodes stay, the empty node and the leaves of the
letters move by the growth of the flattened program, and the duals, the concatenations with the colour letters and
those with the letters move with the nodes that they are built on (`PlusCatalogue.plusRen`). The addresses that the
expansion reads are renamed accordingly (`plusRen_flatAddr`, `plusRen_leafAddr`, `plusRen_emptyAddr`,
`plusRen_dualAddr`, `plusRen_catAddr`, `plusRen_transAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The flattened program of an extension extends the old one**: it starts with the old flattened program, keeps
the addresses of the old nodes, and the children of the old flattened nodes lie in the old flattened program. -/
structure FlatExt (ws ws' : WordProgram) : Prop where
  pre : Cat.flat ws <+: Cat.flat ws'
  addr : ∀ i < ws.length, Cat.flatAddr ws' i = Cat.flatAddr ws i
  kids : ∀ a < (Cat.flat ws).length, ∀ c ∈ nodeKids ((Cat.flat ws).getD a .empty), c < (Cat.flat ws).length

/-- **The flattening of the catalogue extends with the program**: for every program that refers backwards, and every
program that extends it by further nodes. -/
def FlatRename : Prop := ∀ ws more : WordProgram, Backward ws → Cat.FlatExt ws (ws ++ more)

variable (ws ws' : WordProgram)

/-- The renaming of the addresses before the duals: the flattened nodes stay, the empty node and the leaves move by
the growth of the flattened program. -/
def lowRen (a : ℕ) : ℕ := if a < Cat.n0 ws then a else a + (Cat.n0 ws' - Cat.n0 ws)

/-- **The renaming of the addresses of the program of the expansion** for an extended program. -/
def plusRen (a : ℕ) : ℕ :=
  if a < Cat.n1 ws then Cat.lowRen ws ws' a
  else if a < 2 * Cat.n1 ws then Cat.n1 ws' + Cat.lowRen ws ws' (a - Cat.n1 ws)
  else if a < 18 * Cat.n1 ws then
    2 * Cat.n1 ws' + 16 * Cat.lowRen ws ws' ((a - 2 * Cat.n1 ws) / 16) + (a - 2 * Cat.n1 ws) % 16
  else if a < 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws then
    18 * Cat.n1 ws' + 4 * Cat.letters.length * Cat.lowRen ws ws' ((a - 18 * Cat.n1 ws) / (4 * Cat.letters.length)) +
      (a - 18 * Cat.n1 ws) % (4 * Cat.letters.length)
  else a + (18 * Cat.n1 ws' + 4 * Cat.letters.length * Cat.n1 ws') - (18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws)

/-! ## The regions of the program of the expansion -/

/-- The nodes before the duals. -/
def lowNodes : WordProgram := Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map (fun a : Letter => WordNode.letter a.1 a.2)

theorem length_lowNodes : (Cat.lowNodes ws).length = Cat.n1 ws := by
  simp [lowNodes, n1, n0]; omega

theorem letters_pos : 0 < Cat.letters.length := List.length_pos_of_mem (Cat.colour_mem true).1

theorem plusProgram_regions : Cat.plusProgram ws = Cat.lowNodes ws ++ ((List.range (Cat.n1 ws)).map WordNode.dual ++
    ((List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) ++ (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws))) := by
  simp [plusProgram, plusProgram0, lowNodes]

theorem length_plusProgram : (Cat.plusProgram ws).length = 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws := by
  rw [plusProgram_regions]
  simp only [List.length_append, length_lowNodes, List.length_map, List.length_range, List.length_flatMap,
    Cat.length_catNodes, Cat.length_transNodes, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

theorem getD_low (a : ℕ) (ha : a < Cat.n1 ws) :
    (Cat.plusProgram ws).getD a .empty = (Cat.lowNodes ws).getD a .empty := by
  rw [plusProgram_regions, List.getD_append _ _ _ _ (by rw [length_lowNodes]; exact ha)]

theorem getD_dual (q : ℕ) (hq : q < Cat.n1 ws) :
    (Cat.plusProgram ws).getD (Cat.n1 ws + q) .empty = .dual q := by
  rw [plusProgram_regions, List.getD_append_right _ _ _ _ (by rw [length_lowNodes]; omega), length_lowNodes,
    Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by simpa using hq)]
  simp [List.getD_eq_getElem?_getD, hq]

theorem getD_cat (q r : ℕ) (hq : q < Cat.n1 ws) (hr : r < 16) :
    (Cat.plusProgram ws).getD (2 * Cat.n1 ws + (16 * q + r)) .empty =
      (Cat.catNodes ws q)[r]'(by rw [Cat.length_catNodes]; exact hr) := by
  have hcl : ((List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws)).length = 16 * Cat.n1 ws := by
    simp [List.length_flatMap, Cat.length_catNodes, Nat.mul_comm]
  have hj : 16 * q + r < ((List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws)).length := by rw [hcl]; omega
  rw [plusProgram_regions, List.getD_append_right _ _ _ _ (by rw [length_lowNodes]; omega), length_lowNodes,
    List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
    show 2 * Cat.n1 ws + (16 * q + r) - Cat.n1 ws - Cat.n1 ws = 16 * q + r by omega,
    List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ hj,
    getElem_flatMap_range (Cat.length_catNodes ws) _ q r hq hr hj]

theorem getD_trans (q r : ℕ) (hq : q < Cat.n1 ws) (hr : r < 4 * Cat.letters.length) :
    (Cat.plusProgram ws).getD (18 * Cat.n1 ws + (4 * Cat.letters.length * q + r)) .empty =
      (Cat.transNodes ws q)[r]'(by rw [Cat.length_transNodes]; exact hr) := by
  have hcl : ((List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws)).length = 16 * Cat.n1 ws := by
    simp [List.length_flatMap, Cat.length_catNodes, Nat.mul_comm]
  have htl : ((List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws)).length = 4 * Cat.letters.length * Cat.n1 ws := by
    simp [List.length_flatMap, Cat.length_transNodes, Nat.mul_comm]
  have hj : 4 * Cat.letters.length * q + r < ((List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws)).length := by
    rw [htl]
    calc 4 * Cat.letters.length * q + r < 4 * Cat.letters.length * q + 4 * Cat.letters.length := by omega
      _ = 4 * Cat.letters.length * (q + 1) := by ring
      _ ≤ 4 * Cat.letters.length * Cat.n1 ws := Nat.mul_le_mul_left _ hq
  rw [plusProgram_regions, List.getD_append_right _ _ _ _ (by rw [length_lowNodes]; omega), length_lowNodes,
    List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
    List.getD_append_right _ _ _ _ (by rw [hcl]; omega), hcl,
    show 18 * Cat.n1 ws + (4 * Cat.letters.length * q + r) - Cat.n1 ws - Cat.n1 ws - 16 * Cat.n1 ws =
      4 * Cat.letters.length * q + r by omega,
    List.getD_eq_getElem _ _ hj, getElem_flatMap_range_c (Cat.length_transNodes ws) _ q r hq hr hj]

theorem getD_high (a : ℕ) (ha : 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws ≤ a) :
    (Cat.plusProgram ws).getD a .empty = .empty :=
  List.getD_eq_default _ _ (by rw [length_plusProgram]; exact ha)

/-! ## The renaming in the regions -/

variable {ws ws'}

theorem n0_le (h : Cat.FlatExt ws ws') : Cat.n0 ws ≤ Cat.n0 ws' := by
  unfold n0; exact h.pre.length_le

theorem n1_le (h : Cat.FlatExt ws ws') : Cat.n1 ws ≤ Cat.n1 ws' := by
  have := Cat.n0_le h; unfold n1; omega

theorem n1_sub (h : Cat.FlatExt ws ws') : Cat.n1 ws' - Cat.n1 ws = Cat.n0 ws' - Cat.n0 ws := by
  unfold n1; omega

theorem lowRen_lt (h : Cat.FlatExt ws ws') (a : ℕ) (ha : a < Cat.n1 ws) : Cat.lowRen ws ws' a < Cat.n1 ws' := by
  have := Cat.n0_le h
  unfold lowRen; unfold n1 at *; split <;> omega

theorem lowRen_le (h : Cat.FlatExt ws ws') (a : ℕ) : a ≤ Cat.lowRen ws ws' a := by
  unfold lowRen; split <;> omega

theorem lowRen_inj {a b : ℕ} (h : Cat.FlatExt ws ws') (e : Cat.lowRen ws ws' a = Cat.lowRen ws ws' b) : a = b := by
  have := Cat.n0_le h
  unfold lowRen at e; split at e <;> split at e <;> omega

theorem plusRen_low (a : ℕ) (ha : a < Cat.n1 ws) : Cat.plusRen ws ws' a = Cat.lowRen ws ws' a := by
  simp [plusRen, ha]

theorem plusRen_dual (q : ℕ) (hq : q < Cat.n1 ws) :
    Cat.plusRen ws ws' (Cat.n1 ws + q) = Cat.n1 ws' + Cat.lowRen ws ws' q := by
  simp only [plusRen, show ¬ Cat.n1 ws + q < Cat.n1 ws by omega, show Cat.n1 ws + q < 2 * Cat.n1 ws by omega,
    if_true, if_false, Nat.add_sub_cancel_left]

theorem plusRen_cat (q r : ℕ) (hq : q < Cat.n1 ws) (hr : r < 16) :
    Cat.plusRen ws ws' (2 * Cat.n1 ws + (16 * q + r)) = 2 * Cat.n1 ws' + (16 * Cat.lowRen ws ws' q + r) := by
  simp only [plusRen, show ¬ 2 * Cat.n1 ws + (16 * q + r) < Cat.n1 ws by omega,
    show ¬ 2 * Cat.n1 ws + (16 * q + r) < 2 * Cat.n1 ws by omega,
    show 2 * Cat.n1 ws + (16 * q + r) < 18 * Cat.n1 ws by omega, if_true, if_false,
    show (2 * Cat.n1 ws + (16 * q + r) - 2 * Cat.n1 ws) / 16 = q by omega,
    show (2 * Cat.n1 ws + (16 * q + r) - 2 * Cat.n1 ws) % 16 = r by omega]
  omega

theorem divmod_unique {L x y r r' : ℕ} (hr : r < L) (hr' : r' < L) (e : L * x + r = L * y + r') : x = y ∧ r = r' := by
  have hL : 0 < L := by omega
  have h1 : (L * x + r) / L = x := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : (L * y + r') / L = y := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hr', Nat.zero_add]
  have hx : x = y := by rw [← h1, e, h2]
  subst hx
  exact ⟨rfl, by omega⟩

theorem plusRen_trans (q r : ℕ) (hq : q < Cat.n1 ws) (hr : r < 4 * Cat.letters.length) :
    Cat.plusRen ws ws' (18 * Cat.n1 ws + (4 * Cat.letters.length * q + r)) =
      18 * Cat.n1 ws' + (4 * Cat.letters.length * Cat.lowRen ws ws' q + r) := by
  set L4 := 4 * Cat.letters.length with hL4
  have hlt : L4 * q + r < L4 * Cat.n1 ws := by
    calc L4 * q + r < L4 * q + L4 := by omega
      _ = L4 * (q + 1) := by ring
      _ ≤ L4 * Cat.n1 ws := Nat.mul_le_mul_left _ hq
  have hL : 0 < L4 := by omega
  have hdiv : (18 * Cat.n1 ws + (L4 * q + r) - 18 * Cat.n1 ws) / L4 = q := by
    rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (18 * Cat.n1 ws + (L4 * q + r) - 18 * Cat.n1 ws) % L4 = r := by
    rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simp only [plusRen, ← hL4, show ¬ 18 * Cat.n1 ws + (L4 * q + r) < Cat.n1 ws by omega,
    show ¬ 18 * Cat.n1 ws + (L4 * q + r) < 2 * Cat.n1 ws by omega,
    show ¬ 18 * Cat.n1 ws + (L4 * q + r) < 18 * Cat.n1 ws by omega,
    show 18 * Cat.n1 ws + (L4 * q + r) < 18 * Cat.n1 ws + L4 * Cat.n1 ws by omega, if_true, if_false, hdiv, hmod]
  omega

theorem plusRen_high (a : ℕ) (ha : 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws ≤ a) :
    Cat.plusRen ws ws' a =
      a + (18 * Cat.n1 ws' + 4 * Cat.letters.length * Cat.n1 ws') - (18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws) := by
  have h0 : 0 ≤ 4 * Cat.letters.length * Cat.n1 ws := Nat.zero_le _
  simp only [plusRen, show ¬ a < Cat.n1 ws by omega, show ¬ a < 2 * Cat.n1 ws by omega,
    show ¬ a < 18 * Cat.n1 ws by omega, show ¬ a < 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws by omega,
    if_false]

/-- **Every address lies in one region.** -/
theorem regions (a : ℕ) :
    a < Cat.n1 ws ∨ (∃ q < Cat.n1 ws, a = Cat.n1 ws + q) ∨
      (∃ q < Cat.n1 ws, ∃ r < 16, a = 2 * Cat.n1 ws + (16 * q + r)) ∨
      (∃ q < Cat.n1 ws, ∃ r < 4 * Cat.letters.length, a = 18 * Cat.n1 ws + (4 * Cat.letters.length * q + r)) ∨
      18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws ≤ a := by
  have hL := Cat.letters_pos
  by_cases h1 : a < Cat.n1 ws
  · exact Or.inl h1
  by_cases h2 : a < 2 * Cat.n1 ws
  · exact Or.inr (Or.inl ⟨a - Cat.n1 ws, by omega, by omega⟩)
  by_cases h3 : a < 18 * Cat.n1 ws
  · exact Or.inr (Or.inr (Or.inl ⟨(a - 2 * Cat.n1 ws) / 16, by omega, (a - 2 * Cat.n1 ws) % 16, by omega, by omega⟩))
  by_cases h4 : a < 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws
  · set L4 := 4 * Cat.letters.length with hL4
    have hL4p : 0 < L4 := by omega
    have hdm := Nat.div_add_mod (a - 18 * Cat.n1 ws) L4
    have hq : (a - 18 * Cat.n1 ws) / L4 < Cat.n1 ws := by
      rw [Nat.div_lt_iff_lt_mul hL4p]
      have : L4 * Cat.n1 ws = Cat.n1 ws * L4 := Nat.mul_comm _ _
      omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(a - 18 * Cat.n1 ws) / L4, hq, (a - 18 * Cat.n1 ws) % L4,
      Nat.mod_lt _ hL4p, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

/-! ## The addresses that the expansion reads -/

theorem plusRen_flatAddr (h : Cat.FlatExt ws ws') (i : ℕ) (hi : i < ws.length) :
    Cat.plusRen ws ws' (Cat.flatAddr ws i) = Cat.flatAddr ws' i := by
  have hlt := Cat.flatAddr_lt ws i hi
  rw [plusRen_low _ _ (by unfold n1 n0 at *; omega), h.addr i hi]
  unfold lowRen n0; simp [hlt]

theorem plusRen_emptyAddr (h : Cat.FlatExt ws ws') : Cat.plusRen ws ws' (Cat.emptyAddr ws) = Cat.emptyAddr ws' := by
  have := Cat.n0_le h
  rw [plusRen_low _ _ (by unfold emptyAddr n1; omega)]
  unfold lowRen emptyAddr; rw [if_neg (lt_irrefl _)]; omega

theorem plusRen_leafAddr (h : Cat.FlatExt ws ws') (a : Letter) (ha : a ∈ Cat.letters) :
    Cat.plusRen ws ws' (Cat.leafAddr ws a) = Cat.leafAddr ws' a := by
  have := Cat.n0_le h
  have hidx : Cat.letters.idxOf a < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha
  rw [plusRen_low _ _ (by unfold leafAddr n1; omega)]
  unfold lowRen leafAddr; rw [if_neg (by omega)]; omega

theorem plusRen_lowRen (q : ℕ) (hq : q < Cat.n1 ws) : Cat.plusRen ws ws' q = Cat.lowRen ws ws' q :=
  plusRen_low _ _ hq

theorem plusRen_dualAddr (q : ℕ) (hq : q < Cat.n1 ws) :
    Cat.plusRen ws ws' (Cat.dualAddr ws q) = Cat.dualAddr ws' (Cat.plusRen ws ws' q) := by
  rw [dualAddr, plusRen_dual _ _ hq, plusRen_low _ _ hq]; rfl

theorem plusRen_portNode (q : ℕ) (hq : q < Cat.n1 ws) (b : Bool) :
    Cat.plusRen ws ws' (Cat.portNode ws q b) = Cat.portNode ws' (Cat.plusRen ws ws' q) b := by
  cases b
  · rfl
  · exact plusRen_dualAddr _ _ hq

theorem catAddr_eq (q : ℕ) (b s c after : Bool) :
    Cat.catAddr ws q b s c after = 2 * Cat.n1 ws + (16 * q + (8 * b.toNat + 2 * colourIndex s c + after.toNat)) := by
  unfold catAddr; omega

theorem catAddr_rest_lt (b s c after : Bool) : 8 * b.toNat + 2 * colourIndex s c + after.toNat < 16 := by
  unfold colourIndex; cases b <;> cases s <;> cases c <;> cases after <;> decide

theorem plusRen_catAddr (q : ℕ) (hq : q < Cat.n1 ws) (b s c after : Bool) :
    Cat.plusRen ws ws' (Cat.catAddr ws q b s c after) = Cat.catAddr ws' (Cat.plusRen ws ws' q) b s c after := by
  rw [catAddr_eq, plusRen_cat _ _ _ hq (catAddr_rest_lt b s c after), catAddr_eq, plusRen_low _ _ hq]

theorem transAddr_eq (q : ℕ) (b : Bool) (a : Letter) (after : Bool) :
    Cat.transAddr ws q b a after = 18 * Cat.n1 ws + (4 * Cat.letters.length * q +
      (2 * Cat.letters.length * b.toNat + 2 * Cat.letters.idxOf a + (!after).toNat)) := by
  unfold transAddr; omega

theorem transAddr_rest_lt (b : Bool) (a : Letter) (ha : a ∈ Cat.letters) (after : Bool) :
    2 * Cat.letters.length * b.toNat + 2 * Cat.letters.idxOf a + (!after).toNat < 4 * Cat.letters.length := by
  have hidx : Cat.letters.idxOf a < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha
  cases b <;> cases after <;> simp <;> omega

theorem plusRen_transAddr (q : ℕ) (hq : q < Cat.n1 ws) (b : Bool) (a : Letter) (ha : a ∈ Cat.letters) (after : Bool) :
    Cat.plusRen ws ws' (Cat.transAddr ws q b a after) = Cat.transAddr ws' (Cat.plusRen ws ws' q) b a after := by
  rw [transAddr_eq, plusRen_trans _ _ _ hq (transAddr_rest_lt Cat b a ha after), transAddr_eq, plusRen_low _ _ hq]

/-! ## The program of the expansion contains the old one -/

theorem catNodes_ren (h : Cat.FlatExt ws ws') (q : ℕ) (hq : q < Cat.n1 ws) :
    Cat.catNodes ws' (Cat.lowRen ws ws' q) = (Cat.catNodes ws q).map (WordNode.map (Cat.plusRen ws ws')) := by
  have hp : ∀ b, Cat.portNode ws' (Cat.lowRen ws ws' q) b = Cat.plusRen ws ws' (Cat.portNode ws q b) := by
    intro b; rw [plusRen_portNode _ _ hq, plusRen_low _ _ hq]
  have hl : ∀ s c, Cat.leafAddr ws' (Cat.colourLetter s c) = Cat.plusRen ws ws' (Cat.leafAddr ws (Cat.colourLetter s c)) :=
    fun s c => (plusRen_leafAddr _ h _ (Cat.colourLetter_mem s c)).symm
  simp [catNodes, WordNode.map, hp, hl]

theorem transNodes_ren (h : Cat.FlatExt ws ws') (q : ℕ) (hq : q < Cat.n1 ws) :
    Cat.transNodes ws' (Cat.lowRen ws ws' q) = (Cat.transNodes ws q).map (WordNode.map (Cat.plusRen ws ws')) := by
  have hp : ∀ b, Cat.portNode ws' (Cat.lowRen ws ws' q) b = Cat.plusRen ws ws' (Cat.portNode ws q b) := by
    intro b; rw [plusRen_portNode _ _ hq, plusRen_low _ _ hq]
  unfold transNodes
  simp only [List.map_flatMap, List.map_cons, List.map_nil, WordNode.map, hp]
  congr 1
  funext b
  apply List.flatMap_congr
  intro a ha
  rw [plusRen_leafAddr _ h _ ha]

theorem map_eq_self_of_kids {f : ℕ → ℕ} : ∀ (nd : WordNode ℕ ℕ), (∀ c ∈ nodeKids nd, f c = c) → nd.map f = nd
  | .empty, _ => rfl
  | .letter _ _, _ => rfl
  | .cat a b, hk => by simp [WordNode.map, hk a (by simp [nodeKids]), hk b (by simp [nodeKids])]
  | .dual a, hk => by simp [WordNode.map, hk a (by simp [nodeKids])]

theorem lowNodes_getD_flat (a : ℕ) (ha : a < Cat.n0 ws) : (Cat.lowNodes ws).getD a .empty = (Cat.flat ws).getD a .empty := by
  unfold lowNodes; rw [List.append_assoc, List.getD_append _ _ _ _ ha]

theorem lowNodes_getD_rest (h : Cat.FlatExt ws ws') (a : ℕ) (ha : Cat.n0 ws ≤ a) (ha' : a < Cat.n1 ws) :
    (Cat.lowNodes ws').getD (a + (Cat.n0 ws' - Cat.n0 ws)) .empty = (Cat.lowNodes ws).getD a .empty := by
  have := Cat.n0_le h
  have hn : Cat.n0 ws = (Cat.flat ws).length := rfl
  have hn' : Cat.n0 ws' = (Cat.flat ws').length := rfl
  unfold lowNodes
  rw [List.append_assoc, List.append_assoc, List.getD_append_right (Cat.flat ws') _ _ _ (by omega),
    List.getD_append_right (Cat.flat ws) _ _ _ (by omega)]
  congr 1
  omega

/-- **The program of the expansion of an extended program contains the old one, renamed.** -/
theorem plusProgram_progRename (h : Cat.FlatExt ws ws') :
    ProgRename (Cat.plusProgram ws) (Cat.plusProgram ws') (Cat.plusRen ws ws') := by
  have h0 := Cat.n0_le h
  have h1 := Cat.n1_le h
  have hsub := Cat.n1_sub h
  have hL := Cat.letters_pos
  have hn01 : Cat.n0 ws < Cat.n1 ws := Cat.n0_lt_n1' ws
  have hn01' : Cat.n0 ws' < Cat.n1 ws' := Cat.n0_lt_n1' ws'
  have hmul : 4 * Cat.letters.length * Cat.n1 ws ≤ 4 * Cat.letters.length * Cat.n1 ws' := Nat.mul_le_mul_left _ h1
  -- the image of every address, by region
  have img : ∀ a, (a < Cat.n1 ws ∧ Cat.plusRen ws ws' a < Cat.n1 ws') ∨
      (Cat.n1 ws ≤ a ∧ a < 2 * Cat.n1 ws ∧ Cat.n1 ws' ≤ Cat.plusRen ws ws' a ∧ Cat.plusRen ws ws' a < 2 * Cat.n1 ws') ∨
      (2 * Cat.n1 ws ≤ a ∧ a < 18 * Cat.n1 ws ∧ 2 * Cat.n1 ws' ≤ Cat.plusRen ws ws' a ∧
        Cat.plusRen ws ws' a < 18 * Cat.n1 ws') ∨
      (18 * Cat.n1 ws ≤ a ∧ a < 18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws ∧ 18 * Cat.n1 ws' ≤ Cat.plusRen ws ws' a ∧
        Cat.plusRen ws ws' a < 18 * Cat.n1 ws' + 4 * Cat.letters.length * Cat.n1 ws') ∨
      (18 * Cat.n1 ws + 4 * Cat.letters.length * Cat.n1 ws ≤ a ∧ 18 * Cat.n1 ws' + 4 * Cat.letters.length * Cat.n1 ws' ≤ Cat.plusRen ws ws' a) := by
    intro a
    rcases Cat.regions (ws := ws) a with ha | ⟨q, hq, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ha
    · exact Or.inl ⟨ha, by rw [plusRen_low _ _ ha]; exact Cat.lowRen_lt h a ha⟩
    · have := Cat.lowRen_lt h q hq
      exact Or.inr (Or.inl ⟨by omega, by omega, by rw [plusRen_dual _ _ hq]; omega, by rw [plusRen_dual _ _ hq]; omega⟩)
    · have := Cat.lowRen_lt h q hq
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by rw [plusRen_cat _ _ _ hq hr]; omega,
        by rw [plusRen_cat _ _ _ hq hr]; omega⟩))
    · have := Cat.lowRen_lt h q hq
      have hb : 4 * Cat.letters.length * q + r < 4 * Cat.letters.length * Cat.n1 ws := by
        calc 4 * Cat.letters.length * q + r < 4 * Cat.letters.length * q + 4 * Cat.letters.length := by omega
          _ = 4 * Cat.letters.length * (q + 1) := by ring
          _ ≤ 4 * Cat.letters.length * Cat.n1 ws := Nat.mul_le_mul_left _ hq
      have hb' : 4 * Cat.letters.length * Cat.lowRen ws ws' q + r < 4 * Cat.letters.length * Cat.n1 ws' := by
        calc 4 * Cat.letters.length * Cat.lowRen ws ws' q + r < 4 * Cat.letters.length * Cat.lowRen ws ws' q + 4 * Cat.letters.length := by omega
          _ = 4 * Cat.letters.length * (Cat.lowRen ws ws' q + 1) := by ring
          _ ≤ 4 * Cat.letters.length * Cat.n1 ws' := Nat.mul_le_mul_left _ this
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by rw [plusRen_trans _ _ _ hq hr]; omega,
        by rw [plusRen_trans _ _ _ hq hr]; omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by rw [plusRen_high _ _ ha]; omega⟩)))
  have hlowkids : ∀ a, Cat.n0 ws ≤ a → a < Cat.n1 ws → nodeKids ((Cat.lowNodes ws).getD a .empty) = [] := by
    intro a ha ha'
    have hn : Cat.n0 ws = (Cat.flat ws).length := rfl
    unfold lowNodes
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    rcases Nat.eq_zero_or_pos (a - (Cat.flat ws).length) with h0 | h0
    · rw [h0]; rfl
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      have hi : a - (Cat.flat ws).length - ([WordNode.empty] : WordProgram).length < Cat.letters.length := by
        simp; unfold n1 at ha'; omega
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      rfl
  have hcatkids : ∀ q < Cat.n1 ws, ∀ nd ∈ Cat.catNodes ws q, ∀ c ∈ nodeKids nd, c < 2 * Cat.n1 ws := by
    intro q hq nd hnd c hc
    have hl : ∀ s c', Cat.leafAddr ws (Cat.colourLetter s c') < 2 * Cat.n1 ws := by
      intro s c'
      have := List.idxOf_lt_length_iff.mpr (Cat.colourLetter_mem s c')
      unfold leafAddr n1; omega
    have hp : ∀ b, Cat.portNode ws q b < 2 * Cat.n1 ws := fun b => Cat.portNode_lt ws q hq b
    have hq2 : q < 2 * Cat.n1 ws := by omega
    have hd2 : Cat.dualAddr ws q < 2 * Cat.n1 ws := hp true
    simp only [catNodes, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [nodeKids, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> first | exact hl _ _ | exact hp _ | exact hq2 | exact hd2
  have htranskids : ∀ q < Cat.n1 ws, ∀ nd ∈ Cat.transNodes ws q, ∀ c ∈ nodeKids nd, c < 2 * Cat.n1 ws := by
    intro q hq nd hnd c hc
    have hp : ∀ b, Cat.portNode ws q b < 2 * Cat.n1 ws := fun b => Cat.portNode_lt ws q hq b
    simp only [transNodes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hnd
    obtain ⟨b, -, x, hx, hnd⟩ := hnd
    have hl : Cat.leafAddr ws x < 2 * Cat.n1 ws := by
      have := List.idxOf_lt_length_iff.mpr hx
      unfold leafAddr n1; omega
    have hq2 : q < 2 * Cat.n1 ws := by omega
    have hd2 : Cat.dualAddr ws q < 2 * Cat.n1 ws := hp true
    rcases hnd with rfl | rfl <;> simp only [nodeKids, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> first | exact hl | exact hp _ | exact hq2 | exact hd2
  have hsmall : ∀ c, c < 2 * Cat.n1 ws → Cat.plusRen ws ws' c < 2 * Cat.n1 ws' := by
    intro c hc
    rcases img c with h' | h' | h' | h' | h' <;> omega
  have hflatget : ∀ a, a < Cat.n0 ws → (Cat.flat ws').getD a .empty = (Cat.flat ws).getD a .empty := by
    intro a ha
    obtain ⟨t, ht⟩ := h.pre
    rw [← ht, List.getD_append _ _ _ _ ha]
  have htb : ∀ q r, q < Cat.n1 ws → r < 4 * Cat.letters.length →
      4 * Cat.letters.length * q + r < 4 * Cat.letters.length * Cat.n1 ws := by
    intro q r hq hr
    calc 4 * Cat.letters.length * q + r < 4 * Cat.letters.length * q + 4 * Cat.letters.length := by omega
      _ = 4 * Cat.letters.length * (q + 1) := by ring
      _ ≤ 4 * Cat.letters.length * Cat.n1 ws := Nat.mul_le_mul_left _ hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- injective
    intro a b e
    have ia := img a
    have ib := img b
    rcases Cat.regions (ws := ws) a with ha | ⟨q, hq, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ha <;>
    rcases Cat.regions (ws := ws) b with hb | ⟨q', hq', rfl⟩ | ⟨q', hq', r', hr', rfl⟩ | ⟨q', hq', r', hr', rfl⟩ | hb
    all_goals first
      | omega
      | (rw [plusRen_low _ _ ha, plusRen_low _ _ hb] at e; exact Cat.lowRen_inj h e)
      | (rw [plusRen_dual _ _ hq, plusRen_dual _ _ hq'] at e
         rw [Cat.lowRen_inj h (by omega : Cat.lowRen ws ws' q = Cat.lowRen ws ws' q')])
      | (rw [plusRen_cat _ _ _ hq hr, plusRen_cat _ _ _ hq' hr'] at e
         obtain ⟨e1, e2⟩ := divmod_unique hr hr'
           (by omega : 16 * Cat.lowRen ws ws' q + r = 16 * Cat.lowRen ws ws' q' + r')
         rw [Cat.lowRen_inj h e1, e2])
      | (rw [plusRen_trans _ _ _ hq hr, plusRen_trans _ _ _ hq' hr'] at e
         obtain ⟨e1, e2⟩ := divmod_unique hr hr'
           (by omega : 4 * Cat.letters.length * Cat.lowRen ws ws' q + r =
             4 * Cat.letters.length * Cat.lowRen ws ws' q' + r')
         rw [Cat.lowRen_inj h e1, e2])
      | (rw [plusRen_high _ _ ha, plusRen_high _ _ hb] at e; omega)
      | (have := htb q r hq hr; omega)
      | (have := htb q' r' hq' hr'; omega)
  · -- no address moves down
    intro a
    rcases Cat.regions (ws := ws) a with ha | ⟨q, hq, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ha
    · rw [plusRen_low _ _ ha]; exact Cat.lowRen_le h a
    · rw [plusRen_dual _ _ hq]; have := Cat.lowRen_le h q; omega
    · rw [plusRen_cat _ _ _ hq hr]; have := Cat.lowRen_le h q; omega
    · rw [plusRen_trans _ _ _ hq hr]
      have := Nat.mul_le_mul_left (4 * Cat.letters.length) (Cat.lowRen_le h q)
      omega
    · rw [plusRen_high _ _ ha]; omega
  · -- the children
    intro a c hc
    rcases Cat.regions (ws := ws) a with ha | ⟨q, hq, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ha
    · rw [getD_low _ _ _ ha] at hc
      by_cases ha0 : a < Cat.n0 ws
      · rw [lowNodes_getD_flat _ _ ha0] at hc
        have hc0 : c < Cat.n0 ws := h.kids a ha0 c hc
        rw [plusRen_low _ _ ha, plusRen_low _ _ (by omega)]
        unfold lowRen; rw [if_pos ha0, if_pos hc0]
      · rw [hlowkids a (by omega) ha] at hc; simp at hc
    · rw [getD_dual _ _ _ hq] at hc
      simp only [nodeKids, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have := Cat.lowRen_lt h c hq
      rw [plusRen_dual _ _ hq, plusRen_low _ _ hq]
      constructor <;> intro <;> omega
    · rw [getD_cat _ _ _ _ hq hr] at hc
      have hc2 := hcatkids q hq _ (List.getElem_mem _) c hc
      have := hsmall c hc2
      rw [plusRen_cat _ _ _ hq hr]
      constructor <;> intro <;> omega
    · rw [getD_trans _ _ _ _ hq hr] at hc
      have hc2 := htranskids q hq _ (List.getElem_mem _) c hc
      have := hsmall c hc2
      rw [plusRen_trans _ _ _ hq hr]
      constructor <;> intro <;> omega
    · rw [getD_high _ _ _ ha] at hc; simp [nodeKids] at hc
  · -- the nodes
    intro a
    rcases Cat.regions (ws := ws) a with ha | ⟨q, hq, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ⟨q, hq, r, hr, rfl⟩ | ha
    · rw [plusRen_low _ _ ha, getD_low _ _ _ ha]
      by_cases ha0 : a < Cat.n0 ws
      · have hl : Cat.lowRen ws ws' a = a := by unfold lowRen; rw [if_pos ha0]
        rw [hl, getD_low _ _ _ (by omega), lowNodes_getD_flat _ _ (by omega), lowNodes_getD_flat _ _ ha0,
          hflatget a ha0]
        refine (map_eq_self_of_kids _ fun c hc => ?_).symm
        have hc0 : c < Cat.n0 ws := h.kids a ha0 c hc
        rw [plusRen_low _ _ (by omega)]
        unfold lowRen; rw [if_pos hc0]
      · have hl : Cat.lowRen ws ws' a = a + (Cat.n0 ws' - Cat.n0 ws) := by unfold lowRen; rw [if_neg ha0]
        rw [hl, getD_low _ _ _ (by omega), lowNodes_getD_rest _ h a (by omega) ha]
        exact (map_eq_self_of_kids _ fun c hc => by rw [hlowkids a (by omega) ha] at hc; simp at hc).symm
    · rw [plusRen_dual _ _ hq, getD_dual _ _ _ (Cat.lowRen_lt h q hq), getD_dual _ _ _ hq]
      simp [WordNode.map, plusRen_low _ _ hq]
    · rw [plusRen_cat _ _ _ hq hr, getD_cat _ _ _ _ (Cat.lowRen_lt h q hq) hr, getD_cat _ _ _ _ hq hr]
      simp only [catNodes_ren _ h q hq, List.getElem_map]
    · rw [plusRen_trans _ _ _ hq hr, getD_trans _ _ _ _ (Cat.lowRen_lt h q hq) hr, getD_trans _ _ _ _ hq hr]
      simp only [transNodes_ren _ h q hq, List.getElem_map]
    · rw [getD_high _ _ _ ha, getD_high _ _ _ (by rw [plusRen_high _ _ ha]; omega)]
      rfl

end PlusCatalogue

end SymPlGH.Paper.Section14Record
