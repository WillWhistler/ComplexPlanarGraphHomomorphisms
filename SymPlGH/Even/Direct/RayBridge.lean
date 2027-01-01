module

public import SymPlGH.Even.Direct.RayTablesAt
public import SymPlGH.Even.Direct.IslandGramRays

/-!
# The ray table of a shore as a table automaton

Lemma 14.22: the rays of a
family of messages of a shore form an explicit finite table (`ReplayTable.RayFamily.list`), closed under the COPY
product and the wraps by the old letters of the shore. Its entries, and the counits of its entries, are the symbols of a
table automaton (`ReplayTable.RayFamily.rayTabs`): the letter tables, the COPY table and the counit table send the index
of a ray to the index of the ray of the step, the symbol of a decoder of the shore on its type word is the index of its
ray there (zero on every other word), and the range table of a vacuum reads the range test on the counit. These tables
follow the steps on the rays (`ReplayTable.RayFamily.simulatesAt`) and the rays of the messages of the trees of the
shore follow the steps (`ReplayTable.RayFamily.treeRaysAt`), so the choice on the symbols chooses the vacuum of
Lemma 14.22 for every good tree of the shore (`ReplayTable.RayFamily.rayTabs_chooseSym`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CoreProg

/-! ## Lists of pairs and tables -/

/-- Looking up in a graph table gives the value at a listed key. -/
theorem lookup_graph_ite {α β : Type} [BEq α] [LawfulBEq α] (g : α → β) (a : α) (l : List α) :
    (l.map fun x => (x, g x)).lookup a = if a ∈ l then some (g a) else none := by
  split
  · exact List.lookup_graph g ‹a ∈ l›
  · rename_i h
    induction l with
    | nil => rfl
    | cons x l ih =>
        have hx : (a == x) = false := beq_false_of_ne fun e => h (by rw [e]; exact List.mem_cons_self)
        simp only [List.map_cons, List.lookup, hx]
        exact ih fun h' => h (List.mem_cons_of_mem _ h')

/-- The entry of a shore in a list keyed by the shore. -/
theorem lookup_shore {β : Type} (g : ℕ → β) (s : Bool) (l : List ℕ) (x : ℕ) :
    (l.map fun y => ((s, y), g y)).lookup (s, x) = if x ∈ l then some (g x) else none := by
  have e : (l.map fun y => ((s, y), g y)) = ((l.map fun y => (s, y)).map fun p => (p, g p.2)) := by
    rw [List.map_map]
    rfl
  rw [e, lookup_graph_ite]
  simp

/-- The table of a function applies it below `n`. -/
theorem tabApply_tabOf_lt {n : ℕ} (f : ℕ → ℕ) {j : ℕ} (hj : j < n) : tabApply (tabOf n f) j = f j := by
  simp [tabApply, tabOf, List.getD_eq_getElem?_getD, hj]

/-- Reading a mapped range at an index in range is the value there. -/
theorem getD_map_range {α : Type} {n : ℕ} (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The identity table is valid. -/
theorem tabOf_id_valid (n : ℕ) : (tabOf n id).length = n ∧ ∀ j ∈ tabOf n id, j < n := by
  simp [tabOf]

/-! ## The values of the symbols -/

variable {K : Type} [Field K] [StarRing K] [DecidableEq K]

/-- **The values of the symbols**: a ray of a message or a ray of a root. -/
abbrev RayVal (q : ℕ) (K : Type) := Option (GramMsg q K) ⊕ Option (GramRoot q K)

/-- The wrap of a value by a letter at a shore: the wrap of a ray of a message, a ray of a root unchanged. -/
def ReplayTable.wrapV (T : ReplayTable K) (s : Bool) (a : Letter) : RayVal T.q K → RayVal T.q K
  | .inl ρ => .inl (T.wrapRay s a ρ)
  | .inr y => .inr y

/-- The COPY product of two values: the product of two rays of messages, the symbol of zero otherwise. -/
def copyV {q : ℕ} : RayVal q K → RayVal q K → RayVal q K
  | .inl ρ, .inl ρ' => .inl (copyRay ρ ρ')
  | _, _ => .inl none

/-- The counit of a value: the counit of a ray of a message, a ray of a root unchanged. -/
def counitV {q : ℕ} : RayVal q K → RayVal q K
  | .inl ρ => .inr (counitRay ρ)
  | .inr y => .inr y

/-- The value of a message: its ray. -/
def rayV {q : ℕ} (G : GramMsg q K) : RayVal q K := .inl (rayOf G)

/-- The range test of a vacuum of a shore on a value: the range test on a ray of a root, `false` on a ray of a
message. -/
def rangeV {T : ReplayTable K} {X : T.FoldedExtraction} (I : ∀ b, T.IslandCompletion X b) (s : Bool) (ω : ℕ) :
    RayVal T.q K → Bool
  | .inl _ => false
  | .inr y => rangeRay (IslandGram.readChart T X s (I s).chart ω) y

omit [StarRing K] in
/-- Copying with a counit value gives nothing. -/
theorem copyV_inr {q : ℕ} (y : Option (GramRoot q K)) (v : RayVal q K) : copyV (.inr y) v = .inl none := by
  cases v <;> rfl

/-- The word map of a ray value is the wrapped word ray. -/
theorem ReplayTable.wordR_inl (T : ReplayTable K) (s : Bool) (Y : Word) (ρ : Option (GramMsg T.q K)) :
    RayTabs.wordR T.wrapV s Y (.inl ρ) = .inl (T.wrapWordRay s Y ρ) := by
  induction Y with
  | nil => rfl
  | cons a Y ih =>
      show T.wrapV s a (RayTabs.wordR T.wrapV s Y (.inl ρ)) = .inl (T.wrapRay s a (T.wrapWordRay s Y ρ))
      rw [ih]
      rfl

/-! ## The table automaton of a ray table -/

variable {T : ReplayTable K} {s : Bool} {Act : Set (GramMsg T.q K)}

namespace ReplayTable.RayFamily

variable (F : T.RayFamily s Act)

/-- The counits of the rays of the table. -/
def counits : List (Option (GramRoot T.q K)) := F.list.map counitRay

/-- The symbol of a ray: its index in the table. -/
def symOf (ρ : Option (GramMsg T.q K)) : ℕ := F.list.idxOf ρ

/-- The number of symbols: the rays of the table, then their counits. -/
def nSym : ℕ := F.list.length + F.list.length

/-- **The value of a symbol**: a ray of the table, or the counit of a ray of the table. -/
def symVal (i : ℕ) : RayVal T.q K :=
  if i < F.list.length then .inl (F.list.getD i none) else .inr (F.counits.getD (i - F.list.length) none)

/-- The table of a map on the rays of the table, fixing the counits. -/
def onRays (g : Option (GramMsg T.q K) → Option (GramMsg T.q K)) : Tab :=
  tabOf F.nSym fun i => if i < F.list.length then F.symOf (g (F.list.getD i none)) else i

/-- **The ray table of the shore as a table automaton**, with a type word for every decoder of the shore and the
island completions of the vacua. -/
def rayTabs {X : T.FoldedExtraction} (I : ∀ b, T.IslandCompletion X b) (typeWord : ℕ → Word) : RayTabs where
  n := F.nSym
  wrap _ := ⟨F.nSym, T.oldAlphabet.map fun a => (a, F.onRays (T.wrapRay s a))⟩
  copyT := (List.range F.nSym).map fun i => tabOf F.nSym fun j =>
    if i < F.list.length ∧ j < F.list.length then F.symOf (copyRay (F.list.getD i none) (F.list.getD j none))
    else F.symOf none
  counitT := tabOf F.nSym fun i => if i < F.list.length then F.list.length + i else i
  emptyS := F.symOf (T.graftsRay s (fun _ => []) [])
  zeroS := F.symOf none
  leafT := (T.decoders s).map fun dec => ((s, dec), (typeWord dec, F.symOf (T.decoderRay s dec (typeWord dec))))
  rangeT := (T.vacua s).map fun ω => ((s, ω), (List.range F.nSym).map fun i => rangeV I s ω (F.symVal i))

/-- The symbol of a ray is at most the number of rays. -/
theorem symOf_le (ρ : Option (GramMsg T.q K)) : F.symOf ρ ≤ F.list.length := List.idxOf_le_length

/-- The list of rays is nonempty. -/
theorem list_pos : 0 < F.list.length := List.length_pos_of_mem (F.mem_list.mpr F.zero_mem)

/-- There are more symbols than rays. -/
theorem length_lt_nSym : F.list.length < F.nSym := by
  have := F.list_pos
  unfold nSym
  omega

/-- Every symbol is below the number of symbols. -/
theorem symOf_lt_nSym (ρ : Option (GramMsg T.q K)) : F.symOf ρ < F.nSym :=
  lt_of_le_of_lt (F.symOf_le ρ) F.length_lt_nSym

/-- The symbol of a ray of the table is below the number of rays. -/
theorem symOf_lt {ρ : Option (GramMsg T.q K)} (h : ρ ∈ F.table) : F.symOf ρ < F.list.length :=
  List.idxOf_lt_length_iff.mpr (F.mem_list.mpr h)

/-- The ray at the symbol of a ray of the table is that ray. -/
theorem getD_symOf {ρ : Option (GramMsg T.q K)} (h : ρ ∈ F.table) : F.list.getD (F.symOf ρ) none = ρ := by
  rw [List.getD_eq_getElem _ _ (F.symOf_lt h)]
  exact List.getElem_idxOf (F.symOf_lt h)

/-- The value of the symbol of a ray of the table is that ray. -/
theorem symVal_symOf {ρ : Option (GramMsg T.q K)} (h : ρ ∈ F.table) : F.symVal (F.symOf ρ) = .inl ρ := by
  unfold symVal
  rw [ite_eq_left (F.symOf_lt h), F.getD_symOf h]

/-- Every listed ray is in the table. -/
theorem getD_mem_table {i : ℕ} (hi : i < F.list.length) : F.list.getD i none ∈ F.table := by
  rw [List.getD_eq_getElem _ _ hi]
  exact F.mem_list.mp (List.getElem_mem hi)

/-- The value of a symbol below the number of rays is the listed ray. -/
theorem symVal_lt {i : ℕ} (hi : i < F.list.length) : F.symVal i = .inl (F.list.getD i none) := by
  unfold symVal
  rw [ite_eq_left hi]

/-- The value of a symbol beyond the rays is a counit value. -/
theorem symVal_ge {i : ℕ} (hi : ¬ i < F.list.length) : ∃ y, F.symVal i = .inr y :=
  ⟨_, by unfold symVal; rw [ite_eq_right hi]⟩

/-- The value of a shifted symbol is the counit of the listed ray. -/
theorem symVal_counit {i : ℕ} (hi : i < F.list.length) :
    F.symVal (F.list.length + i) = .inr (counitRay (F.list.getD i none)) := by
  unfold symVal counits
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

/-- The table on rays is valid. -/
theorem onRays_valid (g : Option (GramMsg T.q K) → Option (GramMsg T.q K)) :
    (F.onRays g).length = F.nSym ∧ ∀ j ∈ F.onRays g, j < F.nSym := by
  refine ⟨by simp [onRays, tabOf], fun j hj => ?_⟩
  simp only [onRays, tabOf, List.mem_map, List.mem_range] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  split
  · exact F.symOf_lt_nSym _
  · exact hi

/-- The table on rays applies `g` to the listed rays and fixes the other symbols. -/
theorem onRays_apply (g : Option (GramMsg T.q K) → Option (GramMsg T.q K)) {i : ℕ} (hi : i < F.nSym) :
    tabApply (F.onRays g) i = if i < F.list.length then F.symOf (g (F.list.getD i none)) else i :=
  tabApply_tabOf_lt _ hi

variable {X : T.FoldedExtraction} (I : ∀ b, T.IslandCompletion X b) (typeWord : ℕ → Word)

/-- The wrap table of the ray tables is the table of the wrap ray of an old letter. -/
theorem wrapT_rayTabs (s' : Bool) (a : Letter) : ((F.rayTabs I typeWord).wrap s').wrapT a =
    if a ∈ T.oldAlphabet then F.onRays (T.wrapRay s a) else tabOf F.nSym id := by
  show ((T.oldAlphabet.map fun a => (a, F.onRays (T.wrapRay s a))).lookup a).getD (tabOf F.nSym id) = _
  rw [lookup_graph_ite]
  by_cases h : a ∈ T.oldAlphabet <;> simp [h]

/-- The copy of the ray tables applies the copy ray to listed rays. -/
theorem copy_rayTabs {i j : ℕ} (hi : i < F.nSym) (hj : j < F.nSym) :
    (F.rayTabs I typeWord).copy i j = if i < F.list.length ∧ j < F.list.length then
      F.symOf (copyRay (F.list.getD i none) (F.list.getD j none)) else F.symOf none := by
  unfold RayTabs.copy
  rw [show (F.rayTabs I typeWord).copyT.getD i [] = tabOf F.nSym (fun j =>
    if i < F.list.length ∧ j < F.list.length then F.symOf (copyRay (F.list.getD i none) (F.list.getD j none))
    else F.symOf none) from getD_map_range _ _ hi]
  exact tabApply_tabOf_lt _ hj

/-- The counit of the ray tables shifts listed rays. -/
theorem counit_rayTabs {i : ℕ} (hi : i < F.nSym) :
    (F.rayTabs I typeWord).counit i = if i < F.list.length then F.list.length + i else i :=
  tabApply_tabOf_lt _ hi

/-- The leaf symbol of a decoder of the shore is the symbol of its decoder ray. -/
theorem leafSym_rayTabs {dec : ℕ} (hdec : dec ∈ T.decoders s) (w : Word) :
    (F.rayTabs I typeWord).leafSym s dec w =
      if w = typeWord dec then F.symOf (T.decoderRay s dec (typeWord dec)) else F.symOf none := by
  unfold RayTabs.leafSym
  rw [show (F.rayTabs I typeWord).leafT = (T.decoders s).map (fun dec => ((s, dec), (typeWord dec,
    F.symOf (T.decoderRay s dec (typeWord dec))))) from rfl, lookup_shore, ite_eq_left hdec]
  rfl

/-- The leaf symbol of a decoder outside the shore is the symbol of no ray. -/
theorem leafSym_rayTabs_off {dec : ℕ} (hdec : dec ∉ T.decoders s) (w : Word) :
    (F.rayTabs I typeWord).leafSym s dec w = F.symOf none := by
  unfold RayTabs.leafSym
  rw [show (F.rayTabs I typeWord).leafT = (T.decoders s).map (fun dec => ((s, dec), (typeWord dec,
    F.symOf (T.decoderRay s dec (typeWord dec))))) from rfl, lookup_shore, ite_eq_right hdec]
  rfl

/-- **The tables follow the steps on the rays at the shore** (Lemma 14.22): the letter tables of the old letters, the
COPY table and the counit table send the symbol of a value to the symbol of the step, within the symbols. -/
theorem simulatesAt :
    (F.rayTabs I typeWord).SimulatesAt (· ∈ T.oldLetters) F.symVal s T.wrapV copyV counitV where
  valid a := by
    rw [F.wrapT_rayTabs I typeWord s a]
    split
    · exact F.onRays_valid _
    · exact tabOf_id_valid _
  nWrap := rfl
  wrap a i ha hi := by
    unfold WrapData.wrapFun
    rw [F.wrapT_rayTabs I typeWord s a, ite_eq_left (T.mem_oldAlphabet ha), F.onRays_apply _ hi]
    by_cases hil : i < F.list.length
    · rw [ite_eq_left hil, F.symVal_symOf (F.wrap_mem ha (F.getD_mem_table hil)), F.symVal_lt hil]
      rfl
    · rw [ite_eq_right hil]
      obtain ⟨y, hy⟩ := F.symVal_ge hil
      rw [hy]
      rfl
  copyLt i j hi hj := by
    rw [F.copy_rayTabs I typeWord hi hj]
    split
    · exact F.symOf_lt_nSym _
    · exact F.symOf_lt_nSym _
  copy i j hi hj := by
    rw [F.copy_rayTabs I typeWord hi hj]
    split
    · rename_i h
      rw [F.symVal_symOf (F.copy_mem (F.getD_mem_table h.1) (F.getD_mem_table h.2)), F.symVal_lt h.1,
        F.symVal_lt h.2]
      rfl
    · rename_i h
      rw [F.symVal_symOf F.zero_mem]
      by_cases hil : i < F.list.length
      · obtain ⟨y, hy⟩ := F.symVal_ge fun hjl => h ⟨hil, hjl⟩
        rw [F.symVal_lt hil, hy]
        rfl
      · obtain ⟨y, hy⟩ := F.symVal_ge hil
        rw [hy, copyV_inr]
  counitLt i hi := by
    rw [F.counit_rayTabs I typeWord hi]
    split
    · show F.list.length + i < F.nSym
      unfold nSym
      omega
    · exact hi
  counit i hi := by
    rw [F.counit_rayTabs I typeWord hi]
    split
    · rename_i hil
      rw [F.symVal_counit hil, F.symVal_lt hil]
      rfl
    · rename_i hil
      obtain ⟨y, hy⟩ := F.symVal_ge hil
      rw [hy]
      rfl
  emptyLt := F.symOf_lt_nSym _
  leafLt dec w := by
    by_cases hdec : dec ∈ T.decoders s
    · rw [F.leafSym_rayTabs I typeWord hdec]
      split
      · exact F.symOf_lt_nSym _
      · exact F.symOf_lt_nSym _
    · rw [F.leafSym_rayTabs_off I typeWord hdec]
      exact F.symOf_lt_nSym _

/-- **The rays of the messages of the trees of the shore follow the steps** (Lemma 14.22), when every decoder of the
shore has the symbol of zero off its type word. -/
theorem treeRaysAt (offType : ∀ dec ∈ T.decoders s, ∀ Z : Word, Z ≠ typeWord dec → T.decoderRay s dec Z = none)
    (word : ℕ → Word) :
    RayTabs.TreeRaysAt T (F.rayTabs I typeWord) s F.symVal T.wrapV copyV counitV rayV (rangeV I) word
      (fun t ω => t.rangeTest (I t.shore) word ω) where
  strip Y G _ := by
    show (Sum.inl (rayOf (T.stripGram s Y G)) : RayVal T.q K) = RayTabs.wordR T.wrapV s Y (Sum.inl (rayOf G))
    rw [T.rayOf_stripGram, T.wordR_inl]
  copy G₁ G₂ := by
    show (Sum.inl (rayOf (gramCopy G₁ G₂)) : RayVal T.q K) = Sum.inl (copyRay (rayOf G₁) (rayOf G₂))
    rw [rayOf_gramCopy]
  leaf dec input hdec hin := by
    rw [F.leafSym_rayTabs I typeWord hdec]
    by_cases e : word input = typeWord dec
    · rw [ite_eq_left e, F.symVal_symOf (by rw [← e]; exact F.leaf_mem hdec hin)]
      show (Sum.inl (T.decoderRay s dec (word input)) : RayVal T.q K) = Sum.inl (T.decoderRay s dec (typeWord dec))
      rw [e]
    · rw [ite_eq_right e, F.symVal_symOf F.zero_mem]
      show (Sum.inl (T.decoderRay s dec (word input)) : RayVal T.q K) = Sum.inl none
      rw [offType dec hdec _ e]
  empty := by
    show (Sum.inl (T.graftsRay s (fun _ => []) []) : RayVal T.q K) =
      F.symVal (F.symOf (T.graftsRay s (fun _ => []) []))
    rw [F.symVal_symOf (F.empty_mem _)]
  test t ht ω := by
    subst ht
    show t.rangeTest (I t.shore) word ω =
      rangeRay (IslandGram.readChart T X t.shore (I t.shore).chart ω)
        (counitRay (rayOf (T.graftsGram t.shore word t.grafts)))
    rw [RootTree.rangeTest_eq_ray, RootTree.rayOf_gram, T.rayOf_graftsGram]
  range ω i hω hi := by
    unfold RayTabs.range
    rw [show (F.rayTabs I typeWord).rangeT = (T.vacua s).map (fun ω => ((s, ω), (List.range F.nSym).map
      fun i => rangeV I s ω (F.symVal i))) from rfl, lookup_shore, ite_eq_left hω, Option.getD_some]
    exact getD_map_range _ _ hi

/-- **The choice on the symbols of the ray table chooses the vacuum of every good tree of the shore** (Lemma 14.22). -/
theorem rayTabs_chooseSym (offType : ∀ dec ∈ T.decoders s, ∀ Z : Word, Z ≠ typeWord dec → T.decoderRay s dec Z = none)
    {ws : WordProgram} {addr : ℕ → ℕ} {t : RootTree} (ht : t.shore = s)
    (good : t.Good T (fun e => ws.word (addr e))) :
    (F.rayTabs I typeWord).chooseSym (T.vacua t.shore) ws addr t =
      t.chooseVacuum (I t.shore) (fun e => ws.word (addr e)) :=
  (F.rayTabs I typeWord).chooseSym_eq_chooseVacuumAt I (F.simulatesAt I typeWord)
    (F.treeRaysAt I typeWord offType _) ht good

end ReplayTable.RayFamily

end SymPlGH.Record.Direct
