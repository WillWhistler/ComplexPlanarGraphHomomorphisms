module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsNormPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxChain

/-!
# The ports of the regrouped box with its cups carry a new node at most once (Lemma 14.40, (R3); Lemma 14.22)

Let a program refer backwards, with flattened nodes (`PlusCatalogue.FlatCat`). A node has no occurrence in the port of
an earlier node (`portOccs_flat_of_lt`), nor in the port of a dual of an earlier node (`portOccs_flat_dual_ne`); a dual
of an earlier node occurs in its own port exactly once, at its start (`portOccs_flat_dual_self`).

The nodes written for a list of entries (`slRegroupNodes`), each the node of the entry or a fresh dual of it, carry a
node `q` later than all the entries only in the port of `q` itself, at its start (`slRegroupNodes_occ`), and `q` stands
at most once among them (`slRegroupNodes_count`). The cups given back on the box (`slCupChain`) are placed by the nodes
written for their crossings, one after the other (`slCupChain_chainE_nodes`). So, for the box regrouped along a contour
with its cups (`regroupCup_occs`): the occurrences of `q` in the ports of the regrouping stand at one place with one
offset; each port of a cup carries at most one occurrence; either no port of a cup carries `q`, or no port of the
regrouping does and at most one cup does; and the ports of items whose nodes are earlier than `q` carry none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## Occurrences in one port -/

theorem portOccs_eq_nil_iff_false (W : WordProgram) (Q a : ℕ) (b : Bool) :
    portOccs W Q (a, b) = [] ↔ portOccs W Q (a, false) = [] := by
  cases b
  · rfl
  · rw [portOccs_true_eq]; simp

section Flat

variable (hF : Cat.FlatCat) (hB : Backward ws)
include hF hB

/-- **A node has no occurrence in the port of an earlier node.** -/
theorem portOccs_flat_of_lt {m q : ℕ} (hq : q < ws.length) (hmq : m < q) (b : Bool) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws m, b) = [] :=
  portOccs_of_lt _ ((hF ws hB m (by omega) q hq).2.2 hmq)

/-- **A node has no occurrence in the port of a dual of an earlier node.** -/
theorem portOccs_flat_dual_ne {m j q : ℕ} (hm : m < ws.length) (hq : q < ws.length) (h : ws.getD m .empty = .dual j)
    (hjq : j < q) (hmq : m ≠ q) (b : Bool) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws m, b) = [] := by
  rw [portOccs_eq_nil_iff_false, (hF ws hB m hm q hq).2.1 j h, if_neg hmq, List.nil_append]
  exact portOccs_flat_of_lt hF hB hq hjq true

/-- **A dual of an earlier node occurs in its own port exactly once, at its start.** -/
theorem portOccs_flat_dual_self {j q : ℕ} (hq : q < ws.length) (h : ws.getD q .empty = .dual j) (hjq : j < q) :
    portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws q, false) = [(0, false)] ∧
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws q, true) = [(0, true)] := by
  have e : portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws q, false) = [(0, false)] := by
    rw [(hF ws hB q hq q hq).2.1 j h, if_pos rfl, portOccs_flat_of_lt hF hB hq hjq true]; rfl
  refine ⟨e, ?_⟩
  rw [portOccs_true_eq, e]; simp

/-- **The ports of items whose nodes are earlier than `q` carry no occurrence of `q`**, nor do their duals. -/
theorem ports_free_of_lt {q : ℕ} (hq : q < ws.length) (l : List Item)
    (hl : ∀ it ∈ l, ∃ i b, it = Item.node i b ∧ i < q) :
    (∀ w ∈ Cat.ports ws l, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []) ∧
      ∀ w ∈ Cat.ports ws (dualItems l), portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = [] := by
  have h1 : ∀ w ∈ Cat.ports ws l, ∃ i b, w = (Cat.flatAddr ws i, b) ∧ i < q := by
    intro w hw
    obtain ⟨it, hit, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨i, b, rfl, hi⟩ := hl it hit
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hw'
    exact ⟨i, b, hw', hi⟩
  have hn : ∀ it ∈ l, ∃ i b, it = Item.node i b := fun it h => by
    obtain ⟨i, b, e, -⟩ := hl it h; exact ⟨i, b, e⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨i, b, rfl, hi⟩ := h1 w hw
    exact portOccs_flat_of_lt hF hB hq hi b
  · rw [ports_dualItems_of_nodes l hn] at hw
    simp only [dualPorts, List.mem_map, List.mem_reverse] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨i, b, rfl, hi⟩ := h1 v hv
    exact portOccs_flat_of_lt hF hB hq hi _

end Flat

/-! ## The nodes written for a list of entries -/

theorem slRegroupNodes_mem : ∀ (ws₀ : WordProgram) (D : List (ℕ × Bool)) (g : ℕ), g ∈ (slRegroupNodes ws₀ D).1 →
    (∃ x ∈ D, g = x.1) ∨ (ws₀.length ≤ g ∧ g < (slRegroupNodes ws₀ D).2.length)
  | _, [], g, h => by simp [slRegroupNodes] at h
  | ws₀, x :: xs, g, h => by
    have hle := slNearNode_length_le ws₀ x.1 x.2
    obtain ⟨m, hm⟩ := slRegroupNodes_grow_np (slNearNode ws₀ x.1 x.2).2 xs
    simp only [slRegroupNodes] at h ⊢
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · cases hb : x.2
      · right
        have := congrArg List.length hm
        simp only [slNearNode, hb, Bool.false_eq_true, ↓reduceIte, List.length_append] at this ⊢
        simp at this; omega
      · left; exact ⟨x, List.mem_cons_self, by simp [slNearNode, hb]⟩
    · rcases slRegroupNodes_mem _ xs g h with ⟨y, hy, e⟩ | ⟨h1, h2⟩
      · exact .inl ⟨y, List.mem_cons_of_mem _ hy, e⟩
      · exact .inr ⟨by omega, h2⟩

/-- **The nodes written for a list of entries are nodes of entries or fresh duals of them.** -/
theorem slRegroupNodes_shape : ∀ (ws₀ : WordProgram) (D : List (ℕ × Bool)), (∀ x ∈ D, x.1 < ws₀.length) →
    ∀ (more : WordProgram), ∀ g ∈ (slRegroupNodes ws₀ D).1, (∃ x ∈ D, g = x.1) ∨
      (∃ x ∈ D, ((slRegroupNodes ws₀ D).2 ++ more).getD g .empty = .dual x.1 ∧
        g < (slRegroupNodes ws₀ D).2.length)
  | _, [], _, _, g, h => by simp [slRegroupNodes] at h
  | ws₀, x :: xs, hD, more, g, h => by
    have hle := slNearNode_length_le ws₀ x.1 x.2
    obtain ⟨m, hm⟩ := slRegroupNodes_grow_np (slNearNode ws₀ x.1 x.2).2 xs
    have hD' : ∀ y ∈ xs, y.1 < (slNearNode ws₀ x.1 x.2).2.length := fun y hy =>
      lt_of_lt_of_le (hD y (List.mem_cons_of_mem _ hy)) hle
    simp only [slRegroupNodes] at h ⊢
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · cases hb : x.2
      · right
        refine ⟨x, List.mem_cons_self, ?_⟩
        rw [hb] at hm
        rw [hm]
        simp only [slNearNode, hb, Bool.false_eq_true, ↓reduceIte]
        have e : (ws₀ ++ [WordNode.dual x.1]) ++ m ++ more = ws₀ ++ [WordNode.dual x.1] ++ (m ++ more) := by simp
        rw [e]
        obtain ⟨hg, hlt⟩ := getD_appended (base := ws₀) (new := [WordNode.dual x.1]) (more := m ++ more) rfl
          (i := 0) (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hg hlt
        exact ⟨hg, by simp⟩
      · left; exact ⟨x, List.mem_cons_self, by simp [slNearNode, hb]⟩
    · rcases slRegroupNodes_shape _ xs hD' more g h with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
      · exact .inl ⟨y, List.mem_cons_of_mem _ hy, e⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- **A node later than all entries stands at most once among the nodes written for them.** -/
theorem slRegroupNodes_count : ∀ (ws₀ : WordProgram) (D : List (ℕ × Bool)) {q : ℕ}, (∀ x ∈ D, x.1 < q) →
    (slRegroupNodes ws₀ D).1.count q ≤ 1
  | _, [], _, _ => by simp [slRegroupNodes]
  | ws₀, x :: xs, q, hD => by
    have ih := slRegroupNodes_count (slNearNode ws₀ x.1 x.2).2 xs (q := q) fun y hy => hD y (List.mem_cons_of_mem _ hy)
    simp only [slRegroupNodes, List.count_cons]
    by_cases hq : (slNearNode ws₀ x.1 x.2).1 = q
    · have h0 : (slRegroupNodes (slNearNode ws₀ x.1 x.2).2 xs).1.count q = 0 := by
        rw [List.count_eq_zero]
        intro hm
        have hx := hD x List.mem_cons_self
        have hfresh : (slNearNode ws₀ x.1 x.2).1 = ws₀.length ∧ (slNearNode ws₀ x.1 x.2).2.length = ws₀.length + 1 := by
          unfold slNearNode at hq ⊢
          cases hb : x.2
          · simp
          · simp only [hb, ↓reduceIte] at hq; omega
        rcases slRegroupNodes_mem _ xs q hm with ⟨y, hy, e⟩ | ⟨h1, -⟩
        · have := hD y (List.mem_cons_of_mem _ hy); omega
        · omega
      simp [hq, h0]
    · simp only [beq_iff_eq, hq, if_false]; simpa using ih

/-- **A node later than all entries occurs in the ports of the nodes written for them only in its own port, at its
start.** -/
theorem slRegroupNodes_occ (hF : Cat.FlatCat) (hB : Backward ws) (ws₀ : WordProgram) (D : List (ℕ × Bool))
    (hws : ∃ more, ws = (slRegroupNodes ws₀ D).2 ++ more) (hD₀ : ∀ x ∈ D, x.1 < ws₀.length) {q : ℕ}
    (hq : q < ws.length) (hD : ∀ x ∈ D, x.1 < q) :
    ∀ g ∈ (slRegroupNodes ws₀ D).1, ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws g, false),
      g = q ∧ kd = (0, false) := by
  obtain ⟨more, hm⟩ := hws
  intro g hg kd hk
  have hgl : g < ws.length := by
    rcases slRegroupNodes_mem ws₀ D g hg with ⟨x, hx, rfl⟩ | ⟨-, h2⟩
    · have := hD x hx; omega
    · rw [hm, List.length_append]; omega
  rcases slRegroupNodes_shape ws₀ D hD₀ more g hg with ⟨x, hx, rfl⟩ | ⟨x, hx, hd, -⟩
  · rw [portOccs_flat_of_lt hF hB hq (hD x hx)] at hk; simp at hk
  · rw [← hm] at hd
    by_cases hgq : g = q
    · subst hgq
      rw [(portOccs_flat_dual_self hF hB hq hd (hD x hx)).1] at hk
      exact ⟨rfl, List.mem_singleton.mp hk⟩
    · rw [portOccs_flat_dual_ne hF hB hgl hq hd (hD x hx) hgq] at hk; simp at hk

/-! ## Lists in which a value stands at most once -/

theorem getElem?_eq_of_count_le_one {α : Type} [DecidableEq α] {a : α} :
    ∀ (l : List α) (i j : ℕ), l.count a ≤ 1 → l[i]? = some a → l[j]? = some a → i = j
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, 0, 0, _, _, _ => rfl
  | b :: l, 0, j + 1, hc, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    have : 0 < l.count b := List.count_pos_iff.mpr (List.mem_of_getElem? hj)
    simp [List.count_cons] at hc; omega
  | b :: l, i + 1, 0, hc, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    have : 0 < l.count b := List.count_pos_iff.mpr (List.mem_of_getElem? hi)
    simp [List.count_cons] at hc; omega
  | b :: l, i + 1, j + 1, hc, hi, hj => by
    have hc' : l.count a ≤ 1 := le_trans (by simp [List.count_cons]) hc
    simp only [List.getElem?_cons_succ] at hi hj
    rw [getElem?_eq_of_count_le_one l i j hc' hi hj]

theorem length_filter_le_count {α β : Type} [DecidableEq β] (f : α → β) (p : α → Bool) (b : β) :
    ∀ l : List α, (∀ a ∈ l, p a = true → f a = b) → (l.filter p).length ≤ (l.map f).count b
  | [], _ => by simp
  | a :: l, h => by
    have ih := length_filter_le_count f p b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, h a List.mem_cons_self hp, List.count_cons]; omega
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.count_cons]; omega

/-! ## The cups given back on the box, by the nodes written for them -/

/-- The entries of the crossings of a list of cups: node and passage. -/
def stubCupEntries (cs : List (ℕ × ℕ × ℕ × Bool)) : List (ℕ × Bool) := cs.map fun c => (c.2.2.1, c.2.2.2)

/-- **The cups given back on the box are placed by the nodes written for their crossings** (see the head of the
file), with the program of these nodes. -/
theorem slCupChain_chainE_nodes {K : RecordKit} (ws₁ : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool))
    {rf : Record × BVForm},
    rf.2.node < rf.1.exprs.length → (∀ c ∈ cs, c.2.2.1 < rf.1.program.length) →
      (slCupChain ws₁ cs rf).1.program = (slRegroupNodes rf.1.program (stubCupEntries cs)).2 ∧
      ∀ R : Record, (slCupChain ws₁ cs rf).1.Extends R → R.WellTyped K → ∀ x t,
        Record.ExpAt Cat K R rf.2.node x t →
        ∃ l x' t', CupChainE Cat R.program l (x, t) (x', t') ∧
          List.Forall₂ (fun (a : ℕ × ℕ) (b : ℕ × ℕ × Bool) =>
            a.1 = b.1 ∧ a.2 < R.program.length ∧ R.program.word a.2 = WordNode.dualWord (crossWord R.program b.2.1 b.2.2))
            l (cs.map Prod.snd) ∧
          l.map Prod.snd = (slRegroupNodes rf.1.program (stubCupEntries cs)).1 ∧
          Record.ExpAt Cat K R (slCupChain ws₁ cs rf).2.node x' t'
  | [], rf, _, _ => ⟨by simp [slCupChain, stubCupEntries, slRegroupNodes], fun _ _ _ x t hx =>
      ⟨[], x, t, .nil _, .nil, by simp [stubCupEntries, slRegroupNodes], hx⟩⟩
  | (a, k, p, inv) :: rest, rf, hc, hl => by
    simp only [slCupChain]
    have hp : p < rf.1.program.length := hl _ List.mem_cons_self
    set q := slNearNode rf.1.program p inv with hq
    set rf₁ : Record × BVForm := ({ rf.1 with program := q.2 }, rf.2) with hrf₁
    set rf₂ := cupAtStep k q.1 rf₁ with hrf₂
    have he : rf₂.1.exprs[rf₁.1.exprs.length + 1]? = some (.placeCup q.1 rf₁.2.node k) :=
      pushExprs_getElem? rf₁.1 (cupNodes rf₁.2 k q.1) 1 _ rfl
    have hlt₂ : rf₂.2.node < rf₂.1.exprs.length := (List.getElem?_eq_some_iff.mp he).1
    have hle := slNearNode_length_le rf.1.program p inv
    have hprog₂ : rf₂.1.program = q.2 := by
      show (Record.pushExprs _ _).program = _; rw [Record.pushExprs_program]
    have hl₂ : ∀ c ∈ rest, c.2.2.1 < rf₂.1.program.length := fun c hc' => by
      rw [hprog₂]; exact lt_of_lt_of_le (hl c (List.mem_cons_of_mem _ hc')) hle
    obtain ⟨ihp, ih₃⟩ := slCupChain_chainE_nodes ws₁ rest hlt₂ hl₂
    have hent : slRegroupNodes rf.1.program (stubCupEntries ((a, k, p, inv) :: rest)) =
        (q.1 :: (slRegroupNodes rf₂.1.program (stubCupEntries rest)).1, (slRegroupNodes rf₂.1.program (stubCupEntries rest)).2) := by
      rw [hprog₂]; rfl
    refine ⟨by rw [ihp, hent], fun R hR hT x t hx => ?_⟩
    have hext₁ : rf.1.Extends rf₂.1 := by
      obtain ⟨more, hm⟩ := slNearNode_grow rf.1.program p inv
      exact slExt_trans (r' := rf₁.1) ⟨⟨more, hm⟩, ⟨[], by simp [hrf₁]⟩⟩ (pushExprs_extends_sl rf₁.1 _)
    have hR₂ : rf₂.1.Extends R := by
      obtain ⟨e₁, -, -⟩ := slCupChain_chainE (Cat := Cat) (K := K) ws₁ rest hlt₂ hl₂
      exact slExt_trans e₁ hR
    obtain ⟨c₁, c₂, hs, hlg, hpl⟩ := plusAt_placeCup (Cat := Cat) (K := K) hT (hR₂.getElem?_mg he)
      (by show rf.2.node < rf.1.exprs.length + 1; omega) hx.1 hx.2
    obtain ⟨l, x', t', hch, hf, hln, hx'⟩ := ih₃ R hR hT _ _ ⟨hpl, hlg⟩
    obtain ⟨hqR, hwq⟩ := word_slNearNode (R := R) rf.1.program hp inv (by
      obtain ⟨more, hm⟩ := hR₂.program
      exact ⟨more, by rw [hm, hprog₂]⟩)
    refine ⟨(k, q.1) :: l, x', t', .cons hs hch, .cons ⟨rfl, hqR, hwq⟩ hf, ?_, hx'⟩
    rw [hent, List.map_cons, hln]

/-! ## The regrouped box with its cups -/

section Box

variable (hF : Cat.FlatCat) (hB : Backward ws)
include hF hB

/-- **The occurrences of a later node in the ports of the regrouped box with its cups** (see the head of the file):
the regrouping writes its nodes for the entries `D` from the program `ws₀`, the cups theirs for the entries `E` from
the program `ws₁` that the regrouping leaves; `l` lists the cups with their nodes. -/
theorem regroupCup_occs (ws₀ : WordProgram) (D E : List (ℕ × Bool))
    (hws : ∃ more, ws = (slRegroupNodes (slRegroupNodes ws₀ D).2 E).2 ++ more)
    (hD₀ : ∀ x ∈ D, x.1 < ws₀.length) (hE₀ : ∀ x ∈ E, x.1 < (slRegroupNodes ws₀ D).2.length)
    {l : List (ℕ × ℕ)} (hl : l.map Prod.snd = (slRegroupNodes (slRegroupNodes ws₀ D).2 E).1)
    {q : ℕ} (hq : q < ws.length) (hD : ∀ x ∈ D, x.1 < q) (hE : ∀ x ∈ E, x.1 < q) :
    (∀ (L : List (ℕ × Bool)) (w : ℕ × Bool) (R : List (ℕ × Bool)) (kd : ℕ × Bool) (L' : List (ℕ × Bool))
        (w' : ℕ × Bool) (R' : List (ℕ × Bool)) (kd' : ℕ × Bool),
        (slRegroupNodes ws₀ D).1.map (fun g => (Cat.flatAddr ws g, false)) = L ++ w :: R →
        kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w →
        (slRegroupNodes ws₀ D).1.map (fun g => (Cat.flatAddr ws g, false)) = L' ++ w' :: R' →
        kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w' → L = L' ∧ kd = kd') ∧
    (∀ c ∈ l, ∀ kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c.2, false),
      ∀ kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c.2, false), kd = kd') ∧
    ((∀ c ∈ l, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c.2, false) = []) ∨
      ((∀ w ∈ (slRegroupNodes ws₀ D).1.map (fun g => (Cat.flatAddr ws g, false)),
          portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []) ∧
        (l.filter fun c => !(portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c.2, false)).isEmpty).length
          ≤ 1)) := by
  set N := (slRegroupNodes ws₀ D).1 with hN
  set ws₁ := (slRegroupNodes ws₀ D).2 with hws₁
  set M := (slRegroupNodes ws₁ E).1 with hM
  obtain ⟨more, hm⟩ := hws
  obtain ⟨mE, hmE⟩ := slRegroupNodes_grow_np ws₁ E
  have hwsD : ∃ more', ws = ws₁ ++ more' := ⟨mE ++ more, by rw [hm, hmE, List.append_assoc]⟩
  have occN := slRegroupNodes_occ hF hB ws₀ D hwsD hD₀ hq hD
  have occM := slRegroupNodes_occ hF hB ws₁ E ⟨more, hm⟩ hE₀ hq hE
  have hmemM : ∀ c ∈ l, c.2 ∈ M := fun c hc => by
    show c.2 ∈ M
    rw [← hl]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
  refine ⟨fun L w R kd L' w' R' kd' h1 hk h2 hk' => ?_, fun c hc kd hk kd' hk' => ?_, ?_⟩
  · have get : ∀ (L : List (ℕ × Bool)) (w : ℕ × Bool) (R : List (ℕ × Bool)) (kd : ℕ × Bool),
        N.map (fun g => (Cat.flatAddr ws g, false)) = L ++ w :: R →
        kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w → N[L.length]? = some q ∧ kd = (0, false) := by
      intro L w R kd h hk
      have hx : (N.map (fun g => (Cat.flatAddr ws g, false)))[L.length]? = some w := by rw [h]; simp
      rw [List.getElem?_map] at hx
      obtain ⟨g, hg, hgw⟩ := Option.map_eq_some_iff.mp hx
      rw [← hgw] at hk
      obtain ⟨rfl, hkd⟩ := occN g (List.mem_of_getElem? hg) kd hk
      exact ⟨hg, hkd⟩
    obtain ⟨g1, e1⟩ := get L w R kd h1 hk
    obtain ⟨g2, e2⟩ := get L' w' R' kd' h2 hk'
    have hlen := getElem?_eq_of_count_le_one N _ _ (slRegroupNodes_count ws₀ D hD) g1 g2
    refine ⟨?_, by rw [e1, e2]⟩
    have t1 : L = (N.map (fun g => (Cat.flatAddr ws g, false))).take L.length := by rw [h1]; simp
    have t2 : L' = (N.map (fun g => (Cat.flatAddr ws g, false))).take L'.length := by rw [h2]; simp
    rw [t1, t2, hlen]
  · rw [(occM c.2 (hmemM c hc) kd hk).2, (occM c.2 (hmemM c hc) kd' hk').2]
  · by_cases hc : ∃ c ∈ l, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c.2, false) ≠ []
    · right
      obtain ⟨c, hcl, hne⟩ := hc
      obtain ⟨kd, hkd⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hcq, -⟩ := occM c.2 (hmemM c hcl) kd hkd
      have hqge : ws₁.length ≤ q := by
        rcases slRegroupNodes_mem ws₁ E c.2 (hmemM c hcl) with ⟨x, hx, e⟩ | ⟨h1, -⟩
        · have := hE x hx; omega
        · omega
      refine ⟨fun w hw => ?_, ?_⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
        have hgq : g < q := by
          rcases slRegroupNodes_mem ws₀ D g hg with ⟨x, hx, rfl⟩ | ⟨-, h2⟩
          · exact hD x hx
          · have h2' : g < ws₁.length := h2
            omega
        exact portOccs_flat_of_lt hF hB hq hgq false
      · refine le_trans (length_filter_le_count Prod.snd _ q l fun c' hc'l hc' => ?_) ?_
        · simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc'
          obtain ⟨kd', hkd'⟩ := List.exists_mem_of_ne_nil _ hc'
          exact (occM c'.2 (hmemM c' hc'l) kd' hkd').1
        · rw [hl]; exact slRegroupNodes_count ws₁ E hE
    · left
      intro c hcl
      by_contra hne
      exact hc ⟨c, hcl, hne⟩

end Box

end SymPlGH.Paper.Section14Record
