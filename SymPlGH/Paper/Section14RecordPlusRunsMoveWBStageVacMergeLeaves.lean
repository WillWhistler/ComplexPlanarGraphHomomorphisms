module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsExpr
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePorts
public import SymPlGH.Paper.Section14RecordPlusValueNodes
public import SymPlGH.Paper.Section14RecordPlusValueFold
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClosePlus

/-!
# A node of the program that the expansion of an expression node does not reach (Lemma 14.40)

The node `q` of the program occurs in no port of a leaf of an expansion (`VacLeavesFree`) when every leaf reads a
renamed port of a smaller program that `q` lies outside of (`vacLeavesFree_rename`), or a port of the empty node, of
the leaf of a letter, or of a node of the program that does not reach `q` (`vacLeavesFree_of_inN`, by
`PlusCatalogue.FlatReach`). A node of the expressions of one of the plain kinds (`VacPlain`: fixed tensors and maps,
cups, identities, placed cups, tensor products, compositions, applications, juxtapositions, rotations and scalars)
whose own nodes of the program do not reach `q`, over operands with the same property for their expansions and for
the nodes of their items, has it too (`Record.vacFree_plain`). Then `q` occurs nowhere in a record whose contents
and items avoid it (`Record.absent_of_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-! ## Expansions whose leaves avoid a node -/

variable (Cat) in
/-- **The node `q` occurs in no port of a leaf of the expression `c`**, over the program `W`. -/
def VacLeavesFree (W : WordProgram) (q : ℕ) (c : CExpr Pd.R.signature) : Prop :=
  ∀ e ∈ leavesFrom c 0, ∀ bp ∈ leafPorts (Cat.plusProgram W) e.2,
    portOccs (Cat.plusProgram W) (Cat.flatAddr W q) bp.2 = []

/-- **A node of the program that does not reach `q`.** -/
def VacGood (W : WordProgram) (q a : ℕ) : Prop := a < W.length ∧ ¬ ProgReach W a q

section Leaves

variable {W : WordProgram} {q : ℕ}

theorem VacLeavesFree.of_offset {c : CExpr Pd.R.signature} (h : VacLeavesFree Cat W q c) (o : ℕ) :
    ∀ e ∈ leavesFrom c o, ∀ bp ∈ leafPorts (Cat.plusProgram W) e.2,
      portOccs (Cat.plusProgram W) (Cat.flatAddr W q) bp.2 = [] := by
  intro e he
  rw [leavesFrom_offset c o] at he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  exact h e0 he0

theorem VacLeavesFree.tensor {f g : CExpr Pd.R.signature} (hf : VacLeavesFree Cat W q f)
    (hg : VacLeavesFree Cat W q g) : VacLeavesFree Cat W q (.tensor f g) := by
  intro e he
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact hf e he
  · exact hg.of_offset _ e he

theorem VacLeavesFree.comp {f g : CExpr Pd.R.signature} (hf : VacLeavesFree Cat W q f)
    (hg : VacLeavesFree Cat W q g) : VacLeavesFree Cat W q (.comp f g) := by
  intro e he
  simp only [leavesFrom, List.mem_append] at he
  rcases he with he | he
  · exact hf e he
  · exact hg.of_offset _ e he

/-- **A port on the empty node, on the leaf of a letter, or on a node of the program that does not reach `q`**,
holds no occurrence of `q`. -/
theorem vacPort_free (hB : Backward W) (hFR : Cat.FlatReach) (hq : q < W.length) {w : ℕ × Bool}
    (hw : PortInN Cat W (VacGood W q) w) : portOccs (Cat.plusProgram W) (Cat.flatAddr W q) w = [] := by
  obtain ⟨a, b⟩ := w
  rcases hw with h1 | ⟨a', ha', h1⟩ | ⟨l, hl, h1⟩
  · simp only at h1; subst h1
    have h0 := portOccs_emptyAddr (Cat := Cat) W hq
    cases b
    · exact h0
    · rw [portOccs_true_eq, h0]; rfl
  · simp only at h1; subst h1
    exact hFR W hB a' q ha'.1 hq ha'.2 b
  · simp only at h1; subst h1
    exact portOccs_leaf hl (Cat.flatAddr_lt W q hq) b

/-- **Leaves on ports of nodes that do not reach `q` avoid `q`.** -/
theorem vacLeavesFree_of_inN (hB : Backward W) (hFR : Cat.FlatReach) (hq : q < W.length) {c : CExpr Pd.R.signature}
    (h : LeavesInN Cat W (VacGood W q) c) : VacLeavesFree Cat W q c := by
  intro e he bp hbp
  have hok := h e he
  obtain ⟨o, d⟩ := e
  revert hok hbp
  cases d with
  | identity w | cup w | cap w =>
    intro hbp hok
    have : bp = (0, w) := by simpa [leafPorts] using hbp
    subst this
    exact vacPort_free hB hFR hq hok
  | table l s t =>
    intro hbp hok
    obtain ⟨⟨a, ha, hsa⟩, ⟨a', ha', hta⟩⟩ := hok
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl
    · obtain ⟨P', b⟩ := s; simp only at hsa; subst hsa
      exact portOccs_leaf ha (Cat.flatAddr_lt W q hq) b
    · obtain ⟨P', b⟩ := t; simp only at hta; subst hta
      exact portOccs_leaf ha' (Cat.flatAddr_lt W q hq) b
  | _ => intro hbp; simp [leafPorts] at hbp

/-- **A renamed expansion of a smaller program avoids a node outside it.** -/
theorem vacLeavesFree_rename {r R : Record} (E : Record.ExtOK Cat K r R) {q : ℕ} (h₁ : r.program.length ≤ q)
    (h₂ : q < R.program.length) (x : CExpr Pd.R.signature) :
    VacLeavesFree Cat R.program q (renameP (extRen Cat r R) x) := by
  intro e he bp hbp
  rw [leavesFrom_renameP] at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  rw [leafPorts_renameP (wordsKept_of_leaf (wordsKept_of_progRename E.ren _) he₀)] at hbp
  obtain ⟨bp₀, -, rfl⟩ := List.mem_map.mp hbp
  obtain ⟨a, b⟩ := bp₀.2
  exact portOccs_outside E.ren (E.newAddr h₁ h₂) a b

/-! ## Cups and caps on ports -/

variable {N : ℕ → Prop}

theorem vacPortInN_dual {w : ℕ × Bool} (h : PortInN Cat W N w) : PortInN Cat W N (w.1, !w.2) := h

theorem vacPortInN_dualPorts {ps : List (ℕ × Bool)} (h : ∀ w ∈ ps, PortInN Cat W N w) :
    ∀ w ∈ dualPorts ps, PortInN Cat W N w := by
  intro w hw
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  exact vacPortInN_dual (h p hp)

theorem vacLeavesInN_cupPorts : ∀ ps : List (ℕ × Bool), (∀ w ∈ ps, PortInN Cat W N w) →
    LeavesInN Cat W N (Cat.cupPorts W ps)
  | [], _ => leavesInN_identity (portInN_empty false)
  | [w], h => leavesInN_cup (h w (by simp))
  | w :: v :: ps, h => by
    have hw : PortInN Cat W N w := h w (by simp)
    exact (leavesInN_cup hw).comp ((leavesInN_identity hw).tensor
      ((vacLeavesInN_cupPorts (v :: ps) (fun w' hw' => h w' (by simp at hw' ⊢; tauto))).tensor
        (leavesInN_identity (vacPortInN_dual hw))))

theorem vacLeavesInN_capPorts : ∀ ps : List (ℕ × Bool), (∀ w ∈ ps, PortInN Cat W N w) →
    LeavesInN Cat W N (Cat.capPorts W ps)
  | [], _ => leavesInN_identity (portInN_empty false)
  | [w], h => leavesInN_cap (h w (by simp))
  | w :: v :: ps, h => by
    have hw : PortInN Cat W N w := h w (by simp)
    have hr : ∀ w' ∈ v :: ps, PortInN Cat W N w' := fun w' hw' => h w' (by simp at hw' ⊢; tauto)
    exact ((leavesInN_idPorts _ (vacPortInN_dualPorts hr)).tensor ((leavesInN_cap hw).tensor
      (leavesInN_idPorts _ hr))).comp (vacLeavesInN_capPorts (v :: ps) hr)

/-- The leaves of a local tensor with its legs, on letters of the datum. -/
theorem vacLeavesInN_wrapOcc (i : ℕ) (k : Fin Pd.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) : LeavesInN Cat W N (Cat.wrapOcc W (Cat.legTag W i 0) k u v) :=
  (leavesInN_readsAt i 0 u hu).comp ((leavesInN_occ k).comp (leavesInN_readsAt i u.length v hv))

theorem vac_flatW_listed (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := by
  intro a ha
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
  exact Cat.wl_listed b a hb

end Leaves

/-! ## Nodes of the expressions whose expansions avoid a node -/

variable (Cat K) in
/-- **The expansion of the node `j` of the expressions avoids the node `q` of the program.** -/
def Record.VacNodeFree (R : Record) (q j : ℕ) : Prop :=
  ∀ x, R.plusAt Cat (Cat.legTag R.program) K j = some x → VacLeavesFree Cat R.program q x

variable (K) in
/-- **The items of the node `j` of the expressions are on nodes of the program that do not reach `q`.** -/
def Record.VacLegsFree (R : Record) (q j : ℕ) : Prop :=
  ∀ x, R.exprLegs K j = some x → ∀ i b, Item.node i b ∈ x.1 ++ x.2 → VacGood R.program q i

/-- **A node of the expressions of a plain kind**, its own nodes of the program satisfying `G` and its operands,
earlier nodes, satisfying `C`. -/
def VacPlain (G C : ℕ → Prop) (j : ℕ) : ENode → Prop
  | .fixed _ s g => ∀ a ∈ s ++ g, G a
  | .fixedMap _ s g => ∀ a ∈ s ++ g, G a
  | .cup p => G p
  | .ident p => G p
  | .placeCup p a _ => G p ∧ a < j ∧ C a
  | .mtensor a b => a < j ∧ b < j ∧ C a ∧ C b
  | .juxt a b => a < j ∧ b < j ∧ C a ∧ C b
  | .mcomp a b => a < j ∧ b < j ∧ C a ∧ C b
  | .apply m a => m < j ∧ a < j ∧ C m ∧ C a
  | .rotate a _ => a < j ∧ C a
  | .scalar _ a => a < j ∧ C a
  | _ => False

theorem VacPlain.mono {G C C' : ℕ → Prop} (hC : ∀ a, C a → C' a) {j : ℕ} {e : ENode} (h : VacPlain G C j e) :
    VacPlain G C' j e := by
  cases e <;> simp only [VacPlain] at h ⊢
  all_goals first
    | exact h
    | exact ⟨h.1, h.2.1, hC _ h.2.2⟩
    | exact ⟨h.1, h.2.1, hC _ h.2.2.1, hC _ h.2.2.2⟩
    | exact ⟨h.1, hC _ h.2⟩

section Plain

variable {R : Record} {q : ℕ}

theorem vacGood_ports {items : List Item} (h : ∀ i b, Item.node i b ∈ items → VacGood R.program q i) :
    ∀ w ∈ Cat.ports R.program items, PortInN Cat R.program (VacGood R.program q) w :=
  portInN_ports h

/-- **A node of a plain kind avoids `q`**, in its expansion and in its items, when its own nodes of the program and
its operands do. -/
theorem Record.vacFree_plain (hB : Backward R.program) (hFR : Cat.FlatReach) (hq : q < R.program.length) {j : ℕ}
    (hj : j < R.exprs.length)
    (hp : VacPlain (VacGood R.program q) (fun a => R.VacNodeFree Cat K q a ∧ R.VacLegsFree K q a) j R.exprs[j]) :
    R.VacNodeFree Cat K q j ∧ R.VacLegsFree K q j := by
  have conv := fun {c : CExpr Pd.R.signature} (h : LeavesInN Cat R.program (VacGood R.program q) c) =>
    vacLeavesFree_of_inN hB hFR hq h
  constructor
  · intro x hx
    rw [plusAt_eq Cat _ K R j hj] at hx
    generalize R.exprs[j] = e at hp hx
    cases e with
    | fixed t s g =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hx
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact conv (vacLeavesInN_wrapOcc _ k _ _ (vac_flatW_listed _) (vac_flatW_listed _))
    | fixedMap t s g =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hx
      obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact conv (vacLeavesInN_wrapOcc _ k _ _ (vac_flatW_listed _) (vac_flatW_listed _))
    | cup p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hx
      subst hx
      exact conv (leavesInN_cup (portInN_node hp false))
    | ident p =>
      simp only [PlusCatalogue.nodePlus, Option.some.injEq] at hx
      subst hx
      exact conv (leavesInN_identity (portInN_node hp false))
    | placeCup p a n =>
      obtain ⟨hG, ha, hfa, hla⟩ := hp
      simp only [PlusCatalogue.nodePlus, ha, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨la, hla', hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      have hsp := splitItems_append n la.2 c.1 c.2 hc
      have hit : ∀ i b, Item.node i b ∈ c.1 ++ c.2 → VacGood R.program q i := fun i b h =>
        hla la hla' i b (List.mem_append_right _ (by rw [hsp]; exact h))
      refine (hfa y hy).comp (conv ?_)
      refine (leavesInN_idPorts _ (vacGood_ports fun i b h => hit i b (List.mem_append_left _ h))).tensor
        ((leavesInN_cup (portInN_node hG false)).tensor
          (leavesInN_idPorts _ (vacGood_ports fun i b h => hit i b (List.mem_append_right _ h))))
    | mtensor a b =>
      obtain ⟨ha, hb, ⟨hfa, -⟩, ⟨hfb, -⟩⟩ := hp
      simp only [PlusCatalogue.nodePlus, ha, hb, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact (hfa y hy).tensor (hfb z hz)
    | juxt a b =>
      obtain ⟨ha, hb, ⟨hfa, -⟩, ⟨hfb, -⟩⟩ := hp
      simp only [PlusCatalogue.nodePlus, ha, hb, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact (hfa y hy).tensor (hfb z hz)
    | mcomp a b =>
      obtain ⟨ha, hb, ⟨hfa, -⟩, ⟨hfb, -⟩⟩ := hp
      simp only [PlusCatalogue.nodePlus, ha, hb, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact (hfa y hy).comp (hfb z hz)
    | apply m a =>
      obtain ⟨hm, ha, ⟨hfm, -⟩, ⟨hfa, -⟩⟩ := hp
      simp only [PlusCatalogue.nodePlus, ha, hm, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact (hfa y hy).comp (hfm z hz)
    | rotate a n =>
      obtain ⟨ha, hfa, hla⟩ := hp
      simp only [PlusCatalogue.nodePlus, ha, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨la, hla', hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      have hsp := splitItems_append n la.2 c.1 c.2 hc
      have hit : ∀ i b, Item.node i b ∈ c.1 ++ c.2 → VacGood R.program q i := fun i b h =>
        hla la hla' i b (List.mem_append_right _ (by rw [hsp]; exact h))
      have hY := vacGood_ports (Cat := Cat) fun i b h => hit i b (List.mem_append_left _ h)
      have hY₂ := vacGood_ports (Cat := Cat) fun i b h => hit i b (List.mem_append_right _ h)
      refine (conv (vacLeavesInN_cupPorts _ (vacPortInN_dualPorts hY))).comp
        (((conv (leavesInN_idPorts _ (vacPortInN_dualPorts hY))).tensor ((hfa y hy).tensor
          (conv (leavesInN_idPorts _ hY)))).comp (conv ((vacLeavesInN_capPorts _ hY).tensor
            (leavesInN_idPorts _ fun w hw => ?_))))
      rcases List.mem_append.mp hw with hw | hw
      · exact hY₂ w hw
      · exact hY w hw
    | scalar t a =>
      obtain ⟨ha, hfa, -⟩ := hp
      simp only [PlusCatalogue.nodePlus, ha, ite_true] at hx
      exact hfa x hx
    | _ => exact absurd hp id
  · intro x hx i b hib
    rw [exprLegs_eq K R j hj] at hx
    generalize R.exprs[j] = e at hp hx
    cases e with
    | fixed t s g =>
      simp only [ENode.legs, Option.some.injEq] at hx
      subst hx
      simp only [List.mem_append, List.mem_map, Item.node.injEq] at hib
      rcases hib with ⟨a, ha, rfl, -⟩ | ⟨a, ha, rfl, -⟩
      · exact hp a (List.mem_append_left _ ha)
      · exact hp a (List.mem_append_right _ ha)
    | fixedMap t s g =>
      simp only [ENode.legs, Option.some.injEq] at hx
      subst hx
      simp only [List.mem_append, List.mem_map, Item.node.injEq] at hib
      rcases hib with ⟨a, ha, rfl, -⟩ | ⟨a, ha, rfl, -⟩
      · exact hp a (List.mem_append_left _ ha)
      · exact hp a (List.mem_append_right _ ha)
    | cup p =>
      simp only [ENode.legs, Option.some.injEq] at hx
      subst hx
      simp only [List.nil_append, List.mem_cons, Item.node.injEq, List.not_mem_nil, or_false] at hib
      rcases hib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hp
    | ident p =>
      simp only [ENode.legs, Option.some.injEq] at hx
      subst hx
      simp only [List.mem_append, List.mem_cons, Item.node.injEq, List.not_mem_nil, or_false] at hib
      rcases hib with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hp
    | placeCup p a n =>
      obtain ⟨hG, ha, -, hla⟩ := hp
      simp only [ENode.legs, ha, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      have hsp := splitItems_append n y.2 c.1 c.2 hc
      simp only [List.mem_append, List.mem_cons, Item.node.injEq, List.not_mem_nil, or_false] at hib
      rcases hib with h | ((h | (⟨rfl, -⟩ | ⟨rfl, -⟩)) | h)
      · exact hla y hy i b (List.mem_append_left _ h)
      · exact hla y hy i b (List.mem_append_right _ (by rw [hsp]; exact List.mem_append_left _ h))
      · exact hG
      · exact hG
      · exact hla y hy i b (List.mem_append_right _ (by rw [hsp]; exact List.mem_append_right _ h))
    | mtensor a b' =>
      obtain ⟨ha, hb, ⟨-, hla⟩, ⟨-, hlb⟩⟩ := hp
      simp only [ENode.legs, ha, hb, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
      simp only [List.mem_append] at hib
      rcases hib with (h | h) | (h | h)
      · exact hla y hy i b (List.mem_append_left _ h)
      · exact hlb z hz i b (List.mem_append_left _ h)
      · exact hla y hy i b (List.mem_append_right _ h)
      · exact hlb z hz i b (List.mem_append_right _ h)
    | juxt a b' =>
      obtain ⟨ha, hb, ⟨-, hla⟩, ⟨-, hlb⟩⟩ := hp
      simp only [ENode.legs, ha, hb, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
      simp only [List.mem_append] at hib
      rcases hib with (h | h) | (h | h)
      · exact hla y hy i b (List.mem_append_left _ h)
      · exact hlb z hz i b (List.mem_append_left _ h)
      · exact hla y hy i b (List.mem_append_right _ h)
      · exact hlb z hz i b (List.mem_append_right _ h)
    | mcomp a b' =>
      obtain ⟨ha, hb, ⟨-, hla⟩, ⟨-, hlb⟩⟩ := hp
      simp only [ENode.legs, ha, hb, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨z, hz, hx⟩ := Option.bind_eq_some_iff.mp hx
      split_ifs at hx
      cases hx
      rcases List.mem_append.mp hib with h | h
      · exact hla y hy i b (List.mem_append_left _ h)
      · exact hlb z hz i b (List.mem_append_right _ h)
    | apply m a =>
      obtain ⟨hm, ha, ⟨-, hlm⟩, ⟨-, hla⟩⟩ := hp
      simp only [ENode.legs, ha, hm, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨z, hz, hx⟩ := Option.bind_eq_some_iff.mp hx
      split_ifs at hx
      cases hx
      rcases List.mem_append.mp hib with h | h
      · exact hla y hy i b (List.mem_append_left _ h)
      · exact hlm z hz i b (List.mem_append_right _ h)
    | rotate a n =>
      obtain ⟨ha, -, hla⟩ := hp
      simp only [ENode.legs, ha, ite_true] at hx
      obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.mp hx
      split_ifs at hx
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      have hsp := splitItems_append n y.2 c.1 c.2 hc
      simp only [List.mem_append] at hib
      rcases hib with h | h | h
      · exact hla y hy i b (List.mem_append_left _ h)
      · exact hla y hy i b (List.mem_append_right _ (by rw [hsp]; exact List.mem_append_right _ h))
      · exact hla y hy i b (List.mem_append_right _ (by rw [hsp]; exact List.mem_append_left _ h))
    | scalar t a =>
      obtain ⟨ha, -, hla⟩ := hp
      simp only [ENode.legs, ha, ite_true] at hx
      exact hla x hx i b hib
    | _ => exact absurd hp id

/-- **The empty expansion avoids every node of the program.** -/
theorem vacLeavesFree_identity_empty {W : WordProgram} (hq : q < W.length) :
    VacLeavesFree Cat W q (.identity (Cat.emptyAddr W, false)) := by
  intro e he bp hbp
  simp only [leavesFrom, List.mem_singleton] at he
  subst he
  simp only [leafPorts, List.mem_singleton] at hbp
  subst hbp
  exact portOccs_emptyAddr (Cat := Cat) W hq

/-- **The expansion with markers of a node that avoids `q`.** -/
theorem Record.VacNodeFree.tagged {c : ℕ} (h : R.VacNodeFree Cat K q c) (hq : q < R.program.length) :
    VacLeavesFree Cat R.program q (Record.nodeTagged Cat K R c) := by
  unfold Record.nodeTagged
  have e : (Cat.plusFrom R.program (Cat.legTag R.program) K (R.exprLegs K) 0 [] R.exprs).getD c none =
      R.plusAt Cat (Cat.legTag R.program) K c := rfl
  rw [e]
  cases hx : R.plusAt Cat (Cat.legTag R.program) K c with
  | none => exact vacLeavesFree_identity_empty hq
  | some x => exact h x hx

end Plain

/-! ## A node that occurs nowhere -/

/-- **A node occurs nowhere in a record** whose contents read only ports where it does not occur, and whose
crossings and readout leaves are by earlier nodes of the expansion. -/
theorem Record.absent_of_ports {r : Record} {q : ℕ}
    (hports : ∀ f < r.faces.length, VacLeavesFree Cat r.program q (Record.nodeTagged Cat K r (Record.faceContent r f)))
    (hcross : ∀ x ∈ Record.crossingItems r, Cat.flatAddr r.program x.2 < Cat.flatAddr r.program q)
    (hread : ∀ x ∈ Record.readoutItems r, Cat.flatAddr r.program x.2.1 < Cat.flatAddr r.program q) :
    (∀ p x, ¬ Record.WOcc Cat K r q p x) ∧ ∀ B, ¬ Record.WBlockAt Cat K r q B := by
  have hnode : ∀ p', ((∃ κ, (κ, p') ∈ Record.crossingItems r) ∨ ∃ κ d, (κ, p', d) ∈ Record.readoutItems r) →
      ∀ b, portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program p', b) = [] := by
    rintro p' (⟨κ, hκ⟩ | ⟨κ, d, hκ⟩) b
    · exact portOccs_of_lt _ (hcross _ hκ)
    · exact portOccs_of_lt _ (hread _ hκ)
  refine ⟨fun p x hx => ?_, fun B hB => ?_⟩
  · cases x with
    | content f y =>
      obtain ⟨hf, -, e, he, bp, hbp, kd, hkd, -⟩ := hx
      rw [hports f hf e he bp hbp] at hkd; simp at hkd
    | side κ c k =>
      obtain ⟨-, -, p', hp', kd, hkd, -⟩ := hx
      rw [hnode p' (by rcases hp' with h' | ⟨d, h'⟩; exacts [.inl ⟨κ, h'⟩, .inr ⟨κ, d, h'⟩])] at hkd
      simp at hkd
  · cases B with
    | content f X =>
      obtain ⟨hf, e, he, -, bp, hbp, -, hkd⟩ := hB
      rw [hports f hf e he bp hbp] at hkd; simp at hkd
    | side κ c off rev =>
      obtain ⟨-, p', hp', hkd⟩ := hB
      rw [hnode p' (by rcases hp' with h' | ⟨d, h'⟩; exacts [.inl ⟨κ, h'⟩, .inr ⟨κ, d, h'⟩])] at hkd
      simp at hkd

end SymPlGH.Paper.Section14Record
