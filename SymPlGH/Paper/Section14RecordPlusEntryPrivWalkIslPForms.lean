module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkEvalLeaves
public import SymPlGH.Even.Direct.Route.RouteTokNamedAt

/-!
# The island cores of the evaluation expression of `D⁺` in the probe evaluator's form (Lemma 14.43)

The island hook of the walk of an entry of `D⁺` reads, at every composite passing the island test, a core in the probe
evaluator's form, at its enlarged leaves the leg words of one length, and at its local coupons, leaves and strip
coupons node words on the names of the datum. On the evaluation expression of a covered typed record these hold
(`evalWithG_islandForms`):

* every node of an island core of a tree (`islandCore`) has its leg words tied and, when it passes the island test, is
  in the probe evaluator's form (`islandCore_atNodes`); its ports are the bank port, the root and the enlarged legs, the
  written words of the recursion, the ports of the dual strand and of the strand and the empty word
  (`addrsIn_islandCore`);
* outside the island cores every table is at the transport label, whose label is of no class, so no node outside the
  cores passes a test of the probe evaluator (`leavesOut_nodeOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Properties at every node -/

section Nodes

variable {n : ℕ} {S : CouponSignature n}

/-- **A property at every node of an expression**: at the expression, and at every node of its arms and factors. -/
def AtNodes (P : CExpr S → Prop) : CExpr S → Prop
  | .comp f g => P (.comp f g) ∧ AtNodes P f ∧ AtNodes P g
  | .tensor f g => P (.tensor f g) ∧ AtNodes P f ∧ AtNodes P g
  | s => P s

theorem AtNodes.self {P : CExpr S → Prop} : ∀ {c : CExpr S}, AtNodes P c → P c
  | .comp _ _, h => h.1
  | .tensor _ _, h => h.1
  | .occ _, h => h
  | .read _, h => h
  | .select _, h => h
  | .table _ _ _, h => h
  | .identity _, h => h
  | .cup _, h => h
  | .cap _, h => h

/-- **A property at every node holds at every subterm.** -/
theorem AtNodes.occurs {P : CExpr S → Prop} : ∀ {c : CExpr S}, AtNodes P c → ∀ g, COccurs g c → P g
  | .comp f g', h, g, hg => by
      rcases hg.comp_inv with rfl | hg | hg
      · exact h.1
      · exact AtNodes.occurs h.2.1 g hg
      · exact AtNodes.occurs h.2.2 g hg
  | .tensor f g', h, g, hg => by
      rcases hg.tensor_inv with rfl | hg | hg
      · exact h.1
      · exact AtNodes.occurs h.2.1 g hg
      · exact AtNodes.occurs h.2.2 g hg
  | .occ _, h, _, hg => by cases hg; exact h
  | .read _, h, _, hg => by cases hg; exact h
  | .select _, h, _, hg => by cases hg; exact h
  | .table _ _ _, h, _, hg => by cases hg; exact h
  | .identity _, h, _, hg => by cases hg; exact h
  | .cup _, h, _, hg => by cases hg; exact h
  | .cap _, h, _, hg => by cases hg; exact h

/-- **A subterm has its ports where the term has them.** -/
theorem addrsIn_of_cOccurs {B : ℕ → Prop} : ∀ {c : CExpr S}, c.AddrsIn B → ∀ {g : CExpr S}, COccurs g c → g.AddrsIn B
  | .comp _ _, h, _, hg => by
      rcases hg.comp_inv with rfl | hg | hg
      · exact h
      · exact addrsIn_of_cOccurs h.1 hg
      · exact addrsIn_of_cOccurs h.2 hg
  | .tensor _ _, h, _, hg => by
      rcases hg.tensor_inv with rfl | hg | hg
      · exact h
      · exact addrsIn_of_cOccurs h.1 hg
      · exact addrsIn_of_cOccurs h.2 hg
  | .occ _, h, _, hg => by cases hg; exact h
  | .read _, h, _, hg => by cases hg; exact h
  | .select _, h, _, hg => by cases hg; exact h
  | .table _ _ _, h, _, hg => by cases hg; exact h
  | .identity _, h, _, hg => by cases hg; exact h
  | .cup _, h, _, hg => by cases hg; exact h
  | .cap _, h, _, hg => by cases hg; exact h

end Nodes

/-! ## The tests of the probe evaluator at composites -/

section Tests

variable {n : ℕ} {S : CouponSignature n} {closeL stripL leafL : ℕ → Bool}

theorem isIslandC_comp_table {f g : CExpr S} (h : isIslandC closeL (.comp f g) = true) :
    ∃ l s t, f = .table l s t ∧ closeL l = true := by
  cases f with
  | table l s t => exact ⟨l, s, t, rfl, h⟩
  | _ => simp [isIslandC] at h

theorem isStripC_comp_table {f g : CExpr S} (h : isStripC stripL (.comp f g) = true) :
    ∃ l s t, f = .table l s t ∧ stripL l = true := by
  unfold isStripC at h
  split at h
  · rename_i l s t _ _ _ heq
    simp only [CExpr.comp.injEq] at heq
    exact ⟨l, s, t, heq.1, h⟩
  · cases h

theorem isLeafC_comp_table {f g : CExpr S} (h : isLeafC leafL (.comp f g) = true) :
    ∃ l s t, g = .table l s t ∧ leafL l = true := by
  unfold isLeafC at h
  split at h
  · rename_i heq
    cases heq
  · rename_i heq
    simp only [CExpr.comp.injEq] at heq
    exact ⟨_, _, _, heq.2, h⟩
  · cases h

end Tests

/-! ## The nodes of an island core -/

section Core

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) (ws : WordProgram) (closeL localL stripL leafL : ℕ → Bool)

/-- **The condition of the island hook at a node of a core**: its leg words are tied, and it is in the probe
evaluator's form when it passes the island test. -/
def CoreNodeOK (g : CExpr S) : Prop :=
  LeafTie ws g ∧ (isIslandC closeL g = true →
    ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) g)

variable {closeL localL stripL leafL}

/-- **The enlarged recursion of a tree has the enlarged form** when its labels have their classes. -/
theorem enlargedC_islandBody (hDp : localL I.labDp = true) (hSl : ∀ Y, stripL (I.labSl Y) = true)
    (hDl : ∀ Z, leafL (I.labDl Z) = true) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → EnlargedC localL stripL leafL e
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact enlargedC_islandBody hDp hSl hDl b _ _ hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact enlargedC_islandBody hDp hSl hDl a _ _ ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact .node hDp (.tensor (enlargedC_islandBody hDp hSl hDl a _ _ ha)
                (enlargedC_islandBody hDp hSl hDl b _ _ hb))
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact .strip (hSl Y) (enlargedC_islandBody hDp hSl hDl c _ _ he')
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .decLeaf (hDl Z)

theorem coreNodeOK_leaf {g : CExpr S} (hc : ∀ f g', g ≠ .comp f g') : CoreNodeOK ws closeL localL stripL leafL g := by
  refine ⟨?_, fun h => ?_⟩
  · cases g with
    | comp f g' => exact absurd rfl (hc f g')
    | _ => trivial
  · cases g with
    | comp f g' => exact absurd rfl (hc f g')
    | _ => simp [isIslandC] at h

theorem coreNodeOK_nonTable {f g : CExpr S} (hf : ∀ l s t, f ≠ .table l s t) (hg : ∀ l s t, g ≠ .table l s t) :
    CoreNodeOK ws closeL localL stripL leafL (.comp f g) :=
  ⟨leafTie_comp_of_not_table ws hg, fun h => by
    obtain ⟨l, s, t, rfl, -⟩ := isIslandC_comp_table h
    exact absurd rfl (hf l s t)⟩

theorem coreNodeOK_nonTensor {f g : CExpr S} (hf : ∀ a b, f ≠ .tensor a b) (hf' : ∀ l s t, f ≠ .table l s t) :
    CoreNodeOK ws closeL localL stripL leafL (.comp f g) :=
  ⟨leafTie_comp_of_not_tensor ws hf, fun h => by
    obtain ⟨l, s, t, rfl, -⟩ := isIslandC_comp_table h
    exact absurd rfl (hf' l s t)⟩

theorem atNodes_coreLeaf {g : CExpr S} (hc : ∀ f g', g ≠ .comp f g') (ht : ∀ f g', g ≠ .tensor f g') :
    AtNodes (CoreNodeOK ws closeL localL stripL leafL) g := by
  cases g with
  | comp f g' => exact absurd rfl (hc f g')
  | tensor f g' => exact absurd rfl (ht f g')
  | _ => exact coreNodeOK_leaf ws (by intro _ _ h; cases h)

/-- **The local coupon before an enlarged node is in the probe evaluator's form**, the coupon being a local map. -/
theorem coreNodeOK_local (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) {l : ℕ}
    {s t : ℕ × Bool} {e : CExpr S} (hl : localL l = true) (he : EnlargedC localL stripL leafL e) :
    CoreNodeOK ws closeL localL stripL leafL (.comp (.table l s t) e) :=
  ⟨leafTie_comp_of_not_tensor ws (by intro _ _ h; cases h), fun _ => by
    unfold ProbeForm
    simp only [isLocalC, hl, Bool.or_true, ↓reduceIte]
    exact probeForm_of_enlargedC hdisj he⟩

variable (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) (hDp : localL I.labDp = true)
  (hSl : ∀ Y, stripL (I.labSl Y) = true) (hDl : ∀ Z, leafL (I.labDl Z) = true)

include hdisj hDp hSl hDl in
/-- **Every node of the enlarged recursion of a tree has its leg words tied and is in the probe evaluator's form when
it passes the island test.** -/
theorem islandBody_atNodes :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e →
      AtNodes (CoreNodeOK ws closeL localL stripL leafL) e
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact islandBody_atNodes b _ _ hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact islandBody_atNodes a _ _ ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact ⟨coreNodeOK_local ws hdisj hDp (.tensor (enlargedC_islandBody I hDp hSl hDl a _ _ ha)
                  (enlargedC_islandBody I hDp hSl hDl b _ _ hb)), coreNodeOK_leaf ws (by intro _ _ h; cases h),
                ⟨coreNodeOK_leaf ws (by intro _ _ h; cases h), islandBody_atNodes a _ _ ha,
                  islandBody_atNodes b _ _ hb⟩⟩
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨⟨leafTie_comp_of_not_tensor ws (by intro _ _ h; cases h), fun hi => ?_⟩,
        coreNodeOK_leaf ws (by intro _ _ h; cases h),
        coreNodeOK_leaf ws (by intro _ _ h; cases h), coreNodeOK_leaf ws (by intro _ _ h; cases h),
        coreNodeOK_leaf ws (by intro _ _ h; cases h), islandBody_atNodes c _ _ he',
        coreNodeOK_leaf ws (by intro _ _ h; cases h)⟩
      have h1 : closeL (I.labSl Y) = true := hi
      rw [(hdisj _ (hSl Y)).1] at h1
      cases h1
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨⟨leafTie_of_port ws _ _ _ _ _ _ _, fun hi => ?_⟩, ?_, ?_⟩
      · obtain ⟨_, _, _, h, -⟩ := isIslandC_comp_table hi
        cases h
      all_goals
        repeat' first
          | (apply coreNodeOK_leaf ws; intro _ _ h; cases h; done)
          | (apply coreNodeOK_nonTable ws <;> intro _ _ _ h <;> cases h <;> done)
          | (apply coreNodeOK_nonTensor ws; (intro _ _ h; cases h); (intro _ _ _ h; cases h); done)
          | refine ⟨?_, ?_, ?_⟩

include hdisj hDp hSl hDl in
/-- **Every node of the island core of a tree has its leg words tied and is in the probe evaluator's form when it
passes the island test**, its closure a closure coupon and the unit of the enlarged COPY a local
coupon, no strip label being a closure or local label. -/
theorem islandCore_atNodes (hCl : closeL I.labCl = true) (hCu : localL I.labCu = true) {pN : ℕ × Bool} {g : GTree}
    {c : CExpr S} (h : islandCore I pN g = some c) : AtNodes (CoreNodeOK ws closeL localL stripL leafL) c := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hE := enlargedC_islandBody I hDp hSl hDl g 0 e he
  refine ⟨⟨leafTie_comp_of_not_tensor ws (by intro _ _ h; cases h), fun _ => ?_⟩,
    coreNodeOK_leaf ws (by intro _ _ h; cases h),
    coreNodeOK_local ws hdisj hCu hE, coreNodeOK_leaf ws (by intro _ _ h; cases h),
    islandBody_atNodes I ws hdisj hDp hSl hDl g 0 e he⟩
  exact probeForm_of_islandCoreC hdisj (c := .comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) e))
    ⟨hCl, .node hCu hE⟩

omit hdisj hDp hSl hDl

variable {B : ℕ → Prop}

/-- **The ports of the enlarged recursion of a tree**: the enlarged legs, the written words of the recursion from its
index on, the ports of the dual strand and of the strand and the empty word. -/
theorem addrsIn_islandBody (hleg : B I.leg.1) (hleg2 : B I.leg2.1) (haV : B I.aV.1) (ha : B I.a)
    (hempty : B I.empty.1) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e →
      (∀ j, k ≤ j → j < k + g.islandWords → B (I.wp j).1) → e.AddrsIn B
  | .unit, _, _, h, _ => by simp [islandBody] at h
  | .prod a b, k, e, h, hw => by
      have hwa : ∀ j, k ≤ j → j < k + a.islandWords → B (I.wp j).1 := fun j h1 h2 =>
        hw j h1 (by simp only [GTree.islandWords]; omega)
      have hwb : ∀ j, k + a.islandWords ≤ j → j < k + a.islandWords + b.islandWords → B (I.wp j).1 :=
        fun j h1 h2 => hw j (by omega) (by simp only [GTree.islandWords]; omega)
      unfold islandBody at h
      cases ha' : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha', hb] at h; simp at h
          | some eb =>
              rw [ha', hb] at h
              cases h
              exact addrsIn_islandBody hleg hleg2 haV ha hempty b _ _ hb hwb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha', hb] at h
              cases h
              exact addrsIn_islandBody hleg hleg2 haV ha hempty a _ _ ha' hwa
          | some eb =>
              rw [ha', hb] at h
              cases h
              exact ⟨⟨hleg, hleg2⟩, addrsIn_islandBody hleg hleg2 haV ha hempty a _ _ ha' hwa,
                addrsIn_islandBody hleg hleg2 haV ha hempty b _ _ hb hwb⟩
  | .strip Y c, k, e, h, hw => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      have hc : ∀ j, k + 3 ≤ j → j < k + 3 + c.islandWords → B (I.wp j).1 := fun j h1 h2 =>
        hw j (by omega) (by simp only [GTree.islandWords]; omega)
      exact ⟨⟨hleg, hw (k + 2) (by omega) (by simp only [GTree.islandWords]; omega)⟩,
        hw k le_rfl (by simp only [GTree.islandWords]; omega),
        addrsIn_islandBody hleg hleg2 haV ha hempty c _ _ he' hc,
        hw (k + 1) (by omega) (by simp only [GTree.islandWords]; omega)⟩
  | .dec l Z, k, e, h, hw => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      have h0 : B (I.wp k).1 := hw k le_rfl (by simp only [GTree.islandWords]; omega)
      have h1 : B (I.wp (k + 1)).1 := hw (k + 1) (by omega) (by simp only [GTree.islandWords]; omega)
      exact ⟨⟨haV, ⟨⟨⟨trivial, trivial, trivial, ha⟩, haV⟩, h0, haV, hempty⟩, ha⟩, h1, h0⟩

/-- **The ports of the island core of a tree**: the bank port, the root, the enlarged legs, the written words of the
recursion, the ports of the dual strand and of the strand and the empty word. -/
theorem addrsIn_islandCore {pN : ℕ × Bool} {g : GTree} {c : CExpr S} (h : islandCore I pN g = some c)
    (hpN : B pN.1) (hroot : B I.root.1) (hleg : B I.leg.1) (hleg2 : B I.leg2.1) (haV : B I.aV.1) (ha : B I.a)
    (hempty : B I.empty.1) (hw : ∀ j, j < g.islandWords → B (I.wp j).1) : c.AddrsIn B := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨⟨hpN, hroot⟩, ⟨hroot, hleg⟩,
    addrsIn_islandBody I hleg hleg2 haV ha hempty g 0 e he (fun j _ hj => hw j (by omega))⟩

end Core

/-! ## The nodes of an expression with its leaves outside the island cores -/

section Outside

variable {n : ℕ} {S : CouponSignature n} (names : List ℕ) (ws : WordProgram) (closeL localL stripL leafL : ℕ → Bool)

/-- **The condition of the island hook at a node**: a node passing a test of the probe evaluator (a local coupon, a
leaf, a strip, an island core) reads node words on the names at its tokens, has its leg words tied, and is in the
probe evaluator's form when it passes the island test. -/
def IslNodeOK (g : CExpr S) : Prop :=
  (isLocalC closeL localL g = true ∨ isLeafC leafL g = true ∨ isStripC stripL g = true ∨
      isIslandC closeL g = true) →
    (∀ t ∈ g.tokens, TokNamed names ws t) ∧ LeafTie ws g ∧
      (isIslandC closeL g = true → ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) g)

variable {names ws closeL localL stripL leafL}

/-- **A node of a core with its ports at named addresses has the condition of the island hook.** -/
theorem islNodeOK_of_core {c : CExpr S} (hc : AtNodes (CoreNodeOK ws closeL localL stripL leafL) c)
    (ha : c.AddrsIn (NamedW names ws)) : ∀ g, COccurs g c → IslNodeOK names ws closeL localL stripL leafL g :=
  fun g hg _ => ⟨CExpr.tokNamed_of_addrsIn g (addrsIn_of_cOccurs ha hg), (hc.occurs g hg).1, (hc.occurs g hg).2⟩

/-- A node passing no test has the condition of the island hook. -/
theorem islNodeOK_of_none {g : CExpr S} (hl : isLocalC closeL localL g = false) (hf : isLeafC leafL g = false)
    (hs : isStripC stripL g = false) (hi : isIslandC closeL g = false) :
    IslNodeOK names ws closeL localL stripL leafL g := by
  rintro (h | h | h | h)
  · rw [hl] at h; cases h
  · rw [hf] at h; cases h
  · rw [hs] at h; cases h
  · rw [hi] at h; cases h

variable {Lf Core : CExpr S → Prop}
  (hL : ∀ s, Lf s → ∀ l a b, s = .table l a b →
    closeL l = false ∧ localL l = false ∧ stripL l = false ∧ leafL l = false)
  (hC : ∀ s, Core s → ∀ g, COccurs g s → IslNodeOK names ws closeL localL stripL leafL g)

include hL in
theorem islNodeOK_leaf {s : CExpr S} (hs : Lf s) (hc : ∀ f g, s ≠ .comp f g) (ht : ∀ f g, s ≠ .tensor f g) :
    IslNodeOK names ws closeL localL stripL leafL s := by
  cases s with
  | table l a b =>
      obtain ⟨h1, h2, -, h4⟩ := hL _ hs l a b rfl
      exact islNodeOK_of_none (by simp [isLocalC, h1, h2]) (by simp [isLeafC, h4]) (by simp [isStripC])
        (by simp [isIslandC])
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (ht f g)
  | _ => exact islNodeOK_of_none (by simp [isLocalC]) (by simp [isLeafC]) (by simp [isStripC]) (by simp [isIslandC])

/-- A leaf of an expression with its leaves outside the island cores has the property of the leaves. -/
theorem leavesOut_lf {island : CExpr S → Bool} {s : CExpr S} (h : LeavesOut island Lf Core s)
    (hc : ∀ f g, s ≠ .comp f g) (ht : ∀ f g, s ≠ .tensor f g) : Lf s := by
  cases s with
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (ht f g)
  | _ => exact h

include hL hC in
/-- **Every node of an expression with its leaves outside the island cores has the condition of the island hook**,
when the tables outside the cores have labels of no class and every node of the cores has it. -/
theorem leavesOut_nodeOK :
    ∀ (c : CExpr S), LeavesOut (isIslandC closeL) Lf Core c → ∀ g, COccurs g c →
      IslNodeOK names ws closeL localL stripL leafL g
  | .comp f g', h, g, hg => by
      rcases h with h | h
      · exact hC _ h.2 g hg
      rcases hg.comp_inv with rfl | hg | hg
      · refine islNodeOK_of_none (by simp [isLocalC]) ?_ ?_ ?_
        · cases hx : isLeafC leafL (.comp f g') with
          | false => rfl
          | true =>
              obtain ⟨l, a, b, rfl, hl⟩ := isLeafC_comp_table hx
              rw [(hL _ h.2 l a b rfl).2.2.2] at hl
              cases hl
        · cases hx : isStripC stripL (.comp f g') with
          | false => rfl
          | true =>
              obtain ⟨l, a, b, rfl, hl⟩ := isStripC_comp_table hx
              rw [(hL _ h.1 l a b rfl).2.2.1] at hl
              cases hl
        · cases hx : isIslandC closeL (.comp f g') with
          | false => rfl
          | true =>
              obtain ⟨l, a, b, rfl, hl⟩ := isIslandC_comp_table hx
              rw [(hL _ h.1 l a b rfl).1] at hl
              cases hl
      · exact leavesOut_nodeOK f h.1 g hg
      · exact leavesOut_nodeOK g' h.2 g hg
  | .tensor f g', h, g, hg => by
      rcases hg.tensor_inv with rfl | hg | hg
      · exact islNodeOK_of_none (by simp [isLocalC]) (by simp [isLeafC]) (by simp [isStripC]) (by simp [isIslandC])
      · exact leavesOut_nodeOK f h.1 g hg
      · exact leavesOut_nodeOK g' h.2 g hg
  | .occ _, h, _, hg => by
      cases hg; exact islNodeOK_leaf hL h (by intro _ _ h; cases h) (by intro _ _ h; cases h)
  | .read _, h, _, hg => by
      cases hg; exact islNodeOK_leaf hL h (by intro _ _ h; cases h) (by intro _ _ h; cases h)
  | .select _, h, _, hg => by
      cases hg; exact islNodeOK_leaf hL h (by intro _ _ h; cases h) (by intro _ _ h; cases h)
  | .table _ _ _, h, _, hg => by
      cases hg; exact islNodeOK_leaf hL h (by intro _ _ h; cases h) (by intro _ _ h; cases h)
  | .identity _, h, _, hg => by
      cases hg; exact islNodeOK_leaf hL h (by intro _ _ h; cases h) (by intro _ _ h; cases h)
  | .cup _, h, _, hg => by
      cases hg; exact islNodeOK_leaf hL h (by intro _ _ h; cases h) (by intro _ _ h; cases h)
  | .cap _, h, _, hg => by
      cases hg; exact islNodeOK_leaf hL h (by intro _ _ h; cases h) (by intro _ _ h; cases h)

/-- **The premises of the island equation of the walk from the condition of the island hook at every node**: the
local coupons, the leaves and the strip coupons reached from the root read node words on the names, the leaves have
their leg words tied, and the composites passing the island test are in the probe evaluator's form. -/
theorem islandForms_of_nodeOK {c : CExpr S} (h : ∀ g, COccurs g c → IslNodeOK names ws closeL localL stripL leafL g) :
    (∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
        ∀ t ∈ f.tokens, TokNamed names ws t) ∧
      (∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → ∀ t ∈ s.tokens, TokNamed names ws t) ∧
      (∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → LeafTie ws s) ∧
      (∀ f w₁ C w₂ q v,
        EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
        isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
        ∀ t ∈ f.tokens, TokNamed names ws t) ∧
      (∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC closeL (.comp f g) = true →
        ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) (.comp f g)) := by
  refine ⟨fun f g q v hs hl t ht => ?_, fun s q v hs hl => (h s (cOccurs_of_subAt hs) (Or.inr (Or.inl hl))).1,
    fun s q v hs hl => (h s (cOccurs_of_subAt hs) (Or.inr (Or.inl hl))).2.1,
    fun f w₁ C w₂ q v hs hl t ht => ?_,
    fun f g q v hs hi => (h _ (cOccurs_of_subAt hs) (Or.inr (Or.inr (Or.inr hi)))).2.2 hi⟩
  · exact (h f ((COccurs.compL .refl).trans (cOccurs_of_subAt hs)) (Or.inl hl)).1 t ht
  · refine (h _ (cOccurs_of_subAt hs) (Or.inr (Or.inr (Or.inl hl)))).1 t ?_
    simp only [CExpr.tokens, List.mem_append]
    exact Or.inl (Or.inl ht)

end Outside

/-! ## The evaluation expression of a covered record -/

section Eval

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A property holds at the evaluations of the nodes of a record from an index on**, when it holds at the
evaluation of the node at every index whose earlier evaluations have it. -/
theorem evalFrom_allAt (Q : CExpr P.R.signature → Prop) (r : Record) (legs : ℕ → Option (List Item × List Item))
    (hnode : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (c : CExpr P.R.signature),
      r.exprs[i]? = some e → (∀ j c', env j = some c' → Q c') → evalNode Cat Ev K leg r legs env i e = some c →
        Q c) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode), es = r.exprs.drop i →
      (∀ c ∈ acc, ∀ x, c = some x → Q x) → ∀ c ∈ evalFrom Cat Ev K leg r legs i acc es, ∀ x, c = some x → Q x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [evalFrom]
      have hi : r.exprs[i]? = some e := by
        rw [← List.head?_drop, ← hes]
        rfl
      have hrest : rest = r.exprs.drop (i + 1) := by
        rw [← List.tail_drop, ← hes]
        rfl
      refine evalFrom_allAt Q r legs hnode (i + 1) _ rest hrest ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine hnode _ i e x hi ?_ hx
        intro j c' hc'
        have hmem : acc.getD j none ∈ acc ∨ acc.getD j none = none := by
          rcases Nat.lt_or_ge j acc.length with hj | hj
          · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · right; exact List.getD_eq_default _ _ hj
        rcases hmem with hm | hm
        · exact hacc _ hm c' hc'
        · rw [hm] at hc'; cases hc'

/-- **A property holds at the evaluation expression of a record** when it holds at the identity of the empty string
and at the evaluation of the node at every index whose earlier evaluations have it. -/
theorem evalWithG_allAt (Q : CExpr P.R.signature → Prop) (r : Record)
    (hid : Q (.identity (Cat.emptyAddr r.program, false)))
    (hnode : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) (c : CExpr P.R.signature),
      r.exprs[i]? = some e → (∀ j c', env j = some c' → Q c') →
        evalNode Cat Ev K leg r (r.exprLegs K) env i e = some c → Q c) :
    Q (Record.evalWithG Cat Ev K leg r).2 := by
  simp only [Record.evalWithG]
  cases hx : (evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => exact hid
  | some x =>
      simp only [Option.getD_some]
      have hall := evalFrom_allAt Cat Ev K leg Q r (r.exprLegs K) hnode 0 [] r.exprs (by simp)
        (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs).length with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **The evaluation expression of a covered record has its leaves outside the island cores with `Lf`**
(`leavesOut_evalWithG`), with the cores of the detached trees asked to have the property `Core` only at their own
index. -/
theorem leavesOut_evalWithGAt {island : CExpr P.R.signature → Bool} {Lf Core : CExpr P.R.signature → Prop}
    (hid : ∀ p, Lf (.identity p)) (hleg : ∀ i j o a, LeavesOut island Lf Core (leg i j o a))
    (r : Record) (hcov : r.Covered Cat K) (Pok : ℕ × Bool → Prop)
    (hcup : ∀ p, Lf (.cup p)) (hread : ∀ a, Lf (.read a)) (hocc : ∀ k, Lf (.occ k))
    (hcapP : ∀ q, Pok q → Lf (.cap q)) (hflip : ∀ q, Pok q → Pok (q.1, !q.2))
    (htrB : ∀ (a : ℕ × Bool) (M : ℕ) (N : Letter), Pok a → Cat.bank M →
      Lf (.table Cat.transLabel (Cat.transAddr r.program a.1 a.2 (M, false) true, false)
        (Cat.transAddr r.program a.1 a.2 N false, false)))
    (hcapW : ∀ (a : Letter) (x : Letter), x ∈ Cat.wl a → Lf (.cap (Cat.leafAddr r.program (x.1, false), false)))
    (hsel : ∀ t s g k, Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      Lf (.select ((Cat.flatW (legWord r.program g)).map P.X.letterOf)))
    (hPitem : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, ∀ q ∈ Cat.itemPorts r.program it, Pok q)
    (hPflat : ∀ p b, p < r.program.length → Pok (Cat.flatAddr r.program p, b))
    (hcore : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree) (core : CExpr P.R.signature),
      r.exprs[i]? = some (.detached t w) → evalDetached Cat Ev K r.program t w = some sg →
      islandCore (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
        (Ev.bankP r.program sg.2.1) (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) =
          some core → island core = true ∧ Core core) :
    LeavesOut island Lf Core (Record.evalWithG Cat Ev K leg r).2 := by
  refine evalWithG_allAt Cat Ev K leg (LeavesOut island Lf Core) r (hid _) ?_
  intro env i e c hie henv hc
  have he : e ∈ r.exprs := List.mem_of_getElem? hie
  cases e
  case detached t w =>
      simp only [evalNode] at hc
      unfold evalIsland at hc
      obtain ⟨sg, hsg, h⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨core, hcr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hi, hC⟩ := hcore i t w sg core hie hsg hcr
      obtain ⟨e', -, rfl⟩ := islandCore_eq _ hcr
      exact LeavesOut.tensor (hid _) (LeavesOut.comp (leavesOut_readsAt Cat leg hid hleg r.program i 0 0 _)
        (LeavesOut.core hi hC))
  case fixed t s g => exact leavesOut_evalFixed Cat leg hid hleg r.program hocc hsel i t s g c hc
  case fixedMap t s g => exact leavesOut_evalFixed Cat leg hid hleg r.program hocc hsel i t s g c hc
  all_goals
    simp only [evalNode] at hc
    refine PlusCatalogue.leavesOut_nodePlus r.program Pok hid hcup hread hcapP hflip htrB hcapW
      leg K (r.exprLegs K) env henv hPitem hPflat i _ (hcov _ he) ?_ ?_ ?_ c hc
    all_goals (intros; simp)

/-- **The island premises of the walk of an entry of `D⁺` at the evaluation expression of a covered record**
(Lemma 14.43): on a word program `ws` where the ports of every island core of a detached node, at its
own index, carry words on the names, with labels of the island cores of the classes of a closure (at the detached
nodes), local, strip and leaf test, no strip label a closure or local label, and the transport label of no class:

* the local coupons, the leaves and the strip coupons reached from the root read node words on the names;
* the leaves reached from the root have their leg words tied;
* the composites passing the island test are in the probe evaluator's form. -/
theorem evalWithG_islandForms (r : Record) (hcov : r.Covered Cat K) (sel starts : ℕ → ℕ → ℕ → Bool)
    (names : List ℕ) (ws : WordProgram) (closeL localL stripL leafL : ℕ → Bool)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hCl : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached Cat Ev K r.program t w = some sg → closeL (Ev.labCl sg.1 sg.2.1) = true)
    (hCu : ∀ s, localL (Ev.labCu s) = true)
    (hDp : ∀ s, localL (Ev.labDp s) = true) (hSl : ∀ s, stripL (Ev.labSl s) = true)
    (hDl : ∀ s, leafL (Ev.labDl s) = true)
    (htr : closeL Cat.transLabel = false ∧ localL Cat.transLabel = false ∧ stripL Cat.transLabel = false ∧
      leafL Cat.transLabel = false)
    (hnamed : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree) (core : CExpr P.R.signature),
      r.exprs[i]? = some (.detached t w) → evalDetached Cat Ev K r.program t w = some sg →
      islandCore (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
        (Ev.bankP r.program sg.2.1) (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) =
          some core → core.AddrsIn (NamedW names ws)) :
    (∀ f g q v, EvenProg.SubAt (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 0 0 (.comp f g) q v →
        isLocalC closeL localL f = true → ∀ t ∈ f.tokens, TokNamed names ws t) ∧
      (∀ s q v, EvenProg.SubAt (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 0 0 s q v →
        isLeafC leafL s = true → ∀ t ∈ s.tokens, TokNamed names ws t) ∧
      (∀ s q v, EvenProg.SubAt (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 0 0 s q v →
        isLeafC leafL s = true → LeafTie ws s) ∧
      (∀ f w₁ C w₂ q v, EvenProg.SubAt (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 0 0
          (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
        isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
        ∀ t ∈ f.tokens, TokNamed names ws t) ∧
      (∀ f g q v, EvenProg.SubAt (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 0 0
          (.comp f g) q v → isIslandC closeL (.comp f g) = true →
        ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) (.comp f g)) := by
  refine islandForms_of_nodeOK ?_
  have hLO := leavesOut_evalWithGAt Cat Ev K (Cat.stdLegS r.program sel starts) (island := isIslandC closeL)
    (Lf := fun s => ∀ l a b, s = .table l a b → l = Cat.transLabel)
    (Core := fun s => ∀ g, COccurs g s → IslNodeOK names ws closeL localL stripL leafL g)
    (fun _ _ _ _ h => by cases h)
    (fun i j o a => by
      unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
      split_ifs <;> exact fun _ _ _ h => by cases h)
    r hcov (fun _ => True) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ _ => trivial)
    (fun _ _ _ _ _ l a b h => by cases h; rfl) (fun _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun i t w sg core hi hsg hcr =>
      ⟨isIslandC_islandCore _ closeL (hCl i t w sg hi hsg) hcr,
        islNodeOK_of_core (islandCore_atNodes _ ws hdisj (hDp _) (fun _ => hSl _) (fun _ => hDl _)
          (hCl i t w sg hi hsg) (hCu _)
          hcr) (hnamed i t w sg core hi hsg hcr)⟩)
  exact leavesOut_nodeOK (fun s hs l a b he => by rw [hs l a b he]; exact htr) (fun _ h => h) _ hLO

end Eval

end SymPlGH.Paper.Section14Record
