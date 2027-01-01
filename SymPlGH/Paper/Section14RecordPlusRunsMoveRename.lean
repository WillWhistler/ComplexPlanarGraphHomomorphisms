module

public import SymPlGH.Paper.Section14RecordPlusRunsGraph

/-!
# The runs of a compressed expression under a renaming of its ports

A move of the record writes new nodes of the program, and the program of the expansion `D⁺` then places its nodes at
other addresses. An expression of the old record reappears with its ports renamed by a map `σ` of the addresses
(`renameP σ c`). Its leaves, its letters, its joins, its runs and its markers are those of the old expression when
the words at the renamed addresses are the old words and the crossings continue their letters as before; its
occurrences of a node are those of the old one when the occurrences in the renamed ports are the old ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Rename

variable {n : ℕ} {S : CouponSignature n}

/-- A port at a renamed address. -/
def renamePort (σ : ℕ → ℕ) (p : ℕ × Bool) : ℕ × Bool := (σ p.1, p.2)

/-- **An expression with its ports renamed** by a map of the addresses. -/
def renameP (σ : ℕ → ℕ) : CExpr S → CExpr S
  | .occ k => .occ k
  | .read a => .read a
  | .table l s t => .table l (renamePort σ s) (renamePort σ t)
  | .identity w => .identity (renamePort σ w)
  | .cup w => .cup (renamePort σ w)
  | .cap w => .cap (renamePort σ w)
  | .select ls => .select ls
  | .comp f g => .comp (renameP σ f) (renameP σ g)
  | .tensor f g => .tensor (renameP σ f) (renameP σ g)

/-- The ports of an expression. -/
def portsOf : CExpr S → List (ℕ × Bool)
  | .table _ s t => [s, t]
  | .identity w => [w]
  | .cup w => [w]
  | .cap w => [w]
  | .comp f g => portsOf f ++ portsOf g
  | .tensor f g => portsOf f ++ portsOf g
  | _ => []

/-- The source ports of the crossings of an expression. -/
def tableSrcs : CExpr S → List (ℕ × Bool)
  | .table _ s _ => [s]
  | .comp f g => tableSrcs f ++ tableSrcs g
  | .tensor f g => tableSrcs f ++ tableSrcs g
  | _ => []

theorem leafCount_renameP (σ : ℕ → ℕ) : ∀ c : CExpr S, leafCount (renameP σ c) = leafCount c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp f g => by simp [renameP, leafCount, leafCount_renameP σ f, leafCount_renameP σ g]
  | .tensor f g => by simp [renameP, leafCount, leafCount_renameP σ f, leafCount_renameP σ g]

theorem leavesFrom_renameP (σ : ℕ → ℕ) : ∀ (c : CExpr S) (o : ℕ),
    leavesFrom (renameP σ c) o = (leavesFrom c o).map fun e => (e.1, renameP σ e.2)
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select _, _ => rfl
  | .comp f g, o => by
      simp [renameP, leavesFrom, leavesFrom_renameP σ f, leavesFrom_renameP σ g, leafCount_renameP]
  | .tensor f g, o => by
      simp [renameP, leavesFrom, leavesFrom_renameP σ f, leavesFrom_renameP σ g, leafCount_renameP]

variable (ws ws' : WordProgram) (σ : ℕ → ℕ)

/-- **The renaming keeps the words** of the ports of an expression. -/
def WordsKept (c : CExpr S) : Prop := ∀ p ∈ portsOf c, ws'.word (σ p.1) = ws.word p.1

/-- **The renaming keeps the continuations** of the crossings of an expression. -/
def ContKept (c : CExpr S) : Prop :=
  ∀ s ∈ tableSrcs c, ∀ m j, tableCont ws' (renamePort σ s) m j = tableCont ws s m j

theorem portWordAt_rename {p : ℕ × Bool} (h : ws'.word (σ p.1) = ws.word p.1) :
    portWordAt ws' (renamePort σ p) = portWordAt ws p := by
  simp [portWordAt, renamePort, h]

variable {ws ws' σ}

theorem WordsKept.left {f g : CExpr S} (h : WordsKept ws ws' σ (.comp f g)) : WordsKept ws ws' σ f :=
  fun p hp => h p (List.mem_append_left _ hp)

theorem WordsKept.right {f g : CExpr S} (h : WordsKept ws ws' σ (.comp f g)) : WordsKept ws ws' σ g :=
  fun p hp => h p (List.mem_append_right _ hp)

theorem WordsKept.tleft {f g : CExpr S} (h : WordsKept ws ws' σ (.tensor f g)) : WordsKept ws ws' σ f :=
  fun p hp => h p (List.mem_append_left _ hp)

theorem WordsKept.tright {f g : CExpr S} (h : WordsKept ws ws' σ (.tensor f g)) : WordsKept ws ws' σ g :=
  fun p hp => h p (List.mem_append_right _ hp)

theorem ContKept.left {f g : CExpr S} (h : ContKept ws ws' σ (.comp f g)) : ContKept ws ws' σ f :=
  fun p hp => h p (List.mem_append_left _ hp)

theorem ContKept.right {f g : CExpr S} (h : ContKept ws ws' σ (.comp f g)) : ContKept ws ws' σ g :=
  fun p hp => h p (List.mem_append_right _ hp)

theorem ContKept.tleft {f g : CExpr S} (h : ContKept ws ws' σ (.tensor f g)) : ContKept ws ws' σ f :=
  fun p hp => h p (List.mem_append_left _ hp)

theorem ContKept.tright {f g : CExpr S} (h : ContKept ws ws' σ (.tensor f g)) : ContKept ws ws' σ g :=
  fun p hp => h p (List.mem_append_right _ hp)

theorem runSrc_renameP : ∀ (c : CExpr S), WordsKept ws ws' σ c → ∀ o,
    runSrc ws' (renameP σ c) o = runSrc ws c o
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl
  | .table _ s _, h, o => by
      simp only [renameP, runSrc, portWordAt_rename ws ws' σ (h s (by simp [portsOf]))]
  | .identity w, h, o => by
      simp only [renameP, runSrc, portWordAt_rename ws ws' σ (h w (by simp [portsOf]))]
  | .cup _, _, _ => rfl
  | .cap w, h, o => by
      simp only [renameP, runSrc, portWordAt_rename ws ws' σ (h w (by simp [portsOf]))]
  | .comp f g, h, o => by simp only [renameP, runSrc, runSrc_renameP f h.left o]
  | .tensor f g, h, o => by
      simp only [renameP, runSrc, runSrc_renameP f h.tleft o, runSrc_renameP g h.tright, leafCount_renameP]

theorem runTgt_renameP : ∀ (c : CExpr S), WordsKept ws ws' σ c → ∀ o,
    runTgt ws' (renameP σ c) o = runTgt ws c o
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl
  | .table _ s t, h, o => by
      simp only [renameP, runTgt, portWordAt_rename ws ws' σ (h s (by simp [portsOf])),
        portWordAt_rename ws ws' σ (h t (by simp [portsOf]))]
  | .identity w, h, o => by
      simp only [renameP, runTgt, portWordAt_rename ws ws' σ (h w (by simp [portsOf]))]
  | .cup w, h, o => by
      simp only [renameP, runTgt, portWordAt_rename ws ws' σ (h w (by simp [portsOf]))]
  | .cap _, _, _ => rfl
  | .comp f g, h, o => by simp only [renameP, runTgt, runTgt_renameP g h.right, leafCount_renameP]
  | .tensor f g, h, o => by
      simp only [renameP, runTgt, runTgt_renameP f h.tleft o, runTgt_renameP g h.tright, leafCount_renameP]

/-- **The joins of a renamed expression are the old joins.** -/
theorem runJoins_renameP : ∀ (c : CExpr S), WordsKept ws ws' σ c → ContKept ws ws' σ c →
    ∀ o x y φ, RunJoins ws' (renameP σ c) o x y φ ↔ RunJoins ws c o x y φ
  | .occ _, _, _, _, _, _, _ => Iff.rfl
  | .read _, _, _, _, _, _, _ => Iff.rfl
  | .select _, _, _, _, _, _, _ => Iff.rfl
  | .identity _, _, _, _, _, _, _ => Iff.rfl
  | .cup _, _, _, _, _, _, _ => Iff.rfl
  | .cap _, _, _, _, _, _, _ => Iff.rfl
  | .table _ s t, h, hc, o, x, y, φ => by
      simp only [renameP, RunJoins, portWordAt_rename ws ws' σ (h s (by simp [portsOf])),
        portWordAt_rename ws ws' σ (h t (by simp [portsOf])), hc s (by simp [tableSrcs])]
  | .comp f g, h, hc, o, x, y, φ => by
      simp only [renameP, RunJoins, runJoins_renameP f h.left hc.left, runJoins_renameP g h.right hc.right,
        runTgt_renameP f h.left, runSrc_renameP g h.right, leafCount_renameP]
  | .tensor f g, h, hc, o, x, y, φ => by
      simp only [renameP, RunJoins, runJoins_renameP f h.tleft hc.tleft, runJoins_renameP g h.tright hc.tright,
        leafCount_renameP]

/-- **The runs of a renamed expression are the old runs.** -/
theorem runLinked_renameP {c : CExpr S} (h : WordsKept ws ws' σ c) (hc : ContKept ws ws' σ c) :
    RunLinked ws' (renameP σ c) = RunLinked ws c := by
  unfold RunLinked
  congr 1
  funext x y
  simp only [runJoins_renameP c h hc]

/-- A leaf of an expression keeps the words of its ports. -/
theorem wordsKept_of_leaf : ∀ {c : CExpr S} {o : ℕ} {e : ℕ × CExpr S}, WordsKept ws ws' σ c → e ∈ leavesFrom c o →
    WordsKept ws ws' σ e.2
  | .comp f g, o, e, h, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · exact wordsKept_of_leaf h.left he
      · exact wordsKept_of_leaf h.right he
  | .tensor f g, o, e, h, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · exact wordsKept_of_leaf h.tleft he
      · exact wordsKept_of_leaf h.tright he
  | .occ _, _, e, h, he => by simp [leavesFrom] at he; subst he; exact h
  | .read _, _, e, h, he => by simp [leavesFrom] at he; subst he; exact h
  | .table _ _ _, _, e, h, he => by simp [leavesFrom] at he; subst he; exact h
  | .identity _, _, e, h, he => by simp [leavesFrom] at he; subst he; exact h
  | .cup _, _, e, h, he => by simp [leavesFrom] at he; subst he; exact h
  | .cap _, _, e, h, he => by simp [leavesFrom] at he; subst he; exact h
  | .select _, _, e, h, he => by simp [leavesFrom] at he; subst he; exact h

/-- **The letters of a renamed expression are the old letters.** -/
theorem runLetter_renameP {c : CExpr S} (h : WordsKept ws ws' σ c) (x : ℕ × ℕ) :
    RunLetter ws' (renameP σ c) x ↔ RunLetter ws c x := by
  unfold RunLetter
  rw [leavesFrom_renameP]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hk := wordsKept_of_leaf h he₀
    exact ⟨e₀, he₀, h1, by rwa [runSrc_renameP _ hk, runTgt_renameP _ hk] at h2⟩
  · rintro ⟨e, he, h1, h2⟩
    have hk := wordsKept_of_leaf h he
    exact ⟨(e.1, renameP σ e.2), List.mem_map.mpr ⟨e, he, rfl⟩, h1, by
      rwa [runSrc_renameP _ hk, runTgt_renameP _ hk]⟩

/-- **The renaming separates the ports of the crossings**: two ports of one crossing with distinct addresses keep
distinct addresses. -/
def PortsSeparated (σ : ℕ → ℕ) (c : CExpr S) : Prop :=
  ∀ e ∈ leavesFrom c 0, ∀ l s t, e.2 = .table l s t → σ s.1 = σ t.1 → s.1 = t.1

/-- **The markers of a renamed expression** are the old markers, with their ports renamed. -/
theorem markers_renameP {c : CExpr S} (h : PortsSeparated σ c) :
    markers (renameP σ c) = (markers c).map fun m => (m.1, m.2.1, renamePort σ m.2.2) := by
  unfold markers
  rw [leavesFrom_renameP, List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr rfl
  intro e he
  rcases e with ⟨o, c₀⟩
  cases c₀ with
  | table l s t =>
      have hst := h _ he l s t rfl
      simp only [Function.comp, renameP, renamePort]
      have key : ((σ s.1, s.2) == (σ t.1, t.2)) = (s == t) := by
        rcases s with ⟨a, b⟩
        rcases t with ⟨a', b'⟩
        by_cases h1 : a = a'
        · subst h1; simp
        · have h2 : σ a ≠ σ a' := fun h' => h1 (hst h')
          simp [h1, h2]
      rw [key]
      split <;> rfl
  | _ => simp [Function.comp, renameP]

/-- The ports of a leaf are ports of the expression. -/
theorem portsOf_of_leaf : ∀ {c : CExpr S} {o : ℕ} {e : ℕ × CExpr S}, e ∈ leavesFrom c o →
    ∀ p ∈ portsOf e.2, p ∈ portsOf c
  | .comp f g, o, e, he, p, hp => by
      simp only [leavesFrom, List.mem_append] at he
      simp only [portsOf, List.mem_append]
      rcases he with he | he
      · exact Or.inl (portsOf_of_leaf he p hp)
      · exact Or.inr (portsOf_of_leaf he p hp)
  | .tensor f g, o, e, he, p, hp => by
      simp only [leavesFrom, List.mem_append] at he
      simp only [portsOf, List.mem_append]
      rcases he with he | he
      · exact Or.inl (portsOf_of_leaf he p hp)
      · exact Or.inr (portsOf_of_leaf he p hp)
  | .occ _, _, e, he, p, hp => by simp [leavesFrom] at he; subst he; exact hp
  | .read _, _, e, he, p, hp => by simp [leavesFrom] at he; subst he; exact hp
  | .table _ _ _, _, e, he, p, hp => by simp [leavesFrom] at he; subst he; exact hp
  | .identity _, _, e, he, p, hp => by simp [leavesFrom] at he; subst he; exact hp
  | .cup _, _, e, he, p, hp => by simp [leavesFrom] at he; subst he; exact hp
  | .cap _, _, e, he, p, hp => by simp [leavesFrom] at he; subst he; exact hp
  | .select _, _, e, he, p, hp => by simp [leavesFrom] at he; subst he; exact hp

/-- The ports of a leaf of an expression, renamed. -/
theorem leafPorts_renameP {c : CExpr S} (h : WordsKept ws ws' σ c) :
    leafPorts ws' (renameP σ c) = (leafPorts ws c).map fun bp => (bp.1, renamePort σ bp.2) := by
  cases c with
  | table l s t =>
      simp [renameP, leafPorts, portWordAt_rename ws ws' σ (h s (by simp [portsOf]))]
  | identity w => simp [renameP, leafPorts]
  | cup w => simp [renameP, leafPorts]
  | cap w => simp [renameP, leafPorts]
  | _ => simp [renameP, leafPorts]

/-- A port of a leaf is a port of it. -/
theorem mem_portsOf_of_leafPorts {c : CExpr S} {bp : ℕ × (ℕ × Bool)} (h : bp ∈ leafPorts ws c) :
    bp.2 ∈ portsOf c := by
  cases c <;> simp [leafPorts] at h
  all_goals first
    | (subst h; simp [portsOf])
    | (rcases h with rfl | rfl <;> simp [portsOf])

variable (ws ws' σ) in
/-- **The renaming keeps the occurrences** of the node `Q` (now at `Q'`) in the ports of an expression. -/
def OccKept (Q Q' : ℕ) (c : CExpr S) : Prop :=
  (ws'.word Q').length = (ws.word Q).length ∧
    ∀ p ∈ portsOf c, portOccs ws' Q' (renamePort σ p) = portOccs ws Q p

/-- **The occurrence letters of a renamed expression are the old ones.** -/
theorem occLetter_renameP {c : CExpr S} {Q Q' : ℕ} (h : WordsKept ws ws' σ c) (ho : OccKept ws ws' σ Q Q' c)
    (p : ℕ) (x : ℕ × ℕ) : OccLetter ws' (renameP σ c) Q' p x ↔ OccLetter ws c Q p x := by
  obtain ⟨hlen, hocc⟩ := ho
  unfold OccLetter
  rw [leavesFrom_renameP, hlen]
  constructor
  · rintro ⟨hp, e, he, bp, hbp, kd, hkd, rfl⟩
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hk := wordsKept_of_leaf h he₀
    rw [leafPorts_renameP hk] at hbp
    obtain ⟨bp₀, hbp₀, rfl⟩ := List.mem_map.mp hbp
    have hport : bp₀.2 ∈ portsOf c := portsOf_of_leaf he₀ _ (mem_portsOf_of_leafPorts hbp₀)
    rw [hocc _ hport] at hkd
    exact ⟨hp, e₀, he₀, bp₀, hbp₀, kd, hkd, rfl⟩
  · rintro ⟨hp, e, he, bp, hbp, kd, hkd, rfl⟩
    have hk := wordsKept_of_leaf h he
    have hport : bp.2 ∈ portsOf c := portsOf_of_leaf he _ (mem_portsOf_of_leafPorts hbp)
    refine ⟨hp, (e.1, renameP σ e.2), List.mem_map.mpr ⟨e, he, rfl⟩, (bp.1, renamePort σ bp.2), ?_, kd, ?_, rfl⟩
    · rw [leafPorts_renameP hk]; exact List.mem_map.mpr ⟨bp, hbp, rfl⟩
    · rw [hocc _ hport]; exact hkd

end Rename

end SymPlGH.Paper.Section14Record
