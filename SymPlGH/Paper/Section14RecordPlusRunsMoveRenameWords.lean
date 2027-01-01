module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRename
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# Word programs under a renaming of their addresses

A program `A'` contains the program `A` renamed by a strictly increasing map `σ` of the addresses when the node of
`A'` at `σ a` is the node of `A` at `a` with its children renamed (`ProgRename`). Then the words at the renamed
addresses are the old words (`word_progRename`), the occurrences of one node in another are the old ones
(`portOccs_progRename`), and the crossings continue their letters as before (`tableCont_progRename`); so the
hypotheses of the renamed runs (`WordsKept`, `ContKept`, `OccKept`) hold for every expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The word at an address** is its node read in the words of the earlier addresses. -/
theorem word_eq_readBefore (ws : WordProgram) (i : ℕ) :
    ws.word i = (ws.getD i .empty).read (fun j => if j < i then ws.word j else []) := by
  by_cases hi : i < ws.length
  · have hsplit : ws = ws.take i ++ ws.drop i := (List.take_append_drop i ws).symm
    have hd : 0 < (ws.drop i).length := by simp; omega
    have hlen : (ws.take i).length = i := by simp; omega
    have h := word_at (ws.take i) (ws.drop i) 0 hd
    rw [← hsplit, hlen, Nat.add_zero, List.take_zero, List.append_nil] at h
    have hnode : (ws.drop i)[0] = ws.getD i .empty := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [h, hnode]
    congr 1
    funext j
    split
    · next hj =>
        conv_rhs => rw [hsplit]
        rw [word_prefix _ _ _ (by omega)]
    · next hj =>
        unfold WordProgram.word WordProgram.reads
        rw [List.getD_eq_default]
        rw [WordProgram.length_readsFrom]; simp; omega
  · have h1 : ws.getD i .empty = .empty := List.getD_eq_default _ _ (by omega)
    rw [h1]
    unfold WordProgram.word WordProgram.reads
    rw [List.getD_eq_default]
    · rfl
    · rw [WordProgram.length_readsFrom]; simp; omega

/-- The children of a node of a program. -/
def nodeKids : WordNode ℕ ℕ → List ℕ
  | .cat a b => [a, b]
  | .dual a => [a]
  | _ => []

theorem read_congr {f g : ℕ → Word} : ∀ (nd : WordNode ℕ ℕ), (∀ c ∈ nodeKids nd, f c = g c) → nd.read f = nd.read g
  | .empty, _ => rfl
  | .letter _ _, _ => rfl
  | .cat a b, h => by simp [WordNode.read, h a (by simp [nodeKids]), h b (by simp [nodeKids])]
  | .dual a, h => by simp [WordNode.read, h a (by simp [nodeKids])]

/-- **A program contains another, renamed**: a map `σ` of the addresses, injective and moving no address down, such
that the node at `σ a` is the node at `a` with its children renamed, for every address `a` (the empty node off the
programs), the children before their node exactly when their images are. -/
structure ProgRename (A A' : WordProgram) (σ : ℕ → ℕ) : Prop where
  inj : Function.Injective σ
  le : ∀ a, a ≤ σ a
  kids : ∀ a, ∀ c ∈ nodeKids (A.getD a .empty), (c < a ↔ σ c < σ a)
  node : ∀ a, A'.getD (σ a) .empty = (A.getD a .empty).map σ

variable {A A' : WordProgram} {σ : ℕ → ℕ}

/-- **The renamed addresses read the old words.** -/
theorem word_progRename (h : ProgRename A A' σ) : ∀ a, A'.word (σ a) = A.word a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rw [word_eq_readBefore A' (σ a), word_eq_readBefore A a, h.node a, WordNode.read_map]
    apply read_congr
    intro c hc
    simp only [Function.comp]
    by_cases hca : c < a
    · rw [if_pos ((h.kids a c hc).mp hca), if_pos hca, ih c hca]
    · rw [if_neg (fun h' => hca ((h.kids a c hc).mpr h')), if_neg hca]

theorem subOcc_progRename (h : ProgRename A A' σ) (Q : ℕ) :
    ∀ fuel P, subOcc A' (σ Q) fuel (σ P) = subOcc A Q fuel P := by
  intro fuel
  induction fuel with
  | zero => intro P; rfl
  | succ f ih =>
    intro P
    simp only [subOcc]
    rw [h.node P]
    have hPQ : (σ P = σ Q) ↔ P = Q := h.inj.eq_iff
    rcases hn : A.getD P .empty with _ | ⟨c, o⟩ | ⟨a, b⟩ | a
    · simp [WordNode.map, hPQ]
    · simp [WordNode.map, hPQ]
    · have k1 := h.kids P a (by rw [hn]; simp [nodeKids])
      have k2 := h.kids P b (by rw [hn]; simp [nodeKids])
      simp only [WordNode.map, hPQ, ← k1, ← k2, ih, word_progRename h]
    · have k1 := h.kids P a (by rw [hn]; simp [nodeKids])
      simp only [WordNode.map, hPQ, ← k1, ih, word_progRename h]

/-- **The occurrences of a node do not depend on the fuel** beyond the address. -/
theorem subOcc_fuel (ws : WordProgram) (Q : ℕ) :
    ∀ P f g, P + 1 ≤ f → P + 1 ≤ g → subOcc ws Q f P = subOcc ws Q g P := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    intro f g hf hg
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hc : ∀ c, c < P → subOcc ws Q f c = subOcc ws Q g c := fun c hc => ih c hc f g (by omega) (by omega)
    simp only [subOcc]
    congr 1
    cases hn : ws.getD P .empty with
    | cat a b =>
        simp only []
        split_ifs <;> (try rw [hc a (by assumption)]) <;> (try rw [hc b (by assumption)]) <;> rfl
    | dual a =>
        simp only []
        split_ifs <;> (try rw [hc a (by assumption)]) <;> rfl
    | empty => rfl
    | letter c o => rfl

/-- **The occurrences of a node in a renamed port are the old ones.** -/
theorem portOccs_progRename (h : ProgRename A A' σ) (Q : ℕ) (p : ℕ × Bool) :
    portOccs A' (σ Q) (renamePort σ p) = portOccs A Q p := by
  unfold portOccs
  simp only [renamePort]
  rw [subOcc_progRename h Q, subOcc_fuel A Q p.1 (σ p.1 + 1) (p.1 + 1) (by have h1 : p.1 ≤ σ p.1 := h.le p.1; omega)
    (le_refl _), word_progRename h, word_progRename h]
  rfl

/-- **A crossing at a renamed source continues its letters as before.** -/
theorem tableCont_progRename (h : ProgRename A A' σ) (s : ℕ × Bool) (m j : ℕ) :
    tableCont A' (renamePort σ s) m j = tableCont A s m j := by
  unfold tableCont
  simp only [renamePort]
  rw [h.node s.1]
  rcases A.getD s.1 .empty with _ | ⟨c, o⟩ | ⟨a, b⟩ | a <;> simp [WordNode.map, word_progRename h]
  all_goals exact ite_self _

section Exprs

variable {n : ℕ} {S : CouponSignature n}

theorem wordsKept_of_progRename (h : ProgRename A A' σ) (c : CExpr S) : WordsKept A A' σ c :=
  fun p _ => word_progRename h p.1

theorem contKept_of_progRename (h : ProgRename A A' σ) (c : CExpr S) : ContKept A A' σ c :=
  fun s _ m j => tableCont_progRename h s m j

theorem occKept_of_progRename (h : ProgRename A A' σ) (Q : ℕ) (c : CExpr S) : OccKept A A' σ Q (σ Q) c :=
  ⟨by rw [word_progRename h], fun p _ => portOccs_progRename h Q p⟩

theorem portsSeparated_of_progRename (h : ProgRename A A' σ) (c : CExpr S) : PortsSeparated σ c :=
  fun _ _ _ _ _ _ h' => h.inj h'

/-- **The runs of an expression renamed into a program containing its own.** -/
theorem runLinked_progRename (h : ProgRename A A' σ) (c : CExpr S) :
    RunLinked A' (renameP σ c) = RunLinked A c :=
  runLinked_renameP (wordsKept_of_progRename h c) (contKept_of_progRename h c)

theorem runJoins_progRename (h : ProgRename A A' σ) (c : CExpr S) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool) :
    RunJoins A' (renameP σ c) o x y φ ↔ RunJoins A c o x y φ :=
  runJoins_renameP c (wordsKept_of_progRename h c) (contKept_of_progRename h c) o x y φ

theorem runLetter_progRename (h : ProgRename A A' σ) (c : CExpr S) (x : ℕ × ℕ) :
    RunLetter A' (renameP σ c) x ↔ RunLetter A c x :=
  runLetter_renameP (wordsKept_of_progRename h c) x

theorem occLetter_progRename (h : ProgRename A A' σ) (c : CExpr S) (Q p : ℕ) (x : ℕ × ℕ) :
    OccLetter A' (renameP σ c) (σ Q) p x ↔ OccLetter A c Q p x :=
  occLetter_renameP (wordsKept_of_progRename h c) (occKept_of_progRename h Q c) p x

theorem markers_progRename (h : ProgRename A A' σ) (c : CExpr S) :
    markers (renameP σ c) = (markers c).map fun m => (m.1, m.2.1, renamePort σ m.2.2) :=
  markers_renameP (portsSeparated_of_progRename h c)

theorem runSrc_progRename (h : ProgRename A A' σ) (c : CExpr S) (o : ℕ) :
    runSrc A' (renameP σ c) o = runSrc A c o :=
  runSrc_renameP c (wordsKept_of_progRename h c) o

theorem runTgt_progRename (h : ProgRename A A' σ) (c : CExpr S) (o : ℕ) :
    runTgt A' (renameP σ c) o = runTgt A c o :=
  runTgt_renameP c (wordsKept_of_progRename h c) o

end Exprs

end SymPlGH.Paper.Section14Record
