module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChain

/-!
# The runs of an expression with a closing

A closing of an expression `x` (the expansion of `close`) is the composite of `x` with the identities on the letters
of its target before and after the closed letters and the pairing of a node between them (`capStepM`). Its letters
are those of `x`, the letters of the identities and those of the pairing; its joins are those of `x` and, letter by
letter, a letter of the target of `x` with the letter at its place in the source of the identities and the pairing
(`runJoins_capStep`); the pairing reads each of its letters twice, once dualized, so it joins the two closed letters
of the target of `x` through that letter. Its target is the identities around the pairing (`runTgt_capStep`), and it
has the markers of `x` (`markers_capStep`). The expansion of a node `close a n p` is that of `a` with the closing
of the letters of the node `p` after the first `n` letters of its target (`plusFrom_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The pairing placed between the ports `A` and `B`**: the identities on `A` and `B` around the pairing of
`y`. -/
def capStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) : CExpr P.R.signature :=
  .tensor (Cat.idPorts ws A) (.tensor (.cap y) (Cat.idPorts ws B))

variable (W : WordProgram) {Cat ws}

/-- The letters of the pairing of `y` at the leaf `o`: each letter dualized, in reverse, then each letter. -/
theorem runSrc_cap (y : ℕ × Bool) (o : ℕ) :
    runSrc W (.cap y : CExpr P.R.signature) o =
      (lettersAt o (portWordAt W y).length true).reverse ++ lettersAt o (portWordAt W y).length false := rfl

theorem runSrc_capStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) :
    runSrc W (Cat.capStepM ws A y B) o = runTgt W (Cat.idPorts ws A) o ++
      ((lettersAt (o + leafCount (Cat.idPorts ws A)) (portWordAt W y).length true).reverse ++
        lettersAt (o + leafCount (Cat.idPorts ws A)) (portWordAt W y).length false) ++
      runTgt W (Cat.idPorts ws B) (o + leafCount (Cat.idPorts ws A) + 1) := by
  simp [capStepM, runSrc, runSrc_idPorts, leafCount, Nat.add_assoc]

theorem runTgt_capStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) :
    runTgt W (Cat.capStepM ws A y B) o = runTgt W (Cat.idPorts ws A) o ++
      runTgt W (Cat.idPorts ws B) (o + leafCount (Cat.idPorts ws A) + 1) := by
  simp [capStepM, runTgt, leafCount, Nat.add_assoc]

theorem runJoins_capStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) (u v : ℕ × ℕ)
    (φ : Bool) : ¬ RunJoins W (Cat.capStepM ws A y B) o u v φ := by
  simp only [capStepM, RunJoins, not_or]
  exact ⟨runJoins_idPorts Cat ws W A o u v φ, by simp, runJoins_idPorts Cat ws W B _ u v φ⟩

/-- **The joins of an expression with a closing**: those of the expression, and a letter of its target with the
letter at its place in the source of the identities and the pairing. -/
theorem runJoins_capStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))
    (u v : ℕ × ℕ) (φ : Bool) :
    RunJoins W (.comp x (Cat.capStepM ws A y B)) 0 u v φ ↔ RunJoins W x 0 u v φ ∨
      ∃ (k : ℕ) (a b : Bool), (runTgt W x 0)[k]? = some (u, a) ∧
        (runSrc W (Cat.capStepM ws A y B) (leafCount x))[k]? = some (v, b) ∧ φ = (a != b) := by
  simp only [RunJoins, Nat.zero_add]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact absurd h (runJoins_capStepM W A y B _ u v φ)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem runTgt_capStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    runTgt W (.comp x (Cat.capStepM ws A y B)) 0 = runTgt W (Cat.capStepM ws A y B) (leafCount x) := by
  simp [runTgt]

theorem runSrc_capStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    runSrc W (.comp x (Cat.capStepM ws A y B)) 0 = runSrc W x 0 := rfl

theorem leavesFrom_capStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    leavesFrom (.comp x (Cat.capStepM ws A y B)) 0 =
      leavesFrom x 0 ++ leavesFrom (Cat.capStepM ws A y B) (leafCount x) := by
  simp [leavesFrom]

theorem leafCount_capStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    leafCount (Cat.capStepM ws A y B) = leafCount (Cat.idPorts ws A) + 1 + leafCount (Cat.idPorts ws B) := by
  simp [capStepM, leafCount, Nat.add_assoc]

theorem leaves_capStepM (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) (o : ℕ) :
    ∀ e ∈ leavesFrom (Cat.capStepM ws A y B) o,
      (∃ w, e.2 = .identity w) ∨ e = (o + leafCount (Cat.idPorts ws A), .cap y) := by
  intro e he
  simp only [capStepM, leavesFrom, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl | he
  · exact Or.inl (leavesFrom_idPorts_tables Cat ws A o e he)
  · exact Or.inr rfl
  · exact Or.inl (leavesFrom_idPorts_tables Cat ws B _ e he)

/-- **A closing adds no marker.** -/
theorem markers_capStep (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    markers (.comp x (Cat.capStepM ws A y B)) = markers x := by
  unfold markers
  rw [leavesFrom_capStep, List.filterMap_append]
  conv_rhs => rw [← List.append_nil (List.filterMap _ (leavesFrom x 0))]
  congr 1
  rw [List.filterMap_eq_nil_iff]
  intro e he
  rcases leaves_capStepM A y B _ e he with ⟨w, hw⟩ | rfl
  · rw [hw]
  · rfl

/-- **The expansion of a closing**, from the expansion and the items of the node it closes. -/
theorem plusFrom_close (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) (es : List ENode) {i a n p : ℕ} (hi : i < es.length)
    (he : es[i] = .close a n p) (ha : a < i) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none =
      ((Cat.plusFrom ws leg K legs 0 [] es).getD a none).bind fun x => (legs a).bind fun la =>
        (splitItems ws n la.2).bind fun c => (splitItems ws (2 * (ws.word p).length) c.2).map fun d =>
          .comp x (Cat.capStepM ws (Cat.ports ws c.1) (Cat.flatAddr ws p, true) (Cat.ports ws d.2)) := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  simp only [nodePlus, getD_take, ha, ↓reduceIte]
  rfl

end PlusCatalogue

end SymPlGH.Paper.Section14Record
