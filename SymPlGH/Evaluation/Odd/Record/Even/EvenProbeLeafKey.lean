module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafKey

/-!
# The keyed handle of a leaf at the key of its shape

Lemma 14.37 (the transition tables: for every node of kind F, the value of its local multilinear map).

A leaf of the probe evaluator is read by its keyed handle (`leafHKw`): the entry representing its probe row at every
consistent labelling reading the tuple of its variables and the turn slots of the oracle. The handle reads the
expression only through its expansion and the coordinates of its word nodes, which are read off its shape, the postfix
tokens with the addresses erased, and the port words of its word nodes (`shapeKey`, `expOfKey_shapeKey`,
`coordsOfKey_shapeKey`, when the coordinates of a word node are read off its shape and port words), and the turn slots
of the oracle at its word nodes in order (`oracleTurnsK_eq_flatMap`). So the handle is a function of the shape key, the
tuple, the turn slots, the twist, the selected word and the column (`leafKeyVal`, `leafHKw_eq_leafKeyVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion OExpr WordProgram Word expandVars_eq_of_shape
  length_portWords nWord_eq_of_shape)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The turn slots in the order of the word nodes -/

section Turns

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (A : SelAlg R) (O : ℕ → A.Sel)
  (KT : ℕ)

/-- **The turn slots of the oracle at the word nodes, in order**: the first `KT + 1` slots of the oracle value at every
offset of a word node. -/
theorem oracleTurnsK_eq_flatMap : ∀ (c : CExpr S) (off : ℕ),
    oracleTurnsK hr A O KT c off =
      (List.range (nWord c)).flatMap fun i => (selTurns hr (A.den (O (off + i)))).take (KT + 1)
  | .comp f g, off => by
      rw [oracleTurnsK, oracleTurnsK_eq_flatMap f off, oracleTurnsK_eq_flatMap g (off + nWord f), nWord,
        List.range_add, List.flatMap_append, List.flatMap_map]
      simp only [Nat.add_assoc]
  | .tensor f g, off => by
      rw [oracleTurnsK, oracleTurnsK_eq_flatMap f off, oracleTurnsK_eq_flatMap g (off + nWord f), nWord,
        List.range_add, List.flatMap_append, List.flatMap_map]
      simp only [Nat.add_assoc]
  | .table _ _ _, off => by simp [oracleTurnsK, nWord]
  | .identity _, off => by simp [oracleTurnsK, nWord]
  | .cup _, off => by simp [oracleTurnsK, nWord]
  | .cap _, off => by simp [oracleTurnsK, nWord]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- **At most `KT + 1` turn slots at every word node.** -/
theorem length_oracleTurnsK_le : ∀ (c : CExpr S) (off : ℕ),
    (oracleTurnsK hr A O KT c off).length ≤ nWord c * (KT + 1)
  | .comp f g, off => by
      rw [oracleTurnsK, List.length_append, nWord, Nat.add_mul]
      exact Nat.add_le_add (length_oracleTurnsK_le f off) (length_oracleTurnsK_le g _)
  | .tensor f g, off => by
      rw [oracleTurnsK, List.length_append, nWord, Nat.add_mul]
      exact Nat.add_le_add (length_oracleTurnsK_le f off) (length_oracleTurnsK_le g _)
  | .table _ _ _, off => by
      simp only [oracleTurnsK, nWord, Nat.one_mul]
      exact List.length_take_le _ _
  | .identity _, off => by
      simp only [oracleTurnsK, nWord, Nat.one_mul]
      exact List.length_take_le _ _
  | .cup _, off => by
      simp only [oracleTurnsK, nWord, Nat.one_mul]
      exact List.length_take_le _ _
  | .cap _, off => by
      simp only [oracleTurnsK, nWord, Nat.one_mul]
      exact List.length_take_le _ _
  | .occ _, _ => Nat.zero_le _
  | .read _, _ => Nat.zero_le _
  | .select _, _ => Nat.zero_le _

end Turns

/-! ## The shape key -/

section Shape

variable (X : CompressedExpansion R.signature)

/-- **The shape key of an expression over a word program**: its postfix tokens with the addresses erased and the port
words of its word nodes. -/
def shapeKey (ws : WordProgram) (c : CExpr R.signature) : List CToken × List (Word × Word) :=
  (c.tokens.map CExpr.eraseTok, CExpr.portWords ws c)

/-- Two expressions with one shape key have one shape and the same port words. -/
theorem shape_of_shapeKey {ws ws' : WordProgram} {c c' : CExpr R.signature} (h : shapeKey ws c = shapeKey ws' c') :
    CExpr.eraseAddr c = CExpr.eraseAddr c' ∧ CExpr.portWords ws c = CExpr.portWords ws' c' :=
  ⟨CExpr.eraseAddr_eq_of_tokens (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

variable (ws : WordProgram)

open Classical in
/-- **The expansion at a shape key** over a word program: the expansion of any expression with that key. -/
def expOfKey (k : List CToken × List (Word × Word)) : Option ((Σ u v, OExpr R.signature u v) × List ℕ) :=
  if h : ∃ c : CExpr R.signature, shapeKey ws c = k then CExpr.expandVars X ws h.choose else none

/-- **The expansion is read off the shape key.** -/
theorem expOfKey_shapeKey (c : CExpr R.signature) : expOfKey X ws (shapeKey ws c) = CExpr.expandVars X ws c := by
  have h : ∃ c' : CExpr R.signature, shapeKey ws c' = shapeKey ws c := ⟨c, rfl⟩
  unfold expOfKey
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := shape_of_shapeKey h.choose_spec
  exact expandVars_eq_of_shape X _ _ h1 h2

variable (wp : CExpr R.signature → List ℕ)

open Classical in
/-- **The coordinates of the word nodes at a shape key** over a word program: those of any expression with that key. -/
def coordsOfKey (k : List CToken × List (Word × Word)) : List ℕ :=
  if h : ∃ c : CExpr R.signature, shapeKey ws c = k then wordCoords ws X wp h.choose else []

omit ws wp in
/-- **The coordinates of the word nodes are read off the shape and the port words** over two word programs with two
coordinate maps, when those of every word node are. -/
theorem wordCoords_eq_of_shape₂ {ws₁ ws₂ : WordProgram} {wp₁ wp₂ : CExpr R.signature → List ℕ}
    (hwp : ∀ a b : CExpr R.signature, IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords ws₁ a = CExpr.portWords ws₂ b → wp₁ a = wp₂ b) :
    ∀ c c' : CExpr R.signature, CExpr.eraseAddr c = CExpr.eraseAddr c' →
      CExpr.portWords ws₁ c = CExpr.portWords ws₂ c' → wordCoords ws₁ X wp₁ c = wordCoords ws₂ X wp₂ c'
  | .comp f g, c', h, hw => by
      cases c' with
      | comp f' g' =>
          simp only [CExpr.eraseAddr, CExpr.comp.injEq] at h
          have hl : (CExpr.portWords ws₁ f).length = (CExpr.portWords ws₂ f').length := by
            rw [length_portWords, length_portWords, nWord_eq_of_shape h.1]
          simp only [CExpr.portWords] at hw
          obtain ⟨hf, hg⟩ := List.append_inj hw hl
          simp only [wordCoords, arityC, wordCoords_eq_of_shape₂ hwp f f' h.1 hf,
            wordCoords_eq_of_shape₂ hwp g g' h.2 hg, expandVars_eq_of_shape X f f' h.1 hf]
      | _ => simp [CExpr.eraseAddr] at h
  | .tensor f g, c', h, hw => by
      cases c' with
      | tensor f' g' =>
          simp only [CExpr.eraseAddr, CExpr.tensor.injEq] at h
          have hl : (CExpr.portWords ws₁ f).length = (CExpr.portWords ws₂ f').length := by
            rw [length_portWords, length_portWords, nWord_eq_of_shape h.1]
          simp only [CExpr.portWords] at hw
          obtain ⟨hf, hg⟩ := List.append_inj hw hl
          simp only [wordCoords, arityC, wordCoords_eq_of_shape₂ hwp f f' h.1 hf,
            wordCoords_eq_of_shape₂ hwp g g' h.2 hg, expandVars_eq_of_shape X f f' h.1 hf]
      | _ => simp [CExpr.eraseAddr] at h
  | .table l s t, c', h, hw => by
      cases c' with
      | table l' s' t' => exact hwp _ _ trivial h hw
      | _ => simp [CExpr.eraseAddr] at h
  | .identity q, c', h, hw => by
      cases c' with
      | identity q' => exact hwp _ _ trivial h hw
      | _ => simp [CExpr.eraseAddr] at h
  | .cup q, c', h, hw => by
      cases c' with
      | cup q' => exact hwp _ _ trivial h hw
      | _ => simp [CExpr.eraseAddr] at h
  | .cap q, c', h, hw => by
      cases c' with
      | cap q' => exact hwp _ _ trivial h hw
      | _ => simp [CExpr.eraseAddr] at h
  | .occ _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl
  | .read _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl
  | .select _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl

omit ws in
/-- **The coordinates of the word nodes are read off the shape and the port words** when those of every word node
are. -/
theorem wordCoords_eq_of_shape {ws₁ ws₂ : WordProgram}
    (hwp : ∀ a b : CExpr R.signature, IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords ws₁ a = CExpr.portWords ws₂ b → wp a = wp b) :
    ∀ c c' : CExpr R.signature, CExpr.eraseAddr c = CExpr.eraseAddr c' →
      CExpr.portWords ws₁ c = CExpr.portWords ws₂ c' → wordCoords ws₁ X wp c = wordCoords ws₂ X wp c' :=
  wordCoords_eq_of_shape₂ X hwp

/-- **The coordinates of the word nodes are read off the shape key.** -/
theorem coordsOfKey_shapeKey
    (hwp : ∀ a b : CExpr R.signature, IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords ws a = CExpr.portWords ws b → wp a = wp b)
    (c : CExpr R.signature) : coordsOfKey X ws wp (shapeKey ws c) = wordCoords ws X wp c := by
  have h : ∃ c' : CExpr R.signature, shapeKey ws c' = shapeKey ws c := ⟨c, rfl⟩
  unfold coordsOfKey
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := shape_of_shapeKey h.choose_spec
  exact wordCoords_eq_of_shape X wp hwp _ _ h1 h2

end Shape

/-! ## The handle of a leaf at its key -/

section Key

variable {d : ℕ} (ML : MultLines M hsize) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (X : CompressedExpansion R.signature) (ws : WordProgram) (P : ProbeTables M hsize Λ val) (wt : Λ → ℕ)
  (wp : CExpr R.signature → List ℕ)

/-- **The entry of a leaf at its key** (Lemma 14.37): at a shape key over a word program, a tuple, turn slots, a
twist, a selected word and a column, the entry of least weight representing the probe row of the expansion of the key
at every consistent labelling reading the tuple and the turn slots at the coordinates of the key. -/
def leafKeyVal (k : List CToken × List (Word × Word)) (y τ : List (Fin d)) (h : R.Perms) (svw : SelWord R)
    (col : Fin M.blocks) : P.Entry :=
  choiceEntryW (P.pew wt) fun x => ∀ (E : Σ u v, OExpr R.signature u v) (ps : List ℕ),
    expOfKey X ws k = some (E, ps) → ∀ ℓ, R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y →
      Agrees code hr E.2.2 ℓ (coordsOfKey X ws wp k) τ →
        ∀ ev : svw.letters = E.2.1, P.Represents x (ML.prow E.2.2 ℓ h svw ev col)

variable {ML code hr X ws P wt wp}

end Key

end SymPlGH.Evaluation.Odd.Record
