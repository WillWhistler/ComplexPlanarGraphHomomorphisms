module

public import SymPlGH.Even.Direct.TD.TDWalkLifts
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Even.Direct.LiftSelRelift

/-!
# The conditions of the walk at the typed datum

Lemmas 14.36 and 14.37 at the typed datum (Section 14). The walk at the lifts asks a condition at
every block and, along the output of every island core, at
every leaf of the output-only walk (`FlowIL`). At the typed datum both are conditions on the nodes, at the part of the
tuple of variables, the offset and the right lift of the node, with one condition on the frame: the term passed to the
node has the letters at the lifts of the input word of the node (`LetIn`).

The walk runs on the relifting algebra (`liftSelRelift`): every move retypes the moved term from the lift of the move,
so a term with the letters at the lifts of the input word of a node, moved at the left lift of that word, has the
typed letters of the input word (`typedIn_move_relift`, `TypedIn`); no twist of the tensor products is asked
(Lemmas 14.24 and 14.34: the first factor of a tensor product is re-lifted at the left lift of the output of
the second).

A condition at every node in the order of the output selected words (`NodesFit`), and conditions at the blocks of the
evaluator and at every node of the island cores (`BlocksFit`), make the conditions of the walk (`TDWalkC`, `TDWalkC'`)
hold at every frame of the walk from one frame where they hold (`flowIL_tdWalk`): the composites pass the letters at
the lifts to their arms, the second arm on the output of the first (`TDWalkLaws.lettersL_outOLB`), and the tensor
products split them, when every node expands, the permutations of the nodes are those of their port words, and every
leaf outputs the letters at the lifts of its output word on an input with those of its input word.

Along the outputs the node expands, the term has the letters at the lifts of its input word and every leaf below has
its condition (`TDOutOK`, the condition `OK` of the re-lift of the outputs): it passes to the arms of the composites and
the tensor products (`tdOutOK_comp`, `tdOutOK_tensor`), and it holds at every frame of the walk (`flowIL_tdOutOK`),
the expansion of a composite between two blocks coming from its arms (`expandVars_comp_of`); so at the first arm of
every composite visited by the walk the output word is the input word of the second arm (`tdWalk_flowOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Conditions at the nodes -/

section Fit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)

/-- **A condition at every node of an expression read at a right lift**, at the part of the tuple of variables, the
offset and the right lift of the node, as the output selected words read them (`outOL`): a composite passes its right
lift to both arms, a tensor product passes to its first arm the left lift of the output of the second. -/
def NodesFit (Q : CExpr S → List (Fin d) → ℕ → H → Prop) : CExpr S → List (Fin d) → ℕ → H → Prop
  | .comp f g, y, off, ρ => Q (.comp f g) y off ρ ∧ NodesFit Q f (y.take (nVars f)) off ρ ∧
      NodesFit Q g (y.drop (nVars f)) (off + nWord f) ρ
  | .tensor f g, y, off, ρ => Q (.tensor f g) y off ρ ∧
      NodesFit Q f (y.take (nVars f)) off (permLift (outP g) ρ) ∧ NodesFit Q g (y.drop (nVars f)) (off + nWord f) ρ
  | s, y, off, ρ => Q s y off ρ

/-- A condition at every node holds at the root. -/
theorem NodesFit.here {Q : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP Q s y off ρ → Q s y off ρ
  | .comp _ _, _, _, _, h => h.1
  | .tensor _ _, _, _, _, h => h.1
  | .occ _, _, _, _, h => h
  | .read _, _, _, _, h => h
  | .select _, _, _, _, h => h
  | .table _ _ _, _, _, _, h => h
  | .identity _, _, _, _, h => h
  | .cup _, _, _, _, h => h
  | .cap _, _, _, _, h => h

variable (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

/-- **A condition `Q` at every node of an expression outside its island cores and a condition `Q'` at every node of
its island cores**, read at a right lift as `NodesFit`: at an island core `Q` only at its root, the nodes of the core
being read at the lifts (Lemma 14.24, the twisted tensor products of the enlarged decoder leaves sitting inside the
cores). -/
def NodesFitB (Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop) : CExpr S → List (Fin d) → ℕ → H → Prop
  | .comp f g, y, off, ρ => Q (.comp f g) y off ρ ∧
      (isIslandC (.comp f g) = true → NodesFit outP Q' (.comp f g) y off ρ) ∧ (isIslandC (.comp f g) = false →
        NodesFitB Q Q' f (y.take (nVars f)) off ρ ∧ NodesFitB Q Q' g (y.drop (nVars f)) (off + nWord f) ρ)
  | .tensor f g, y, off, ρ => Q (.tensor f g) y off ρ ∧
      NodesFitB Q Q' f (y.take (nVars f)) off (permLift (outP g) ρ) ∧
        NodesFitB Q Q' g (y.drop (nVars f)) (off + nWord f) ρ
  | s, y, off, ρ => Q s y off ρ

/-- A condition at every node outside the island cores holds at the root. -/
theorem NodesFitB.here {Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFitB outP isIslandC Q Q' s y off ρ → Q s y off ρ
  | .comp _ _, _, _, _, h => h.1
  | .tensor _ _, _, _, _, h => h.1
  | .occ _, _, _, _, h => h
  | .read _, _, _, _, h => h
  | .select _, _, _, _, h => h
  | .table _ _ _, _, _, _, h => h
  | .identity _, _, _, _, h => h
  | .cup _, _, _, _, h => h
  | .cap _, _, _, _, h => h

/-- **Conditions at the blocks of the evaluator and at the nodes of the island cores**, in the order of the walk
(`FlowIL`): at an island core the condition `Qo` at every node of the core, at a composite read at the output of an
occurrence and at every leaf the condition `Qb`, the other composites and the tensor products passing the parts of the
tuple, the offsets and the right lifts to their arms. -/
def BlocksFit (Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop) : CExpr S → List (Fin d) → ℕ → H → Prop
  | .comp f g, y, off, ρ =>
      if isIslandC (.comp f g) then NodesFit outP Qo (.comp f g) y off ρ
      else if occReadNode carries f g then Qb (.comp f g) y off ρ
      else BlocksFit Qb Qo f (y.take (nVars f)) off ρ ∧ BlocksFit Qb Qo g (y.drop (nVars f)) (off + nWord f) ρ
  | .tensor f g, y, off, ρ =>
      BlocksFit Qb Qo f (y.take (nVars f)) off (permLift (outP g) ρ) ∧
        BlocksFit Qb Qo g (y.drop (nVars f)) (off + nWord f) ρ
  | s, y, off, ρ => Qb s y off ρ

/-- At an island core the conditions at the blocks are the condition `Qo` at every node of the core. -/
theorem blocksFit_island {Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop} {f g : CExpr S} {y : List (Fin d)}
    {off : ℕ} {ρ : H} (hi : isIslandC (.comp f g) = true) :
    BlocksFit outP carries isIslandC Qb Qo (.comp f g) y off ρ = NodesFit outP Qo (.comp f g) y off ρ := by
  show (if isIslandC (.comp f g) then _ else _) = _
  rw [hi, ite_eq_left rfl]

/-- At a composite that is neither an island core nor read at the output of an occurrence the conditions at the
blocks are those of its arms. -/
theorem blocksFit_comp {Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop} {f g : CExpr S} {y : List (Fin d)}
    {off : ℕ} {ρ : H} (hi : isIslandC (.comp f g) = false) (ho : occReadNode carries f g = false) :
    BlocksFit outP carries isIslandC Qb Qo (.comp f g) y off ρ =
      (BlocksFit outP carries isIslandC Qb Qo f (y.take (nVars f)) off ρ ∧
        BlocksFit outP carries isIslandC Qb Qo g (y.drop (nVars f)) (off + nWord f) ρ) := by
  show (if isIslandC (.comp f g) then _ else if occReadNode carries f g then _ else _) = _
  rw [hi, ite_eq_right Bool.false_ne_true, ho, ite_eq_right Bool.false_ne_true]

/-- At a composite read at the output of an occurrence, not an island core, the condition at the blocks is `Qb`. -/
theorem blocksFit_occRead {Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop} {f g : CExpr S} {y : List (Fin d)}
    {off : ℕ} {ρ : H} (hi : isIslandC (.comp f g) = false) (ho : occReadNode carries f g = true) :
    BlocksFit outP carries isIslandC Qb Qo (.comp f g) y off ρ = Qb (.comp f g) y off ρ := by
  show (if isIslandC (.comp f g) then _ else if occReadNode carries f g then _ else _) = _
  rw [hi, ite_eq_right Bool.false_ne_true, ho, ite_eq_left rfl]

/-- A condition at every node follows from a stronger one at every node. -/
theorem NodesFit.mono {Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop}
    (hQ : ∀ s y off ρ, Q s y off ρ → Q' s y off ρ) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP Q s y off ρ → NodesFit outP Q' s y off ρ
  | .comp f g, y, off, ρ, h =>
      ⟨hQ _ y off ρ h.1, NodesFit.mono hQ f _ _ _ h.2.1, NodesFit.mono hQ g _ _ _ h.2.2⟩
  | .tensor f g, y, off, ρ, h =>
      ⟨hQ _ y off ρ h.1, NodesFit.mono hQ f _ _ _ h.2.1, NodesFit.mono hQ g _ _ _ h.2.2⟩
  | .occ _, y, off, ρ, h => hQ _ y off ρ h
  | .read _, y, off, ρ, h => hQ _ y off ρ h
  | .select _, y, off, ρ, h => hQ _ y off ρ h
  | .table _ _ _, y, off, ρ, h => hQ _ y off ρ h
  | .identity _, y, off, ρ, h => hQ _ y off ρ h
  | .cup _, y, off, ρ, h => hQ _ y off ρ h
  | .cap _, y, off, ρ, h => hQ _ y off ρ h

/-- **The condition at the leaves**: at a leaf, `Qt` or `Qo`; no condition at a composite or a tensor product. -/
def LeafQ (Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop) (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) :
    Prop :=
  IsLeafC s → Qt s y off ρ ∨ Qo s y off ρ

/-- Conditions at the nodes outside and inside the island cores give the condition at every leaf. -/
theorem nodesFit_leafQ_of_B {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFitB outP isIslandC Qt Qo s y off ρ →
      NodesFit outP (LeafQ Qt Qo) s y off ρ
  | .comp f g, y, off, ρ, h => by
      cases hi : isIslandC (.comp f g) with
      | true => exact NodesFit.mono outP (fun _ _ _ _ hq _ => Or.inr hq) _ y off ρ (h.2.1 hi)
      | false =>
          exact ⟨fun hl => False.elim hl, nodesFit_leafQ_of_B f _ _ _ (h.2.2 hi).1,
            nodesFit_leafQ_of_B g _ _ _ (h.2.2 hi).2⟩
  | .tensor f g, _, _, _, h =>
      ⟨fun hl => False.elim hl, nodesFit_leafQ_of_B f _ _ _ h.2.1, nodesFit_leafQ_of_B g _ _ _ h.2.2⟩
  | .occ _, _, _, _, h => fun _ => Or.inl h
  | .read _, _, _, _, h => fun _ => Or.inl h
  | .select _, _, _, _, h => fun _ => Or.inl h
  | .table _ _ _, _, _, _, h => fun _ => Or.inl h
  | .identity _, _, _, _, h => fun _ => Or.inl h
  | .cup _, _, _, _, h => fun _ => Or.inl h
  | .cap _, _, _, _, h => fun _ => Or.inl h

end Fit

/-! ## Expansions of composites and tensor products -/

section Expand

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}

/-- A composite expands where its arms expand and the input word of the second is the output word of the first. -/
theorem expandVars_comp_of {f g : CExpr S} {Ef Eg : Σ u v, OExpr S u v} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (Ef, pf)) (hg : CExpr.expandVars X ws g = some (Eg, pg))
    (hv : Eg.1 = Ef.2.1) :
    ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws (.comp f g) = some (E, ps) := by
  obtain ⟨u, v, e⟩ := Ef
  obtain ⟨v', w, e'⟩ := Eg
  obtain rfl : v' = v := hv
  rcases h : CExpr.expandVars X ws (.comp f g) with _ | ⟨E, ps⟩
  · simp [CExpr.expandVars, hf, hg] at h
  · exact ⟨E, ps, rfl⟩

/-- A tensor product expands where its factors expand. -/
theorem expandVars_tensor_of {f g : CExpr S} {Ef Eg : Σ u v, OExpr S u v} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (Ef, pf)) (hg : CExpr.expandVars X ws g = some (Eg, pg)) :
    ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws (.tensor f g) = some (E, ps) := by
  obtain ⟨u, v, e⟩ := Ef
  obtain ⟨u', v', e'⟩ := Eg
  rcases h : CExpr.expandVars X ws (.tensor f g) with _ | ⟨E, ps⟩
  · simp [CExpr.expandVars, hf, hg] at h
  · exact ⟨E, ps, rfl⟩

end Expand

/-! ## The typed letters of the input of a node -/

section Typed

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters RT n H) (PT : DecoProgram) (DT : DecoReading RT) (X : CompressedExpansion S) (ws : WordProgram)

/-- **A typed term has the typed letters of the input word of a node** at a right lift: the letters of its selected
word are the typed word of the input word of the expansion of the node, from the left lift of that word. -/
def TypedIn (s : CExpr S) (ρ : H) (τ : DecoSel RT RT.Perms) : Prop :=
  ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
    SelWord.letters (DecoSel.den PT DT τ) = T.word E.1 (leftLift T.σ E.1 ρ)

end Typed

/-! ## The conditions of the walk -/

section Walk

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))

local notation "AR" => liftSelRelift T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD

variable {S : CouponSignature R₀.letters} {d : ℕ} (X : CompressedExpansion S) (ws : WordProgram)
  (code : RT.Perms ↪ Fin d)
  (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

/-- **A selected word at the lifts has the letters of the input word of a node**: the untyped letters of its
selected word are the input word of the expansion of the node. -/
def LetIn (s : CExpr S) (σ : (AR).Sel) : Prop :=
  ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) → ((AR).den σ).map Sigma.fst = E.1

/-- A move keeps the letters at the lifts. -/
theorem map_den_move (g : RT.Perms) (l : H) (σ : (AR).Sel) :
    ((AR).den ((AR).move g l σ)).map Sigma.fst = ((AR).den σ).map Sigma.fst := by
  rw [(AR).den_move]
  exact T.letters_moveSel readers hreaders g l _

/-- A move keeps the letters at the lifts of the input of a node. -/
theorem letIn_move {s : CExpr S} {σ : (AR).Sel} (g : RT.Perms) (l : H)
    (h : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s σ) :
    LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s ((AR).move g l σ) :=
  fun hE => (map_den_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD g l σ).trans (h hE)

/-- **A term with the letters at the lifts of the input word of a node, moved at the left lift of that word, has
the typed letters of the input word** (Lemmas 14.24 and 14.34): the move retypes the term from the lift of the move. -/
theorem typedIn_move_relift
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      inProgram c = wordPerm T.σ E.1)
    {s : CExpr S} {σ : (AR).Sel} (g : RT.Perms) (ρ : H)
    (h : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s σ) :
    TypedIn T PT DT X ws s ρ ((AR).move g (permLift (inProgram s) ρ) σ).1 := fun {E} {_} hE => by
  rw [liftSelRelift_letters_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD hrtL, hinP s hE]
  exact congrArg (fun u => T.word u (leftLift T.σ E.1 ρ)) (h hE)

/-- The letters at the lifts of the input of a composite are those of the input of its first arm. -/
theorem letIn_comp_left {f g : CExpr S} {σ : (AR).Sel}
    (hex : ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws (.comp f g) = some (E, ps))
    (h : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws (.comp f g) σ) :
    LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws f σ := by
  intro Ef pf hf
  obtain ⟨E, ps, hE⟩ := hex
  obtain ⟨u, v, w, e, e', pf', pg, hf', -, rfl, -⟩ := expandVars_comp_inv hE
  rw [hf] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq] at hf'
  obtain ⟨rfl, -⟩ := hf'
  have h' := h hE
  exact h'

/-- The walk starts on the empty term at a node with the empty input word. -/
theorem letIn_lit_nil {s : CExpr S}
    (h0 : ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) → E.1 = []) :
    LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s ((AR).lit []) := fun hE => by
  rw [h0 hE, (AR).den_lit]
  rfl

/-- **The condition of the walk at the typed datum at a block** (`C` of `FlowIL`): the conditions `Qt` at every node
outside the island cores and `Qb`, `Qo` at the blocks and the nodes of the island cores below the frame, and the
letters at the lifts of the input. -/
def TDWalkC (Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop) (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (_h : RT.Perms) (_t : H) (σ : (AR).Sel) : Prop :=
  NodesFitB outP isIslandC Qt Qo s y off ρ ∧ BlocksFit outP carries isIslandC Qb Qo s y off ρ ∧
    LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s σ

/-- **The condition of the walk at the typed datum at the root**: the conditions at the nodes and the blocks, on the
empty term of an expression with the empty input word. -/
theorem tdWalkC_root {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop} {s : CExpr S} {y : List (Fin d)} {off : ℕ}
    {ρ : H} (h : RT.Perms) (t : H) (hN : NodesFitB outP isIslandC Qt Qo s y off ρ)
    (hB : BlocksFit outP carries isIslandC Qb Qo s y off ρ)
    (h0 : ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) → E.1 = []) :
    TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo s y off
      ρ h t ((AR).lit []) :=
  ⟨hN, hB, letIn_lit_nil T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws h0⟩

/-- **The condition of the walk at the typed datum along the output of an island core** (`C'` of `FlowIL`; Lemma 14.24):
the condition `Qo` at every node below the frame, and the letters at the lifts of the input. -/
def TDWalkC' (Qo : CExpr S → List (Fin d) → ℕ → H → Prop) (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (τ : (AR).Sel) : Prop :=
  NodesFit outP Qo s y off ρ ∧ LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s τ

/-- **The laws of the walk at the typed datum** under a condition `Qt` at the nodes outside the island cores and a
condition `Qo` at the nodes of the island cores (Lemmas 14.24 and 14.34): every node where `Qt` or `Qo` holds
expands; the permutations of the nodes are those of their port words; every leaf where `Qt` or `Qo` holds outputs the
letters at the lifts of its output word on an input with those of its input word. No twist is asked: the walk on the
relifting algebra retypes every moved term. -/
structure TDWalkLaws (HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel)
    (Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop) : Prop where
  expands : ∀ s y off ρ, Qt s y off ρ →
    ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps)
  inP_eq : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    inProgram c = wordPerm T.σ E.1
  outP_eq : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    outP c = wordPerm T.σ E.2.1
  leafLetT : ∀ s, IsLeafC s → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
    ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AR).Sel), Qt s y off ρ → ((AR).den τ).map Sigma.fst = E.1 →
      ((AR).den (HoutL s y off ρ τ)).map Sigma.fst = E.2.1
  expandsO : ∀ s y off ρ, Qo s y off ρ →
    ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps)
  leafLet : ∀ s, IsLeafC s → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
    ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AR).Sel), Qo s y off ρ → ((AR).den τ).map Sigma.fst = E.1 →
      ((AR).den (HoutL s y off ρ τ)).map Sigma.fst = E.2.1

/-- **The condition of the outputs of the walk at the typed datum** (the condition `OK` of the re-lift of the outputs;
Lemma 14.34): the node expands, the term has the letters at the lifts of its input word, and `Qt` or `Qo` holds at
every leaf below the node. -/
def TDOutOK (Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop) (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (τ : (AR).Sel) : Prop :=
  (∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps)) ∧
    LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s τ ∧
    NodesFit outP (LeafQ Qt Qo) s y off ρ

variable {T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws code inProgram outP carries isIslandC}

/-- The letters at the lifts of the parts of the input of a tensor product: the first part of the input of its first
arm, the rest of the input of its second arm. -/
theorem map_den_take_drop {f : CExpr S} {u u' : List (Fin R₀.letters)} {τ : (AR).Sel}
    (hlen : inLen ws f = u.length) (hτ : ((AR).den τ).map Sigma.fst = u ++ u') :
    ((AR).den ((AR).take (inLen ws f) τ)).map Sigma.fst = u ∧
      ((AR).den ((AR).drop (inLen ws f) τ)).map Sigma.fst = u' := by
  constructor
  · rw [(AR).den_take, List.map_take, hτ, hlen, List.take_left' rfl]
  · rw [(AR).den_drop, List.map_drop, hτ, hlen, List.drop_left' rfl]

/-- **The output selected words have the letters at the lifts of the output words** (Lemma 14.24): where a condition
`Q` holds at every node, on an input with the letters at the lifts of the input word. No twist is asked: the letters
at the lifts pass through the tensor products as they are. -/
theorem lettersL_outOL {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (hleafLet : ∀ s, IsLeafC s → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AR).Sel), Qo s y off ρ → ((AR).den τ).map Sigma.fst = E.1 →
        ((AR).den (HoutL s y off ρ τ)).map Sigma.fst = E.2.1) :
    ∀ (s : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AR).Sel), NodesFit outP Qo s y off ρ →
        ((AR).den τ).map Sigma.fst = E.1 →
          ((AR).den (outOL code act inProgram outP ws (AR) HoutL s y off ρ τ)).map Sigma.fst = E.2.1 := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro E ps hE y off ρ τ hP hτ
      obtain ⟨-, hPf, hPg⟩ := hP
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      exact ihg hg _ _ ρ _ hPg (ihf hf _ off ρ τ hPf hτ)
  | tensor f g ihf ihg =>
      intro E ps hE y off ρ τ hP hτ
      obtain ⟨-, hPf, hPg⟩ := hP
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      obtain ⟨e₁, e₂⟩ := map_den_take_drop (inLen_spec X ws f hf).symm hτ
      change ((AR).den ((AR).cat (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f))
          off (permLift (outP g) ρ) ((AR).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) ((AR).take (inLen ws f) τ)))
        (outOL code act inProgram outP ws (AR) HoutL g (y.drop (nVars f)) (off + nWord f) ρ
          ((AR).drop (inLen ws f) τ)))).map Sigma.fst = v ++ v'
      rw [(AR).den_cat, List.map_append, ihf hf _ off _ _ hPf ((map_den_move T readers hreaders un hun act PT DT hunlo
        hS hcons lo P hrtD _ _ _).trans e₁), ihg hg _ _ ρ _ hPg e₂]
  | occ k => exact fun hE y off ρ τ hP hτ => hleafLet (.occ k) trivial hE y off ρ τ hP hτ
  | read a => exact fun hE y off ρ τ hP hτ => hleafLet (.read a) trivial hE y off ρ τ hP hτ
  | select ls => exact fun hE y off ρ τ hP hτ => hleafLet (.select ls) trivial hE y off ρ τ hP hτ
  | table l a b => exact fun hE y off ρ τ hP hτ => hleafLet (.table l a b) trivial hE y off ρ τ hP hτ
  | identity w => exact fun hE y off ρ τ hP hτ => hleafLet (.identity w) trivial hE y off ρ τ hP hτ
  | cup w => exact fun hE y off ρ τ hP hτ => hleafLet (.cup w) trivial hE y off ρ τ hP hτ
  | cap w => exact fun hE y off ρ τ hP hτ => hleafLet (.cap w) trivial hE y off ρ τ hP hτ

/-- **The output selected words have the letters at the lifts of the output words, outside and inside the island
cores** (Lemmas 14.24 and 14.34): under the laws of the walk, where `Qt` holds at every node outside the cores
and `Qo` at
the nodes of the cores, on an input with the letters at the lifts of the input word. -/
theorem TDWalkLaws.lettersL_outOLB {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo) :
    ∀ (s : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AR).Sel), NodesFitB outP isIslandC Qt Qo s y off ρ →
        ((AR).den τ).map Sigma.fst = E.1 →
          ((AR).den (outOL code act inProgram outP ws (AR) HoutL s y off ρ τ)).map Sigma.fst = E.2.1 := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro E ps hE y off ρ τ hP hτ
      cases hi : isIslandC (.comp f g) with
      | true => exact lettersL_outOL W.leafLet (.comp f g) hE y off ρ τ (hP.2.1 hi) hτ
      | false =>
          obtain ⟨hPf, hPg⟩ := hP.2.2 hi
          obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
          exact ihg hg _ _ ρ _ hPg (ihf hf _ off ρ τ hPf hτ)
  | tensor f g ihf ihg =>
      intro E ps hE y off ρ τ hP hτ
      obtain ⟨-, hPf, hPg⟩ := hP
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      obtain ⟨e₁, e₂⟩ := map_den_take_drop (inLen_spec X ws f hf).symm hτ
      change ((AR).den ((AR).cat (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f))
          off (permLift (outP g) ρ) ((AR).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) ((AR).take (inLen ws f) τ)))
        (outOL code act inProgram outP ws (AR) HoutL g (y.drop (nVars f)) (off + nWord f) ρ
          ((AR).drop (inLen ws f) τ)))).map Sigma.fst = v ++ v'
      rw [(AR).den_cat, List.map_append, ihf hf _ off _ _ hPf ((map_den_move T readers hreaders un hun act PT DT hunlo
        hS hcons lo P hrtD _ _ _).trans e₁), ihg hg _ _ ρ _ hPg e₂]
  | occ k => exact fun hE y off ρ τ hP hτ => W.leafLetT (.occ k) trivial hE y off ρ τ hP hτ
  | read a => exact fun hE y off ρ τ hP hτ => W.leafLetT (.read a) trivial hE y off ρ τ hP hτ
  | select ls => exact fun hE y off ρ τ hP hτ => W.leafLetT (.select ls) trivial hE y off ρ τ hP hτ
  | table l a b => exact fun hE y off ρ τ hP hτ => W.leafLetT (.table l a b) trivial hE y off ρ τ hP hτ
  | identity w => exact fun hE y off ρ τ hP hτ => W.leafLetT (.identity w) trivial hE y off ρ τ hP hτ
  | cup w => exact fun hE y off ρ τ hP hτ => W.leafLetT (.cup w) trivial hE y off ρ τ hP hτ
  | cap w => exact fun hE y off ρ τ hP hτ => W.leafLetT (.cap w) trivial hE y off ρ τ hP hτ

/-- **At an island core the condition of the walk gives the condition along its output** on the input moved by any
label at any lift. -/
theorem tdWalkC_island {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop} {f g : CExpr S} {y : List (Fin d)}
    {off : ℕ} {ρ : H} {h : RT.Perms} {t : H} {σ : (AR).Sel} (hi : isIslandC (.comp f g) = true)
    (hJ : TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo
      (.comp f g) y off ρ h t σ) (l : H) :
    TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo (.comp f g) y off ρ
      ((AR).move h l σ) := by
  obtain ⟨-, hB, hL⟩ := hJ
  exact ⟨(blocksFit_island outP carries isIslandC hi).mp hB,
    letIn_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws h l hL⟩

/-- **The condition of the walk passes from a composite that is neither an island core nor read at the output of an
occurrence to its arms**, the second on the output of the first on the moved input. -/
theorem tdWalkC_comp {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {h : RT.Perms} {t : H} {σ : (AR).Sel}
    (hi : isIslandC (.comp f g) = false) (ho : occReadNode carries f g = false)
    (hJ : TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo
      (.comp f g) y off ρ h t σ) (h' : RT.Perms) (t' : H) :
    TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo f
        (y.take (nVars f)) off ρ h t σ ∧
      TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo g
        (y.drop (nVars f)) (off + nWord f) ρ h' t'
        (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ ((AR).move h (permLift (inProgram f) ρ) σ)) := by
  obtain ⟨hN, hB, hL⟩ := hJ
  have hex := W.expands _ y off ρ hN.1
  obtain ⟨hNf, hNg⟩ := hN.2.2 hi
  have hB' := (blocksFit_comp outP carries isIslandC hi ho).mp hB
  have hLf : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws f σ :=
    letIn_comp_left T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws hex hL
  refine ⟨⟨hNf, hB'.1, hLf⟩, ⟨hNg, hB'.2, fun {Eg} {pg} hg => ?_⟩⟩
  obtain ⟨E, ps, hE⟩ := hex
  obtain ⟨u, v, w, e, e', pf, pg', hf, hg', -, -⟩ := expandVars_comp_inv hE
  rw [hg] at hg'
  simp only [Option.some.injEq, Prod.mk.injEq] at hg'
  obtain ⟨rfl, -⟩ := hg'
  exact W.lettersL_outOLB f hf _ off ρ _ hNf
    (letIn_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws h _ hLf hf)

/-- **The condition of the walk passes from a tensor product to its arms**, the first on its part of the input at
the left lift of the output of the second, with the permutation of the input of the first arm on the letters of that
part. -/
theorem tdWalkC_tensor {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {h : RT.Perms} {t : H} {σ : (AR).Sel}
    (hJ : TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo
      (.tensor f g) y off ρ h t σ) (h' : RT.Perms) (t' : H) :
    wordPerm T.σ ((((AR).den σ).take (inLen ws f)).map Sigma.fst) = inProgram f ∧
      TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo f
          (y.take (nVars f)) off (permLift (outP g) ρ) h' t' ((AR).take (inLen ws f) σ) ∧
        TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo g
          (y.drop (nVars f)) (off + nWord f) ρ h t ((AR).drop (inLen ws f) σ) := by
  obtain ⟨hN, hB, hL⟩ := hJ
  obtain ⟨E, ps, hE⟩ := W.expands _ y off ρ hN.1
  obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
  have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
  obtain ⟨e₁, e₂⟩ := map_den_take_drop hlen (hL hE)
  refine ⟨?_, ⟨hN.2.1, hB.1, fun {Ef} {pf'} hf' => ?_⟩, ⟨hN.2.2, hB.2, fun {Eg} {pg'} hg' => ?_⟩⟩
  · rw [← (AR).den_take, e₁, W.inP_eq f hf]
  · rw [hf] at hf'
    simp only [Option.some.injEq, Prod.mk.injEq] at hf'
    obtain ⟨rfl, -⟩ := hf'
    exact e₁
  · rw [hg] at hg'
    simp only [Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨rfl, -⟩ := hg'
    exact e₂

/-- **The condition along the output of an island core passes from a composite to its arms**, the second on the output
of the first. -/
theorem tdWalkC'_comp {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {τ : (AR).Sel}
    (hJ : TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo (.comp f g) y off ρ τ) :
    TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo f (y.take (nVars f)) off ρ τ ∧
      TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo g (y.drop (nVars f))
        (off + nWord f) ρ (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ τ) := by
  obtain ⟨hO, hL⟩ := hJ
  have hex := W.expandsO _ y off ρ hO.1
  have hLf : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws f τ :=
    letIn_comp_left T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws hex hL
  refine ⟨⟨hO.2.1, hLf⟩, ⟨hO.2.2, fun {Eg} {pg} hg => ?_⟩⟩
  obtain ⟨E, ps, hE⟩ := hex
  obtain ⟨u, v, w, e, e', pf, pg', hf, hg', -, -⟩ := expandVars_comp_inv hE
  rw [hg] at hg'
  simp only [Option.some.injEq, Prod.mk.injEq] at hg'
  obtain ⟨rfl, -⟩ := hg'
  exact lettersL_outOL W.leafLet f hf _ off ρ τ hO.2.1 (hLf hf)

/-- **The condition along the output of an island core passes from a tensor product to its arms**, the first on its
part of the input moved at any lift; no twist is asked (Lemma 14.24). -/
theorem tdWalkC'_tensor {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {τ : (AR).Sel}
    (hJ : TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo (.tensor f g) y off ρ τ)
    (g' : RT.Perms) (l : H) :
    TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo f (y.take (nVars f)) off
        (permLift (outP g) ρ) ((AR).move g' l ((AR).take (inLen ws f) τ)) ∧
      TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo g (y.drop (nVars f))
        (off + nWord f) ρ ((AR).drop (inLen ws f) τ) := by
  obtain ⟨hO, hL⟩ := hJ
  obtain ⟨E, ps, hE⟩ := W.expandsO _ y off ρ hO.1
  obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
  have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
  have hτ : ((AR).den τ).map Sigma.fst = u ++ u' := hL hE
  refine ⟨⟨hO.2.1, fun {Ef} {pf'} hf' => ?_⟩, ⟨hO.2.2, fun {Eg} {pg'} hg' => ?_⟩⟩
  · rw [hf] at hf'
    simp only [Option.some.injEq, Prod.mk.injEq] at hf'
    obtain ⟨rfl, -⟩ := hf'
    rw [map_den_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD, (AR).den_take, List.map_take, hτ,
      hlen, List.take_left' rfl]
  · rw [hg] at hg'
    simp only [Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨rfl, -⟩ := hg'
    rw [(AR).den_drop, List.map_drop, hτ, hlen, List.drop_left' rfl]

/-- **The conditions of the walk at the typed datum hold at every frame of the walk** (`FlowIL`,
Lemmas 14.24, 14.34, 14.36 and 14.37): under the laws of the walk, from a frame where `TDWalkC`
holds, at every block and,
along the output of every island core, at every leaf of the output-only walk. -/
theorem flowIL_tdWalk {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H) (σ : (AR).Sel),
      TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo s y off
        ρ h t σ →
        EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
          (TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo)
          (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) T.σ s y off ρ h t σ :=
  EvenProg.flowIL_of code act inProgram outP ws (AR) HoutL carries isIslandC _ _ T.σ
    (TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo)
    (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo)
    (fun _ _ _ _ _ _ _ _ hJ => hJ) (fun _ _ _ _ _ _ _ _ hi hJ => tdWalkC_island hi hJ _)
    (fun _ _ _ _ _ _ _ _ _ _ hJ => hJ) (fun _ _ _ _ _ _ _ _ hi ho hJ => tdWalkC_comp W hi ho hJ 1 1)
    (fun _ _ _ _ _ _ _ _ hJ => tdWalkC_tensor W hJ _ _) (fun _ _ _ _ _ _ hJ => hJ)
    (fun _ _ _ _ _ _ hJ => tdWalkC'_comp W hJ) (fun _ _ _ _ _ _ hJ => tdWalkC'_tensor W hJ _ _)

/-! ## The re-lift of the outputs at the typed datum -/

/-- The letters at the lifts of the input of a node are those of the term before a move. -/
theorem letIn_of_move {s : CExpr S} {σ : (AR).Sel} {g : RT.Perms} {l : H}
    (h : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s ((AR).move g l σ)) :
    LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws s σ :=
  fun hE => (map_den_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD g l σ).symm.trans (h hE)

/-- The letters at the lifts of the input of the first arm of a composite are those of the composite. -/
theorem letIn_comp_of_left {f g : CExpr S} {σ : (AR).Sel}
    (h : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws f σ) :
    LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws (.comp f g) σ := fun hE => by
  obtain ⟨u, v, w, e, e', pf, pg, hf, -, rfl, -⟩ := expandVars_comp_inv hE
  have hu := h hf
  exact hu

/-- The letters at the lifts of the input of a tensor product are those of its parts, the first moved. -/
theorem letIn_tensor_of {f g : CExpr S} {σ : (AR).Sel} {g' : RT.Perms} {l : H}
    (hf : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws f
      ((AR).move g' l ((AR).take (inLen ws f) σ)))
    (hg : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws g ((AR).drop (inLen ws f) σ)) :
    LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws (.tensor f g) σ := fun hE => by
  obtain ⟨u, v, u', v', e, e', pf, pg, hf', hg', rfl, -⟩ := expandVars_tensor_inv hE
  have h1 := (letIn_of_move hf) hf'
  have h2 := hg hg'
  rw [(AR).den_take] at h1
  rw [(AR).den_drop] at h2
  change ((AR).den σ).map Sigma.fst = u ++ u'
  rw [← List.take_append_drop (inLen ws f) ((AR).den σ), List.map_append, h1, h2]

/-- A move keeps the condition of the outputs. -/
theorem tdOutOK_move {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop} {s : CExpr S} {y : List (Fin d)} {off : ℕ}
    {ρ : H} {σ : (AR).Sel}
    (h : TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo s y off ρ σ)
    (g : RT.Perms) (l : H) :
    TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo s y off ρ ((AR).move g l σ) :=
  ⟨h.1, letIn_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws g l h.2.1, h.2.2⟩

/-- **The output selected words have the letters at the lifts of the output words** where `Qt` or `Qo` holds at every
leaf, under the laws of the walk. -/
theorem TDWalkLaws.lettersL_leafQ {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo) :
    ∀ (s : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AR).Sel), NodesFit outP (LeafQ Qt Qo) s y off ρ →
        ((AR).den τ).map Sigma.fst = E.1 →
          ((AR).den (outOL code act inProgram outP ws (AR) HoutL s y off ρ τ)).map Sigma.fst = E.2.1 :=
  lettersL_outOL fun s hs {_} {_} hE y off ρ τ hQ hτ =>
    (hQ hs).elim (fun hq => W.leafLetT s hs hE y off ρ τ hq hτ) (fun hq => W.leafLet s hs hE y off ρ τ hq hτ)

/-- **The condition of the outputs passes from a composite to its arms**, the second on the output of the first, and
the permutation of the output of a composite is that of its second arm (the premise `hOKc` of the re-lift). -/
theorem tdOutOK_comp {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {τ : (AR).Sel}
    (h : TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo (.comp f g) y off ρ τ) :
    TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo f (y.take (nVars f)) off ρ τ ∧
      TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo g (y.drop (nVars f))
        (off + nWord f) ρ (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ τ) ∧
      outP (.comp f g) = outP g := by
  obtain ⟨⟨E, ps, hE⟩, hL, hN⟩ := h
  have hLf : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws f τ :=
    letIn_comp_left T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws ⟨E, ps, hE⟩ hL
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
  refine ⟨⟨⟨_, _, hf⟩, hLf, hN.2.1⟩, ⟨⟨_, _, hg⟩, fun {Eg} {pg'} hg' => ?_, hN.2.2⟩, ?_⟩
  · rw [hg] at hg'
    simp only [Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨rfl, -⟩ := hg'
    exact W.lettersL_leafQ f hf _ off ρ τ hN.2.1 (hLf hf)
  · rw [W.outP_eq _ hE, W.outP_eq _ hg]

/-- **The condition of the outputs passes from a tensor product to its arms**, the first on its part of the input
moved, and the permutations of the outputs of a tensor product and of its first arm are those of their output words
(the premise `hOKt` of the re-lift). -/
theorem tdOutOK_tensor {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {τ : (AR).Sel}
    (h : TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo (.tensor f g) y off ρ τ)
    (g' : RT.Perms) (l : H) :
    TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo f (y.take (nVars f)) off
        (permLift (outP g) ρ) ((AR).move g' l ((AR).take (inLen ws f) τ)) ∧
      TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo g (y.drop (nVars f))
        (off + nWord f) ρ ((AR).drop (inLen ws f) τ) ∧
      outP (.tensor f g) = outP g * outP f ∧
      selPerm T un (DecoSel.den PT DT (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off
        (permLift (outP g) ρ) ((AR).move g' l ((AR).take (inLen ws f) τ))).1) = outP f := by
  obtain ⟨⟨E, ps, hE⟩, hL, hN⟩ := h
  obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
  obtain ⟨e₁, e₂⟩ := map_den_take_drop (inLen_spec X ws f hf).symm (hL hE)
  have hLf : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws f
      ((AR).move g' l ((AR).take (inLen ws f) τ)) := fun {Ef} {pf'} hf' => by
    rw [hf] at hf'
    simp only [Option.some.injEq, Prod.mk.injEq] at hf'
    obtain ⟨rfl, -⟩ := hf'
    exact (map_den_move T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD _ _ _).trans e₁
  refine ⟨⟨⟨_, _, hf⟩, hLf, hN.2.1⟩, ⟨⟨_, _, hg⟩, fun {Eg} {pg'} hg' => ?_, hN.2.2⟩, ?_, ?_⟩
  · rw [hg] at hg'
    simp only [Option.some.injEq, Prod.mk.injEq] at hg'
    obtain ⟨rfl, -⟩ := hg'
    exact e₂
  · rw [W.outP_eq _ hE, W.outP_eq _ hf, W.outP_eq _ hg]
    exact wordPerm_append _ _ _
  · rw [W.outP_eq _ hf, selPerm_eq_letters T readers un hun]
    exact congrArg (wordPerm T.σ) (W.lettersL_leafQ f hf _ off _ _ hN.2.1 (hLf hf))

/-- **At a leaf the condition of the outputs gives the permutation of the output word of the leaf to the letters of
its output** (the premise `hperm` of the re-lift at the handle). -/
theorem tdOutOK_leafPerm {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {c : CExpr S} (hc : IsLeafC c) {y : List (Fin d)} {off : ℕ} {ρ : H} {τ : (AR).Sel}
    (h : TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo c y off ρ τ) :
    wordPerm T.σ (TSel.letters ((AR).den (HoutL c y off ρ τ))) = outP c := by
  obtain ⟨⟨E, ps, hE⟩, hL, hN⟩ := h
  rw [W.outP_eq c hE]
  exact congrArg (wordPerm T.σ) ((NodesFit.here outP c y off ρ hN hc).elim
    (fun hq => W.leafLetT c hc hE y off ρ τ hq (hL hE)) (fun hq => W.leafLet c hc hE y off ρ τ hq (hL hE)))

/-- The condition of the walk at a block gives the condition of the outputs there. -/
theorem tdOutOK_of_tdWalkC {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {s : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {h : RT.Perms} {t : H} {σ : (AR).Sel}
    (hJ : TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo s y
      off ρ h t σ) :
    TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo s y off ρ σ :=
  ⟨W.expands s y off ρ (NodesFitB.here outP isIslandC s y off ρ hJ.1), hJ.2.2,
    nodesFit_leafQ_of_B outP isIslandC s y off ρ hJ.1⟩

/-- The condition along the output of an island core gives the condition of the outputs there. -/
theorem tdOutOK_of_tdWalkC' {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {s : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {τ : (AR).Sel}
    (hJ : TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo s y off ρ τ) :
    TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo s y off ρ τ :=
  ⟨W.expandsO s y off ρ (NodesFit.here outP s y off ρ hJ.1), hJ.2,
    NodesFit.mono outP (fun _ _ _ _ hq _ => Or.inr hq) s y off ρ hJ.1⟩

/-- **A composite has the condition of the outputs** where its first arm has it on a term with the letters of the
input of the composite and its second arm on the output of the first. -/
theorem tdOutOK_comp_of {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {τ σ : (AR).Sel}
    (hf : TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo f (y.take (nVars f)) off
      ρ τ)
    (hg : TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo g (y.drop (nVars f))
      (off + nWord f) ρ (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ τ))
    (hσ : LetIn T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws f σ) :
    TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo (.comp f g) y off ρ σ := by
  obtain ⟨⟨Ef, pf, hEf⟩, hLf, hNf⟩ := hf
  obtain ⟨⟨Eg, pg, hEg⟩, hLg, hNg⟩ := hg
  exact ⟨expandVars_comp_of hEf hEg ((hLg hEg).symm.trans (W.lettersL_leafQ f hEf _ off ρ τ hNf (hLf hEf))),
    letIn_comp_of_left hσ, fun hl => False.elim hl, hNf, hNg⟩

/-- **A tensor product has the condition of the outputs** where its arms have it on their parts of the input, the
first moved. -/
theorem tdOutOK_tensor_of {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop} {f g : CExpr S} {y : List (Fin d)}
    {off : ℕ} {ρ : H} {σ : (AR).Sel} {g' : RT.Perms} {l : H}
    (hf : TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo f (y.take (nVars f)) off
      (permLift (outP g) ρ) ((AR).move g' l ((AR).take (inLen ws f) σ)))
    (hg : TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo g (y.drop (nVars f))
      (off + nWord f) ρ ((AR).drop (inLen ws f) σ)) :
    TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo (.tensor f g) y off ρ σ := by
  obtain ⟨⟨Ef, pf, hEf⟩, hLf, hNf⟩ := hf
  obtain ⟨⟨Eg, pg, hEg⟩, hLg, hNg⟩ := hg
  exact ⟨expandVars_tensor_of hEf hEg, letIn_tensor_of hLf hLg, fun hl => False.elim hl, hNf, hNg⟩

/-- **Along the output of an island core the condition of the outputs holds** (`FlowOutL` of `TDWalkC'`), under the
laws of the walk. -/
theorem flowOutL_tdOutOK {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AR).Sel),
      EvenProg.FlowOutL code act inProgram outP ws (AR) HoutL
          (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) s y off ρ τ →
        TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo s y off ρ τ
  | .comp f g, y, off, ρ, τ, hF => by
      obtain ⟨hf, hg⟩ := hF
      have hOf := flowOutL_tdOutOK W f _ _ _ _ hf
      exact tdOutOK_comp_of W hOf (flowOutL_tdOutOK W g _ _ _ _ hg) hOf.2.1
  | .tensor f g, y, off, ρ, τ, hF => by
      obtain ⟨hf, hg⟩ := hF
      exact tdOutOK_tensor_of (flowOutL_tdOutOK W f _ _ _ _ hf) (flowOutL_tdOutOK W g _ _ _ _ hg)
  | .occ _, _, _, _, _, hF => tdOutOK_of_tdWalkC' W hF
  | .read _, _, _, _, _, hF => tdOutOK_of_tdWalkC' W hF
  | .select _, _, _, _, _, hF => tdOutOK_of_tdWalkC' W hF
  | .table _ _ _, _, _, _, _, hF => tdOutOK_of_tdWalkC' W hF
  | .identity _, _, _, _, _, hF => tdOutOK_of_tdWalkC' W hF
  | .cup _, _, _, _, _, hF => tdOutOK_of_tdWalkC' W hF
  | .cap _, _, _, _, _, hF => tdOutOK_of_tdWalkC' W hF

/-- **At every frame of the walk the condition of the outputs holds on the input of the frame** (`FlowIL` of
`TDWalkC` and `TDWalkC'`), under the laws of the walk. -/
theorem flowIL_tdOutOK {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H) (σ : (AR).Sel),
      EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
          (TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo)
          (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) T.σ s y off ρ h t σ →
        TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo s y off ρ σ
  | .comp f g, y, off, ρ, h, t, σ, hF => by
      change (if isIslandC (.comp f g) then
          EvenProg.FlowOutL code act inProgram outP ws (AR) HoutL
            (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) (.comp f g) y off ρ
            ((AR).move h (permLift (inProgram (.comp f g)) ρ) σ)
        else if occReadNode carries f g then
          TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo
            (.comp f g) y off ρ h t σ
        else EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
            (TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo)
            (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) T.σ f
            (y.take (nVars f)) off ρ h t σ ∧
          EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
            (TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo)
            (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) T.σ g
            (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ
              ((AR).move h (permLift (inProgram f) ρ) σ))) at hF
      cases hi : isIslandC (.comp f g) with
      | true =>
          rw [hi, ite_eq_left rfl] at hF
          have hO := flowOutL_tdOutOK W _ _ _ _ _ hF
          exact ⟨hO.1, letIn_of_move hO.2.1, hO.2.2⟩
      | false =>
          rw [hi, ite_eq_right Bool.false_ne_true] at hF
          cases ho : occReadNode carries f g with
          | true =>
              rw [ho, ite_eq_left rfl] at hF
              exact tdOutOK_of_tdWalkC W hF
          | false =>
              rw [ho, ite_eq_right Bool.false_ne_true] at hF
              obtain ⟨hf, hg⟩ := hF
              have hOf := flowIL_tdOutOK W f _ _ _ _ _ _ hf
              exact tdOutOK_comp_of W (tdOutOK_move hOf h (permLift (inProgram f) ρ))
                (flowIL_tdOutOK W g _ _ _ _ _ _ hg) hOf.2.1
  | .tensor f g, y, off, ρ, h, t, σ, hF => by
      obtain ⟨-, hf, hg⟩ := hF
      exact tdOutOK_tensor_of (tdOutOK_move (flowIL_tdOutOK W f _ _ _ _ _ _ hf) 1 1)
        (flowIL_tdOutOK W g _ _ _ _ _ _ hg)
  | .occ _, _, _, _, _, _, _, hF => tdOutOK_of_tdWalkC W hF
  | .read _, _, _, _, _, _, _, hF => tdOutOK_of_tdWalkC W hF
  | .select _, _, _, _, _, _, _, hF => tdOutOK_of_tdWalkC W hF
  | .table _ _ _, _, _, _, _, _, _, hF => tdOutOK_of_tdWalkC W hF
  | .identity _, _, _, _, _, _, _, hF => tdOutOK_of_tdWalkC W hF
  | .cup _, _, _, _, _, _, _, hF => tdOutOK_of_tdWalkC W hF
  | .cap _, _, _, _, _, _, _, hF => tdOutOK_of_tdWalkC W hF

/-- **At a composite visited by the walk the first arm has the condition of the outputs on the moved input, and the
input word of the second arm has the permutation of the output word of the first** (the premise `hflow` of the
re-lift), under the laws of the walk. -/
theorem tdWalk_flowOK {HoutL : CExpr S → List (Fin d) → ℕ → H → (AR).Sel → (AR).Sel}
    {Qt Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop}
    (W : TDWalkLaws T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws inProgram outP HoutL Qt Qo)
    {f g : CExpr S} {y : List (Fin d)} {off : ℕ} {ρ : H} {h : RT.Perms} {t : H} {σ : (AR).Sel}
    (hi : isIslandC (.comp f g) = false) (ho : occReadNode carries f g = false)
    (hF : EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
      (TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo)
      (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) T.σ (.comp f g) y off ρ h
      t σ) :
    TDOutOK T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qt Qo f (y.take (nVars f)) off ρ
        ((AR).move h (permLift (inProgram f) ρ) σ) ∧ inProgram g = outP f := by
  change (if isIslandC (.comp f g) then _ else if occReadNode carries f g then _ else
    EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
      (TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo)
      (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) T.σ f
      (y.take (nVars f)) off ρ h t σ ∧
    EvenProg.FlowIL code act inProgram outP ws (AR) HoutL carries isIslandC
      (TDWalkC T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP carries isIslandC Qt Qb Qo)
      (TDWalkC' T readers hreaders un hun act PT DT hunlo hS hcons lo P hrtD X ws outP Qo) T.σ g
      (y.drop (nVars f)) (off + nWord f) ρ 1 1
      (outOL code act inProgram outP ws (AR) HoutL f (y.take (nVars f)) off ρ ((AR).move h (permLift (inProgram f) ρ) σ))) at hF
  rw [hi, ite_eq_right Bool.false_ne_true, ho, ite_eq_right Bool.false_ne_true] at hF
  obtain ⟨hf, hg⟩ := hF
  have hOf := tdOutOK_move (flowIL_tdOutOK W f _ _ _ _ _ _ hf) h (permLift (inProgram f) ρ)
  refine ⟨hOf, ?_⟩
  obtain ⟨⟨Ef, pf, hEf⟩, hLf, hNf⟩ := hOf
  obtain ⟨⟨Eg, pg, hEg⟩, hLg, -⟩ := flowIL_tdOutOK W g _ _ _ _ _ _ hg
  rw [W.inP_eq g hEg, W.outP_eq f hEf, ← hLg hEg, W.lettersL_leafQ f hEf _ off ρ _ hNf (hLf hEf)]

end Walk

end SymPlGH.Record.Direct
