module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ExchKeys

/-!
# The line swap from letters read off by keys

See Lemma 17.27. The
strand matrix of a line swap read at its faces is a gate, the reader entries of its input strands and the marks of its
output strands, times the sign of its crossings times its one letter, on the first strand of the second line
(`swapVal_eq_gate`). When the letter keeps the transitions, the readers of the lines vanish off their transitions and
admit only the strands of the lines at their labels, this letter is, where the gate does not vanish, the value of the
letter at its position (`swapVal_eq_posVal`). The program of a line swap consists of letters and crossings
(`swapProgram_keepsWidth`), so a nonzero entry has a nonzero gate and a nonzero value (`swapProgram_kern_ne`). With the letter read
off by keys from the union of the blocks of the tags, the form of the swap holds (`swap_lformP_of_keys`) and its entries
have their tuples in the supports (`swap_out_of_keys`, `swap_kill_of_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-- A list of length four lists its four entries. -/
theorem list_eq_of_length_four {α : Type} {l : List α} (h : l.length = 4) : ∃ a₀ a₁ a₂ a₃, l = [a₀, a₁, a₂, a₃] := by
  rcases l with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, l⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a₀, a₁, a₂, a₃, rfl⟩

/-! ## Conditions and positions -/

section Positions

variable {G : Type} [DecidableEq G] {n sd : ℕ} [NeZero n] [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The condition of a line swap at strand coordinates**: the first strand of the second line sits at `g` at both
ends, the strands of the first line are `a₀`, `a₁` and the second strand of the second line is `b₁` at both ends. -/
def SwapCond (g : G) (a₀ a₁ b₁ : Fin sd) (ys xs : List (Fin sd)) : Prop :=
  ys = [crd (g, crdAt crd ys 0), b₁, a₀, a₁] ∧ xs = [a₀, a₁, crd (g, crdAt crd xs 2), b₁]

/-- **The position of the letter of a line swap**: from the first strand of the second line at the input to the first
strand of the output. -/
def swapPos : Fin 1 → List (Fin sd) → List (Fin sd) → Fin n × Fin n :=
  ![fun ys xs => (crdAt crd ys 0, crdAt crd xs 2)]

omit [DecidableEq G] in
/-- The condition and the position of a line swap determine the strand lists. -/
theorem swapPos_det (g : G) (a₀ a₁ b₁ : Fin sd) (ys xs ys' xs' : List (Fin sd)) (h : SwapCond crd g a₀ a₁ b₁ ys xs)
    (h' : SwapCond crd g a₀ a₁ b₁ ys' xs') (hp : ∀ j, swapPos crd j ys xs = swapPos crd j ys' xs') :
    ys = ys' ∧ xs = xs' := by
  obtain ⟨hy, hx⟩ := h
  obtain ⟨hy', hx'⟩ := h'
  have h0 := hp 0
  simp only [swapPos, Matrix.cons_val_zero, Prod.mk.injEq] at h0
  constructor
  · rw [hy, hy', h0.1]
  · rw [hx, hx', h0.2]

variable {K : Type} [Field K]

/-- **The letter of a line swap at a strand at `g`** is the value of the letter at its position, the other strands
being `a₀`, `a₁`, `b₁` at both ends. -/
theorem swap_prod_eq_posVal (g : G) (a₀ a₁ b₁ : Fin sd) (Mg : G → Fin 1 → Matrix (Fin n) (Fin n) K) (y₀ : Fin sd)
    (μ : Fin n) :
    gradedL crd (blockL id fun h => Mg h 0) y₀ (crd (g, μ)) =
      posVal (SwapCond crd g a₀ a₁ b₁) (swapPos crd) (Mg g) [y₀, b₁, a₀, a₁] [a₀, a₁, crd (g, μ), b₁] := by
  by_cases hc : ∃ ν, y₀ = crd (g, ν)
  · obtain ⟨ν, rfl⟩ := hc
    have hcond : SwapCond crd g a₀ a₁ b₁ [crd (g, ν), b₁, a₀, a₁] [a₀, a₁, crd (g, μ), b₁] := by
      simp [SwapCond, crdAt, crdIdx_crd]
    unfold posVal
    rw [ite_eq_left hcond, Fin.prod_univ_one]
    simp [swapPos, crdAt, crdIdx_crd, gradedL_blockL_id_crd]
  · have hc' : ¬ SwapCond crd g a₀ a₁ b₁ [y₀, b₁, a₀, a₁] [a₀, a₁, crd (g, μ), b₁] := by
      intro h
      apply hc
      obtain ⟨hy, -⟩ := h
      simp only [List.cons.injEq] at hy
      exact ⟨_, hy.1⟩
    unfold posVal
    rw [ite_eq_right hc']
    by_contra hne
    exact hc (exists_of_gradedL_blockL_ne crd hne)

/-- **A gated value of a line swap is the gated value of its letter at its position**, when a nonzero gate puts the
strands of the first line at `a₀`, `a₁` and the second strand of the second line at `b₁` at both ends, and the first
input strand of the second line at `g`. -/
theorem swap_val_posVal (g : G) (a₀ a₁ b₁ : Fin sd) (Mg : G → Fin 1 → Matrix (Fin n) (Fin n) K) (Gt S : K)
    (y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃ : Fin sd)
    (hG : Gt ≠ 0 → x₀ = a₀ ∧ x₁ = a₁ ∧ x₃ = b₁ ∧ y₁ = b₁ ∧ y₂ = a₀ ∧ y₃ = a₁ ∧ ∃ μ, x₂ = crd (g, μ)) :
    Gt * (S * gradedL crd (blockL id fun h => Mg h 0) y₀ x₂) =
      Gt * (S * posVal (SwapCond crd g a₀ a₁ b₁) (swapPos crd) (Mg g) [y₀, y₁, y₂, y₃] [x₀, x₁, x₂, x₃]) := by
  by_cases hg : Gt = 0
  · rw [hg, zero_mul, zero_mul]
  obtain ⟨e0, e1, e3, f1, f2, f3, μ, e2⟩ := hG hg
  rw [e0, e1, e3, f1, f2, f3, e2, swap_prod_eq_posVal]

end Positions

/-! ## Signs -/

section Signs

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)

/-- **The sign of the crossings of a line swap** at its input strand list: the two strands of each line cross. -/
def swapSg (xs : List (Fin sd)) : K :=
  bitSign (par (xs.getD 1 0) * par (xs.getD 2 0)) * bitSign (par (xs.getD 0 0) * par (xs.getD 2 0)) *
    bitSign (par (xs.getD 1 0) * par (xs.getD 3 0)) * bitSign (par (xs.getD 0 0) * par (xs.getD 3 0))

/-- The sign of the crossings of a line swap squares to one. -/
theorem swapSg_mul_self (xs : List (Fin sd)) : swapSg (K := K) par xs * swapSg par xs = 1 := by
  have hmul : ∀ a b : K, a * a = 1 → b * b = 1 → a * b * (a * b) = 1 := fun a b ha hb => by
    rw [show a * b * (a * b) = a * a * (b * b) by ring, ha, hb, one_mul]
  unfold swapSg
  refine hmul _ _ (hmul _ _ (hmul _ _ ?_ ?_) ?_) ?_ <;> exact bitSign_mul_self_eq_one _

end Signs

/-! ## The program of a line swap -/

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The gate of a line swap at strand lists**: the reader entries of its input strands and the marks of its output
strands. -/
def swapGate (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd)) : Lp.K :=
  rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨0, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 l (xs.getD 0 0) *
    rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨1, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 l (xs.getD 1 0) *
    rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨0, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ l) (xs.getD 2 0) *
    rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨1, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ l) (xs.getD 3 0) *
    (rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨2, by norm_num⟩)
        (refConfig (List.ofFn t, List.ofFn t) refs).1 l (ys.getD 0 0) *
      (if (ys.getD 1 0) = (xs.getD 3 0) then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨3, by norm_num⟩)
        (refConfig (List.ofFn t, List.ofFn t) refs).1 l (ys.getD 1 0) else 0) *
      (if (ys.getD 2 0) = (xs.getD 0 0) then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨2, by norm_num⟩)
        (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ' l) (ys.getD 2 0) else 0) *
      (if (ys.getD 3 0) = (xs.getD 1 0) then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨3, by norm_num⟩)
        (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ' l) (ys.getD 3 0) else 0))

omit [CommGroup G] [Fintype G] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- **The value of a line swap is its gate times the sign of its crossings times its letter.** -/
theorem swapVal_eq_gate (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd)) :
    swapVal ρ lineR crd frRL plainML par ℓ ℓ' t refs l ys xs =
      swapGate ρ lineR crd frRL ℓ ℓ' t refs l ys xs *
        (swapSg par xs * plainML (.swap ℓ ℓ') l (ys.getD 0 0) (xs.getD 2 0)) := by
  unfold swapVal swapGate swapSg
  ring

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- **A nonzero gate of a line swap** puts the strands of the first line at its strands `cs ℓ l` at both ends, the
second strand of the second line at its strand after the first line at both ends and the first input strand of the
second line at the unit transition, when the readers of the lines vanish off the unit transition and admit only
the strands of the lines at the labels. -/
theorem swapGate_ne (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (hLT : ∀ (j : Fin 4) v h l', h ≠ 1 → frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0)
    (cs : LineLetter N → J₀ → Fin sd × Fin sd)
    (hL : ∀ m v l' z, (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').1) ∧ (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').2))
    (y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃ : Fin sd)
    (h : swapGate ρ lineR crd frRL ℓ ℓ' t refs l [y₀, y₁, y₂, y₃] [x₀, x₁, x₂, x₃] ≠ 0) :
    x₀ = (cs ℓ l).1 ∧ x₁ = (cs ℓ l).2 ∧ x₃ = (cs ℓ' (lineR ℓ l)).2 ∧ y₁ = (cs ℓ' (lineR ℓ l)).2 ∧
      y₂ = (cs ℓ l).1 ∧ y₃ = (cs ℓ l).2 ∧ ∃ μ, x₂ = crd (1, μ) := by
  unfold swapGate at h
  simp only [List.getD_cons_zero, List.getD_cons_succ, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨⟨⟨r0, r1⟩, r2⟩, r3⟩, ⟨⟨-, m1⟩, m2⟩, m3⟩ := h
  have e0 := (hL ℓ _ _ _).1 r0
  have e1 := (hL ℓ _ _ _).2 r1
  have e3 := (hL ℓ' _ _ _).2 r3
  have f1 : y₁ = x₃ := by
    by_contra hc
    exact m1 (by rw [ite_eq_right hc])
  have f2 : y₂ = x₀ := by
    by_contra hc
    exact m2 (by rw [ite_eq_right hc])
  have f3 : y₃ = x₁ := by
    by_contra hc
    exact m3 (by rw [ite_eq_right hc])
  obtain ⟨g, μ, e2, hF⟩ := exists_of_readerL_diag_ne crd r2
  have hg : g = 1 := by
    by_contra hc
    exact hF (by rw [hLT _ _ g _ hc, Matrix.zero_apply])
  exact ⟨e0, e1, e3, f1.trans e3, f2.trans e0, f3.trans e1, μ, by rw [e2, hg]⟩

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- **The value of a line swap at four strands is its gate times the sign of its crossings times the value of its
letter at its position**, when its letter keeps the transitions and the readers of the lines vanish off their
transitions and admit only the strands of the lines at the labels. -/
theorem swapVal_eq_posVal (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) [NeZero n]
    (Mg : G → Fin 1 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : plainML (.swap ℓ ℓ') l = gradedL crd (blockL id fun h => Mg h 0))
    (hLT : ∀ (j : Fin 4) v h l', h ≠ 1 → frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0)
    (cs : LineLetter N → J₀ → Fin sd × Fin sd)
    (hL : ∀ m v l' z, (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').1) ∧ (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').2))
    (ys xs : List (Fin sd)) (hy : ys.length = 4) (hx : xs.length = 4) :
    swapVal ρ lineR crd frRL plainML par ℓ ℓ' t refs l ys xs =
      swapGate ρ lineR crd frRL ℓ ℓ' t refs l ys xs *
        (swapSg par xs * posVal (SwapCond crd 1 (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2) (swapPos crd)
          (Mg 1) ys xs) := by
  obtain ⟨y₀, y₁, y₂, y₃, rfl⟩ := list_eq_of_length_four hy
  obtain ⟨x₀, x₁, x₂, x₃, rfl⟩ := list_eq_of_length_four hx
  rw [swapVal_eq_gate, hPl]
  exact swap_val_posVal crd _ _ _ _ Mg _ _ y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃
    (swapGate_ne ρ lineR crd frRL ℓ ℓ' t refs l hLT cs hL y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃)

omit [Fintype G] in
/-- **The program of a line swap consists of letters and crossings.** -/
theorem swapProgram_keepsWidth (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    ∀ μ ∈ roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.swap ℓ ℓ') t refs l, KeepsWidth μ := by
  simp only [roleProgAtP, roleProgT, progMovesT_append, progMovesT_at, progMoves_strandReaders, progMoves_swap,
    progMoves_lineMarks, faceLabel_nil, faceLabel_line, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, swapMoves, swapCrosses, TMove.toMove, Nat.zero_mod, Nat.reduceMod,
    Nat.reduceAdd, zero_add]
  simp [KeepsWidth]

omit [Fintype G] in
/-- **The kernel of the program of a line swap at four strands is its value**, with the reader letters of the lines
diagonal. -/
theorem swapProgram_kern_four (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag) (y₀ y₁ y₂ y₃ x₀ x₁ x₂ x₃ : Fin sd) :
    kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.swap ℓ ℓ') t refs l)
        [y₀, y₁, y₂, y₃] [x₀, x₁, x₂, x₃] =
      swapVal ρ lineR crd frRL plainML par ℓ ℓ' t refs l [y₀, y₁, y₂, y₃] [x₀, x₁, x₂, x₃] := by
  simp only [roleProgAtP, roleProgT, progMovesT_append, progMovesT_at, progMoves_strandReaders, progMoves_swap,
    progMoves_lineMarks, faceLabel_nil, faceLabel_line, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, swapMoves, swapCrosses, TMove.toMove, Nat.zero_mod, Nat.reduceMod,
    Nat.reduceAdd, zero_add]
  rw [readerL_eq_diagonal crd (fun h => frRAt frRL l (.reader (ρ.letter (.ofLine ℓ)) ⟨0, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL l (.reader (ρ.letter (.ofLine ℓ)) ⟨1, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL (lineR ℓ l) (.reader (ρ.letter (.ofLine ℓ')) ⟨0, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL (lineR ℓ l) (.reader (ρ.letter (.ofLine ℓ')) ⟨1, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL l (.reader (ρ.letter (.ofLine ℓ')) ⟨2, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL l (.reader (ρ.letter (.ofLine ℓ')) ⟨3, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL (lineR ℓ' l) (.reader (ρ.letter (.ofLine ℓ)) ⟨2, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    readerL_eq_diagonal crd (fun h => frRAt frRL (lineR ℓ' l) (.reader (ρ.letter (.ofLine ℓ)) ⟨3, by norm_num⟩)
      (refConfig (List.ofFn t, List.ofFn t) refs).1 h) (fun _ => hRd _ _ _ _ (Or.inl ⟨_, _, rfl⟩)),
    kern_swapP_apply]
  rfl

omit [Fintype G] in
/-- **A nonzero entry of the program of a line swap** with one word of four strands has a nonzero gate and a nonzero
value of its letter at its position. -/
theorem swapProgram_kern_ne (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) [NeZero n]
    (Mg : G → Fin 1 → Matrix (Fin n) (Fin n) Lp.K)
    (hPl : plainML (.swap ℓ ℓ') l = gradedL crd (blockL id fun h => Mg h 0))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hLT : ∀ (j : Fin 4) v h l', h ≠ 1 → frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0)
    (cs : LineLetter N → J₀ → Fin sd × Fin sd)
    (hL : ∀ m v l' z, (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').1) ∧ (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').2))
    (ys xs : List (Fin sd)) (hlen : ys.length = 4 ∨ xs.length = 4)
    (hk : κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML (.swap ℓ ℓ') t refs l) ys xs) ≠ 0) :
    swapGate ρ lineR crd frRL ℓ ℓ' t refs l ys xs ≠ 0 ∧
      posVal (SwapCond crd 1 (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2) (swapPos crd) (Mg 1)
        ys xs ≠ 0 := by
  have hk' := (map_ne_zero κ).1 hk
  have hl := length_eq_of_kern_ne par (swapProgram_keepsWidth ρ tagTr lineR trXL crd frL frRL frSh plainML ℓ ℓ' t refs l)
    hk'
  have hy : ys.length = 4 := by omega
  have hx : xs.length = 4 := by omega
  obtain ⟨y₀, y₁, y₂, y₃, rfl⟩ := list_eq_of_length_four hy
  obtain ⟨x₀, x₁, x₂, x₃, rfl⟩ := list_eq_of_length_four hx
  rw [swapProgram_kern_four ρ tagTr lineR trXL crd frL frRL frSh plainML par ℓ ℓ' t refs l hRd,
    swapVal_eq_posVal ρ lineR crd frRL plainML par ℓ ℓ' t refs l Mg hPl hLT cs hL _ _ rfl rfl] at hk'
  exact ⟨left_ne_zero_of_mul hk', right_ne_zero_of_mul (right_ne_zero_of_mul hk')⟩

/-- **The form of a line swap from its letter read off the union of its blocks by keys** (Lemma 17.27): its letter
keeps the transitions with matrices `Mg` of the label and the grade (`hPl`), read off by keys from the union `U` of the
blocks multiplied entrywise by the sign of the crossings (`hlet`); the readers it reads are diagonal (`hRd`,
`PlainRd`), those of the second line vanish off its transition (`hLT`) and those of the lines admit only the strands
`cs` of the lines at the labels (`hL`); the fibre block at the tags is the gate times the union where the law holds
(`hblk`). -/
theorem swap_lformP_of_keys [NeZero n] (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ ℓ' : LineLetter N) {kt : ℕ}
    (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (Mg : J₀ → G → Fin 1 → Matrix (Fin n) (Fin n) Lp.K) (cs : LineLetter N → J₀ → Fin sd × Fin sd)
    (hPl : ∀ l, plainML (.swap ℓ ℓ') l = gradedL crd (blockL id fun h => Mg l h 0))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hLT : ∀ (j : Fin 4) v h l', h ≠ 1 → frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0)
    (hL : ∀ m v l' z, (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').1) ∧ (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').2))
    (U : J₀ → G →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))) ℂ)
    (hlet : ∀ l g, Mg l g = keyLetters κ (swapPos crd) 0
      (fun o i => κ (swapSg par (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      SwapCond crd g (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hincl : ∀ l g o i, ∃ c', κ c' = U l g o i)
    (hblk : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) p = some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) t p o i =
          κ (swapGate ρ lineR crd frRL ℓ ℓ' t refs (p 0)
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) *
            U (p 0) 1 o i)
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) p = some q →
      ∀ o i, U (p 0) 1 o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))), EndsAgree p q →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) t p o i = 0) :
    LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e)
      (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) (kt := kt) Fr legs idx Ψ := by
  refine lformP_of_union_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
    (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) Fr tup hB htotL legs idx Ψ 0
    (fun l g => SwapCond crd g (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2) (swapPos crd) Mg (fun _ => 1)
    (fun t l ys xs => swapGate ρ lineR crd frRL ℓ ℓ' t refs l ys xs)
    (fun _ xs => swapSg par xs) (fun _ xs => swapSg_mul_self par xs) ?_ U hlet
    (fun l g => swapPos_det crd g _ _ _) hpat (fun _ _ _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj)
    (fun _ _ _ _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj)
    (fun _ _ _ _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj)
    hincl hblk hfit hlaw
  intro t l o i
  rw [swapProgram_atomMatAtP_tup ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj ℓ ℓ' t refs l hRd Fr tup o
    i]
  obtain ⟨h, h', j₀, j₁, j₂, j₃, hy⟩ := toListS_tupCoords_two_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (swap_output ρ ℓ ℓ') (sOf_ofLine ρ ℓ') (sOf_ofLine ρ ℓ) o
  obtain ⟨k, k', i₀, i₁, i₂, i₃, hx⟩ := toListS_tupCoords_two_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (swap_input ρ ℓ ℓ') (sOf_ofLine ρ ℓ) (sOf_ofLine ρ ℓ') i
  exact swapVal_eq_posVal ρ lineR crd frRL plainML par ℓ ℓ' t refs l (Mg l) (hPl l) hLT cs hL _ _
    (by rw [hy]; rfl) (by rw [hx]; rfl)

omit [Fintype G] in
/-- **The output condition of a line swap from its letter read off the union of its blocks by keys.** -/
theorem swap_out_of_keys [NeZero n] (ℓ ℓ' : LineLetter N) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Mg : J₀ → G → Fin 1 → Matrix (Fin n) (Fin n) Lp.K) (cs : LineLetter N → J₀ → Fin sd × Fin sd)
    (hPl : ∀ l, plainML (.swap ℓ ℓ') l = gradedL crd (blockL id fun h => Mg l h 0))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hLT : ∀ (j : Fin 4) v h l', h ≠ 1 → frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0)
    (hL : ∀ m v l' z, (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').1) ∧ (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').2))
    (U : J₀ → G →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))) ℂ)
    (hlet : ∀ l g, Mg l g = keyLetters κ (swapPos crd) 0
      (fun o i => κ (swapSg par (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      SwapCond crd g (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) p = some q →
      ∀ o i, U (p 0) 1 o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutTwoP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.swap ℓ ℓ') (kt := kt) refs Fr
      (ρ.letter (CompiledLetter.ofLine ℓ')) (ρ.letter (CompiledLetter.ofLine ℓ)) (fun _ => 1)
      (fun _ => 1) :=
  loutP_two_of_union_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.swap ℓ ℓ') refs Fr tup hsp
    _ _ (fun _ => 1) (fun _ => 1) (swap_output ρ ℓ ℓ') (by rw [sOf_ofLine]; norm_num)
    (by rw [sOf_ofLine]; norm_num) 0 (fun l g => SwapCond crd g (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2)
    (swapPos crd) Mg (fun _ => 1)
    (fun t l ys xs => swapGate ρ lineR crd frRL ℓ ℓ' t refs l ys xs)
    (fun _ xs => swapSg par xs) U hlet (fun l g => swapPos_det crd g _ _ _) hpat
    (fun _ _ _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj)
    (fun _ _ _ _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj)
    (fun t l _ _ xs hk => swapProgram_kern_ne ρ tagTr lineR trXL crd frL frRL frSh plainML par ℓ ℓ' t refs l (Mg l)
      (hPl l) hRd hLT cs hL _ xs (Or.inl (by simp only [List.length_append, length_digits, sOf_ofLine])) hk) hfit

omit [Fintype G] in
/-- **The input condition of a line swap from its letter read off the union of its blocks by keys.** -/
theorem swap_kill_of_keys [NeZero n] (ℓ ℓ' : LineLetter N) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (Mg : J₀ → G → Fin 1 → Matrix (Fin n) (Fin n) Lp.K) (cs : LineLetter N → J₀ → Fin sd × Fin sd)
    (hPl : ∀ l, plainML (.swap ℓ ℓ') l = gradedL crd (blockL id fun h => Mg l h 0))
    (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (hLT : ∀ (j : Fin 4) v h l', h ≠ 1 → frRL (.reader (ρ.letter (.ofLine ℓ')) j) v h l' = 0)
    (hL : ∀ m v l' z, (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨0, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').1) ∧ (rdDiag crd frRL (.reader (ρ.letter (.ofLine m)) ⟨1, by norm_num⟩) v l' z ≠ 0 →
      z = (cs m l').2))
    (U : J₀ → G →
      Matrix (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
        (WordIdx (pdim Φ (someL σ'))
          ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))) ℂ)
    (hlet : ∀ l g, Mg l g = keyLetters κ (swapPos crd) 0
      (fun o i => κ (swapSg par (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      SwapCond crd g (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs) p = some q →
      ∀ o i, U (p 0) 1 o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillTwoP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) (.swap ℓ ℓ') (kt := kt) refs Fr
      (ρ.letter (CompiledLetter.ofLine ℓ)) (ρ.letter (CompiledLetter.ofLine ℓ')) (fun _ => 1)
      (fun _ => 1) :=
  lkillP_two_of_union_keys ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (.swap ℓ ℓ') refs Fr tup hsp
    _ _ (fun _ => 1) (fun _ => 1) (swap_input ρ ℓ ℓ') (by rw [sOf_ofLine]; norm_num)
    (by rw [sOf_ofLine]; norm_num) 0 (fun l g => SwapCond crd g (cs ℓ l).1 (cs ℓ l).2 (cs ℓ' (lineR ℓ l)).2)
    (swapPos crd) Mg (fun _ => 1)
    (fun t l ys xs => swapGate ρ lineR crd frRL ℓ ℓ' t refs l ys xs)
    (fun _ xs => swapSg par xs) U hlet (fun l g => swapPos_det crd g _ _ _) hpat
    (fun _ _ _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj)
    (fun _ _ _ _ _ _ _ _ _ j hj => absurd (Subsingleton.elim j 0) hj)
    (fun t l _ _ ys hk => swapProgram_kern_ne ρ tagTr lineR trXL crd frL frRL frSh plainML par ℓ ℓ' t refs l (Mg l)
      (hPl l) hRd hLT cs hL ys _ (Or.inr (by simp only [List.length_append, length_digits, sOf_ofLine])) hk) hfit

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
