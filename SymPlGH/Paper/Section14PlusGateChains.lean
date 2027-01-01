module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains

/-!
# Names carried along chains without variables (proof of Lemma 14.36, Rule 2 at a gate)

A letter entering the first arm of a tensor product is moved by the top label of the second arm, read from the
variables of that arm (`srcMoves`). Along a path into an expression on which every such second arm has no variable
(`PathVarFree`), the moves do not depend on the text tuple (`srcMoves_congr_of_pathVarFree`); so the moves of a band
whose composite has such a second arm (`compFree`, `bandMoves_congr`), and the move along a chain of such bands,
crossings and readers (`ChainVarFree`, `chainTransport_congr`), are the same at all text tuples.

The name of a letter at a turn coordinate is the slot of a variable moved along a chain from its reader
(Lemma 14.47, Lemma 14.47). Two names moved from one variable along a chain and along its continuation by a
chain of fixed move are related by a fixed map (`name_congr_of_transport`): at two tuples where the first names agree,
so do the second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section PathFree

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **A path into an expression without variables beside it**: along the way of the input letter `j` to the leaf that
reads it, every tensor product into whose first arm it passes has a second arm without variables. -/
def PathVarFree : CExpr S → ℕ → Prop
  | .comp f _, j => PathVarFree f j
  | .tensor f g, j => if j < inLen ws f then nVars g = 0 ∧ PathVarFree f j else PathVarFree g (j - inLen ws f)
  | _, _ => True

/-- **The composites of an expression whose second arms have paths without variables beside them**, one predicate on
the places of the source of the second arm for each composite, in the order of `compPairs`. -/
def compFree : CExpr S → List (ℕ → Prop)
  | .comp f g => (fun k => PathVarFree ws g k) :: (compFree f ++ compFree g)
  | .tensor f g => compFree f ++ compFree g
  | _ => []

end PathFree

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **Moves along a path without variables beside it do not depend on the text tuple.** -/
theorem srcMoves_congr_of_pathVarFree : ∀ (c : CExpr R₀.signature) (ρ : H) (vb : ℕ) (y y' : List (Fin d)) (j : ℕ),
    PathVarFree ws c j →
      srcMoves T code act inProgram outP X ws ρ c vb y j = srcMoves T code act inProgram outP X ws ρ c vb y' j
  | .comp f _, ρ, vb, y, y', j, h => by
      simp only [srcMoves]
      exact srcMoves_congr_of_pathVarFree f ρ vb y y' j h
  | .tensor f g, ρ, vb, y, y', j, h => by
      simp only [PathVarFree] at h
      simp only [srcMoves]
      split_ifs with hj
      · simp only [hj, ↓reduceIte] at h
        obtain ⟨h0, hf⟩ := h
        rw [h0, List.take_zero, List.take_zero, srcMoves_congr_of_pathVarFree f _ vb y y' j hf]
      · simp only [hj, ↓reduceIte] at h
        exact srcMoves_congr_of_pathVarFree g ρ _ y y' _ h
  | .occ _, _, _, _, _, _, _ => rfl
  | .read _, _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _, _ => rfl
  | .table _ _ _, _, _, _, _, _, _ => rfl

/-- One predicate of `compFree` for each composite carrying moves. -/
theorem length_compFree : ∀ (c : CExpr R₀.signature) (ρ : H) (vb : ℕ) (y : List (Fin d)),
    (compFree ws c).length = (compMoves T code act inProgram outP X ws ρ c vb y).length
  | .comp f g, ρ, vb, y => by
      simp only [compFree, compMoves, List.length_cons, List.length_append]
      rw [length_compFree f ρ vb y, length_compFree g ρ _ y]
  | .tensor f g, ρ, vb, y => by
      simp only [compFree, compMoves, List.length_append]
      rw [length_compFree f _ vb y, length_compFree g ρ _ y]
  | .occ _, _, _, _ => rfl
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => rfl
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .table _ _ _, _, _, _ => rfl

/-- **The moves carried by a composite whose second arm has a path without variables beside it do not depend on the
text tuple.** -/
theorem compMoves_congr : ∀ (c : CExpr R₀.signature) (ρ : H) (vb : ℕ) (y y' : List (Fin d)) (i k : ℕ),
    (compFree ws c).getD i (fun _ => False) k →
      ((compMoves T code act inProgram outP X ws ρ c vb y).getD i fun _ => []) k =
        ((compMoves T code act inProgram outP X ws ρ c vb y').getD i fun _ => []) k
  | .comp f g, ρ, vb, y, y', i, k, h => by
      cases i with
      | zero =>
          simp only [compFree, compMoves, List.getD_cons_zero] at h ⊢
          exact srcMoves_congr_of_pathVarFree T code act inProgram outP X ws g ρ _ y y' k h
      | succ i =>
          simp only [compFree, compMoves, List.getD_cons_succ] at h ⊢
          have hf := length_compFree T code act inProgram outP X ws f ρ vb y
          have hf' := length_compFree T code act inProgram outP X ws f ρ vb y'
          by_cases hi : i < (compFree ws f).length
          · rw [List.getD_append _ _ _ _ hi] at h
            rw [List.getD_append _ _ _ _ (hf ▸ hi), List.getD_append _ _ _ _ (hf' ▸ hi)]
            exact compMoves_congr f ρ vb y y' i k h
          · have hi' : (compFree ws f).length ≤ i := by omega
            rw [List.getD_append_right _ _ _ _ hi'] at h
            rw [List.getD_append_right _ _ _ _ (hf ▸ hi'), List.getD_append_right _ _ _ _ (hf' ▸ hi'), ← hf, ← hf']
            exact compMoves_congr g ρ _ y y' _ k h
  | .tensor f g, ρ, vb, y, y', i, k, h => by
      simp only [compFree, compMoves] at h ⊢
      have hf := length_compFree T code act inProgram outP X ws f (permLift (outP g) ρ) vb y
      have hf' := length_compFree T code act inProgram outP X ws f (permLift (outP g) ρ) vb y'
      by_cases hi : i < (compFree ws f).length
      · rw [List.getD_append _ _ _ _ hi] at h
        rw [List.getD_append _ _ _ _ (hf ▸ hi), List.getD_append _ _ _ _ (hf' ▸ hi)]
        exact compMoves_congr f _ vb y y' i k h
      · have hi' : (compFree ws f).length ≤ i := by omega
        rw [List.getD_append_right _ _ _ _ hi'] at h
        rw [List.getD_append_right _ _ _ _ (hf ▸ hi'), List.getD_append_right _ _ _ _ (hf' ▸ hi'), ← hf, ← hf']
        exact compMoves_congr g ρ _ y y' _ k h
  | .occ _, _, _, _, _, _, _, h => by simp [compFree] at h
  | .read _, _, _, _, _, _, _, h => by simp [compFree] at h
  | .select _, _, _, _, _, _, _, h => by simp [compFree] at h
  | .identity _, _, _, _, _, _, _, h => by simp [compFree] at h
  | .cup _, _, _, _, _, _, _, h => by simp [compFree] at h
  | .cap _, _, _, _, _, _, _, h => by simp [compFree] at h
  | .table _ _ _, _, _, _, _, _, _, h => by simp [compFree] at h

/-- **The moves of a band at a composite whose second arm has a path without variables beside it do not depend on the
text tuple.** -/
theorem bandMoves_congr (ρ : H) (c : CExpr R₀.signature) (y y' : List (Fin d)) {i k : ℕ}
    (h : (compFree ws c).getD i (fun _ => False) k) :
    bandMoves T code act inProgram outP X ws ρ c y i k = bandMoves T code act inProgram outP X ws ρ c y' i k :=
  compMoves_congr T code act inProgram outP X ws c ρ 0 y y' i k h

/-- **A chain of steps without variables beside them**: every band of the chain is at a composite whose second arm has
a path without variables beside it at the place of the band. -/
def ChainVarFree (c : CExpr R₀.signature) (s : List (FlowStep × Bool)) : Prop :=
  ∀ p ∈ s, ∀ i k, p.1 = .band i k → (compFree ws c).getD i (fun _ => False) k

/-- **The move along a chain without variables beside its bands does not depend on the text tuple.** -/
theorem chainTransport_congr (ρ : H) (c : CExpr R₀.signature) (y y' : List (Fin d)) :
    ∀ s : List (FlowStep × Bool), ChainVarFree ws c s →
      chainTransport T code act inProgram outP X ws ρ c y s = chainTransport T code act inProgram outP X ws ρ c y' s
  | [], _ => rfl
  | (st, dir) :: rest, h => by
      have hr : ChainVarFree ws c rest := fun p hp => h p (List.mem_cons_of_mem _ hp)
      have hst : stepMoves T code act inProgram outP X ws ρ c y st =
          stepMoves T code act inProgram outP X ws ρ c y' st := by
        cases st with
        | band i k => exact bandMoves_congr T code act inProgram outP X ws ρ c y y' (h _ List.mem_cons_self i k rfl)
        | cross _ _ => rfl
        | read _ => rfl
      simp only [chainTransport, stepPerm, hst, chainTransport_congr ρ c y y' rest hr]

/-! ## Bounds -/

theorem perm_inv_lt_of_lt {N : ℕ} (f : Equiv.Perm ℕ) (hf : ∀ m < N, f m < N) : ∀ m < N, f⁻¹ m < N := by
  let g : Fin N → Fin N := fun m => ⟨f m, hf m m.isLt⟩
  have hg : Function.Injective g := fun a b h => Fin.ext (f.injective (congrArg Fin.val h))
  have hs := Finite.injective_iff_surjective.mp hg
  intro m hm
  obtain ⟨k, hk⟩ := hs ⟨m, hm⟩
  have : f k = m := congrArg Fin.val hk
  rw [← this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact k.isLt

omit [Group H] in
theorem movesPerm_lt_of_le (hrT : ∀ a, RT.readerCount a ≤ d) :
    ∀ (ms : List (RT.Perms × Option (Fin RT.letters))) (v : ℕ), v < d → movesPerm ms v < d
  | [], v, hv => hv
  | m :: ms, v, hv => by
      simp only [movesPerm, Equiv.Perm.mul_apply]
      refine movesPerm_lt_of_le hrT ms _ ?_
      rcases m with ⟨h, _ | a⟩
      · exact hv
      · show RT.moveAt h a v < d
        unfold RecordDatum.moveAt
        split_ifs with hn
        · exact lt_of_lt_of_le (Fin.isLt _) (hrT a)
        · exact hv

/-- **A move along a chain keeps the numbers below the bound of the readers.** -/
theorem chainTransport_lt_of_le (hrT : ∀ a, RT.readerCount a ≤ d) (ρ : H) (c : CExpr R₀.signature)
    (y : List (Fin d)) :
    ∀ (s : List (FlowStep × Bool)) (v : ℕ), v < d → chainTransport T code act inProgram outP X ws ρ c y s v < d
  | [], v, hv => hv
  | (st, dir) :: rest, v, hv => by
      simp only [chainTransport, Equiv.Perm.mul_apply]
      refine chainTransport_lt_of_le hrT ρ c y rest _ ?_
      unfold stepPerm
      split_ifs
      · exact movesPerm_lt_of_le hrT _ v hv
      · exact perm_inv_lt_of_lt _ (movesPerm_lt_of_le hrT _) v hv

/-! ## Names along chains -/

omit [Group H] in
/-- Two chains of letters, one after the other. -/
theorem letterChainOK_cat (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (c : CExpr R₀.signature) :
    ∀ (s₁ s₂ : List (FlowStep × Bool)) (x y z : ℕ × ℕ), LetterChainOK ws passes c x s₁ y →
      LetterChainOK ws passes c y s₂ z → LetterChainOK ws passes c x (s₁ ++ s₂) z
  | [], s₂, x, y, z, h, h' => by
      have e : x = y := h
      subst e
      exact h'
  | (st, true) :: s₁, s₂, x, y, z, h, h' => by
      obtain ⟨w, hw, hr⟩ := h
      exact ⟨w, hw, letterChainOK_cat passes c s₁ s₂ w y z hr h'⟩
  | (st, false) :: s₁, s₂, x, y, z, h, h' => by
      obtain ⟨w, hw, hr⟩ := h
      exact ⟨w, hw, letterChainOK_cat passes c s₁ s₂ w y z hr h'⟩

theorem chainTransport_cat (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) :
    ∀ (s₁ s₂ : List (FlowStep × Bool)), chainTransport T code act inProgram outP X ws ρ c y (s₁ ++ s₂) =
      chainTransport T code act inProgram outP X ws ρ c y s₂ * chainTransport T code act inProgram outP X ws ρ c y s₁
  | [], s₂ => by simp [chainTransport]
  | (st, dir) :: s₁, s₂ => by
      simp only [List.cons_append, chainTransport, chainTransport_cat ρ c y s₁ s₂, mul_assoc]

/-- **A name moved along a chain of fixed move after another is a function of the first** (Lemma 14.47:
along a run the name changes by the moves of its bands only): let the labels `u₀`, `u` at the text tuple `y`, and
`u₀'`, `u'` at `y'`, be the slot of one variable `v` moved along `s₀` and along `s₀ ++ g`; when the chain `g` has the
same move at `y` and `y'` and the first labels agree, so do the second. -/
theorem name_congr_of_transport (hrT : ∀ a, RT.readerCount a ≤ d) (ρ : H) (c : CExpr R₀.signature)
    {y y' : List (Fin d)} {v : ℕ} {s₀ g : List (FlowStep × Bool)} {u₀ u u₀' u' : Fin d}
    (e₀ : u₀.val = chainTransport T code act inProgram outP X ws ρ c y s₀ (slotVal y v) % d)
    (e : u.val = chainTransport T code act inProgram outP X ws ρ c y (s₀ ++ g) (slotVal y v) % d)
    (e₀' : u₀'.val = chainTransport T code act inProgram outP X ws ρ c y' s₀ (slotVal y' v) % d)
    (e' : u'.val = chainTransport T code act inProgram outP X ws ρ c y' (s₀ ++ g) (slotVal y' v) % d)
    (hfix : chainTransport T code act inProgram outP X ws ρ c y g =
      chainTransport T code act inProgram outP X ws ρ c y' g)
    (h₀ : u₀ = u₀') : u = u' := by
  have hsl : ∀ (z : List (Fin d)), 0 < d → slotVal z v < d := by
    intro z hd
    unfold slotVal
    rcases h : z[v]? with _ | w
    · simpa using hd
    · simp
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have l1 := chainTransport_lt_of_le T code act inProgram outP X ws hrT ρ c y s₀ _ (hsl y hd)
  have l2 := chainTransport_lt_of_le T code act inProgram outP X ws hrT ρ c y' s₀ _ (hsl y' hd)
  rw [Nat.mod_eq_of_lt l1] at e₀
  rw [Nat.mod_eq_of_lt l2] at e₀'
  apply Fin.ext
  rw [e, e', chainTransport_cat, chainTransport_cat, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hfix, ← e₀, ← e₀',
    h₀]

end Moves

end SymPlGH.Paper.Section14Record
