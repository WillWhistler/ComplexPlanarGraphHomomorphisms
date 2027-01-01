module

public import SymPlGH.Hardness.Sorted.ThreadClose

/-!
# Thread: the threaded map is connected

Theorem 29.2. A stage keeps the map connected
(`stage_connected`): every old rotation step is a path of the new map
(`t → A`, `a ← b`, `B → σ t`; `x → B' → j' → B`; `d → ϖ₂ → σ d`;
`b₋ → b → a → ϖ → σ b₋`; `A → j → A' → f`), the pairing is unchanged on the
old darts, and every new dart is joined to an old one. The final tie and the
apex keep connectivity (`finalTie_connected`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadConn

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadClose

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A connected map: one component. -/
def Conn (S : PermutationSystem α) : Prop := ∀ a b, S.Connected a b

/-- A dart is connected to its rotation. -/
theorem conn_left (S : PermutationSystem α) (z : α) : S.Connected z (S.left z) :=
  .rel _ _ (Or.inl rfl)

/-- A dart is connected to its partner. -/
theorem conn_right (S : PermutationSystem α) (z : α) : S.Connected z (S.right z) :=
  .rel _ _ (Or.inr rfl)

/-- A dart is connected to any dart its rotation sends it to. -/
theorem conn_of_left {S : PermutationSystem α} {z w : α} (h : S.left z = w) : S.Connected z w :=
  h ▸ conn_left S z

/-- A dart and its edge partner are connected. -/
theorem conn_of_right {S : PermutationSystem α} {z w : α} (h : S.right z = w) : S.Connected z w :=
  h ▸ conn_right S z

/-- **Transfer of connectivity**: if every old step is a path of the new
map along an embedding and every new point is joined to an image, a
connected map gives a connected map. -/
theorem conn_transfer {β : Type} {S : PermutationSystem α} {S' : PermutationSystem β} (g : α → β)
    (hstep : ∀ z, S'.Connected (g z) (g (S.left z)) ∧ S'.Connected (g z) (g (S.right z)))
    (hnew : ∀ u, ∃ z, S'.Connected u (g z)) (hc : Conn S) : ∀ u v, S'.Connected u v := by
  have key : ∀ a b, S.Connected a b → S'.Connected (g a) (g b) := by
    intro a b h
    induction h with
    | rel x y hxy =>
      rcases hxy with hxy | hxy
      · rw [← show S.left x = y from hxy]; exact (hstep x).1
      · rw [← show S.right x = y from hxy]; exact (hstep x).2
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  intro u v
  obtain ⟨a, ha⟩ := hnew u
  obtain ⟨b, hb⟩ := hnew v
  exact ha.trans _ _ _ ((key a b (hc a b)).trans _ _ _ hb.symm)

/-- **A stage keeps the map connected.** -/
theorem stage_connected {S : PermutationSystem α} {d : α} {bm : Option α} (h : StageHyp S d bm)
    (hc : Conn S) : Conn (stage S d bm) := by
  set S' := stage S d bm with hS'
  have R : ∀ z, S'.right z = (withNew S).right z := fun z => by rw [hS', st_right_stage]
  have rN : ∀ (i : Fin 6) (s : Bool), S'.Connected (nd i s) (nd i (!s)) := fun i s =>
    conn_of_right (by rw [R, withNew_right_inr])
  let C := S'.Connected
  have tr : ∀ {x y z}, C x y → C y z → C x z := fun h1 h2 => h1.trans _ _ _ h2
  have sy : ∀ {x y}, C x y → C y x := fun h1 => h1.symm
  -- the arcs of the new edges
  have tA : C (.inl (tOf S d)) (nd 2 false) := conn_of_left (stage_left_t h)
  have Aa : C (nd 2 false) (nd 2 true) := rN 2 false
  have ba : C (nd 1 true) (nd 2 true) := conn_of_left stage_left_b
  have bB : C (nd 1 true) (nd 1 false) := rN 1 true
  have Aj : C (nd 2 false) (nd 0 true) := conn_of_left (stage_left_A h)
  have jA' : C (nd 0 true) (nd 4 false) := conn_of_left stage_left_j
  have A'f : C (nd 4 false) (.inl (fOf S d)) := conn_of_left stage_left_A'
  have a'A' : C (nd 4 true) (nd 4 false) := rN 4 true
  have a'b' : C (nd 4 true) (nd 5 true) := conn_of_left stage_left_a'
  have B'j' : C (nd 5 false) (nd 0 false) := conn_of_left (stage_left_B' h)
  have j'B : C (nd 0 false) (nd 1 false) := conn_of_left stage_left_j'
  have aw : C (nd 2 true) (nd 3 true) := conn_of_left stage_left_a
  have dW : C (.inl d) (nd 3 false) := conn_of_left (stage_left_d h)
  have Wσd : C (nd 3 false) (.inl (S.left d)) := conn_of_left (stage_left_W h)
  -- `t` and `f` are joined
  have tf : C (.inl (tOf S d)) (.inl (fOf S d)) := tr tA (tr Aj (tr jA' A'f))
  -- `B` and `t` are joined
  have Bt : C (nd 1 false) (.inl (tOf S d)) := tr (sy bB) (tr ba (tr (sy Aa) (sy tA)))
  -- `B` reaches `σ t`, and `B'` is joined to `B`
  have hBσt : C (nd 1 false) (.inl (S.left (tOf S d))) := by
    by_cases hx : xOf S d = tOf S d
    · -- `σ t = f`
      have e : S.left (tOf S d) = fOf S d := by
        have := left_xOf S d; rw [hx] at this; exact this
      rw [e]; exact tr Bt tf
    · exact conn_of_left (stage_left_B hx)
  have B'B : C (nd 5 false) (nd 1 false) := tr B'j' j'B
  apply conn_transfer Sum.inl (fun z => ⟨?_, ?_⟩) (fun u => ?_) hc
  · -- the rotation steps
    by_cases hzt : z = tOf S d
    · subst hzt; exact tr (sy Bt) hBσt
    by_cases hzx : z = xOf S d
    · subst hzx
      have e : S.left (xOf S d) = fOf S d := left_xOf S d
      rw [e]
      exact tr (conn_of_left (stage_left_x (Ne.symm (Ne.symm hzt))))
        (tr B'B (tr Bt tf))
    by_cases hzd : z = d
    · subst hzd; exact tr dW Wσd
    by_cases hzb : ∃ b0, bm = some b0 ∧ z = b0
    · obtain ⟨b0, hb, rfl⟩ := hzb
      exact tr (conn_of_left (stage_left_b0 h hb)) (tr ba (tr aw
        (conn_of_left (stage_left_w_some h hb))))
    · push Not at hzb
      exact conn_of_left (stage_left_old hzt hzx hzd fun b0 hb => hzb b0 hb)
  · exact conn_of_right (by rw [R]; rfl)
  · -- the new darts
    rcases u with z | ⟨i, s⟩
    · exact ⟨z, .refl _⟩
    · have hb : C (nd 1 true) (.inl (tOf S d)) := tr bB Bt
      have ha : C (nd 2 true) (.inl (tOf S d)) := tr (sy Aa) (sy tA)
      have hA : C (nd 2 false) (.inl (tOf S d)) := sy tA
      have hj : C (nd 0 true) (.inl (tOf S d)) := tr (sy Aj) hA
      have hA' : C (nd 4 false) (.inl (tOf S d)) := tr (sy jA') hj
      fin_cases i <;> cases s
      · exact ⟨_, tr j'B Bt⟩
      · exact ⟨_, hj⟩
      · exact ⟨_, Bt⟩
      · exact ⟨_, hb⟩
      · exact ⟨_, hA⟩
      · exact ⟨_, ha⟩
      · exact ⟨_, sy dW⟩
      · exact ⟨_, tr (sy aw) ha⟩
      · exact ⟨_, hA'⟩
      · exact ⟨_, tr a'A' hA'⟩
      · exact ⟨_, tr B'B Bt⟩
      · exact ⟨_, tr (sy a'b') (tr a'A' hA')⟩

/-- Darts of one vertex are connected. -/
theorem connected_of_sameCycle {S : PermutationSystem α} {a b : α} (h : S.left.SameCycle a b) :
    S.Connected a b := by
  have hn : ∀ n : ℕ, ∀ z, S.Connected z ((S.left ^ n) z) := by
    intro n
    induction n with
    | zero => intro z; exact .refl _
    | succ n ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih z).trans _ _ _ (conn_left S _)
  obtain ⟨n, rfl⟩ := h
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hn m a
  · rw [zpow_neg, zpow_natCast]
    have := hn m ((S.left ^ m)⁻¹ a)
    rw [show (S.left ^ m) ((S.left ^ m)⁻¹ a) = a by simp] at this
    exact this.symm

/-- **The final tie keeps the map connected.** -/
theorem finalTie_connected {T : PermutationSystem α} {b0 d : α} (hbd : b0 ≠ d) (hc : Conn T) :
    Conn (finalTie T b0 d) := by
  set F := finalTie T b0 d
  have hw : F.left (.inr (0, true)) = .inl (T.left b0) := finalTie_left_w
  have hW : F.left (.inr (0, false)) = .inl (T.left d) := finalTie_left_W hbd
  have hb : F.left (.inl b0) = .inr (0, true) := finalTie_left_b0 hbd
  have hd : F.left (.inl d) = .inr (0, false) := finalTie_left_d
  apply conn_transfer Sum.inl (fun z => ⟨?_, conn_of_right rfl⟩) (fun u => ?_) hc
  · by_cases h1 : z = b0
    · subst h1; exact (conn_of_left hb).trans _ _ _ (conn_of_left hw)
    by_cases h2 : z = d
    · subst h2; exact (conn_of_left hd).trans _ _ _ (conn_of_left hW)
    exact conn_of_left (finalTie_left_inl h1 h2)
  · rcases u with z | ⟨j, s⟩
    · exact ⟨z, .refl _⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      cases s
      · exact ⟨d, (conn_of_left hd).symm⟩
      · exact ⟨b0, (conn_of_left hb).symm⟩

end SymPlGH.Hardness.Sorted.ThreadConn
