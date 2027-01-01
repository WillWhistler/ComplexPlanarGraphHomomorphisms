module

public import SymPlGH.Hardness.Sorted.ThreadExtra

/-!
# Thread: the faces after a stage

Lemma 29.3, in the convention `φ = σ α` (the corner of
a dart `x` is the dart `σ x`). A stage changes `φ` at the old darts only at
`σ d`, `α x`, `α b₋` and `α d`. The step of `α x` (to `f`) becomes the
detour `α x → B' → a' → f`; `α b₋` continues with `b`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadFace

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap

variable {α : Type} [Fintype α] [DecidableEq α] {S : PermutationSystem α} {d : α} {bm : Option α}

/-- The face permutation `φ = σ α`. -/
abbrev phi (T : PermutationSystem α) : Equiv.Perm α := T.left * T.right

/-- Away from the changed darts, the face permutation of the stage agrees with the old one. -/
theorem phi_stage_inl {z : α} (h1 : S.right z ≠ tOf S d) (h2 : S.right z ≠ xOf S d)
    (h3 : S.right z ≠ d) (h4 : ∀ b0, bm = some b0 → S.right z ≠ b0) :
    phi (stage S d bm) (.inl z) = .inl (phi S z) := by
  simp only [phi, Equiv.Perm.mul_apply, st_right_stage, withNew_right_inl]
  exact stage_left_old h1 h2 h3 h4

/-- The face permutation of the stage at a new dart is the rotation of its partner. -/
theorem phi_stage_nd (i : Fin 6) (s : Bool) :
    phi (stage S d bm) (nd i s) = (stage S d bm).left (nd i (!s)) := by
  simp only [phi, Equiv.Perm.mul_apply, st_right_stage, withNew_right_inr]

/-- **One old step of a face is a path after a stage**, away from `σ d`,
`α d` and `α b₋` (the step of `α x` becomes the detour through `B'`, `a'`). -/
theorem sameCycle_step (hinv : Function.Involutive S.right) {z : α}
    (h1 : z ≠ S.left d) (h2 : z ≠ S.right d) (h3 : ∀ b0, bm = some b0 → z ≠ S.right b0) :
    (phi (stage S d bm)).SameCycle (.inl z) (.inl (phi S z)) := by
  by_cases hx : S.right z = xOf S d ∧ xOf S d ≠ tOf S d
  · -- the detour `α x → B' → a' → f`
    have hz : z = S.right (xOf S d) := by rw [← hx.1, hinv]
    have p1 : phi (stage S d bm) (.inl z) = nd 5 false := by
      simp only [phi, Equiv.Perm.mul_apply, st_right_stage, withNew_right_inl]
      rw [hx.1]; exact stage_left_x hx.2
    have p2 : phi (stage S d bm) (nd 5 false) = nd 4 true := by
      rw [phi_stage_nd]; exact stage_left_b'
    have p3 : phi (stage S d bm) (nd 4 true) = .inl (phi S z) := by
      rw [phi_stage_nd]
      simp only [Bool.not_true]
      rw [stage_left_A']
      simp only [phi, Equiv.Perm.mul_apply, hx.1, left_xOf]
    exact ((sameCycle_of_apply p1).trans (sameCycle_of_apply p2)).trans (sameCycle_of_apply p3)
  · refine sameCycle_of_apply (phi_stage_inl ?_ ?_ ?_ ?_)
    · intro e1; apply h1; rw [← hinv z, e1]; exact hinv _
    · intro e1; exact hx ⟨e1, fun e2 => h1 (by rw [← hinv z, e1, e2]; exact hinv _)⟩
    · intro e1; apply h2; rw [← e1, hinv]
    · intro b0 hb e1; apply h3 b0 hb; rw [← e1, hinv]

/-! ### Arcs of a face -/

section Arc

variable {γ : Type} [Finite γ] [DecidableEq γ]

/-- Every entry of a permutation chain other than its head has a predecessor in the chain. -/
theorem chain_pred {φ : Equiv.Perm γ} : ∀ {l : List γ} (_ : l.IsChain fun a b => φ a = b) {y : γ},
    y ∈ l → l.head? ≠ some y → ∃ y' ∈ l, φ y' = y
  | [], _, _, hy, _ => by simp at hy
  | [a], _, _, hy, hh => by simp at hy; subst hy; simp at hh
  | a :: b :: l, hch, y, hy, hh => by
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hy with rfl | hy
    · simp at hh
    · by_cases hb : y = b
      · subst hb; exact ⟨a, by simp, hch.1⟩
      · obtain ⟨y', hy', e⟩ := chain_pred hch.2 hy (by simpa using Ne.symm hb)
        exact ⟨y', List.mem_cons_of_mem _ hy', e⟩

/-- **The first entry into an arc is at its head**: from a dart of the face
off the arc `Sh` (a `φ`-path starting at `s0 = φ p`), the face reaches `p`
without meeting the arc. -/
theorem reach_before_arc {φ : Equiv.Perm γ} {Sh : List γ} (hch : Sh.IsChain fun a b => φ a = b)
    {s0 p : γ} (hhead : Sh.head? = some s0) (hp : φ p = s0) {z : γ} (hzF : φ.SameCycle z s0)
    (hz : z ∉ Sh) : ∃ n, (φ ^ n) z = p ∧ ∀ i ≤ n, (φ ^ i) z ∉ Sh := by
  classical
  have hs0 : s0 ∈ Sh := by
    cases Sh with
    | nil => simp at hhead
    | cons a l => simp at hhead; subst hhead; simp
  have hex : ∃ k, (φ ^ k) z ∈ Sh := by
    obtain ⟨k, hk⟩ := hzF.exists_nat_pow_eq
    exact ⟨k, hk ▸ hs0⟩
  let n0 := Nat.find hex
  have hn0 : (φ ^ n0) z ∈ Sh := Nat.find_spec hex
  have hmin : ∀ i < n0, (φ ^ i) z ∉ Sh := fun i hi => Nat.find_min hex hi
  have hpos : 0 < n0 := by
    rcases Nat.eq_zero_or_pos n0 with h0 | h0
    · rw [h0] at hn0; exact absurd hn0 (by simpa using hz)
    · exact h0
  have hhd : (φ ^ n0) z = s0 := by
    by_contra hne
    obtain ⟨y', hy', e⟩ := chain_pred hch hn0 (by rw [hhead]; simpa using Ne.symm hne)
    apply hmin (n0 - 1) (by omega)
    have : (φ ^ n0) z = φ ((φ ^ (n0 - 1)) z) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']; congr 2; omega
    rw [this] at e
    rw [φ.injective e] at hy'
    exact hy'
  refine ⟨n0 - 1, ?_, fun i hi => hmin i (by omega)⟩
  apply φ.injective
  rw [hp, ← hhd, ← Equiv.Perm.mul_apply, ← pow_succ']; congr 2; omega

/-- All entries of a permutation chain lie on the cycle of its head. -/
theorem chain_sameCycle {φ : Equiv.Perm γ} : ∀ {l : List γ} (_ : l.IsChain fun a b => φ a = b)
    {a y : γ}, l.head? = some a → y ∈ l → φ.SameCycle a y
  | [], _, _, _, hh, _ => by simp at hh
  | [c], _, a, y, hh, hy => by simp at hh hy; subst hh; subst hy; exact Equiv.Perm.SameCycle.refl _ _
  | c :: c' :: l, hch, a, y, hh, hy => by
    simp at hh; subst hh
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact (sameCycle_of_apply hch.1).trans (chain_sameCycle hch.2 (by simp) hy)

end Arc

/-! ### The face `Ω` -/

section Omega

open ThreadWalk

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β]

/-- An entry of an expanded list other than the last is an image of an entry or an inserted dart. -/
theorem mem_dropLast_expandAll {γ δ : Type} {emb : γ → δ} {ins : γ → List δ} :
    ∀ {l : List γ} {x : δ}, x ∈ (expandAll emb ins l).dropLast →
      (∃ u ∈ l.dropLast, x = emb u) ∨ ∃ u, x ∈ ins u
  | [], x, hx => by simp [expandAll] at hx
  | [w], x, hx => by simp [expandAll] at hx
  | w :: w' :: r, x, hx => by
    obtain ⟨r', hr'⟩ := expandAll_cons emb ins w' r
    rw [expandAll_cons_cons, hr', List.dropLast_cons_of_ne_nil (by simp),
      List.dropLast_append_of_ne_nil (by simp), ← hr'] at hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact .inl ⟨w, by simp, rfl⟩
    · exact .inr ⟨w, hx⟩
    · rcases mem_dropLast_expandAll hx with ⟨u, hu, e⟩ | h
      · exact .inl ⟨u, by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu, e⟩
      · exact .inr h

/-- **The invariant of the face `Ω`** after the first stage (Lemma 29.4):
`Ω` is the face of the corner `b₁` of `ρ₀` (preceded by `ϖ₂₁`, the corner of
`r₁`); the corner `s₂` of `r₂` lies on `Ω`; the short arc `Sh` of the
current face runs from the corner `a'` of the thread end to the corner of
the landing dart; no future landing dart but the last has its corner at a
target, and the last has its corner at `cEnd` (`s₂` linked, `ϖ₂₁`
separated); when the walk is on `Ω` no target lies on the short arc but the
corner of the landing dart. -/
structure OmegaInv (T : PermutationSystem D) (row : D → Bool) (d b0 b1 w21 s2 cEnd : D)
    (R Sh : List D) : Prop where
  yc : phi T w21 = b1
  rw21 : row w21 = true
  rb1 : row b1 = true
  rs2 : row s2 = true
  rαw21 : row (T.right w21) = true
  na : b1 ≠ T.left b0 ∧ w21 ≠ T.left b0 ∧ s2 ≠ T.left b0
  onΩ : (phi T).SameCycle b1 s2
  shChain : Sh.IsChain fun a b => phi T a = b
  shHead : Sh.head? = some (T.left b0)
  shLast : Sh.getLast? = some (T.left d)
  shPrev : phi T (T.right b0) = T.left b0
  notCorner : ∀ u ∈ (d :: R).dropLast, T.left u ≠ w21 ∧ T.left u ≠ b1 ∧ T.left u ≠ s2
  lastC : T.left ((d :: R).getLast (List.cons_ne_nil _ _)) = cEnd
  cEndT : cEnd = w21 ∨ cEnd = s2
  away : (phi T).SameCycle (T.left d) b1 → ∀ z ∈ [w21, b1, s2], z ∈ Sh → z = T.left d
  dist : b1 ≠ s2 ∧ w21 ≠ s2 ∧ w21 ≠ b1

variable {T : PermutationSystem D} {row : D → Bool} {o : D → β} {bm : Option D} {d w : D}
  {R : List D} {b0 b1 w21 s2 cEnd : D} {Sh : List D}

/-- **A pass** keeps the invariant of `Ω`; the short arc grows by `t`, `σ (σ d)`. -/
theorem OmegaInv.pass (I : Inv T row o bm d (w :: R))
    (Om : OmegaInv T row d b0 b1 w21 s2 cEnd (w :: R) Sh) (hp : T.left (tOf T d) = tOf T d) :
    OmegaInv T row w b0 b1 w21 s2 cEnd R (Sh ++ [tOf T d, T.left w]) := by
  have hw : w = T.left d := by
    have h1 : w = T.right (fOf T d) := trans_eq I.inv (I.chain (d, w) (by simp))
    have h2 : fOf T d = tOf T d := by
      simp only [fOf]; rw [Equiv.symm_apply_eq]; exact hp.symm
    rw [h1, h2]; exact I.inv _
  have p1 : phi T (T.left d) = tOf T d := by
    simp only [phi, Equiv.Perm.mul_apply]; exact hp
  have p2 : phi T (tOf T d) = T.left w := by
    show T.left (T.right (T.right (T.left d))) = T.left w
    rw [I.inv, hw]
  have hrt : row (tOf T d) = false := I.row_t
  have hnc := Om.notCorner d (by simp)
  refine ⟨Om.yc, Om.rw21, Om.rb1, Om.rs2, Om.rαw21, Om.na, Om.onΩ, ?_, ?_, ?_, Om.shPrev,
    fun u hu => Om.notCorner u (by
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hu),
    ?_, Om.cEndT, ?_, ?_⟩
  · refine Om.shChain.append (List.IsChain.cons_cons p2 (List.IsChain.singleton _)) ?_
    intro x hx y hy
    rw [Om.shLast] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, p1]
  · have := Om.shHead
    cases Sh with
    | nil => simp at this
    | cons a l => simpa using this
  · simp
  · rw [← Om.lastC, List.getLast_cons (List.cons_ne_nil w R)]
  · intro hc z hz hzS
    have hc' : (phi T).SameCycle (T.left d) b1 :=
      ((sameCycle_of_apply p1).trans (sameCycle_of_apply p2)).trans hc
    rw [List.mem_append] at hzS
    rcases hzS with hzS | hzS
    · have e := Om.away hc' z hz hzS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      exfalso
      rcases hz with rfl | rfl | rfl
      · exact hnc.1 e.symm
      · exact hnc.2.1 e.symm
      · exact hnc.2.2 e.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzS
      rcases hzS with rfl | rfl
      · exfalso
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with e | e | e
        · rw [e, Om.rw21] at hrt; exact Bool.noConfusion hrt
        · rw [e, Om.rb1] at hrt; exact Bool.noConfusion hrt
        · rw [e, Om.rs2] at hrt; exact Bool.noConfusion hrt
      · rfl
  · exact Om.dist

/-- An old face path avoiding the changed darts stays on one face of the stage. -/
theorem sameCycle_stage_path {S : PermutationSystem D} {d : D} {bm : Option D}
    (hinv : Function.Involutive S.right) {z : D} {n : ℕ}
    (hoff : ∀ k < n, (phi S ^ k) z ≠ S.left d ∧ (phi S ^ k) z ≠ S.right d ∧
      ∀ b0, bm = some b0 → (phi S ^ k) z ≠ S.right b0) :
    (phi (stage S d bm)).SameCycle (.inl z) (.inl ((phi S ^ n) z)) := by
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    refine (ih fun k hk => hoff k (by omega)).trans ?_
    obtain ⟨h1, h2, h3⟩ := hoff n (by omega)
    have := sameCycle_step (bm := bm) hinv h1 h2 h3
    rwa [← Equiv.Perm.mul_apply, ← pow_succ'] at this

/-- **A stage** keeps the invariant of `Ω`. -/
theorem OmegaInv.stage (I : Inv T row o bm d (w :: R)) (hb : bm = some b0) (hft : fOf T d ≠ tOf T d)
    (Om : OmegaInv T row d b0 b1 w21 s2 cEnd (w :: R) Sh) {R' : List (D ⊕ (Fin 6 × Bool))}
    (hE : expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R') :
    OmegaInv (stage T d bm) (newRow row) (.inl w) (nd 5 true) (.inl b1) (.inl w21) (.inl s2)
      (.inl cEnd) R' [nd 4 true, .inl (fOf T d), (stage T d bm).left (.inl w)] := by
  have h := I.stage_hyp hft
  have hinv := I.inv
  have hnc := Om.notCorner d (by simp)
  obtain ⟨hb0L, hb0r, _⟩ := I.last b0 hb
  have hrt : row (tOf T d) = false := I.row_t
  have hrx : row (xOf T d) = false := I.row_x
  have hrf : row (fOf T d) = false := I.row_f
  -- the last future dart is not `d`
  have hlast : (d :: w :: R).getLast (List.cons_ne_nil _ _) ≠ d := by
    intro e
    have := Om.lastC; rw [e] at this
    rcases Om.cEndT with h1 | h1 <;> rw [h1] at this
    · exact hnc.1 this
    · exact hnc.2.2 this
  -- old darts of the future away from `d` keep their successor
  have keptOf : ∀ u ∈ d :: w :: R, u ≠ d → ThreadWalk.Kept T d bm u := by
    intro u hu hud
    have hr := I.rowL u hu
    refine ⟨fun e => ?_, fun e => ?_, hud, fun b0' hb' e => ?_⟩
    · rw [e, hrt] at hr; exact Bool.noConfusion hr
    · rw [e, hrx] at hr; exact Bool.noConfusion hr
    · rw [hb] at hb'; cases hb'; exact hb0L (e ▸ hu)
  -- `b₁`, `s₂`, `ϖ₂₁` on the faces
  have hσb0Sh : T.left b0 ∈ Sh := by
    have := Om.shHead
    cases Sh with
    | nil => simp at this
    | cons a l => simp at this; subst this; simp
  have hσdSh : T.left d ∈ Sh := List.mem_of_getLast? Om.shLast
  have hσbd : (phi T).SameCycle (T.left b0) (T.left d) := chain_sameCycle Om.shChain Om.shHead hσdSh
  have hαdSh : T.right d ∈ Sh := by
    have hne : Sh.head? ≠ some (T.left d) := by
      rw [Om.shHead]; intro e
      simp only [Option.some.injEq] at e
      exact hb0L (T.left.injective e ▸ by simp)
    obtain ⟨y, hy, e⟩ := chain_pred Om.shChain hσdSh hne
    have e2 : phi T (T.right d) = T.left d := by
      simp only [phi, Equiv.Perm.mul_apply]; rw [hinv]
    rw [(phi T).injective (e.trans e2.symm)] at hy
    exact hy
  have onF : ∀ z, (phi T).SameCycle (T.left d) z → z ∉ Sh →
      (phi (ThreadMap.stage T d bm)).SameCycle (.inl z) (.inl (T.right b0)) := by
    intro z hzF hz
    obtain ⟨n, hn, hoff⟩ := reach_before_arc Om.shChain Om.shHead Om.shPrev
      ((hσbd.trans hzF).symm) hz
    rw [← hn]
    refine sameCycle_stage_path hinv fun k hk => ⟨fun e => hoff k hk.le (e ▸ hσdSh),
      fun e => hoff k hk.le (e ▸ hαdSh), fun b0' hb' e => ?_⟩
    rw [hb] at hb'; cases hb'
    apply hoff (k + 1) (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, e, Om.shPrev]
    exact hσb0Sh
  refine ⟨?_, by simpa [newRow] using Om.rw21, by simpa [newRow] using Om.rb1,
    by simpa [newRow] using Om.rs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ϖ₂₁ → b₁`
    have hα : row (T.right w21) = true := Om.rαw21
    rw [phi_stage_inl, Om.yc]
    · intro e; rw [e, hrt] at hα; exact Bool.noConfusion hα
    · intro e; rw [e, hrx] at hα; exact Bool.noConfusion hα
    · intro e; apply hnc.2.1
      rw [← Om.yc]; simp only [phi, Equiv.Perm.mul_apply]; rw [e]
    · intro b0' hb' e; rw [hb] at hb'; cases hb'; apply Om.na.1
      rw [← Om.yc]; simp only [phi, Equiv.Perm.mul_apply]; rw [e]
  · simp only [newRow, st_right_stage, withNew_right_inl, Sum.elim_inl]; exact Om.rαw21
  · rw [stage_left_b']; simp
  · -- `b₁` and `s₂` stay on one face
    by_cases hc : (phi T).SameCycle (T.left d) b1
    · have hb1 : b1 ∉ Sh := fun e => hnc.2.1 (Om.away hc b1 (by simp) e).symm
      have hs2 : s2 ∉ Sh := fun e => hnc.2.2 (Om.away hc s2 (by simp) e).symm
      exact (onF b1 hc hb1).trans (onF s2 (hc.trans Om.onΩ) hs2).symm
    · obtain ⟨n, hn⟩ := Om.onΩ.exists_nat_pow_eq
      rw [← hn]
      refine sameCycle_stage_path hinv fun k _ => ?_
      have hk : (phi T).SameCycle b1 ((phi T ^ k) b1) := ⟨k, by simp⟩
      refine ⟨fun e => hc (e ▸ hk).symm, fun e => ?_, fun b0' hb' e => ?_⟩
      · apply hc
        have e2 : phi T (T.right d) = T.left d := by
          simp only [phi, Equiv.Perm.mul_apply]; rw [hinv]
        exact ((sameCycle_of_apply e2).symm.trans (e ▸ hk).symm)
      · rw [hb] at hb'; cases hb'
        apply hc
        exact (hσbd.symm.trans ((sameCycle_of_apply Om.shPrev).symm.trans (e ▸ hk).symm))
  · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    refine ⟨?_, ?_⟩
    · rw [phi_stage_nd]; exact stage_left_A'
    · simp only [phi, Equiv.Perm.mul_apply, st_right_stage, withNew_right_inl]
      rw [← I.right_w, hinv]
  · simp [stage_left_b']
  · simp
  · rw [st_right_stage, withNew_right_inr, phi_stage_nd]; rfl
  · -- no future corner at a target
    intro u hu
    rw [← hE] at hu
    rcases mem_dropLast_expandAll hu with ⟨u0, hu0, rfl⟩ | ⟨u0, hu0⟩
    · have hu0' : u0 ∈ d :: w :: R := List.mem_cons_of_mem d (List.mem_of_mem_dropLast hu0)
      have hud : u0 ≠ d := fun e => I.head (e ▸ hu0)
      have hk := keptOf u0 hu0' hud
      rw [stage_left_old hk.t hk.x hk.d hk.b]
      have := Om.notCorner u0 (by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hu0)
      simp only [ne_eq, Sum.inl.injEq]; exact this
    · rcases ThreadWalk.mem_ins hu0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [stage_left_a']; simp
      · rw [stage_left_b]; simp
  · -- the last future dart
    have e := ThreadRun.getLast?_expandAll Sum.inl (ins T d) w R
    rw [hE, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at e
    rw [Option.some_injective _ e]
    have hl : (w :: R).getLast (List.cons_ne_nil _ _) = (d :: w :: R).getLast (List.cons_ne_nil _ _) :=
      (List.getLast_cons (List.cons_ne_nil w R)).symm
    have hmem : (d :: w :: R).getLast (List.cons_ne_nil _ _) ∈ d :: w :: R := List.getLast_mem _
    have hk := keptOf _ hmem hlast
    rw [hl, stage_left_old hk.t hk.x hk.d hk.b, Om.lastC]
  · rcases Om.cEndT with e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr rfl
  · -- the new short arc is `a' → f → σ (α f)`
    intro _ z hz hzS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hzS
    rcases hzS with rfl | rfl | rfl
    · rcases hz with e | e | e <;> exact absurd e (by simp)
    · exfalso
      rcases hz with e | e | e <;> simp only [Sum.inl.injEq] at e
      · rw [e, Om.rw21] at hrf; exact Bool.noConfusion hrf
      · rw [e, Om.rb1] at hrf; exact Bool.noConfusion hrf
      · rw [e, Om.rs2] at hrf; exact Bool.noConfusion hrf
    · rfl
  · obtain ⟨d1, d2, d3⟩ := Om.dist
    exact ⟨by simpa using d1, by simpa using d2, by simpa using d3⟩

/-- **The first stage** starts the invariant of `Ω`: the corner `s₂` of
`r₂` lies on the face of the corner of `d₀` (both outer corners), the new
face `Ω` of `b₁` contains it, and `ϖ₂₁ → b₁`. -/
theorem OmegaInv.first (I : Inv T row o none d (w :: R)) (hft : fOf T d ≠ tOf T d) {s2 : D}
    (hs2F : (phi T).SameCycle (T.left d) s2) (hs2d : s2 ≠ T.left d) (hrs2 : row s2 = true)
    (hnc0 : ∀ u ∈ (d :: w :: R).dropLast, T.left u ≠ s2) {cEnd' : D ⊕ (Fin 6 × Bool)}
    (hEnd : ((d :: w :: R).getLast (List.cons_ne_nil _ _) = d ∧ cEnd' = nd 3 false) ∨
      ((d :: w :: R).getLast (List.cons_ne_nil _ _) ≠ d ∧
        T.left ((d :: w :: R).getLast (List.cons_ne_nil _ _)) = s2 ∧ cEnd' = .inl s2))
    {R' : List (D ⊕ (Fin 6 × Bool))} (hE : expandAll Sum.inl (ins T d) (w :: R) = .inl w :: R') :
    OmegaInv (ThreadMap.stage T d none) (newRow row) (.inl w) (nd 5 true) (nd 1 true) (nd 3 false)
      (.inl s2) cEnd' R' [nd 4 true, .inl (fOf T d), (ThreadMap.stage T d none).left (.inl w)] := by
  have h := I.stage_hyp hft
  have hinv := I.inv
  have hrt : row (tOf T d) = false := I.row_t
  have hrx : row (xOf T d) = false := I.row_x
  have hrf : row (fOf T d) = false := I.row_f
  have keptOf : ∀ u ∈ d :: w :: R, u ≠ d → ThreadWalk.Kept T d none u := by
    intro u hu hud
    have hr := I.rowL u hu
    refine ⟨fun e => ?_, fun e => ?_, hud, fun b0' hb' _ => by cases hb'⟩
    · rw [e, hrt] at hr; exact Bool.noConfusion hr
    · rw [e, hrx] at hr; exact Bool.noConfusion hr
  refine ⟨?_, by simp [newRow], by simp [newRow], by simpa [newRow] using hrs2, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by simp⟩
  · rw [phi_stage_nd]; exact stage_left_w_none
  · rw [st_right_stage, withNew_right_inr]; simp [newRow]
  · rw [stage_left_b']; simp
  · -- `b₁` and `s₂` on one face
    have e2 : phi T (T.right d) = T.left d := by
      simp only [phi, Equiv.Perm.mul_apply]; rw [hinv]
    obtain ⟨n, hn, hoff⟩ := reach_before_arc (Sh := [T.left d]) (by simp) (by simp) e2 hs2F.symm
      (by simpa using hs2d)
    have p1 : (phi (ThreadMap.stage T d none)).SameCycle (.inl s2) (.inl (T.right d)) := by
      rw [← hn]
      refine sameCycle_stage_path hinv fun k hk => ⟨fun e => hoff k hk.le (by simp [e]),
        fun e => hoff (k + 1) (by omega) ?_, fun b0' hb' => by cases hb'⟩
      rw [pow_succ', Equiv.Perm.mul_apply, e, e2]; simp
    have p2 : phi (ThreadMap.stage T d none) (.inl (T.right d)) = nd 3 false := by
      simp only [phi, Equiv.Perm.mul_apply, st_right_stage, withNew_right_inl]
      rw [hinv]; exact stage_left_d h
    have p3 : phi (ThreadMap.stage T d none) (nd 3 false) = nd 1 true := by
      rw [phi_stage_nd]; exact stage_left_w_none
    exact (((sameCycle_of_apply p3).symm.trans (sameCycle_of_apply p2).symm).trans p1.symm)
  · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    refine ⟨?_, ?_⟩
    · rw [phi_stage_nd]; exact stage_left_A'
    · simp only [phi, Equiv.Perm.mul_apply, st_right_stage, withNew_right_inl]
      rw [← I.right_w, hinv]
  · simp [stage_left_b']
  · simp
  · rw [st_right_stage, withNew_right_inr, phi_stage_nd]; rfl
  · intro u hu
    rw [← hE] at hu
    rcases mem_dropLast_expandAll hu with ⟨u0, hu0, rfl⟩ | ⟨u0, hu0⟩
    · have hu0' : u0 ∈ d :: w :: R := List.mem_cons_of_mem d (List.mem_of_mem_dropLast hu0)
      have hud : u0 ≠ d := fun e => I.head (e ▸ hu0)
      have hk := keptOf u0 hu0' hud
      rw [stage_left_old hk.t hk.x hk.d hk.b]
      have := hnc0 u0 (by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]; exact List.mem_cons_of_mem _ hu0)
      refine ⟨by simp, by simp, ?_⟩
      simp only [ne_eq, Sum.inl.injEq]; exact this
    · rcases ThreadWalk.mem_ins hu0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [stage_left_a']; simp
      · rw [stage_left_b]; simp
  · have e := ThreadRun.getLast?_expandAll Sum.inl (ins T d) w R
    rw [hE, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at e
    rw [Option.some_injective _ e]
    have hl : (w :: R).getLast (List.cons_ne_nil _ _) = (d :: w :: R).getLast (List.cons_ne_nil _ _) :=
      (List.getLast_cons (List.cons_ne_nil w R)).symm
    rw [hl]
    rcases hEnd with ⟨hl1, rfl⟩ | ⟨hl1, hl2, rfl⟩
    · rw [hl1]; exact stage_left_d h
    · have hk := keptOf _ (List.getLast_mem _) hl1
      rw [stage_left_old hk.t hk.x hk.d hk.b, hl2]
  · rcases hEnd with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · intro _ z hz hzS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hzS
    rcases hzS with rfl | rfl | rfl
    · rcases hz with e | e | e <;> exact absurd e (by simp)
    · exfalso
      rcases hz with e | e | e
      · exact absurd e (by simp)
      · exact absurd e (by simp)
      · simp only [Sum.inl.injEq] at e
        rw [e, hrs2] at hrf; exact Bool.noConfusion hrf
    · rfl

end Omega

/-! ### The four corners at the end -/

section End

open ThreadWalk

variable {D : Type} [Fintype D] [DecidableEq D] {β : Type} [DecidableEq β]

/-- Four darts in this cyclic order on one face of `φ`, the face not closing
before the last. -/
def Cyc4 {γ : Type} (φ : Equiv.Perm γ) (c : Fin 4 → γ) : Prop :=
  ∃ n₁ n₂ n₃ : ℕ, 0 < n₁ ∧ n₁ < n₂ ∧ n₂ < n₃ ∧ (φ ^ n₁) (c 0) = c 1 ∧ (φ ^ n₂) (c 0) = c 2 ∧
    (φ ^ n₃) (c 0) = c 3 ∧ ∀ k, 0 < k → k ≤ n₃ → (φ ^ k) (c 0) ≠ c 0

variable {T : PermutationSystem D} {row : D → Bool} {o : D → β} {b0 d b1 w21 s2 cEnd : D}
  {Sh : List D}

/-- The final tie pairs old darts as before. -/
theorem finalTie_right_inl (z : D) : (finalTie T b0 d).right (.inl z) = .inl (T.right z) := rfl

/-- Away from the tie ends, the face permutation of the final tie agrees with the old one. -/
theorem finalTie_phi_inl {z : D} (h1 : T.right z ≠ b0) (h2 : T.right z ≠ d) :
    phi (finalTie T b0 d) (.inl z) = .inl (phi T z) := by
  simp only [phi, Equiv.Perm.mul_apply]
  rw [finalTie_right_inl]
  unfold finalTie
  rw [join_left_apply_ne _ (by simpa using h2) (by simp), join_left_apply_ne _ (by simpa using h1)
    (by simp)]
  rfl

/-- The face permutation of the final tie sends the partner of `b₀` to its first new dart. -/
theorem finalTie_phi_b0 (hinv : Function.Involutive T.right) (hbd : b0 ≠ d) :
    phi (finalTie T b0 d) (.inl (T.right b0)) = .inr (0, true) := by
  simp only [phi, Equiv.Perm.mul_apply]
  rw [finalTie_right_inl, hinv]
  unfold finalTie
  rw [join_left_apply_ne _ (by simpa using hbd) (by simp), join_left_apply_p]
  rfl

/-- The face permutation of the final tie sends its first new dart to the old successor of `d`. -/
theorem finalTie_phi_w (hbd : b0 ≠ d) :
    phi (finalTie T b0 d) (.inr (0, true)) = .inl (T.left d) := by
  simp only [phi, Equiv.Perm.mul_apply]
  have r : (finalTie T b0 d).right (.inr (0, true)) = .inr (0, false) := by
    change Sum.inr ((isoEdges (Fin 1)).right (0, true)) = _
    rw [isoEdges_right_apply]; rfl
  rw [r]
  unfold finalTie
  rw [join_left_apply_q, join_left_apply_ne _ (by simpa using hbd.symm) (by simp)]
  rfl

/-- For a point of period `k`, powers of a permutation depend on the exponent modulo `k`. -/
theorem pow_mod_of_periodic {γ : Type} {φ : Equiv.Perm γ} {y : γ} {k : ℕ} (hk : (φ ^ k) y = y)
    (m : ℕ) : (φ ^ m) y = (φ ^ (m % k)) y := by
  conv_lhs => rw [← Nat.mod_add_div m k]
  rw [pow_add, Equiv.Perm.mul_apply]
  congr 1
  induction m / k with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hk, ih]

/-- The common part of the end: the corner `b₁` lies on the long arc of the
last face and the final tie closes it through `ϖ_h`. -/
theorem end_path (I : Inv T row o (some b0) d []) (Om : OmegaInv T row d b0 b1 w21 s2 cEnd [] Sh)
    (hb1F : (phi T).SameCycle (T.left d) b1) (hb1S : b1 ∉ Sh) (hwd : T.right w21 ≠ d) :
    ∃ n, (phi T ^ n) b1 = T.right b0 ∧ (∀ i ≤ n, (phi T ^ i) b1 ∉ Sh) ∧
      (∀ k ≤ n + 1, (phi (finalTie T b0 d) ^ k) (.inl w21) =
        if k = 0 then .inl w21 else .inl ((phi T ^ (k - 1)) b1)) ∧
      (phi (finalTie T b0 d) ^ (n + 2)) (.inl w21) = .inr (0, true) ∧
      (phi (finalTie T b0 d) ^ (n + 3)) (.inl w21) = .inl (T.left d) ∧
      ∀ k, 0 < k → k ≤ n + 1 → (phi (finalTie T b0 d) ^ k) (.inl w21) ≠ .inl w21 := by
  have hinv := I.inv
  obtain ⟨hb0L, _, _⟩ := I.last b0 rfl
  have hbd : b0 ≠ d := fun e => hb0L (e ▸ by simp)
  have hσdSh : T.left d ∈ Sh := List.mem_of_getLast? Om.shLast
  have hσbd : (phi T).SameCycle (T.left b0) (T.left d) := chain_sameCycle Om.shChain Om.shHead hσdSh
  have hσb0Sh : T.left b0 ∈ Sh := by
    have := Om.shHead
    cases Sh with
    | nil => simp at this
    | cons a l => simp at this; subst this; simp
  have hαdSh : T.right d ∈ Sh := by
    have hne : Sh.head? ≠ some (T.left d) := by
      rw [Om.shHead]; intro e
      simp only [Option.some.injEq] at e
      exact hbd (T.left.injective e)
    obtain ⟨y, hy, e⟩ := chain_pred Om.shChain hσdSh hne
    have e2 : phi T (T.right d) = T.left d := by
      simp only [phi, Equiv.Perm.mul_apply]; rw [hinv]
    rw [(phi T).injective (e.trans e2.symm)] at hy
    exact hy
  obtain ⟨n, hn, hoff⟩ := reach_before_arc Om.shChain Om.shHead Om.shPrev (hσbd.trans hb1F).symm hb1S
  -- the first step `ϖ₂₁ → b₁`
  have hw1 : phi (finalTie T b0 d) (.inl w21) = .inl b1 := by
    rw [finalTie_phi_inl, Om.yc]
    · intro e; apply Om.na.1; rw [← Om.yc]; simp only [phi, Equiv.Perm.mul_apply]; rw [e]
    · exact hwd
  have hstep : ∀ k ≤ n, k < n → phi (finalTie T b0 d) (.inl ((phi T ^ k) b1)) =
      .inl ((phi T ^ (k + 1)) b1) := by
    intro k _ hk
    rw [finalTie_phi_inl, ← Equiv.Perm.mul_apply, ← pow_succ']
    · intro e
      apply hoff (k + 1) (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp only [phi, Equiv.Perm.mul_apply]; rw [e]; exact hσb0Sh
    · intro e
      apply hoff k hk.le
      rw [← hinv ((phi T ^ k) b1), e]; exact hαdSh
  have hpath : ∀ k ≤ n + 1, (phi (finalTie T b0 d) ^ k) (.inl w21) =
      if k = 0 then .inl w21 else .inl ((phi T ^ (k - 1)) b1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [hw1]
      · simp only [show k ≠ 0 by omega, ite_false, show k + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        have := hstep (k - 1) (by omega) (by omega)
        rwa [show k - 1 + 1 = k by omega] at this
  have h2 : (phi (finalTie T b0 d) ^ (n + 2)) (.inl w21) = .inr (0, true) := by
    rw [pow_succ', Equiv.Perm.mul_apply, hpath (n + 1) le_rfl]
    simp only [show n + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel, hn]
    exact finalTie_phi_b0 hinv hbd
  refine ⟨n, hn, hoff, hpath, h2, ?_, ?_⟩
  · rw [show n + 3 = (n + 2) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, h2]
    exact finalTie_phi_w hbd
  · intro k hk0 hk
    rw [hpath k hk]
    simp only [show k ≠ 0 by omega, ite_false, ne_eq, Sum.inl.injEq]
    intro e
    have hper : (phi T ^ k) b1 = b1 := by
      rw [show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, e, Om.yc]
    have := pow_mod_of_periodic hper (n + 1)
    rw [pow_succ', Equiv.Perm.mul_apply, hn, Om.shPrev] at this
    exact hoff ((n + 1) % k) (by have := Nat.mod_lt (n + 1) hk0; omega) (this ▸ hσb0Sh)

/-- **The end, linked** (Lemma 29.4): the corners of `r₁` (`ϖ₂₁`), `ρ₀`
(`b₁`), `ρ_h` (`ϖ_h`) and `r₂` (the landing dart `d₂`) in this order on one
face after the final tie. -/
theorem omega_end_linked (I : Inv T row o (some b0) d []) (Om : OmegaInv T row d b0 b1 w21 s2 cEnd [] Sh)
    (hc : cEnd = s2) :
    Cyc4 (phi (finalTie T b0 d)) ![.inl w21, .inl b1, .inr (0, true), .inl (T.left d)] := by
  have hσd : T.left d = s2 := by have := Om.lastC; simpa [hc] using this
  obtain ⟨d1, d2, d3⟩ := Om.dist
  have hb1F : (phi T).SameCycle (T.left d) b1 := hσd ▸ Om.onΩ.symm
  have hb1S : b1 ∉ Sh := fun e => d1 ((Om.away hb1F b1 (by simp) e).trans hσd)
  have hwd : T.right w21 ≠ d := by
    intro e; apply d1; rw [← hσd, ← e]; rw [← Om.yc]; rfl
  obtain ⟨n, _, _, hpath, h2, h3, hret⟩ := end_path I Om hb1F hb1S hwd
  refine ⟨1, n + 2, n + 3, by omega, by omega, by omega, ?_, h2, h3, ?_⟩
  · simpa using hpath 1 (by omega)
  · intro k hk0 hk
    show (phi (finalTie T b0 d) ^ k) (.inl w21) ≠ .inl w21
    rcases Nat.lt_or_ge k (n + 2) with h | h
    · exact hret k hk0 (by omega)
    · rcases Nat.eq_or_lt_of_le h with e | e
      · subst e; rw [h2]; simp
      · have : k = n + 3 := by omega
        subst this; rw [h3]; simp only [ne_eq, Sum.inl.injEq]
        rw [hσd]; exact Ne.symm d2

/-- **The end, separated** (Lemma 29.4): the corners of `r₁` (the landing
dart `d₀`, whose corner is `ϖ₂₁`), `ρ₀` (`b₁`), `r₂` (`s₂`) and `ρ_h`
(`ϖ_h`) in this order on one face after the final tie. -/
theorem omega_end_separated (I : Inv T row o (some b0) d [])
    (Om : OmegaInv T row d b0 b1 w21 s2 cEnd [] Sh) (hc : cEnd = w21) :
    Cyc4 (phi (finalTie T b0 d)) ![.inl (T.left d), .inl b1, .inl s2, .inr (0, true)] := by
  have hσd : T.left d = w21 := by have := Om.lastC; simpa [hc] using this
  obtain ⟨d1, d2, d3⟩ := Om.dist
  have hb1F : (phi T).SameCycle (T.left d) b1 := hσd ▸ sameCycle_of_apply Om.yc
  have hb1S : b1 ∉ Sh := fun e => d3 ((Om.away hb1F b1 (by simp) e).trans hσd).symm
  have hwd : T.right w21 ≠ d := by
    intro e; apply d3; rw [← Om.yc]; simp only [phi, Equiv.Perm.mul_apply]; rw [e, hσd]
  obtain ⟨n, hn, hoff, hpath, h2, _, hret⟩ := end_path I Om hb1F hb1S hwd
  -- `s₂` on the long arc after `b₁`
  have hs2F : (phi T).SameCycle (T.left d) s2 := hb1F.trans Om.onΩ
  have hs2S : s2 ∉ Sh := fun e => d2 ((Om.away hb1F s2 (by simp) e).trans hσd).symm
  have hσdSh : T.left d ∈ Sh := List.mem_of_getLast? Om.shLast
  have hσbd : (phi T).SameCycle (T.left b0) (T.left d) := chain_sameCycle Om.shChain Om.shHead hσdSh
  obtain ⟨m, hm, hoffm⟩ := reach_before_arc Om.shChain Om.shHead Om.shPrev (hσbd.trans hs2F).symm hs2S
  have hmn : m ≤ n := by
    by_contra hlt
    push Not at hlt
    have e : (phi T ^ (m - n)) s2 = b1 := by
      apply (phi T ^ n).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show n + (m - n) = m by omega, hm, hn]
    apply hoffm (m - n - 1) (by omega)
    have : (phi T ^ (m - n - 1)) s2 = w21 := by
      apply (phi T).injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show m - n - 1 + 1 = m - n by omega, e, Om.yc]
    rw [this, ← hσd]; exact hσdSh
  have hs2 : (phi T ^ (n - m)) b1 = s2 := by
    apply (phi T ^ m).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show m + (n - m) = n by omega, hn, hm]
  have hj : 1 ≤ n - m := by
    rcases Nat.eq_zero_or_pos (n - m) with h0 | h0
    · rw [h0] at hs2; exact absurd hs2 d1
    · exact h0
  have hc0 : (![.inl (T.left d), .inl b1, .inl s2, .inr (0, true)] : Fin 4 → D ⊕ (Fin 1 × Bool)) 0 =
      .inl w21 := by simp [hσd]
  refine ⟨1, n - m + 1, n + 2, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hc0]; simpa using hpath 1 (by omega)
  · rw [hc0, hpath (n - m + 1) (by omega)]; simp [hs2]
  · rw [hc0, h2]; rfl
  · rw [hc0]
    intro k hk0 hk
    rcases Nat.lt_or_ge k (n + 2) with h | h
    · exact hret k hk0 (by omega)
    · have : k = n + 2 := by omega
      subst this; rw [h2]; simp

end End

end SymPlGH.Hardness.Sorted.ThreadFace
