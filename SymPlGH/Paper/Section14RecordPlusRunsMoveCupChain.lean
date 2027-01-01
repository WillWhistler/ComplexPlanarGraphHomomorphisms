module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupStep
public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-!
# The runs of an expression with a chain of placed cups

A chain of cups placed one after the other on an expression `x` (`PlusCatalogue.chainE`, the expansion of the
contents with the nested cups of a moved interval) is `x` composed with the placed cups in turn. Its joins are those
of `x` and, at each placed cup, the letters of the target so far with the letters of the identities at their places
(`runJoins_chainE`); its leaves are those of `x` followed by those of the placed cups (`leavesFrom_chainE`); its markers
are those of `x` (`markers_chainE`); its target is that of the last placed cup (`runTgt_chainE_snoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- A placed cup: the ports before the cut, the port of the cup, the ports after the cut. -/
abbrev CupData := List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)

/-- **An expression with a chain of placed cups**, the first placed first. -/
def chainE : CExpr P.R.signature → List CupData → CExpr P.R.signature
  | x, [] => x
  | x, s :: ss => chainE (.comp x (Cat.cupStepM ws s.1 s.2.1 s.2.2)) ss

variable {Cat ws}

theorem chainE_snoc (x : CExpr P.R.signature) : ∀ (ss : List CupData) (s : CupData),
    Cat.chainE ws x (ss ++ [s]) = .comp (Cat.chainE ws x ss) (Cat.cupStepM ws s.1 s.2.1 s.2.2)
  | [], _ => rfl
  | t :: ss, s => chainE_snoc _ ss s

variable (W : WordProgram)

variable (Cat ws) in
/-- **A join at a placed cup**: at the placed cup `s` after the cups `ss₁`, a letter of the target so far and the letter
of the identity at its place. -/
def ChainJoin (x : CExpr P.R.signature) (ss : List CupData) (u v : ℕ × ℕ) (φ : Bool) : Prop :=
  ∃ ss₁ s ss₂, ss = ss₁ ++ s :: ss₂ ∧ ∃ (k : ℕ) (a b : Bool),
    (runTgt W (Cat.chainE ws x ss₁) 0)[k]? = some (u, a) ∧
    (runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.chainE ws x ss₁)))[k]? = some (v, b) ∧ φ = (a != b)

/-- **The joins of an expression with a chain of placed cups.** -/
theorem runJoins_chainE (x : CExpr P.R.signature) : ∀ (ss : List CupData) (u v : ℕ × ℕ) (φ : Bool),
    RunJoins W (Cat.chainE ws x ss) 0 u v φ ↔ RunJoins W x 0 u v φ ∨ ChainJoin Cat ws W x ss u v φ := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil => intro u v φ; simp [chainE, ChainJoin]
  | append_singleton ss s ih =>
      intro u v φ
      rw [chainE_snoc, runJoins_cupStep, ih]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · obtain ⟨ss₁, t, ss₂, e, hj⟩ := h
          exact Or.inr ⟨ss₁, t, ss₂ ++ [s], by rw [e]; simp, hj⟩
        · exact Or.inr ⟨ss, s, [], rfl, h⟩
      · rintro (h | ⟨ss₁, t, ss₂, e, hj⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.eq_nil_or_concat ss₂ with rfl | ⟨ss₃, t', rfl⟩
          · obtain ⟨rfl, h2⟩ := List.append_inj' e rfl
            simp only [List.cons.injEq, and_true] at h2
            subst h2
            exact Or.inr hj
          · have e' : ss ++ [s] = (ss₁ ++ t :: ss₃) ++ [t'] := by rw [e]; simp
            obtain ⟨rfl, -⟩ := List.append_inj' e' rfl
            exact Or.inl (Or.inr ⟨ss₁, t, ss₃, rfl, hj⟩)

theorem leafCount_chainE_snoc (x : CExpr P.R.signature) (ss : List CupData) (s : CupData) :
    leafCount (Cat.chainE ws x (ss ++ [s])) =
      leafCount (Cat.chainE ws x ss) + leafCount (Cat.cupStepM ws s.1 s.2.1 s.2.2) := by
  rw [chainE_snoc]; rfl

theorem runTgt_chainE_snoc (x : CExpr P.R.signature) (ss : List CupData) (s : CupData) :
    runTgt W (Cat.chainE ws x (ss ++ [s])) 0 =
      runTgt W (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.chainE ws x ss)) := by
  rw [chainE_snoc, runTgt_cupStep]

theorem leavesFrom_chainE_snoc (x : CExpr P.R.signature) (ss : List CupData) (s : CupData) :
    leavesFrom (Cat.chainE ws x (ss ++ [s])) 0 =
      leavesFrom (Cat.chainE ws x ss) 0 ++ leavesFrom (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.chainE ws x ss)) := by
  rw [chainE_snoc, leavesFrom_cupStep]

/-- **A chain of placed cups adds no marker.** -/
theorem markers_chainE (x : CExpr P.R.signature) : ∀ ss : List CupData, markers (Cat.chainE ws x ss) = markers x := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil => rfl
  | append_singleton ss s ih => rw [chainE_snoc, markers_cupStep, ih]

theorem leafCount_le_chainE (x : CExpr P.R.signature) : ∀ ss : List CupData,
    leafCount x ≤ leafCount (Cat.chainE ws x ss) := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil => exact le_refl _
  | append_singleton ss s ih => rw [leafCount_chainE_snoc]; omega

theorem leavesFrom_chainE_prefix (x : CExpr P.R.signature) : ∀ ss : List CupData,
    ∃ rest, leavesFrom (Cat.chainE ws x ss) 0 = leavesFrom x 0 ++ rest ∧ ∀ e ∈ rest, leafCount x ≤ e.1 ∧
      ((∃ w, e.2 = .identity w) ∨ ∃ y, e.2 = .cup y) := by
  intro ss
  induction ss using List.reverseRecOn with
  | nil => exact ⟨[], by simp [chainE], by simp⟩
  | append_singleton ss s ih =>
      obtain ⟨rest, h1, h2⟩ := ih
      refine ⟨rest ++ leavesFrom (Cat.cupStepM ws s.1 s.2.1 s.2.2) (leafCount (Cat.chainE ws x ss)), ?_, ?_⟩
      · rw [leavesFrom_chainE_snoc, h1, List.append_assoc]
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact h2 e he
        · have hle := leafCount_le_chainE (Cat := Cat) (ws := ws) x ss
          have hlo := leavesFrom_ge (Cat.cupStepM ws s.1 s.2.1 s.2.2) _ e he
          refine ⟨by omega, ?_⟩
          rcases leaves_cupStepM s.1 s.2.1 s.2.2 _ e he with h | rfl
          · exact Or.inl h
          · exact Or.inr ⟨_, rfl⟩
where
  /-- The leaves of an expression are numbered from its first leaf on. -/
  leavesFrom_ge : ∀ (c : CExpr P.R.signature) (o : ℕ), ∀ e ∈ leavesFrom c o, o ≤ e.1
    | .comp f g, o, e, he => by
        simp only [leavesFrom, List.mem_append] at he
        rcases he with he | he
        · exact leavesFrom_ge f o e he
        · have := leavesFrom_ge g _ e he; omega
    | .tensor f g, o, e, he => by
        simp only [leavesFrom, List.mem_append] at he
        rcases he with he | he
        · exact leavesFrom_ge f o e he
        · have := leavesFrom_ge g _ e he; omega
    | .occ _, o, e, he => by simp [leavesFrom] at he; rw [he]
    | .read _, o, e, he => by simp [leavesFrom] at he; rw [he]
    | .table _ _ _, o, e, he => by simp [leavesFrom] at he; rw [he]
    | .identity _, o, e, he => by simp [leavesFrom] at he; rw [he]
    | .cup _, o, e, he => by simp [leavesFrom] at he; rw [he]
    | .cap _, o, e, he => by simp [leavesFrom] at he; rw [he]
    | .select _, o, e, he => by simp [leavesFrom] at he; rw [he]

/-- **The expansion of a placed cup**, from the expansion and the items of the node it is placed in. -/
theorem plusFrom_placeCup (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) (es : List ENode) {i p a n : ℕ} (hi : i < es.length)
    (he : es[i] = .placeCup p a n) (ha : a < i) :
    (Cat.plusFrom ws leg K legs 0 [] es).getD i none =
      ((Cat.plusFrom ws leg K legs 0 [] es).getD a none).bind fun x => (legs a).bind fun la =>
        (splitItems ws n la.2).map fun c =>
          .comp x (Cat.cupStepM ws (Cat.ports ws c.1) (Cat.flatAddr ws p, false) (Cat.ports ws c.2)) := by
  have e := plusFrom_eq Cat ws leg K legs [] es
  simp only [List.length_nil] at e
  rw [e, foldApp_getD _ _ _ hi, he]
  simp only [List.length_take, length_foldApp, Nat.min_eq_left hi.le, nodePlus, getD_take, if_pos ha]
  rfl

end PlusCatalogue

end SymPlGH.Paper.Section14Record
