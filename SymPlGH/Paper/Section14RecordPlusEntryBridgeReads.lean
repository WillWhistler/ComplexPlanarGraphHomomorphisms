module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeMatch

/-!
# Readers on the outputs of a fixed tensor (Lemma 14.37)

The public legs on the outputs of a fixed tensor are a selection of one letter (`.select [a]`, expanded to the reader
of the letter tensored with the identity of the empty word), a reader, or an identity; the private expression reads
all outputs by one reader layer (`.select`). A reader tensored with the identity of the empty word matches the reader
(`liftEq_tensor_read_id_nil`), and an identity matches an unmarked reader (`liftEq_read_id`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open scoped BigOperators Kronecker

section Unit

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

theorem leftLift_nil' (ρ : H) : leftLift σ [] ρ = ρ := by simp [leftLift]

/-- **A reader tensored with the identity of the empty word matches the reader**, at the mark of its slot. -/
theorem liftEq_tensor_read_id_nil (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (a : Fin n) (t : Fin d) :
    LiftEq A dim σ P mat Pi readers Θ code hr (Expr.tensor (Expr.read (S := S) a) (Expr.id [])) [2] [t]
      (Expr.read (S := S) a) [1] [t] := by
  intro ρ
  have h1 := liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ (Expr.read (S := S) a) (Expr.id [])
    (pf := [1]) (pg := []) [t] (by intro p hp; simp at hp; subst hp; simp [Expr.arity])
  simp only [List.map_cons, List.map_nil, List.nil_append, List.length_cons, List.length_nil, Nat.zero_add,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.append_nil] at h1
  rw [h1, liftSum_read A dim σ P mat Pi readers Θ code hr complete,
    liftSum_read A dim σ P mat Pi readers Θ code hr complete,
    liftSum_nil A dim σ P mat Pi readers Θ code hr complete readers_complete]
  simp only [leftLift_nil', List.append_nil]
  split_ifs with ht
  · ext p q
    obtain ⟨l, ia, ⟨⟩⟩ := p
    obtain ⟨⟨l₁, l₂⟩, ib, ⟨⟩⟩ := q
    simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, tensorNodeAt,
      leftExtend, Matrix.of_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    have hX : atUnit A (completion A (wordPassageAt σ P [] ρ) (wordPassageAt σ P [] ρ)
        (Expr.value dim mat (Expr.id (S := S) []))) = (1 : Matrix Λ Λ 𝕜) ⊗ₖ (1 : Matrix Unit Unit 𝕜) := by
      rw [completion_eq_leftExtend, atUnit_leftExtend]
      simp only [Expr.value]
      rw [conjugate_one, one_kronecker_one]
    rw [tensorConjAt_self_right_plain A _ _ hX]
    simp only [Matrix.one_apply_eq, mul_one]
    exact congrFun (congrFun (atUnit_leftExtend A (Θ (leftLift σ [a] ρ) a ⟨t.val, ht⟩)) _) _
  · ext p q
    simp only [Matrix.submatrix_apply, Matrix.zero_apply]
    rw [tensorNodeAt_zero_left]
    rfl

end Unit

/-! ## A chain of legs against one reader layer -/

section Chain

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X Xe : CompressedExpansion S) (ws ws' : WordProgram)

/-- **The chain of legs** on a word: the leg `lg o a` at the leg `o` with the letter `a`, closed by `c₀`. -/
def legChain (lg : ℕ → SymPlGH.Record.Direct.Letter → CExpr S) (c₀ : CExpr S) :
    ℕ → SymPlGH.Record.Direct.Word → CExpr S
  | _, [] => c₀
  | o, a :: rest => .tensor (lg o a) (legChain lg c₀ (o + 1) rest)

/-- The private sources of a chain of legs read by one reader layer: a public variable at every marked leg, an added
position at every other leg. -/
def srcChain (mk : ℕ → SymPlGH.Record.Direct.Letter → Bool) : ℕ → SymPlGH.Record.Direct.Word → List (Option ℕ)
  | _, [] => []
  | o, a :: rest => if mk o a then some 0 :: shiftSrc 1 (srcChain mk (o + 1) rest) else none :: srcChain mk (o + 1) rest

/-- No forced value on a chain of legs. -/
def forcedChain (mk : ℕ → SymPlGH.Record.Direct.Letter → Bool) : ℕ → SymPlGH.Record.Direct.Word →
    List (Option (Fin d))
  | _, [] => []
  | o, a :: rest => if mk o a then none :: forcedChain mk (o + 1) rest else forcedChain mk (o + 1) rest

/-- **The expansion of a leg**: a marked leg is a reader of its letter, or a selection of its letter; an unmarked
leg is the identity of its letter. -/
def LegExp (c : CExpr S) (la : Fin n) (m : Bool) : Prop :=
  (m = true ∧ (CExpr.expandVars X ws c = some (⟨[la], [la], Expr.read la⟩, [1]) ∨
      CExpr.expandVars X ws c = some (⟨[la] ++ [], [la] ++ [], Expr.tensor (Expr.read la) (Expr.id [])⟩, [2]))) ∨
    (m = false ∧ CExpr.expandVars X ws c = some (⟨[la], [la], Expr.id [la]⟩, []))

theorem forcedOK_of_none {forced : List (Option (Fin d))} (h : ∀ o ∈ forced, o = none) (y : List (Fin d)) :
    ForcedOK forced y := by
  intro i c hi
  have := h _ (List.mem_of_getElem? hi)
  cases this

theorem mem_forcedChain (mk : ℕ → SymPlGH.Record.Direct.Letter → Bool) :
    ∀ (o : ℕ) (w : SymPlGH.Record.Direct.Word), ∀ x ∈ (forcedChain (d := d) mk o w), x = none
  | _, [] => by simp [forcedChain]
  | o, a :: rest => by
      intro x hx
      unfold forcedChain at hx
      split_ifs at hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact mem_forcedChain mk (o + 1) rest x hx
      · exact mem_forcedChain mk (o + 1) rest x hx

theorem length_srcChain (mk : ℕ → SymPlGH.Record.Direct.Letter → Bool) :
    ∀ (o : ℕ) (w : SymPlGH.Record.Direct.Word), (srcChain mk o w).length = w.length
  | _, [] => rfl
  | o, a :: rest => by
      unfold srcChain
      split_ifs <;> simp [shiftSrc, length_srcChain mk (o + 1) rest]

theorem expandVars_select (ls : List (Fin n)) :
    CExpr.expandVars Xe ws' (.select ls) = some (⟨ls, ls, SymPlGH.Record.Direct.readsOn ls⟩,
      SymPlGH.Record.Direct.readsSlots ls) := rfl

theorem keptPos_cons_some (i : ℕ) (src : List (Option ℕ)) (p : ℕ) (ps : List ℕ) :
    keptPos (some i :: src) (p :: ps) = p :: keptPos src ps := rfl

theorem keptPos_cons_none (src : List (Option ℕ)) (p : ℕ) (ps : List ℕ) :
    keptPos (none :: src) (p :: ps) = keptPos src ps := rfl

theorem keptVals_cons_none (src : List (Option ℕ)) (y : List (Fin d)) :
    keptVals (none :: src) y = keptVals src y := rfl

theorem keptVals_some_zero_shift (src : List (Option ℕ)) (t : Fin d) (y : List (Fin d)) :
    keptVals (some 0 :: shiftSrc 1 src) (t :: y) = t :: keptVals src y := by
  have h := keptVals_append_right (src := src) (y₁ := [t]) (y₂ := y)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, List.singleton_append] at h
  simp only [keptVals, List.filterMap_cons, Option.bind_some, List.getElem?_cons_zero]
  unfold keptVals at h
  rw [h]

/-- **A chain of legs matches one reader layer on its word**, every marked leg kept, every other leg an added
position. -/
theorem matchAt_legChain (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (lg : ℕ → SymPlGH.Record.Direct.Letter → CExpr S) (mk : ℕ → SymPlGH.Record.Direct.Letter → Bool)
    (c₀ : CExpr S) (hc₀ : CExpr.expandVars X ws c₀ = some (⟨[], [], Expr.id []⟩, [])) :
    ∀ (o : ℕ) (w : SymPlGH.Record.Direct.Word),
      (∀ o' a, a ∈ w → LegExp X ws (lg o' a) (X.letterOf a) (mk o' a)) →
      MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (legChain lg c₀ o w) (.select (w.map X.letterOf))
        (srcChain mk o w) (forcedChain mk o w)
  | o, [], _ => by
      intro E ps hE
      rw [legChain, hc₀] at hE
      simp only [Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨hs, rfl⟩ := hE
      cases hs
      refine ⟨Expr.id [], [], rfl, rfl, rfl, by simp [srcChain], fun y hy => ?_⟩
      have hy0 : y = [] := List.eq_nil_of_length_eq_zero hy
      subst hy0
      exact ⟨fun hn => absurd (forcedOK_of_none (mem_forcedChain mk o []) []) hn,
        fun _ => LiftEq.refl _ _ _⟩
  | o, a :: rest, hl => by
      intro E ps hE
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hEq, rfl⟩ := expandVars_tensor_inv hE
      cases hEq
      obtain ⟨E₂', p₂', h₂', hl₂, hf₂, hb₂, H₂⟩ :=
        matchAt_legChain complete readers_complete lg mk c₀ hc₀ (o + 1) rest
          (fun o' a' ha => hl o' a' (List.mem_cons_of_mem _ ha)) e₂ p₂ h₂
      have hs₂ : (⟨u₂, v₂, E₂'⟩ : Σ u v, OExpr S u v) = ⟨rest.map X.letterOf, rest.map X.letterOf,
          SymPlGH.Record.Direct.readsOn (rest.map X.letterOf)⟩ ∧
          p₂' = SymPlGH.Record.Direct.readsSlots (rest.map X.letterOf) := by
        rw [expandVars_select] at h₂'
        simp only [Option.some.injEq, Prod.mk.injEq] at h₂'
        exact ⟨h₂'.1.symm, h₂'.2.symm⟩
      obtain ⟨hs, rfl⟩ := hs₂
      cases hs
      have hrs := SymPlGH.Record.Direct.readsSlots_spec (S := S) (rest.map X.letterOf)
      have hsp₂ := (CExpr.expandVars_spec X ws _ h₂).2
      have hrsl := SymPlGH.Record.Direct.length_readsSlots (n := n) (rest.map X.letterOf)
      have hsel : CExpr.expandVars Xe ws' (.select ((a :: rest).map X.letterOf)) =
          some (⟨_, _, SymPlGH.Record.Direct.readsOn ((a :: rest).map X.letterOf)⟩,
            2 :: (SymPlGH.Record.Direct.readsSlots (rest.map X.letterOf)).map (· + 3)) := rfl
      have hok : ∀ y, ForcedOK (forcedChain (d := d) mk o (a :: rest)) y :=
        forcedOK_of_none (mem_forcedChain mk o (a :: rest))
      have hok₂ : ∀ y, ForcedOK (forcedChain (d := d) mk (o + 1) rest) y :=
        forcedOK_of_none (mem_forcedChain mk (o + 1) rest)
      rcases hl o a List.mem_cons_self with ⟨hm, hle | hle⟩ | ⟨hm, hle⟩
      · rw [hle] at h₁
        simp only [Option.some.injEq, Prod.mk.injEq] at h₁
        obtain ⟨hs₁, rfl⟩ := h₁
        cases hs₁
        have hsrc : srcChain mk o (a :: rest) = some 0 :: shiftSrc 1 (srcChain mk (o + 1) rest) := by
          simp [srcChain, hm]
        refine ⟨_, _, hsel, ?_, ?_, ?_, fun y hy => ?_⟩
        · simp [length_srcChain, hrsl]
        · simp [forcedChain, hm, hf₂]
        · intro s hs i hi
          rw [hsrc] at hs
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
          rcases List.mem_cons.mp hs with rfl | hs
          · cases hi
            omega
          · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
            obtain ⟨j, hj, rfl⟩ := Option.mem_map.mp hi
            have := hb₂ s₀ hs₀ j hj
            omega
        · obtain ⟨t, y₂, rfl⟩ : ∃ t y₂, y = t :: y₂ := by
            cases y with
            | nil => simp at hy
            | cons t y₂ => exact ⟨t, y₂, rfl⟩
          have hy₂ : y₂.length = p₂.length := by simp at hy; omega
          refine ⟨fun hn => absurd (hok _) hn, fun _ => ?_⟩
          rw [hsrc, keptPos_cons_some, keptVals_some_zero_shift, keptPos_shift, keptPos_map]
          exact LiftEq.tensor (f := Expr.read (X.letterOf a)) (f' := Expr.read (X.letterOf a)) (pf := [1]) (pf' := [1])
            (yf := [t]) (yf' := [t]) complete (by simp [Expr.arity]) (by simp [Expr.arity]) rfl rfl
            (LiftEq.refl _ _ _) ((H₂ y₂ hy₂).2 (hok₂ _))
      · rw [hle] at h₁
        simp only [Option.some.injEq, Prod.mk.injEq] at h₁
        obtain ⟨hs₁, rfl⟩ := h₁
        cases hs₁
        have hsrc : srcChain mk o (a :: rest) = some 0 :: shiftSrc 1 (srcChain mk (o + 1) rest) := by
          simp [srcChain, hm]
        refine ⟨_, _, hsel, ?_, ?_, ?_, fun y hy => ?_⟩
        · simp [length_srcChain, hrsl]
        · simp [forcedChain, hm, hf₂]
        · intro s hs i hi
          rw [hsrc] at hs
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
          rcases List.mem_cons.mp hs with rfl | hs
          · cases hi
            omega
          · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
            obtain ⟨j, hj, rfl⟩ := Option.mem_map.mp hi
            have := hb₂ s₀ hs₀ j hj
            omega
        · obtain ⟨t, y₂, rfl⟩ : ∃ t y₂, y = t :: y₂ := by
            cases y with
            | nil => simp at hy
            | cons t y₂ => exact ⟨t, y₂, rfl⟩
          have hy₂ : y₂.length = p₂.length := by simp at hy; omega
          refine ⟨fun hn => absurd (hok _) hn, fun _ => ?_⟩
          rw [hsrc, keptPos_cons_some, keptVals_some_zero_shift, keptPos_shift, keptPos_map]
          exact LiftEq.tensor (f := Expr.tensor (Expr.read (X.letterOf a)) (Expr.id []))
            (f' := Expr.read (X.letterOf a)) (pf := [2]) (pf' := [1])
            (yf := [t]) (yf' := [t]) complete (by simp [Expr.arity]) (by simp [Expr.arity]) rfl rfl
            (liftEq_tensor_read_id_nil complete readers_complete _ t) ((H₂ y₂ hy₂).2 (hok₂ _))
      · rw [hle] at h₁
        simp only [Option.some.injEq, Prod.mk.injEq] at h₁
        obtain ⟨hs₁, rfl⟩ := h₁
        cases hs₁
        have hsrc : srcChain mk o (a :: rest) = none :: srcChain mk (o + 1) rest := by
          simp [srcChain, hm]
        refine ⟨_, _, hsel, ?_, ?_, ?_, fun y hy => ?_⟩
        · simp [length_srcChain, hrsl]
        · simp [forcedChain, hm, hf₂]
        · intro s hs i hi
          rw [hsrc] at hs
          simp only [List.length_append, List.length_map, List.length_nil, Nat.zero_add]
          rcases List.mem_cons.mp hs with rfl | hs
          · cases hi
          · exact hb₂ s hs i hi
        · have hy₂ : y.length = p₂.length := by simpa using hy
          refine ⟨fun hn => absurd (hok _) hn, fun _ => ?_⟩
          rw [hsrc, keptPos_cons_none, keptVals_cons_none, keptPos_map]
          exact LiftEq.tensor (f := Expr.id [X.letterOf a]) (f' := Expr.read (X.letterOf a)) (pf := []) (pf' := [])
            (yf := []) (yf' := []) complete (by simp) (by simp) rfl rfl
            (liftEq_read_id complete readers_complete _).symm ((H₂ y hy₂).2 (hok₂ _))

end Chain

end SymPlGH.Paper.Section14Record
