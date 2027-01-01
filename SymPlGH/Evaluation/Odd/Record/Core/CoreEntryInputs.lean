module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreEntryForm
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.Core.CoreTensorOutputs

/-!
# The input words of the visits of an island core read by the evaluator are bounded

Lemma 14.37 (the bound of the ports), Lemma 14.37 (the enlarged form), Lemma 14.36.

Along the walk of a core from a root in the enlarged form with an expansion whose input word is bounded, every reached
node expands, and its input word is bounded except at the outer identities of the word subdivisions and at the two
tensor products around the child of a subdivision, whose child has a bounded input word (`CoreInputInv`,
`coreInputInv_reached`): the first arm of a composite reads the input of the composite, the second arm of a local
composite the output of the local map (bounded, as `ProbeHypsL.localOut`), the child of a word subdivision an input
word of the length of the input of the subdivision (its leg), and the factors of a tensor product parts of its input.
So the reached visits read at their own entries have bounded input words (`coreReachedE_inBounded`: the premise `hK`
of the native facts of a core).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram portWordAt)

section Inputs

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram) (Kb : ℕ)

/-- The node expands, and the input words of its expansions have length at most `Kb`. -/
def InBounded (c : CExpr S) : Prop :=
  (∃ E ps, CExpr.expandVars X ws c = some (E, ps)) ∧
    ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) → E.1.length ≤ Kb

/-- **The input bounds of the nodes of the walk of a core**: an expanding node with a bounded input word, an identity,
or one of the two tensor products around the child of a subdivision, expanding, with a child of bounded input word. -/
def CoreInputInv (c : CExpr S) : Prop :=
  InBounded X ws Kb c ∨ (∃ w, c = .identity w) ∨
    (∃ w₁ C w₂, c = .tensor (.identity w₁) (.tensor C (.identity w₂)) ∧
      (∃ E ps, CExpr.expandVars X ws c = some (E, ps)) ∧ InBounded X ws Kb C) ∨
    (∃ C w₂, c = .tensor C (.identity w₂) ∧ (∃ E ps, CExpr.expandVars X ws c = some (E, ps)) ∧
      InBounded X ws Kb C)

variable {X ws Kb}

/-- The first arm of a composite reads the input of the composite. -/
theorem inBounded_compL {f g : CExpr S} (h : InBounded X ws Kb (.comp f g)) : InBounded X ws Kb f := by
  obtain ⟨⟨E, ps, hE⟩, hb⟩ := h
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
  refine ⟨⟨_, _, hf⟩, fun E' ps' hE' => ?_⟩
  rw [hf] at hE'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE')
  exact (hb _ _ hE :)

/-- The second arm of a composite reads the output of the first: bounded when the outputs of the first are. -/
theorem inBounded_compR {f g : CExpr S} (h : InBounded X ws Kb (.comp f g))
    (hout : ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws f = some (E, ps) → E.2.1.length ≤ Kb) :
    InBounded X ws Kb g := by
  obtain ⟨⟨E, ps, hE⟩, -⟩ := h
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
  refine ⟨⟨_, _, hg⟩, fun E' ps' hE' => ?_⟩
  rw [hg] at hE'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE')
  exact hout _ _ hf

/-- The factors of a tensor product expand when it does. -/
theorem expands_tensor {f g : CExpr S} (h : ∃ E ps, CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    (∃ E ps, CExpr.expandVars X ws f = some (E, ps)) ∧ ∃ E ps, CExpr.expandVars X ws g = some (E, ps) :=
  SymPlGH.Evaluation.Odd.Record.expands_tensor_arms h

/-- The factors of a tensor product read parts of its input. -/
theorem inBounded_tensor {f g : CExpr S} (h : InBounded X ws Kb (.tensor f g)) :
    InBounded X ws Kb f ∧ InBounded X ws Kb g := by
  obtain ⟨⟨E, ps, hE⟩, hb⟩ := h
  obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
  have hl := hb _ _ hE
  simp only [List.length_append] at hl
  refine ⟨⟨⟨_, _, hf⟩, fun E' ps' hE' => ?_⟩, ⟨⟨_, _, hg⟩, fun E' ps' hE' => ?_⟩⟩
  · rw [hf] at hE'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE')
    show u.length ≤ Kb
    omega
  · rw [hg] at hE'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hE')
    show u'.length ≤ Kb
    omega

/-- **The child of a word subdivision reads an input word of the length of the input of the subdivision**, when its
outer words are those around its source word (`StripWords`). -/
theorem inLen_stripChild {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S}
    (hsw : StripWords ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))))
    {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) =
      some (E, ps))
    {EC : Σ u v, OExpr S u v} {psC : List ℕ} (hEC : CExpr.expandVars X ws C = some (EC, psC)) :
    EC.1.length = E.1.length := by
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
  obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, he, -⟩ := expandVars_tensor_inv hg
  obtain ⟨u₃, v₃, u₄, v₄, e₃, e₄, p₃, p₄, h₃, h₄, he', -⟩ := expandVars_tensor_inv h₂
  simp only [CExpr.expandVars, Option.map_eq_some_iff] at hf h₁ h₄
  obtain ⟨e₀, -, hf⟩ := hf
  have hu : u = (portWordAt ws a).map X.letterOf := (congrArg (fun x => x.1.1) hf).symm
  have hv : v = (portWordAt ws b).map X.letterOf := (congrArg (fun x => x.1.2.1) hf).symm
  have hu₁ : u₁ = (portWordAt ws w₁).map X.letterOf := (congrArg (fun x => x.1.1) (Option.some.inj h₁)).symm
  have hu₄ : u₄ = (portWordAt ws w₂).map X.letterOf := (congrArg (fun x => x.1.1) (Option.some.inj h₄)).symm
  rw [hEC] at h₃
  have hu₃ : EC.1 = u₃ := congrArg (fun x => x.1.1) (Option.some.inj h₃)
  have hvv : v = u₁ ++ (u₃ ++ u₄) := by
    have h1 := congrArg (fun x : Σ u v, OExpr S u v => x.1) he
    have h2 := congrArg (fun x : Σ u v, OExpr S u v => x.1) he'
    simp only at h1 h2
    rw [h1, h2]
  have hw := hsw.1
  have hl := congrArg List.length hvv
  rw [hv, hu₁, hu₄, hw] at hl
  simp only [List.length_map, List.length_append] at hl
  show EC.1.length = u.length
  rw [hu₃, hu, List.length_map]
  omega

end Inputs

section Walk

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {closeL localL stripL leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}
  {X : CompressedExpansion S} {ws : WordProgram} {Kb : ℕ}

/-- **The input bounds hold along the walk of a core** from a root in the enlarged form with a bounded input word, when
the local maps have bounded outputs (`hloc`) and the child of every word subdivision reads an input word of the length
of the input word of the subdivision, its outer words being those around its source word (`hsw`,
`inLen_stripChild`). -/
theorem coreInputInv_reached
    (hloc : ∀ f : CExpr S, isLocalC closeL localL f = true → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws f = some (E, ps) → E.2.1.length ≤ Kb)
    {u₀ w : CoreVisit.Of Wk}
    (hsw : ∀ v, CoreReached Wk leafL carries u₀ v → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (C : CExpr S),
      v.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) → stripL l = true →
        StripWords ws v.row.node)
    (h₀ : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) u₀.row.node)
    (hb₀ : InBounded X ws Kb u₀.row.node) (h : CoreReached Wk leafL carries u₀ w) :
    CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) w.row.node ∧
      CoreInputInv X ws Kb w.row.node := by
  induction h with
  | root => exact ⟨Or.inl h₀, Or.inl hb₀⟩
  | @compL v f g hv hc hi ih =>
      obtain ⟨hF, hI⟩ := ih
      rw [hc] at hF hI
      refine ⟨coreFormInv_compL hF hi, ?_⟩
      rcases hI with hI | ⟨_, hI⟩ | ⟨_, _, _, hI, _⟩ | ⟨_, _, hI, _⟩
      · exact Or.inl (inBounded_compL hI)
      all_goals exact absurd hI (by simp)
  | @compR v f g hv hc hi ih =>
      obtain ⟨hF, hI⟩ := ih
      rw [hc] at hF hI
      refine ⟨coreFormInv_compR hF hi, ?_⟩
      rcases hI with hI | ⟨_, hI⟩ | ⟨_, _, _, hI, _⟩ | ⟨_, _, hI, _⟩
      · have hl : isLeafC leafL (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
        rcases hF with hF | ⟨_, _, _, hF⟩ | ⟨_, hF⟩ | ⟨_, _, _, hF, _⟩ | ⟨_, _, hF, _⟩
        · unfold ProbeForm at hF
          by_cases hloc' : isLocalC closeL localL f = true
          · exact Or.inl (inBounded_compR hI (fun E ps hE => hloc f hloc' hE))
          · simp only [hloc', Bool.false_eq_true, ↓reduceIte] at hF
            split at hF
            · rename_i i₁ C i₂
              split_ifs at hF with hs
              · cases f with
                | table l s t =>
                    cases i₁ with
                    | identity w₁ =>
                        cases i₂ with
                        | identity w₂ =>
                            have hs' : stripL l = true := hs
                            obtain ⟨⟨E, ps, hE⟩, hb⟩ := hI
                            obtain ⟨u, v', w', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
                            have hexg : ∃ E ps, CExpr.expandVars X ws
                                (.tensor (.identity w₁) (.tensor C (.identity w₂))) = some (E, ps) := ⟨_, _, hg⟩
                            obtain ⟨-, hexr⟩ := expands_tensor hexg
                            obtain ⟨hexC, -⟩ := expands_tensor hexr
                            refine Or.inr (Or.inr (Or.inl ⟨w₁, C, w₂, rfl, hexg, hexC, fun EC psC hEC => ?_⟩))
                            have hsw' := hsw v hv l s t w₁ w₂ C hc hs'
                            rw [hc] at hsw'
                            rw [inLen_stripChild hsw' hE hEC]
                            exact hb _ _ hE
                        | _ => exact absurd hs (by simp [isStripC])
                    | _ => exact absurd hs (by simp [isStripC])
                | _ => exact absurd hs (by simp [isStripC])
              · rw [hl] at hF; exact absurd hF (by simp)
            · rw [hl] at hF; exact absurd hF (by simp)
        all_goals exact absurd hF (by simp)
      all_goals exact absurd hI (by simp)
  | @tensorL v f g hv hc ih =>
      obtain ⟨hF, hI⟩ := ih
      rw [hc] at hF hI
      refine ⟨coreFormInv_tensorL hF, ?_⟩
      rcases hI with hI | ⟨_, hI⟩ | ⟨w₁, C, w₂, hI, -, hC⟩ | ⟨C, w₂, hI, -, hC⟩
      · exact Or.inl (inBounded_tensor hI).1
      · exact absurd hI (by simp)
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj hI
        exact Or.inr (Or.inl ⟨w₁, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj hI
        exact Or.inl hC
  | @tensorR v f g hv hc ih =>
      obtain ⟨hF, hI⟩ := ih
      rw [hc] at hF hI
      refine ⟨coreFormInv_tensorR hF, ?_⟩
      rcases hI with hI | ⟨_, hI⟩ | ⟨w₁, C, w₂, hI, hex, hC⟩ | ⟨C, w₂, hI, -, hC⟩
      · exact Or.inl (inBounded_tensor hI).2
      · exact absurd hI (by simp)
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj hI
        exact Or.inr (Or.inr (Or.inr ⟨C, w₂, rfl, (expands_tensor hex).2, hC⟩))
      · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj hI
        exact Or.inr (Or.inl ⟨w₂, rfl⟩)

/-- **The reached visits read at their own entries have bounded input words** (the premise `hK` of the native facts
of a core). -/
theorem coreReachedE_inBounded
    (hloc : ∀ f : CExpr S, isLocalC closeL localL f = true → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws f = some (E, ps) → E.2.1.length ≤ Kb)
    {u₀ w : CoreVisit.Of Wk}
    (hsw : ∀ v, CoreReached Wk leafL carries u₀ v → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (C : CExpr S),
      v.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) → stripL l = true →
        StripWords ws v.row.node)
    (h₀ : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) u₀.row.node)
    (hb₀ : InBounded X ws Kb u₀.row.node) (h : CoreReachedE Wk localL stripL leafL carries u₀ w) :
    InBounded X ws Kb w.row.node := by
  obtain ⟨hw, hk⟩ := h
  rcases (coreInputInv_reached hloc hsw h₀ hb₀ hw).2 with hI | ⟨_, hI⟩ | ⟨_, _, _, hI, _⟩ | ⟨_, _, hI, _⟩
  · exact hI
  all_goals
    rw [hI] at hk
    rcases hk with hk | hk | hk | hk <;> simp [coreKind] at hk

end Walk

end SymPlGH.Evaluation.Odd.Record
