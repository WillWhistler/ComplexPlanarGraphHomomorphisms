module

public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Even.Direct.LetterFitStripPermsRoute
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The output words of the tensor products of the walk of an island core

Lemma 14.37 (the old output of each child fixes the middle
block; the enlarged disk `ttilde_w : A_0ᵛ P_w A_1 → Y_w` has the output `Y_w` of the child), Lemma 14.36.

The output word of a node of the enlarged form of an island core is made of the output words of its leaves and of the
outer words of its word subdivisions: a local composite has the output of its child, a tensor product the outputs of
its factors side by side, a word subdivision its outer words around the output of its child, a leaf and an enlarged
leaf the output word of their leaf coupon. So when the leaf coupons read words whose letters satisfy a condition, and
the outer words of the word subdivisions do, every output letter of a node of the enlarged form does
(`enlargedC_outLetters`). The walk of the core meets the nodes of the enlarged form, the two tensor products around
the child of a word subdivision, and nodes without arms (`CoreOutAt`, `coreOutAt_reachedAt`); so the output letters of
every tensor product the walk meets satisfy the condition (`coreTensor_outLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr Word WordProgram portWordAt LeafNodesAt
  table_of_expandVars decoderExpr)

/-! ## The output letters of an expression -/

section Outputs

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram) (P : Fin n → Prop)

/-- **The output letters of an expression satisfy a condition**: at its expansion, every letter of its output
word. -/
def OutLettersC (c : CExpr S) : Prop :=
  ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ a ∈ E.2.1, P a

variable {X ws P}

/-- The output word of a table node is the datum word of its target. -/
theorem outLettersC_table {l : ℕ} {s t : ℕ × Bool} (h : ∀ y ∈ portWordAt ws t, P (X.letterOf y)) :
    OutLettersC X ws P (.table l s t) := by
  intro E ps hE a ha
  obtain ⟨e, -, rfl⟩ := table_of_expandVars hE
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  exact h y hy

/-- The output word of an identity is the datum word of its port. -/
theorem outLettersC_identity {w : ℕ × Bool} (h : ∀ y ∈ portWordAt ws w, P (X.letterOf y)) :
    OutLettersC X ws P (.identity w) := by
  intro E ps hE a ha
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  exact h y hy

/-- The output word of a composite is that of its second arm. -/
theorem outLettersC_comp {f g : CExpr S} (h : OutLettersC X ws P g) : OutLettersC X ws P (.comp f g) := by
  intro E ps hE a ha
  obtain ⟨u, v, w, e, e', pf, pg, -, hg, rfl, -⟩ := expandVars_comp_inv hE
  exact h hg a ha

/-- The output word of a tensor product is the output word of its left factor followed by that of its right one. -/
theorem outLettersC_tensor {f g : CExpr S} (hf : OutLettersC X ws P f) (hg : OutLettersC X ws P g) :
    OutLettersC X ws P (.tensor f g) := by
  intro E ps hE a ha
  obtain ⟨u, v, u', v', e, e', pf, pg, hf', hg', rfl, -⟩ := expandVars_tensor_inv hE
  rcases List.mem_append.mp ha with ha | ha
  · exact hf hf' a ha
  · exact hg hg' a ha

end Outputs

/-! ## The output letters of the nodes of the enlarged form -/

section Enlarged

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram) (P : Fin n → Prop)
  (closeL localL stripL leafL : ℕ → Bool) (Zs : List Word)

/-- **The outer words of the word subdivisions satisfy a condition**: at a strip table with an expansion whose word
subdivision has its source between its outer words, the letters of both outer words. -/
def StripOuterLetters : Prop :=
  ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool) (Cc : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, stripL l = true →
    StripWords ws (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) →
    CExpr.expandVars X ws (.table l a b) = some (E, ps) →
    (∀ y ∈ portWordAt ws w₁, P (X.letterOf y)) ∧ ∀ y ∈ portWordAt ws w₂, P (X.letterOf y)

variable {X ws P closeL localL stripL leafL Zs}

/-- **The output letters of a node of the enlarged form satisfy a condition** (Lemma 14.37) when the words of its leaf
coupons and the outer words of its word subdivisions do: the output of a local composite is that of its child, of a
tensor product those of its factors, of a word subdivision its outer words around the output of its child, of a leaf
and of an enlarged leaf the output word of the leaf coupon. -/
theorem enlargedC_outLetters (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, P (X.letterOf y)) (hstrip : StripOuterLetters X ws P stripL) {c : CExpr S}
    (hc : EnlargedC localL stripL leafL c) (hL : LeafNodesAt leafL Zs ws c)
    (hp : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) c) : OutLettersC X ws P c := by
  induction hc with
  | @node l s t g hl _ ih =>
      rw [ProbeWords.eq_def] at hp
      simp only [isLocalC, hl, Bool.or_true, ↓reduceIte] at hp
      exact outLettersC_comp (ih hL.2 hp)
  | tensor _ _ ihf ihg => exact outLettersC_tensor (ihf hL.1 hp.1) (ihg hL.2 hp.2)
  | @strip l s t w₁ w₂ C hl _ ih =>
      have hloc : isLocalC closeL localL (.table l s t : CExpr S) = false := by
        simp [isLocalC, (hdisj l hl).1, (hdisj l hl).2]
      have hst : isStripC stripL (.comp (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂))) :
          CExpr S) = true := hl
      rw [ProbeWords] at hp
      simp only [hloc, hst, Bool.false_eq_true, ↓reduceIte] at hp
      intro E ps hE
      obtain ⟨u, v, w, e, e', pf, pg, hf, -, -, -⟩ := expandVars_comp_inv hE
      obtain ⟨h₁, h₂⟩ := hstrip l s t w₁ w₂ C hl hp.1 hf
      exact outLettersC_comp (outLettersC_tensor (outLettersC_identity h₁)
        (outLettersC_tensor (ih hL.2.2.1 hp.2) (outLettersC_identity h₂))) hE
  | leaf hl => exact outLettersC_table fun y hy => hZ _ (hL hl) y hy
  | decLeaf hl => exact outLettersC_comp (outLettersC_table fun y hy => hZ _ (hL.2 hl) y hy)

end Enlarged

/-! ## The nodes met by the walk of an island core -/

section Walk

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram) (P : Fin n → Prop)
  (closeL localL stripL leafL : ℕ → Bool) (Zs : List Word)

/-- **The nodes met by the walk of an island core with the letters of their outer words** (Lemma 14.37): a node of the
enlarged form whose leaves read words of `Zs` with the outer words of its word subdivisions, the tensor product of the
outer identities around the child of a word subdivision or of the child and the right outer identity, with the
letters of these identities satisfying the condition, or a node without arms; each with an expansion. -/
def CoreOutAt (c : CExpr S) : Prop :=
  (∃ E ps, CExpr.expandVars X ws c = some (E, ps)) ∧
    ((EnlargedC localL stripL leafL c ∧ LeafNodesAt leafL Zs ws c ∧
        ProbeWords ws (isLocalC closeL localL) (isStripC stripL) c) ∨
      (∃ w₁ C w₂, c = .tensor (.identity w₁) (.tensor C (.identity w₂)) ∧ EnlargedC localL stripL leafL C ∧
        LeafNodesAt leafL Zs ws C ∧ ProbeWords ws (isLocalC closeL localL) (isStripC stripL) C ∧
        (∀ y ∈ portWordAt ws w₁, P (X.letterOf y)) ∧ ∀ y ∈ portWordAt ws w₂, P (X.letterOf y)) ∨
      (∃ C w₂, c = .tensor C (.identity w₂) ∧ EnlargedC localL stripL leafL C ∧ LeafNodesAt leafL Zs ws C ∧
        ProbeWords ws (isLocalC closeL localL) (isStripC stripL) C ∧ ∀ y ∈ portWordAt ws w₂, P (X.letterOf y)) ∨
      ((∀ f g, c ≠ .comp f g) ∧ ∀ f g, c ≠ .tensor f g))

variable {X ws P closeL localL stripL leafL Zs}

/-- The output word at an atom. -/
theorem coreOutAt_atom {c : CExpr S} (hE : ∃ E ps, CExpr.expandVars X ws c = some (E, ps))
    (h₁ : ∀ f g, c ≠ .comp f g) (h₂ : ∀ f g, c ≠ .tensor f g) :
    CoreOutAt X ws P closeL localL stripL leafL Zs c :=
  ⟨hE, Or.inr (Or.inr (Or.inr ⟨h₁, h₂⟩))⟩

/-- The arms of an expandable composite are expandable. -/
theorem expands_comp_arms {f g : CExpr S} (h : ∃ E ps, CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    (∃ E ps, CExpr.expandVars X ws f = some (E, ps)) ∧ ∃ E ps, CExpr.expandVars X ws g = some (E, ps) := by
  obtain ⟨E, ps, hE⟩ := h
  obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv hE
  exact ⟨⟨_, _, hf⟩, ⟨_, _, hg⟩⟩

/-- The arms of an expandable tensor product are expandable. -/
theorem expands_tensor_arms {f g : CExpr S} (h : ∃ E ps, CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    (∃ E ps, CExpr.expandVars X ws f = some (E, ps)) ∧ ∃ E ps, CExpr.expandVars X ws g = some (E, ps) := by
  obtain ⟨E, ps, hE⟩ := h
  obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv hE
  exact ⟨⟨_, _, hf⟩, ⟨_, _, hg⟩⟩

/-- The output word of the left arm of a composite. -/
theorem coreOutAt_compL {f g : CExpr S} (hi : isLeafC leafL (.comp f g) = false)
    (h : CoreOutAt X ws P closeL localL stripL leafL Zs (.comp f g)) :
    CoreOutAt X ws P closeL localL stripL leafL Zs f := by
  obtain ⟨hE, h⟩ := h
  have hEf := (expands_comp_arms hE).1
  rcases h with ⟨hc, -, -⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨h₁, -⟩
  · cases hc with
    | node _ _ => exact coreOutAt_atom hEf (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    | strip _ _ => exact coreOutAt_atom hEf (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hi
  · cases he
  · cases he
  · exact absurd rfl (h₁ f g)

/-- The output word of the right arm of a composite. -/
theorem coreOutAt_compR (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hstrip : StripOuterLetters X ws P stripL) {f g : CExpr S} (hi : isLeafC leafL (.comp f g) = false)
    (h : CoreOutAt X ws P closeL localL stripL leafL Zs (.comp f g)) :
    CoreOutAt X ws P closeL localL stripL leafL Zs g := by
  obtain ⟨hE, h⟩ := h
  have hEg := (expands_comp_arms hE).2
  rcases h with ⟨hc, hL, hp⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩ | ⟨h₁, -⟩
  · cases hc with
    | @node l a b g hl hg =>
        rw [ProbeWords.eq_def] at hp
        simp only [isLocalC, hl, Bool.or_true, ↓reduceIte] at hp
        exact ⟨hEg, Or.inl ⟨hg, hL.2, hp⟩⟩
    | @strip l a b w₁ w₂ C hl hC =>
        have hloc : isLocalC closeL localL (.table l a b : CExpr S) = false := by
          simp [isLocalC, (hdisj l hl).1, (hdisj l hl).2]
        have hst : isStripC stripL (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) :
            CExpr S) = true := hl
        rw [ProbeWords] at hp
        simp only [hloc, hst, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨E, ps, hE'⟩ := (expands_comp_arms hE).1
        obtain ⟨h₁, h₂⟩ := hstrip l a b w₁ w₂ C hl hp.1 hE'
        exact ⟨hEg, Or.inr (Or.inl ⟨w₁, C, w₂, rfl, hC, hL.2.2.1, hp.2, h₁, h₂⟩)⟩
    | decLeaf hl => simp [isLeafC, decoderExpr, hl] at hi
  · cases he
  · cases he
  · exact absurd rfl (h₁ f g)

/-- The output word condition of a tensor product holds for its left arm. -/
theorem coreOutAt_tensorL {f g : CExpr S} (h : CoreOutAt X ws P closeL localL stripL leafL Zs (.tensor f g)) :
    CoreOutAt X ws P closeL localL stripL leafL Zs f := by
  obtain ⟨hE, h⟩ := h
  have hEf := (expands_tensor_arms hE).1
  rcases h with ⟨hc, hL, hp⟩ | ⟨w₁, C, w₂, he, -⟩ | ⟨C, w₂, he, hC, hLC, hpC, -⟩ | ⟨-, h₂⟩
  · cases hc with
    | tensor hf _ => exact ⟨hEf, Or.inl ⟨hf, hL.1, hp.1⟩⟩
  · cases he
    exact coreOutAt_atom hEf (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · cases he
    exact ⟨hEf, Or.inl ⟨hC, hLC, hpC⟩⟩
  · exact absurd rfl (h₂ f g)

/-- The output word condition of a tensor product holds for its right arm. -/
theorem coreOutAt_tensorR {f g : CExpr S} (h : CoreOutAt X ws P closeL localL stripL leafL Zs (.tensor f g)) :
    CoreOutAt X ws P closeL localL stripL leafL Zs g := by
  obtain ⟨hE, h⟩ := h
  have hEg := (expands_tensor_arms hE).2
  rcases h with ⟨hc, hL, hp⟩ | ⟨w₁, C, w₂, he, hC, hLC, hpC, -, h₂⟩ | ⟨C, w₂, he, -⟩ | ⟨-, h₂⟩
  · cases hc with
    | tensor _ hg => exact ⟨hEg, Or.inl ⟨hg, hL.2, hp.2⟩⟩
  · cases he
    exact ⟨hEg, Or.inr (Or.inr (Or.inl ⟨C, w₂, rfl, hC, hLC, hpC, h₂⟩))⟩
  · cases he
    exact coreOutAt_atom hEg (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · exact absurd rfl (h₂ f g)

/-- **The output letters of a tensor product met by the walk of a core satisfy the condition** (Lemma 14.37): of a
tensor product of nodes of the enlarged form by `enlargedC_outLetters`, of the tensor products around the child of a
word subdivision from those of the child and the letters of the outer identities. -/
theorem coreOutAt_tensor_outLetters (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, P (X.letterOf y)) (hstrip : StripOuterLetters X ws P stripL) {f g : CExpr S}
    (h : CoreOutAt X ws P closeL localL stripL leafL Zs (.tensor f g)) : OutLettersC X ws P (.tensor f g) := by
  rcases h.2 with ⟨hc, hL, hp⟩ | ⟨w₁, C, w₂, he, hC, hLC, hpC, h₁, h₂⟩ | ⟨C, w₂, he, hC, hLC, hpC, h₂⟩ | ⟨-, h₂⟩
  · exact enlargedC_outLetters hdisj hZ hstrip hc hL hp
  · rw [he]
    exact outLettersC_tensor (outLettersC_identity h₁)
      (outLettersC_tensor (enlargedC_outLetters hdisj hZ hstrip hC hLC hpC) (outLettersC_identity h₂))
  · rw [he]
    exact outLettersC_tensor (enlargedC_outLetters hdisj hZ hstrip hC hLC hpC) (outLettersC_identity h₂)
  · exact absurd rfl (h₂ f g)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {nC : ℕ}
  {carries : Fin S.coupons → Bool}

/-- **Every visit of the walk of an island core meets a node with the letters of its outer words** (Lemma 14.37), from
the enlarged root with an expansion, whose leaves read words of `Zs` and which has the outer words of its word
subdivisions. -/
theorem coreOutAt_reachedAt (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hstrip : StripOuterLetters X ws P stripL) {v : CoreVisit.Of Wk} {cl U : CExpr S}
    (hU : EnlargedC localL stripL leafL U) (hUE : ∃ E ps, CExpr.expandVars X ws U = some (E, ps))
    (hL : LeafNodesAt leafL Zs ws U) (hp : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) U) {tq β : ℕ}
    {p : CoreVisit.Of Wk × ℕ × ℕ} (h : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) p) :
    CoreOutAt X ws P closeL localL stripL leafL Zs p.1.row.node := by
  induction h with
  | root => exact ⟨hUE, Or.inl ⟨hU, hL, hp⟩⟩
  | @compL p f g _ hc hni ih =>
      show CoreOutAt X ws P closeL localL stripL leafL Zs f
      exact coreOutAt_compL (Bool.or_eq_false_iff.mp hni).1 (hc ▸ ih)
  | @compR p f g _ hc hni ih =>
      show CoreOutAt X ws P closeL localL stripL leafL Zs g
      exact coreOutAt_compR hdisj hstrip (Bool.or_eq_false_iff.mp hni).1 (hc ▸ ih)
  | @tensorL p f g _ hc ih =>
      show CoreOutAt X ws P closeL localL stripL leafL Zs f
      exact coreOutAt_tensorL (hc ▸ ih)
  | @tensorR p f g _ hc ih =>
      show CoreOutAt X ws P closeL localL stripL leafL Zs g
      exact coreOutAt_tensorR (hc ▸ ih)

/-- **The output letters of every tensor product of the walk of an island core satisfy a condition**
(Lemmas 14.36 and 14.37) when the leaves of the core read words of `Zs` whose letters satisfy it and
the outer words of its word
subdivisions do: the premise `hLt` of the recursion of the output classes over the walk of the core. -/
theorem coreTensor_outLetters (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hZ : ∀ Z ∈ Zs, ∀ y ∈ Z, P (X.letterOf y)) (hstrip : StripOuterLetters X ws P stripL) {v : CoreVisit.Of Wk}
    {cl U : CExpr S} (hU : EnlargedC localL stripL leafL U) (hUE : ∃ E ps, CExpr.expandVars X ws U = some (E, ps))
    (hL : LeafNodesAt leafL Zs ws U) (hp : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) U) {tq β : ℕ} :
    ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .tensor f g → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
        CExpr.expandVars X ws w.row.node = some (E, ps) → ∀ a ∈ E.2.1, P a := by
  intro w tv st f g h hn E ps hE
  have ho := coreOutAt_reachedAt (P := P) (Zs := Zs) hdisj hstrip hU hUE hL hp h
  simp only [hn] at ho hE
  exact coreOutAt_tensor_outLetters hdisj hZ hstrip ho hE

end Walk

end SymPlGH.Evaluation.Odd.Record
