module

public import SymPlGH.Decision.Compile.Bal.OddCol.ReadTab

/-!
# Programs of bounded size from generating expressions

Lemma 43.2 (decoding a member gives a generated map) with Theorem 45.2:
the witness of a membership is a generated expression of bounded size, written in the grading part as a program of
operations (`GOp`: kind, slot, letter list). A generating expression of size `n` in listed generators gives the zero
map or a program of at most `n` operations whose operations are bounded (`exists_progWB`):

* the kinds are at most `8`, the slots are generator indices or scalar slots after the base, below
  `|Gs| + base + n` (`OpLe`);
* the letter lists are those of the words of the expression. Let `g ≥ 1` bound the letter lists of the generators
  (the unit has one letter). Along an expression of size `m` without zero leaves between words `X` and `Y`, the
  lengths of the letter lists of `X` and `Y` differ by at most `m g`, and every word of the expression has at most
  `min(|X|, |Y|) + m g` letters: at a composite `X → Y → Z` of sizes `m₁`, `m₂` the middle word has at most
  `min(|X| + m₁ g, |Z| + m₂ g)` letters, and the zero leaves are pruned since a composite, a tensor product, an
  adjoint or a multiple of zero is zero and a sum with a zero summand is the other summand;
* the codes of the letter lists are those of the realized words.

`ProgWB` is `ProgW` with these bounds on the operations.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v u' v'

/-! ### Bounded operations -/

/-- **An operation within bounds**: kind at most `8`, slot below `M`, letter list of at most `L` codes, each code at
most `cb`. -/
def OpLe (M L cb : ℕ) (op : GOp) : Prop :=
  op.1 ≤ 8 ∧ op.2.1 < M ∧ op.2.2.length ≤ L ∧ ∀ x ∈ op.2.2, x ≤ cb

/-- The operation bound `OpLe` is monotone in `M` and `L`. -/
theorem opLe_mono {M M' L L' cb : ℕ} {op : GOp} (h : OpLe M L cb op) (hM : M ≤ M') (hL : L ≤ L') :
    OpLe M' L' cb op :=
  ⟨h.1, lt_of_lt_of_le h.2.1 hM, h.2.2.1.trans hL, h.2.2.2⟩

/-- An operation with kind at most eight, slot below `M` and a short list of bounded codes is
    within the bounds. -/
theorem opLe_mk {M L cb k s : ℕ} {l : List ℕ} (hk : k ≤ 8) (hs : s < M) (hl : l.length ≤ L)
    (hc : ∀ x ∈ l, x ≤ cb) : OpLe M L cb (k, s, l) :=
  ⟨hk, hs, hl, hc⟩

/-- A step operation with no arguments is within the bounds. -/
theorem opLe_step {M L cb k : ℕ} (hk : k ≤ 8) (hM : 0 < M) : OpLe M L cb (k, 0, []) :=
  opLe_mk hk hM (by simp) (by simp)

section Prog

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K'] {dK' : MonoidalDagger K'}
  {W : Λ ⊕ κ → K'} (Φ : WordFunctor d dK' (gl R D) W) (r : FlatCat dK')
  (Gs : List (Σ X Y : Word (Λ ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))

/-- The number of letters of the letter list of a realized word. -/
abbrev olLen (W : Λ ⊕ κ → K') (r : FlatCat dK') (X : Word (Λ ⊕ κ)) : ℕ := (r.ol (real W X)).length

/-- The opened length of a tensor word is the sum of the opened lengths. -/
theorem olLen_tensor (X Y : Word (Λ ⊕ κ)) : olLen W r (.tensor X Y) = olLen W r X + olLen W r Y := by
  show (r.ol (real W X ⊗ real W Y)).length = _
  rw [r.ol_tensor, List.length_append]

/-- The opened length of the empty word is one. -/
theorem olLen_empty : olLen W r (.empty : Word (Λ ⊕ κ)) = 1 := by
  show (r.ol (𝟙_ K')).length = 1
  rw [r.ol_unit]
  rfl

/-- **A program of at most `n` bounded operations, fixed before the shape**: scalars, and for every base a program of
operations within `OpLe (|Gs| + base + n) L cb` reading the image of the map at every shape with the facts for the
programs whose slots after the base hold the scalars. -/
def ProgWB (n L cb : ℕ) {X Y : Word (Λ ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) : Prop :=
  ∃ cs : List ℂ, cs.length ≤ n ∧ ∀ base : ℕ, ∃ ops : List GOp, ops.length ≤ n ∧
    (∀ op ∈ ops, OpLe (Gs.length + base + n) L cb op) ∧
    ∀ (S : Shape) (A : ℕ → FM) (V : LTab) (N : ℕ), ProgEnv Φ r Gs S A V N → ScalarsAt S A base cs →
      ProgRd r S A V ops (Φ.map f)

variable {Φ r Gs}

/-- The program bound `ProgWB` is monotone in its length and size bounds. -/
theorem ProgWB.mono {m n L L' cb : ℕ} {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (h : ProgWB Φ r Gs m L cb f) (hmn : m ≤ n) (hL : L ≤ L') : ProgWB Φ r Gs n L' cb f := by
  obtain ⟨cs, hl, h₁⟩ := h
  refine ⟨cs, by omega, fun base => ?_⟩
  obtain ⟨ops, ho, hb, p⟩ := h₁ base
  exact ⟨ops, by omega, fun op hop => opLe_mono (hb op hop) (by omega) hL, p⟩

/-- A bounded program is a program. -/
theorem ProgWB.prog_w {n L cb : ℕ} {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (h : ProgWB Φ r Gs n L cb f) : ProgW Φ r Gs n f := by
  obtain ⟨cs, hl, h₁⟩ := h
  refine ⟨cs, hl, fun base => ?_⟩
  obtain ⟨ops, ho, -, p⟩ := h₁ base
  exact ⟨ops, ho, p⟩

/-- The bounds of a combination of two bounded programs, the second at the base after the scalars of the first,
followed by one step. -/
theorem opLe_append₃ {base n₁ n₂ L₁ L₂ L cb k : ℕ} {cs₁ : List ℂ} (hcs : cs₁.length ≤ n₁) (hk : k ≤ 8)
    {ops₁ ops₂ : List GOp} (h₁ : ∀ op ∈ ops₁, OpLe (Gs.length + base + n₁) L₁ cb op)
    (h₂ : ∀ op ∈ ops₂, OpLe (Gs.length + (base + cs₁.length) + n₂) L₂ cb op) (hL₁ : L₁ ≤ L) (hL₂ : L₂ ≤ L) :
    ∀ op ∈ ops₁ ++ ops₂ ++ [(k, 0, [])], OpLe (Gs.length + base + (n₁ + n₂ + 1)) L cb op := by
  intro op hop
  simp only [List.mem_append, List.mem_singleton] at hop
  rcases hop with (hop | hop) | rfl
  · exact opLe_mono (h₁ op hop) (by omega) hL₁
  · exact opLe_mono (h₂ op hop) (by omega) hL₂
  · exact opLe_step hk (by omega)

variable (Φ r Gs)

/-- **A generating expression of size `n` in listed generators gives the zero map or a bounded program**: the letter
lists of the source and the target differ by at most `n g`, and there is a program of at most `n` operations within
`OpLe (|Gs| + base + n) (min(|X|, |Y|) + n g) cb`, where `g ≥ 1` bounds the letter lists of the listed generators and
`cb` the codes of the realized words. -/
theorem exists_progWB {g cb : ℕ} (hg1 : 1 ≤ g)
    (hgen : ∀ i (hi : i < Gs.length), olLen W r Gs[i].1 ≤ g ∧ olLen W r Gs[i].2.1 ≤ g)
    (hcb : ∀ (X : Word (Λ ⊕ κ)), ∀ x ∈ r.ol (real W X), x ≤ cb)
    {n : ℕ} {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (h : GenN d R D (listedGens Gs) n f) :
    f = 0 ∨ (olLen W r Y ≤ olLen W r X + n * g ∧ olLen W r X ≤ olLen W r Y + n * g ∧
      ProgWB Φ r Gs n (min (olLen W r X) (olLen W r Y) + n * g) cb f) := by
  induction h with
  | @gen X Y f hf =>
    right
    obtain ⟨i, hi, he⟩ := hf
    have e1 : Gs[i].1 = X := congrArg Sigma.fst he
    have e2 : Gs[i].2.1 = Y := congrArg (fun e => e.2.1) he
    obtain ⟨h1, h2⟩ := hgen i hi
    rw [e1] at h1
    rw [e2] at h2
    refine ⟨by omega, by omega, [], by simp, fun base => ⟨[(0, i, [])], by simp, ?_, fun S A V N E _ st => ?_⟩⟩
    · intro op hop
      rw [List.mem_singleton] at hop
      subst hop
      exact opLe_mk (by norm_num) (by omega) (by simp) (by simp)
    · obtain ⟨hlt, hrd⟩ := E.gen i hi
      rw [he] at hrd
      exact ⟨_, by simp [gStep, hlt], hrd⟩
  | id X =>
    right
    refine ⟨by omega, by omega, [], by simp, fun _ => ⟨[(1, 0, r.ol (real W X))], by simp, ?_,
      fun S A V N E _ st => ?_⟩⟩
    · intro op hop
      rw [List.mem_singleton] at hop
      subst hop
      refine opLe_mk (by norm_num) (by omega) ?_ (hcb X)
      show olLen W r X ≤ min (olLen W r X) (olLen W r X) + 1 * g
      omega
    · refine ⟨V.tid (r.ol (real W X)), by simp [gStep, E.good X], ?_⟩
      rw [Φ.map_id]
      exact Reads.tid E.hV (E.goodOb X)
  | assoc X Y Z =>
    right
    have hs : olLen W r (.tensor (.tensor X Y) Z) = olLen W r (.tensor X (.tensor Y Z)) := by
      rw [olLen_tensor, olLen_tensor, olLen_tensor, olLen_tensor]
      omega
    refine ⟨by omega, by omega, [], by simp, fun _ => ⟨[(1, 0, r.ol (real W (.tensor (.tensor X Y) Z)))], by simp, ?_,
      fun S A V N E _ st => ?_⟩⟩
    · intro op hop
      rw [List.mem_singleton] at hop
      subst hop
      refine opLe_mk (by norm_num) (by omega) ?_ (hcb _)
      show olLen W r (.tensor (.tensor X Y) Z) ≤ _
      omega
    · refine ⟨V.tid (r.ol (real W (.tensor (.tensor X Y) Z))), by simp [gStep, E.good], ?_⟩
      rw [Φ.map_associator]
      exact Reads.triv' E.hV (E.goodOb _) rfl (FlatCat.triv_assoc _ _ _)
  | leftUnitor X =>
    right
    have hs : olLen W r (.tensor .empty X) = 1 + olLen W r X := by
      rw [olLen_tensor, olLen_empty]
    refine ⟨by omega, by omega, [], by simp, fun _ => ⟨[(7, 0, r.ol (real W X))], by simp, ?_,
      fun S A V N E _ st => ?_⟩⟩
    · intro op hop
      rw [List.mem_singleton] at hop
      subst hop
      refine opLe_mk (by norm_num) (by omega) ?_ (hcb X)
      show olLen W r X ≤ _
      omega
    · refine ⟨V.tlam (r.ol (real W X)), by simp [gStep, E.good X], ?_⟩
      rw [Φ.map_leftUnitor]
      exact Reads.tlam E.hV (E.goodOb X)
  | rightUnitor X =>
    right
    have hs : olLen W r (.tensor X .empty) = olLen W r X + 1 := by
      rw [olLen_tensor, olLen_empty]
    refine ⟨by omega, by omega, [], by simp, fun _ => ⟨[(8, 0, r.ol (real W X))], by simp, ?_,
      fun S A V N E _ st => ?_⟩⟩
    · intro op hop
      rw [List.mem_singleton] at hop
      subst hop
      refine opLe_mk (by norm_num) (by omega) ?_ (hcb X)
      show olLen W r X ≤ _
      omega
    · refine ⟨V.trho (r.ol (real W X)), by simp [gStep, E.good X], ?_⟩
      rw [Φ.map_rightUnitor]
      exact Reads.trho E.hV (E.goodOb X)
  | zero => exact Or.inl rfl
  | @comp m n X Y Z f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with h0 | ⟨b₁, b₁', cs₁, hl₁, h₁⟩
    · exact Or.inl (by rw [h0, Limits.zero_comp])
    rcases ih₂ with h0 | ⟨b₂, b₂', cs₂, hl₂, h₂⟩
    · exact Or.inl (by rw [h0, Limits.comp_zero])
    right
    have e : (m + n + 1) * g = m * g + n * g + g := by ring
    refine ⟨by omega, by omega, cs₁ ++ cs₂, by simp; omega, fun base => ?_⟩
    obtain ⟨ops₁, ho₁, hb₁, p₁⟩ := h₁ base
    obtain ⟨ops₂, ho₂, hb₂, p₂⟩ := h₂ (base + cs₁.length)
    refine ⟨ops₁ ++ ops₂ ++ [(2, 0, [])], by simp; omega,
      opLe_append₃ hl₁ (by norm_num) hb₁ hb₂ (by omega) (by omega), fun S A V N E hsc st => ?_⟩
    obtain ⟨t₁, e₁, r₁⟩ := p₁ S A V N E (scalarsAt_left hsc) st
    obtain ⟨t₂, e₂, r₂⟩ := p₂ S A V N E (scalarsAt_right hsc) (t₁ :: st)
    refine ⟨tcomp t₁ t₂, ?_, ?_⟩
    · rw [List.foldl_append, foldl_append_some _ _ _ _ _ e₁, e₂]
      simp [gStep, r₁.2.1, r₂.1]
    · rw [Φ.map_comp]
      exact Reads.tcomp r₁ r₂
  | @tensor m n X Y X' Y' f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with h0 | ⟨b₁, b₁', cs₁, hl₁, h₁⟩
    · exact Or.inl (by rw [h0, MonoidalPreadditive.zero_tensor])
    rcases ih₂ with h0 | ⟨b₂, b₂', cs₂, hl₂, h₂⟩
    · exact Or.inl (by rw [h0, MonoidalPreadditive.tensor_zero])
    right
    have e : (m + n + 1) * g = m * g + n * g + g := by ring
    have hX := olLen_tensor (W := W) r X X'
    have hY := olLen_tensor (W := W) r Y Y'
    refine ⟨by omega, by omega, cs₁ ++ cs₂, by simp; omega, fun base => ?_⟩
    obtain ⟨ops₁, ho₁, hb₁, p₁⟩ := h₁ base
    obtain ⟨ops₂, ho₂, hb₂, p₂⟩ := h₂ (base + cs₁.length)
    refine ⟨ops₁ ++ ops₂ ++ [(3, 0, [])], by simp; omega,
      opLe_append₃ hl₁ (by norm_num) hb₁ hb₂ (by omega) (by omega), fun S A V N E hsc st => ?_⟩
    obtain ⟨t₁, e₁, r₁⟩ := p₁ S A V N E (scalarsAt_left hsc) st
    obtain ⟨t₂, e₂, r₂⟩ := p₂ S A V N E (scalarsAt_right hsc) (t₁ :: st)
    refine ⟨V.ttens t₁ t₂, ?_, ?_⟩
    · rw [List.foldl_append, foldl_append_some _ _ _ _ _ e₁, e₂]
      simp [gStep]
    · rw [Φ.map_tensor]
      exact Reads.ttens E.hV r₁ r₂ (E.goodOb Y) (E.goodOb Y')
  | @adjoint n X Y f₁ _ ih =>
    rcases ih with h0 | ⟨b₁, b₁', cs, hl, h₁⟩
    · exact Or.inl (by rw [h0, map_zero])
    right
    have e : (n + 1) * g = n * g + g := by ring
    refine ⟨by omega, by omega, cs, by omega, fun base => ?_⟩
    obtain ⟨ops, ho, hb, p⟩ := h₁ base
    refine ⟨ops ++ [(4, 0, [])], by simp; omega, ?_, fun S A V N E hsc st => ?_⟩
    · intro op hop
      simp only [List.mem_append, List.mem_singleton] at hop
      rcases hop with hop | rfl
      · exact opLe_mono (hb op hop) (by omega) (by omega)
      · exact opLe_step (by norm_num) (by omega)
    obtain ⟨t, e₁, r₁⟩ := p S A V N E hsc st
    refine ⟨tadj t, ?_, ?_⟩
    · rw [foldl_append_some _ _ _ _ _ e₁]
      simp [gStep]
    · rw [Φ.map_adjoint]
      exact Reads.tadj r₁
  | @add m n X Y f₁ f₂ _ _ ih₁ ih₂ =>
    have e : (m + n + 1) * g = m * g + n * g + g := by ring
    rcases ih₁ with h0 | ⟨b₁, b₁', h₁'⟩
    · rw [h0, zero_add]
      exact ih₂.imp_right fun ⟨b₂, b₂', h₂'⟩ => ⟨by omega, by omega, h₂'.mono (by omega) (by omega)⟩
    rcases ih₂ with h0 | ⟨b₂, b₂', h₂'⟩
    · rw [h0, add_zero]
      exact Or.inr ⟨by omega, by omega, h₁'.mono (by omega) (by omega)⟩
    obtain ⟨cs₁, hl₁, h₁⟩ := h₁'
    obtain ⟨cs₂, hl₂, h₂⟩ := h₂'
    right
    refine ⟨by omega, by omega, cs₁ ++ cs₂, by simp; omega, fun base => ?_⟩
    obtain ⟨ops₁, ho₁, hb₁, p₁⟩ := h₁ base
    obtain ⟨ops₂, ho₂, hb₂, p₂⟩ := h₂ (base + cs₁.length)
    refine ⟨ops₁ ++ ops₂ ++ [(6, 0, [])], by simp; omega,
      opLe_append₃ hl₁ (by norm_num) hb₁ hb₂ (by omega) (by omega), fun S A V N E hsc st => ?_⟩
    obtain ⟨t₁, e₁, r₁⟩ := p₁ S A V N E (scalarsAt_left hsc) st
    obtain ⟨t₂, e₂, r₂⟩ := p₂ S A V N E (scalarsAt_right hsc) (t₁ :: st)
    refine ⟨(t₁.1, t₁.2.1, t₁.2.2 ++ t₂.2.2 ++ [(5, 0, 0)]), ?_, r₁.1, r₁.2.1, ?_⟩
    · rw [List.foldl_append, foldl_append_some _ _ _ _ _ e₁, e₂]
      simp [gStep, r₁.1, r₁.2.1, r₂.1, r₂.2.1]
    · rw [map_add, r.read_add]
      have hp := pushes_add r₁.2.2 r₂.2.2
      rwa [fbox_of_boxed ((r.boxed _).add (r.boxed _))] at hp
  | @smul n c X Y f₁ _ ih =>
    rcases ih with h0 | ⟨b₁, b₁', cs, hl, h₁⟩
    · exact Or.inl (by rw [h0, smul_zero])
    right
    have e : (n + 1) * g = n * g + g := by ring
    refine ⟨by omega, by omega, cs ++ [c], by simp; omega, fun base => ?_⟩
    obtain ⟨ops, ho, hb, p⟩ := h₁ base
    refine ⟨ops ++ [(5, base + cs.length, [])], by simp; omega, ?_, fun S A V N E hsc st => ?_⟩
    · intro op hop
      simp only [List.mem_append, List.mem_singleton] at hop
      rcases hop with hop | rfl
      · exact opLe_mono (hb op hop) (by omega) (by omega)
      · exact opLe_mk (by norm_num) (by omega) (by simp) (by simp)
    obtain ⟨t, e₁, r₁⟩ := p S A V N E (scalarsAt_left hsc) st
    obtain ⟨hr, hc, hm⟩ := hsc cs.length (by simp)
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at hm
    refine ⟨tsmul (base + cs.length) t, ?_, ?_⟩
    · rw [foldl_append_some _ _ _ _ _ e₁]
      simp [gStep, hr, hc]
    · rw [map_smul]
      exact Reads.tsmul hr hc (by rw [hm]; rfl) r₁
  | @mono m n X Y f _ hmn ih =>
    have e : m * g ≤ n * g := Nat.mul_le_mul_right g hmn
    exact ih.imp_right fun ⟨b₁, b₁', h₁⟩ => ⟨by omega, by omega, h₁.mono hmn (by omega)⟩

end Prog

end SymPlGH.Decision.Compile.Bal.OddCol
