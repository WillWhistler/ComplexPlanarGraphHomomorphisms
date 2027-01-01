module

public import SymPlGH.Hardness.Ordinary.BalancedLibrary
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import SymPlGH.Problem.ExposedTernaryAdjacentDressing
public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives

/-!
# Theorem 28.6: the library of block-local physical values

See Theorem 28.6: every port is joined to its variable by `P₀`, and in the
sectors of each occurrence `E` is put between cyclically consecutive
variables, so that all variables share the root block.

Physical labels `M` live on colours `C`; some colours are rows carrying a
block (`rowBlock`), and the rows of the block `l₀` are numbered by `κ`
onto a finite set `X` with fibres of one size `N`. A physical boundary value
is *block-local* if it vanishes unless all its legs are rows of one common
block. The library `blockLib` on `X` holds the tensors `T` that, on legs in
the block `l₀`, are a constant times a block-local value of a balanced
ordered drawing over `M` (`blockValues`). It is closed under the seam
contraction, reflection and rotation of legs (`blockLib`): a seam keeps
the sum inside the block by block-locality, and a juxtaposition joins the
two adjacent legs of its parts by the block tie `E` drawn in the outer face
(`OrderedBoundaryDrawing.addAdjacentEdge`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.PumpCtor

open PlanarHom SymPlGH SymPlGH.Hardness.Ordinary
open scoped BigOperators Classical

/-- **The setting of the block library**: physical labels on `C`, the
block of the rows, the numbering of the rows of the block `l₀` with fibres
of size `N`, a cup label (the label tie `P₀`) and a tie label (the block
tie `E`). -/
structure BlockSetting (C X ι K : Type) [Fintype C] [Fintype X] [Field K] where
  b : ℕ
  M : Fin b → Matrix C C K
  rowBlock : C → Option ι
  κ : C → X
  l₀ : ι
  N : ℕ
  N_pos : 0 < N
  fibre : ∀ z : X, (Finset.univ.filter fun x => rowBlock x = some l₀ ∧ κ x = z).card = N
  cup : Fin b
  cup_local : ∀ x y, M cup x y ≠ 0 → rowBlock x = rowBlock y ∧ rowBlock x ≠ none
  cup_read : ∀ x y, rowBlock x = some l₀ → rowBlock y = some l₀ →
    M cup x y = if κ x = κ y then 1 else 0
  cup_bool : ∀ x y, M cup x y = 0 ∨ M cup x y = 1
  cup_symm : ∀ x y, M cup x y = M cup y x
  tie : Fin b
  tie_local : ∀ x y, rowBlock x ≠ none → rowBlock y ≠ none → M tie x y ≠ 0 →
    rowBlock x = rowBlock y
  tie_read : ∀ x y, rowBlock x = some l₀ → rowBlock y = some l₀ → M tie x y = 1

variable {C X ι K : Type} [Fintype C] [Fintype X] [Field K] (B : BlockSetting C X ι K)

namespace BlockSetting

/-- The balanced boundary values over the labels, with all charges zero. -/
abbrev PL (n : ℕ) : Set ((Fin n → C) → K) := balancedBoundaryValues B.M (fun _ => 0) n

/-- A physical value vanishing unless all its legs are rows of one block. -/
def BlockLocal {n : ℕ} (T : (Fin n → C) → K) : Prop :=
  ∀ y, T y ≠ 0 → ∀ p p', B.rowBlock (y p) = B.rowBlock (y p') ∧ B.rowBlock (y p) ≠ none

/-- A tensor on `X` read by a physical value on the legs of the block `l₀`. -/
def Faithful {n : ℕ} (T : (Fin n → X) → K) (c : K) (Tp : (Fin n → C) → K) : Prop :=
  ∀ y : Fin n → C, (∀ p, B.rowBlock (y p) = some B.l₀) → T (B.κ ∘ y) = c * Tp y

/-- **The values of the block library.** -/
def blockValues (n : ℕ) : Set ((Fin n → X) → K) :=
  {T | ∃ c Tp, Tp ∈ B.PL n ∧ B.BlockLocal Tp ∧ B.Faithful T c Tp}

/-- The boundary value of any ordered drawing is balanced for zero charges. -/
theorem mem_PL_of_drawing {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (kind : E → Fin B.b) (D : OrderedBoundaryDrawing G) :
    boundaryGraphValue G (fun ε => B.M (kind ε)) (fun _ => 1) ∈ B.PL n :=
  ⟨V, E, inferInstance, inferInstance, G, kind, ⟨D⟩, fun x => by
    simp [MultiGraph.tallyU_eq_add], rfl⟩

/-- A balanced value times a label between two consecutive legs is balanced. -/
theorem mul_adjacent_mem {n : ℕ} {f : (Fin n → C) → K} (hf : f ∈ B.PL n) (i : Fin (n - 1))
    (j : Fin B.b) :
    (fun pins => f pins * B.M j (pins (Fisher.pathSource i)) (pins (Fisher.pathTarget i))) ∈ B.PL n := by
  obtain ⟨V, E, _, _, G, kind, ⟨D⟩, -, rfl⟩ := hf
  have h := B.mem_PL_of_drawing (G.withEdge (.inl (Fisher.pathSource i)) (.inl (Fisher.pathTarget i)))
    (Sum.elim kind (fun _ => j)) (D.addAdjacentEdge i)
  have e : (fun ε => B.M (Sum.elim kind (fun _ : Unit => j) ε)) =
      Sum.elim (fun ε => B.M (kind ε)) (fun _ => B.M j) := by
    funext ε; rcases ε <;> rfl
  rw [e] at h
  convert h using 1
  funext pins
  rw [boundaryGraphValue_addAdjacentEdge]

/-- The single cup edge. -/
def cupValue : (Fin 2 → C) → K := fun p => B.M B.cup (p 0) (p 1)

/-- The cup value lies in the block-local library. -/
theorem cupValue_mem : B.cupValue ∈ B.PL 2 := by
  have h := B.mem_PL_of_drawing boundaryEdgeGraph (fun _ => B.cup) boundaryEdgeOrderedDrawing
  convert h using 1
  funext p
  rw [boundaryGraphValue_boundaryEdge]
  rfl

section Seam

variable [CharZero K]

/-- Summing a function of the numbering over the rows of the block `l₀`
counts every point of `X` with the fibre size. -/
theorem sum_block_lift {b' : ℕ} (F : (Fin b' → X) → K) :
    (∑ z : Fin b' → C, if ∀ j, B.rowBlock (z j) = some B.l₀ then F (B.κ ∘ z) else 0) =
      (B.N : K) ^ b' * ∑ z', F z' := by
  have h1 : ∀ z : Fin b' → C, (if ∀ j, B.rowBlock (z j) = some B.l₀ then F (B.κ ∘ z) else 0) =
      ∑ z' : Fin b' → X, (∏ j, if B.rowBlock (z j) = some B.l₀ ∧ B.κ (z j) = z' j then (1 : K) else 0) *
        F z' := by
    intro z
    rw [Finset.sum_eq_single (B.κ ∘ z)]
    · by_cases h : ∀ j, B.rowBlock (z j) = some B.l₀
      · rw [ite_eq_left h, Finset.prod_eq_one (fun j _ => by simp [h j]), one_mul]
      · rw [ite_eq_right h]
        obtain ⟨j, hj⟩ := not_forall.mp h
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
    · intro z' _ hz'
      obtain ⟨j, hj⟩ : ∃ j, B.κ (z j) ≠ z' j := by
        by_contra hc
        push Not at hc
        exact hz' (funext fun j => (hc j).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [← Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← Fintype.prod_sum (fun j x => if B.rowBlock x = some B.l₀ ∧ B.κ x = z' j then (1 : K) else 0)]
  rw [Finset.prod_congr rfl fun j _ => (by rw [Finset.sum_boole, B.fibre]), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- A seam of block-local values is block-local, when the seam is
nonempty or one part has no free legs. -/
theorem seam_local {a b' c : ℕ} {Tf : (Fin (a + b') → C) → K} {Tg : (Fin (c + b') → C) → K}
    (lf : B.BlockLocal Tf) (lg : B.BlockLocal Tg) (h : 0 < b' ∨ a = 0 ∨ c = 0) :
    B.BlockLocal (boundarySeamContraction Tf Tg) := by
  intro y hy
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨hzf, hzg⟩ := mul_ne_zero_iff.mp hz
  have lF := lf _ hzf
  have lG := lg _ hzg
  -- every leg has the block of a reference leg
  have key : ∃ β, β ≠ none ∧ ∀ p, B.rowBlock (y p) = β := by
    rcases h with hb | ha | hc
    · let j₀ : Fin b' := ⟨0, hb⟩
      refine ⟨B.rowBlock (z j₀), ?_, fun p => ?_⟩
      · have := (lF (Fin.natAdd a j₀) (Fin.natAdd a j₀)).2
        rwa [Fin.append_right] at this
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) p
        · have := (lF (Fin.castAdd b' i) (Fin.natAdd a j₀)).1
          rwa [Fin.append_left, Fin.append_right] at this
        · have := (lG (Fin.castAdd b' j.rev) (Fin.natAdd c j₀)).1
          rw [Fin.append_left, Fin.append_right, Fin.rev_rev] at this
          exact this
    · subst ha
      by_cases hc0 : c = 0
      · subst hc0; exact ⟨some B.l₀, by simp, fun p => p.elim0⟩
      · let j₀ : Fin c := ⟨0, Nat.pos_of_ne_zero hc0⟩
        refine ⟨B.rowBlock (y (Fin.natAdd 0 j₀.rev)), ?_, fun p => ?_⟩
        · have := (lG (Fin.castAdd b' j₀) (Fin.castAdd b' j₀)).2
          rwa [Fin.append_left] at this
        · refine Fin.addCases (fun i => i.elim0) (fun j => ?_) p
          have := (lG (Fin.castAdd b' j.rev) (Fin.castAdd b' j₀)).1
          rw [Fin.append_left, Fin.append_left, Fin.rev_rev] at this
          exact this
    · subst hc
      by_cases ha0 : a = 0
      · subst ha0; exact ⟨some B.l₀, by simp, fun p => p.elim0⟩
      · let i₀ : Fin a := ⟨0, Nat.pos_of_ne_zero ha0⟩
        refine ⟨B.rowBlock (y (Fin.castAdd 0 i₀)), ?_, fun p => ?_⟩
        · have := (lF (Fin.castAdd b' i₀) (Fin.castAdd b' i₀)).2
          rwa [Fin.append_left] at this
        · refine Fin.addCases (fun i => ?_) (fun j => j.elim0) p
          have := (lF (Fin.castAdd b' i) (Fin.castAdd b' i₀)).1
          rw [Fin.append_left, Fin.append_left] at this
          exact this
  obtain ⟨β, hβ, hall⟩ := key
  intro p p'
  rw [hall p, hall p']
  exact ⟨rfl, hβ⟩

/-- Composing with an appended tuple appends the compositions. -/
theorem comp_append {α β : Type} {m n : ℕ} (g : α → β) (u : Fin m → α) (v : Fin n → α) :
    g ∘ Fin.append u v = Fin.append (g ∘ u) (g ∘ v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- A seam of faithful readings is faithful, with the constant divided by
the fibre size to the power of the seam. -/
theorem seam_faithful {a b' c : ℕ} (hac : 0 < a + c) {Tf : (Fin (a + b') → X) → K}
    {Tg : (Fin (c + b') → X) → K} {cf cg : K} {Tpf : (Fin (a + b') → C) → K}
    {Tpg : (Fin (c + b') → C) → K} (lf : B.BlockLocal Tpf) (lg : B.BlockLocal Tpg)
    (ff : B.Faithful Tf cf Tpf) (fg : B.Faithful Tg cg Tpg) :
    B.Faithful (boundarySeamContraction Tf Tg) (cf * cg / (B.N : K) ^ b')
      (boundarySeamContraction Tpf Tpg) := by
  intro y hy
  have hN : (B.N : K) ^ b' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr B.N_pos.ne')
  set ya : Fin a → C := fun i => y (Fin.castAdd c i)
  set yc : Fin c → C := fun j => y (Fin.natAdd a j.rev)
  -- only seams inside the block contribute
  have hres : boundarySeamContraction Tpf Tpg y =
      ∑ z : Fin b' → C, if ∀ j, B.rowBlock (z j) = some B.l₀ then
        Tpf (Fin.append ya z) * Tpg (Fin.append yc z) else 0 := by
    unfold boundarySeamContraction
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h
    · rfl
    · by_contra hne
      obtain ⟨hf, hg⟩ := mul_ne_zero_iff.mp hne
      apply h
      intro j
      rcases Nat.eq_zero_or_pos a with ha | ha
      · have hc : 0 < c := by omega
        let j₀ : Fin c := ⟨0, hc⟩
        have := (lg _ hg (Fin.natAdd c j) (Fin.castAdd b' j₀)).1
        rw [Fin.append_right, Fin.append_left] at this
        rw [this]
        exact hy _
      · let i₀ : Fin a := ⟨0, ha⟩
        have := (lf _ hf (Fin.natAdd a j) (Fin.castAdd b' i₀)).1
        rw [Fin.append_right, Fin.append_left] at this
        rw [this]
        exact hy _
  have hlift : cf * cg * boundarySeamContraction Tpf Tpg y =
      (B.N : K) ^ b' * boundarySeamContraction Tf Tg (B.κ ∘ y) := by
    rw [hres, Finset.mul_sum]
    have hterm : ∀ z : Fin b' → C,
        cf * cg * (if ∀ j, B.rowBlock (z j) = some B.l₀ then
          Tpf (Fin.append ya z) * Tpg (Fin.append yc z) else 0) =
        if ∀ j, B.rowBlock (z j) = some B.l₀ then
          (fun z' : Fin b' → X => Tf (Fin.append (B.κ ∘ ya) z') * Tg (Fin.append (B.κ ∘ yc) z'))
            (B.κ ∘ z) else 0 := by
      intro z
      split_ifs with h
      · have legs_f : ∀ p, B.rowBlock (Fin.append ya z p) = some B.l₀ := fun p =>
          Fin.addCases (fun i => by rw [Fin.append_left]; exact hy _)
            (fun j => by rw [Fin.append_right]; exact h j) p
        have legs_g : ∀ p, B.rowBlock (Fin.append yc z p) = some B.l₀ := fun p =>
          Fin.addCases (fun i => by rw [Fin.append_left]; exact hy _)
            (fun j => by rw [Fin.append_right]; exact h j) p
        have e1 := ff _ legs_f
        have e2 := fg _ legs_g
        rw [comp_append] at e1 e2
        simp only
        rw [e1, e2]
        ring
      · rw [mul_zero]
    simp only [hterm]
    exact B.sum_block_lift
      (fun z' : Fin b' → X => Tf (Fin.append (B.κ ∘ ya) z') * Tg (Fin.append (B.κ ∘ yc) z'))
  rw [div_mul_eq_mul_div, eq_div_iff hN, hlift]
  ring

/-- A closed physical value: two cup edges between the same two vertices. -/
def closedValue : (Fin (0 + 0) → C) → K :=
  boundarySeamContraction (a := 0) (b := 2) (c := 0) B.cupValue B.cupValue

/-- The closed value lies in the block-local library. -/
theorem closedValue_mem : B.closedValue ∈ B.PL (0 + 0) :=
  balanced_joinSeam B.M (fun _ => 0) (a := 0) (b' := 2) (c := 0) B.cupValue_mem B.cupValue_mem

/-- Some colour lies in the base block. -/
theorem exists_blockRow [Nonempty X] : ∃ x, B.rowBlock x = some B.l₀ := by
  obtain ⟨z₀⟩ : Nonempty X := inferInstance
  have h := B.fibre z₀
  have hne : (Finset.univ.filter fun x => B.rowBlock x = some B.l₀ ∧ B.κ x = z₀).Nonempty := by
    rw [← Finset.card_pos, h]; exact B.N_pos
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_filter.mp hx).2.1⟩

/-- The closed value is nonzero. -/
theorem closedValue_ne [Nonempty X] (y : Fin (0 + 0) → C) : B.closedValue y ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := B.exists_blockRow
  have hval : B.closedValue y = ∑ z : Fin 2 → C,
      (if B.M B.cup (z 0) (z 1) = 1 then (1 : K) else 0) := by
    unfold closedValue boundarySeamContraction
    refine Finset.sum_congr rfl fun z _ => ?_
    change B.M B.cup (z 0) (z 1) * B.M B.cup (z 0) (z 1) = _
    rcases B.cup_bool (z 0) (z 1) with h | h
    · rw [h, mul_zero, ite_eq_right (by simp)]
    · rw [h, mul_one, ite_eq_left rfl]
  rw [hval, Finset.sum_boole]
  refine Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨![x₀, x₀], ?_⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [B.cup_read x₀ x₀ hx₀ hx₀, ite_eq_left rfl]

/-- Every tensor of arity zero is a value of the block library. -/
theorem mem_blockValues_zero [Nonempty X] {n : ℕ} (hn : n = 0) (T : (Fin n → X) → K) :
    T ∈ B.blockValues n := by
  subst hn
  refine ⟨T Fin.elim0 / B.closedValue Fin.elim0, B.closedValue, B.closedValue_mem,
    fun y _ p => p.elim0, fun y _ => ?_⟩
  have h1 : B.κ ∘ y = Fin.elim0 := funext fun p => p.elim0
  have h2 : y = Fin.elim0 := funext fun p => p.elim0
  rw [h1, h2, div_mul_cancel₀ _ (B.closedValue_ne _)]

/-- The juxtaposition of two block-local values joined by the tie label
between the two adjacent legs. -/
def tiedJuxt {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (Tpf : (Fin (a + 0) → C) → K)
    (Tpg : (Fin (c + 0) → C) → K) : (Fin (a + c) → C) → K :=
  fun pins => boundarySeamContraction Tpf Tpg pins *
    B.M B.tie (pins (Fisher.pathSource (⟨a - 1, by omega⟩ : Fin (a + c - 1))))
      (pins (Fisher.pathTarget (⟨a - 1, by omega⟩ : Fin (a + c - 1))))

/-- The tied juxtaposition of two members of the block-local library is a member. -/
theorem tiedJuxt_mem {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {Tpf : (Fin (a + 0) → C) → K}
    {Tpg : (Fin (c + 0) → C) → K} (mf : Tpf ∈ B.PL (a + 0)) (mg : Tpg ∈ B.PL (c + 0)) :
    B.tiedJuxt ha hc Tpf Tpg ∈ B.PL (a + c) :=
  B.mul_adjacent_mem (balanced_joinSeam B.M (fun _ => 0) mf mg) _ B.tie

/-- The tied juxtaposition of two block-local values is block local. -/
theorem tiedJuxt_local {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {Tpf : (Fin (a + 0) → C) → K}
    {Tpg : (Fin (c + 0) → C) → K} (lf : B.BlockLocal Tpf) (lg : B.BlockLocal Tpg) :
    B.BlockLocal (B.tiedJuxt ha hc Tpf Tpg) := by
  intro y hy
  obtain ⟨hs, ht⟩ := mul_ne_zero_iff.mp hy
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨hzf, hzg⟩ := mul_ne_zero_iff.mp hz
  have lF := lf _ hzf
  have lG := lg _ hzg
  let i₀ : Fin a := ⟨a - 1, by omega⟩
  let j₀ : Fin c := ⟨c - 1, by omega⟩
  have hF : ∀ i : Fin a, B.rowBlock (y (Fin.castAdd c i)) = B.rowBlock (y (Fin.castAdd c i₀)) := by
    intro i
    have := (lF (Fin.castAdd 0 i) (Fin.castAdd 0 i₀)).1
    rwa [Fin.append_left, Fin.append_left] at this
  have hG : ∀ j : Fin c, B.rowBlock (y (Fin.natAdd a j.rev)) = B.rowBlock (y (Fin.natAdd a j₀.rev)) := by
    intro j
    have := (lG (Fin.castAdd 0 j) (Fin.castAdd 0 j₀)).1
    rwa [Fin.append_left, Fin.append_left] at this
  have nF : B.rowBlock (y (Fin.castAdd c i₀)) ≠ none := by
    have := (lF (Fin.castAdd 0 i₀) (Fin.castAdd 0 i₀)).2
    rwa [Fin.append_left] at this
  have nG : B.rowBlock (y (Fin.natAdd a j₀.rev)) ≠ none := by
    have := (lG (Fin.castAdd 0 j₀) (Fin.castAdd 0 j₀)).2
    rwa [Fin.append_left] at this
  have e1 : Fisher.pathSource (⟨a - 1, by omega⟩ : Fin (a + c - 1)) = Fin.castAdd c i₀ :=
    Fin.ext rfl
  have e2 : Fisher.pathTarget (⟨a - 1, by omega⟩ : Fin (a + c - 1)) = Fin.natAdd a j₀.rev := by
    apply Fin.ext
    simp only [Fisher.pathTarget, Fin.val_natAdd, Fin.val_rev, j₀]
    omega
  rw [e1, e2] at ht
  have hβ := B.tie_local _ _ nF nG ht
  have hall : ∀ p, B.rowBlock (y p) = B.rowBlock (y (Fin.castAdd c i₀)) := by
    intro p
    refine Fin.addCases (fun i => hF i) (fun j => ?_) p
    have := hG j.rev
    rw [Fin.rev_rev] at this
    rw [this, ← hβ]
  intro p p'
  rw [hall p, hall p']
  exact ⟨rfl, nF⟩

/-- The tied juxtaposition of two faithful values is faithful for the product. -/
theorem tiedJuxt_faithful {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {Tf : (Fin (a + 0) → X) → K}
    {Tg : (Fin (c + 0) → X) → K} {cf cg : K} {Tpf : (Fin (a + 0) → C) → K}
    {Tpg : (Fin (c + 0) → C) → K} (lf : B.BlockLocal Tpf) (lg : B.BlockLocal Tpg)
    (ff : B.Faithful Tf cf Tpf) (fg : B.Faithful Tg cg Tpg) :
    B.Faithful (boundarySeamContraction Tf Tg) (cf * cg / (B.N : K) ^ 0) (B.tiedJuxt ha hc Tpf Tpg) := by
  intro y hy
  rw [B.seam_faithful (by omega) lf lg ff fg y hy, tiedJuxt, B.tie_read _ _ (hy _) (hy _), mul_one]

end Seam

/-! ### Pendant cups at the ports -/

/-- The nested bundle of `n` cup edges on `n + n` legs: leg `i` joined to
leg `2n − 1 − i`. -/
def bundle (n : ℕ) : (Fin (n + n) → C) → K :=
  fun u => ∏ i : Fin n, B.M B.cup (u (Fin.castAdd n i)) (u (Fin.natAdd n i.rev))


/-- The flip of `Fin (m + 1)` sends `x` to `x + 1` below `m` and `m` to zero. -/
theorem val_finAddFlip_one {m : ℕ} (x : Fin (m + 1)) :
    ((finAddFlip : Fin (m + 1) ≃ Fin (1 + m)) x).val = if x.val < m then x.val + 1 else 0 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · rw [finAddFlip_apply_castAdd]
    simp only [Fin.val_natAdd, Fin.val_castAdd, i.isLt, ↓reduceIte]
    omega
  · rw [finAddFlip_apply_natAdd]
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp

/-- The bundle of size `n + 1` is the bundle of size `n` juxtaposed with a cup and reindexed. -/
theorem bundle_succ (n : ℕ) (u : Fin ((n + 1) + (n + 1)) → C) :
    B.bundle (n + 1) u =
      juxtaposeBoundaryTensors (B.bundle n) B.cupValue
        ((u ∘ Fin.cast (by omega : 1 + (n + n + 1) = (n + 1) + (n + 1))) ∘
          (finAddFlip : Fin ((n + n + 1) + 1) ≃ Fin (1 + (n + n + 1)))) := by
  simp only [bundle, juxtaposeBoundaryTensors, cupValue, Function.comp_apply]
  rw [Fin.prod_univ_succ, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    · congr 1
      apply Fin.ext
      rw [Fin.val_cast, val_finAddFlip_one]
      simp only [Fin.val_castAdd, Fin.val_succ]
      split_ifs <;> omega
    · congr 1
      apply Fin.ext
      rw [Fin.val_cast, val_finAddFlip_one]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev, Fin.val_succ]
      split_ifs <;> omega
  · rw [B.cup_symm]
    congr 1
    · congr 1
      apply Fin.ext
      rw [Fin.val_cast, val_finAddFlip_one]
      simp only [Fin.val_natAdd, Fin.val_rev, Fin.val_zero]
      split_ifs <;> omega
    · congr 1
      apply Fin.ext
      rw [Fin.val_cast, val_finAddFlip_one]
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero, Fin.val_one]
      split_ifs <;> omega

/-- Every bundle of positive size lies in the block-local library. -/
theorem bundle_mem : ∀ n : ℕ, 0 < n → B.bundle n ∈ B.PL (n + n)
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by
    convert B.cupValue_mem using 1
    funext u
    simp [bundle, cupValue]
  | n + 2, _ => by
    have ih := bundle_mem (n + 1) (Nat.succ_pos n)
    have j := OrderedTensorLibrary.juxtapose (balancedLibrary B.M (fun _ => 0)) ih B.cupValue_mem
    have r := balanced_rotateBlocks B.M (fun _ => 0) (a := n + 1 + (n + 1) + 1) (b' := 1) j
    have c := OrderedTensorLibrary.cast (balancedLibrary B.M (fun _ => 0))
      (by omega : 1 + (n + 1 + (n + 1) + 1) = (n + 2) + (n + 2)) r
    have e : B.bundle (n + 2) = fun u => juxtaposeBoundaryTensors (B.bundle (n + 1)) B.cupValue
        ((u ∘ Fin.cast (by omega : 1 + (n + 1 + (n + 1) + 1) = (n + 2) + (n + 2))) ∘
          (finAddFlip : Fin ((n + 1 + (n + 1) + 1) + 1) ≃ Fin (1 + (n + 1 + (n + 1) + 1)))) :=
      funext fun u => B.bundle_succ (n + 1) u
    rw [e]
    exact c

/-- A cup pendant at every port: the ports become private vertices, each
joined by the cup label to a new port. -/
def sandwich {n : ℕ} (f : (Fin n → C) → K) : (Fin n → C) → K :=
  fun y => ∑ x : Fin n → C, f x * ∏ p, B.M B.cup (y p) (x p)

/-- The sandwich of a member of the block-local library is a member. -/
theorem sandwich_mem {n : ℕ} {f : (Fin n → C) → K} (hf : f ∈ B.PL n) : B.sandwich f ∈ B.PL n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have e : B.sandwich f = f := by
      funext y
      simp only [sandwich, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [Fintype.sum_unique]
      congr 1
      exact Subsingleton.elim _ _
    rw [e]; exact hf
  · let L := balancedLibrary B.M (fun _ => 0)
    have hf' := OrderedTensorLibrary.cast L (Nat.zero_add n).symm hf
    have hj := balanced_joinSeam B.M (fun _ => 0) (a := 0) (b' := n) (c := n) hf' (B.bundle_mem n hn)
    have hc := OrderedTensorLibrary.cast L (Nat.zero_add n) hj
    refine (show B.sandwich f = _ from ?_) ▸ hc
    funext y
    simp only [sandwich, boundarySeamContraction, bundle, Function.comp_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | congr 1
    · congr 1
      funext i
      have : (Fin.cast (Nat.zero_add n).symm i : Fin (0 + n)) = Fin.natAdd 0 i := Fin.ext (by simp)
      rw [Function.comp_apply, this, Fin.append_right]
    · refine (Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_).symm
      rw [Fin.append_left, Fin.append_right]
      congr 2
      apply Fin.ext
      simp [Fin.val_rev]

/-- A sum over the functions into a subtype is a sum over the functions
with values in it. -/
theorem sum_subtype_fun {m : ℕ} (Q : C → Prop) [DecidablePred Q] (g : (Fin m → C) → K) :
    (∑ z : Fin m → {c // Q c}, g (fun p => (z p).1)) =
      ∑ x : Fin m → C, if ∀ p, Q (x p) then g x else 0 := by
  calc (∑ z : Fin m → {c // Q c}, g (fun p => (z p).1))
      = ∑ x : {x : Fin m → C // ∀ p, Q (x p)}, g x.1 :=
        Fintype.sum_equiv (Equiv.subtypePiEquivPi (p := fun _ c => Q c)).symm _ _ (fun z => rfl)
    _ = ∑ x ∈ Finset.univ.filter (fun x : Fin m → C => ∀ p, Q (x p)), g x :=
        (Finset.sum_subtype _ (by simp) g).symm
    _ = _ := Finset.sum_filter _ _

/-- The pendant cups on legs of the block `l₀` select the legs of the block
with the same numbering. -/
theorem prod_cup_block {m : ℕ} (y x : Fin m → C) (hy : ∀ p, B.rowBlock (y p) = some B.l₀) :
    (∏ p, B.M B.cup (y p) (x p)) =
      if ∀ p, B.rowBlock (x p) = some B.l₀ ∧ B.κ (x p) = B.κ (y p) then 1 else 0 := by
  have h : ∀ p, B.M B.cup (y p) (x p) =
      if B.rowBlock (x p) = some B.l₀ ∧ B.κ (x p) = B.κ (y p) then 1 else 0 := by
    intro p
    by_cases hx : B.rowBlock (x p) = some B.l₀
    · rw [B.cup_read _ _ (hy p) hx]
      by_cases hk : B.κ (y p) = B.κ (x p)
      · rw [ite_eq_left hk, ite_eq_left ⟨hx, hk.symm⟩]
      · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.2.symm)]
    · rw [ite_eq_right (fun h => hx h.1)]
      by_contra hne
      have := (B.cup_local _ _ hne).1
      rw [hy p] at this
      exact hx this.symm
  rw [Finset.prod_congr rfl fun p _ => h p, Finset.prod_boole]
  simp

/-- A physical value whose rows of consecutive legs share their block,
with pendant cups, is block-local. -/
theorem sandwich_local {m : ℕ} (f : (Fin m → C) → K)
    (hf : ∀ x, f x ≠ 0 → (∀ p, B.rowBlock (x p) ≠ none) → ∀ p p',
      B.rowBlock (x p) = B.rowBlock (x p')) :
    B.BlockLocal (B.sandwich f) := by
  intro y hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨hfx, hprod⟩ := mul_ne_zero_iff.mp hx
  have hcup : ∀ p, B.rowBlock (y p) = B.rowBlock (x p) ∧ B.rowBlock (y p) ≠ none := fun p =>
    B.cup_local _ _ (Finset.prod_ne_zero_iff.mp hprod p (Finset.mem_univ p))
  have hrow : ∀ p, B.rowBlock (x p) ≠ none := fun p => (hcup p).1 ▸ (hcup p).2
  intro p p'
  rw [(hcup p).1, (hcup p').1, hf x hfx hrow p p']
  exact ⟨rfl, hrow p'⟩


section Library

variable [Nonempty X] [CharZero K]

/-- The seam contraction of two block values is a block value. -/
theorem blockValues_joinSeam {a b' c : ℕ} {f : (Fin (a + b') → X) → K} {g : (Fin (c + b') → X) → K}
    (hf : f ∈ B.blockValues (a + b')) (hg : g ∈ B.blockValues (c + b')) :
    boundarySeamContraction f g ∈ B.blockValues (a + c) := by
  by_cases hac : a + c = 0
  · exact B.mem_blockValues_zero hac _
  obtain ⟨cf, Tpf, mf, lf, ff⟩ := hf
  obtain ⟨cg, Tpg, mg, lg, fg⟩ := hg
  by_cases hcase : 0 < b' ∨ a = 0 ∨ c = 0
  · exact ⟨_, _, balanced_joinSeam B.M (fun _ => 0) mf mg, B.seam_local lf lg hcase,
      B.seam_faithful (by omega) lf lg ff fg⟩
  · have hb : b' = 0 := by omega
    subst hb
    have ha : 0 < a := by omega
    have hc : 0 < c := by omega
    exact ⟨_, _, B.tiedJuxt_mem ha hc mf mg, B.tiedJuxt_local ha hc lf lg,
      B.tiedJuxt_faithful ha hc lf lg ff fg⟩

/-- Block-locality is kept by a surjective renumbering of the legs. -/
theorem blockLocal_comp {m n : ℕ} {Tp : (Fin m → C) → K} (h : B.BlockLocal Tp) (σ : Fin m → Fin n)
    (hσ : Function.Surjective σ) :
    B.BlockLocal (fun p : Fin n → C => Tp (p ∘ σ)) := by
  intro y hy q q'
  obtain ⟨p, rfl⟩ := hσ q
  obtain ⟨p', rfl⟩ := hσ q'
  exact h _ hy p p'

/-- Reindexing a block value along a surjection compatible with the library gives a block value. -/
theorem blockValues_comp {m n : ℕ} {T : (Fin m → X) → K} (hT : T ∈ B.blockValues m) (σ : Fin m → Fin n)
    (hσ : Function.Surjective σ)
    (hPL : ∀ Tp ∈ B.PL m, (fun p : Fin n → C => Tp (p ∘ σ)) ∈ B.PL n) :
    (fun p : Fin n → X => T (p ∘ σ)) ∈ B.blockValues n := by
  obtain ⟨c, Tp, m', l', f'⟩ := hT
  refine ⟨c, _, hPL Tp m', B.blockLocal_comp l' σ hσ, fun y hy => ?_⟩
  exact f' (y ∘ σ) (fun p => hy (σ p))

/-- **The library of block-local physical values** on `X`. -/
def blockLib : OrderedTensorLibrary X K where
  values := B.blockValues
  joinSeam := B.blockValues_joinSeam
  reflect hf := B.blockValues_comp hf Fin.rev Fin.rev_surjective
    fun _ h => balanced_reflect B.M (fun _ => 0) h
  rotateBlocks hf := B.blockValues_comp hf finAddFlip finAddFlip.surjective
    fun _ h => balanced_rotateBlocks B.M (fun _ => 0) h

/-- The cup of `X` is a value of the block library (the cup label). -/
theorem cup_mem_blockLib : (fun p : Fin 2 → X => if p 0 = p 1 then (1 : K) else 0) ∈ B.blockLib.values 2 := by
  refine ⟨1, B.cupValue, B.cupValue_mem, fun y hy p p' => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := B.cup_local _ _ hy
    have hall : ∀ p : Fin 2, B.rowBlock (y p) = B.rowBlock (y 0) := by
      intro p
      fin_cases p
      · rfl
      · exact h1.symm
    rw [hall p, hall p']
    exact ⟨rfl, h2⟩
  · change (if B.κ (y 0) = B.κ (y 1) then (1 : K) else 0) = 1 * B.M B.cup (y 0) (y 1)
    rw [one_mul, B.cup_read _ _ (hy 0) (hy 1)]

end Library

end BlockSetting

end SymPlGH.Hardness.Sorted.PumpCtor
