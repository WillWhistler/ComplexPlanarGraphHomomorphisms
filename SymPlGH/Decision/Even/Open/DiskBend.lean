module

public import SymPlGH.Decision.Even.Open.OldNF
public import SymPlGH.Even.Direct.ExprNaturality

/-!
# The disk of a white bigon is a natural map

Theorem 14.10 and Section 14 (the normal form `J(ω_B ⊗ ω_A)`, `J` natural for both physical wires).

A term of the normal form is a natural map `J : B A → Y`. With the vacuum `ω_B` of the bank of `R` inserted (it is
transparent for the passage of `L`), `J(ω_B ⊗ I_A) : A → Y` is natural (`isNaturalMap_feed`). When the reading of the
disk is `U` followed by the dual of the word `W_y` of the stack of the deleted `Q`, bending that dual word onto the input
by the genuine cap (`MagicBlocks.cap_natural`) gives a natural map `A W_y → U` (`isNaturalMap_bendTail`): the disk map of
the merge (`NFTerm.disk_natural`). Both steps are instances of one fact, a composite of natural maps, identities and
genuine caps is natural (Theorem 14.1; `isNaturalMap_comp`, `isNaturalMap_tensor`).

* `isNaturalMap_feed`: a natural map with a natural state fed into its first inputs.
* `isNaturalMap_bendTail`: a natural map whose output ends with a dual word, that word bent onto the input.
* `NFTerm.disk_natural`: the disk map of a term of the normal form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Generic

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}

/-- Naturality passes to a map that agrees on the valid assignments. -/
theorem isNaturalMap_congr {X Y : Word} {f g : List ℕ → List ℕ → K} (nf : IsNaturalMap dim n h X Y f)
    (e : ∀ y x, Valid dim Y y → Valid dim X x → f y x = g y x) : IsNaturalMap dim n h X Y g := by
  intro i j hi hj y' x vy vx
  have := nf i j hi hj y' x vy vx
  rw [sumOver_congr dim Y (g := fun y => wordBlock n h Y j i y' y * f y x) fun y hy => by rw [e y x hy vx],
    sumOver_congr dim X (g := fun x' => f y' x' * wordBlock n h X j i x' x) fun x' hx' => by rw [e y' x' vy hx']]
  exact this

/-- **A natural map fed by a natural state** (for Lemma 14.11: the vacuum `ω_A` is moved across the gate): if
`J : B A → Y` is natural and the state `ω` on `B` is natural, then `J(ω ⊗ I_A) : A → Y` is natural. -/
theorem isNaturalMap_feed (B A Y : Word) (J : List ℕ → List ℕ → K) (ω : List ℕ → K)
    (natJ : IsNaturalMap dim n h (B ++ A) Y J) (natω : IsNaturalState dim n h B ω) :
    IsNaturalMap dim n h A Y (fun y a => sumOver dim B (fun b => J y (b ++ a) * ω b)) := by
  have nB : IsNaturalMap dim n h [] B (fun o _ => ω o) := isNaturalMap_ofState natω
  have nT := isNaturalMap_tensor nB (isNaturalMap_identity (dim := dim) (n := n) (h := h) A)
  have nC := isNaturalMap_comp nT natJ
  refine isNaturalMap_congr nC fun y a vy va => ?_
  rw [sumOver_append_words]
  refine sumOver_congr _ _ fun b vb => ?_
  have lb : b.length = B.length := (List.Forall₂.length_eq vb).symm
  have e : ∀ a', (b ++ a').take B.length = b ∧ (b ++ a').drop B.length = a' := fun a' =>
    ⟨List.take_left' lb, List.drop_left' lb⟩
  simp only [e, List.length_nil, List.drop_zero]
  rw [show (fun a' => J y (b ++ a') * (ω b * if a' = a then (1 : K) else 0)) =
      fun a' => (J y (b ++ a') * ω b) * (if a' = a then (1 : K) else 0) from funext fun a' => by ring]
  exact sumOver_delta_right dim A a va (fun a' => J y (b ++ a') * ω b)

end Generic

section Bend

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **A natural map whose output ends with a dual word, bent onto its input** (for Theorem 14.10:
oppositely directed ribbons are bent by their mates): if `Φ : X → V W^∨` is natural, then `X W → V`,
reading the assignment `w` of `W`
reversed on `W^∨`, is natural. It is `Φ ⊗ I_W` followed by `I_V ⊗` the genuine cap of `W`. -/
theorem isNaturalMap_bendTail (M : MagicBlocks dim letters n h) (X V W : Word)
    (old : MagicBlocks.OnWord letters (WordNode.dualWord W))
    (mate : ∀ x ∈ WordNode.dualWord W ++ W, ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    (Φ : List ℕ → List ℕ → K) (nat : IsNaturalMap dim n h X (V ++ WordNode.dualWord W) Φ) :
    IsNaturalMap dim n h (X ++ W) V (fun u w => Φ (u ++ (w.drop X.length).reverse) (w.take X.length)) := by
  have nB := isNaturalMap_tensor (isNaturalMap_identity (dim := dim) (n := n) (h := h) V)
    (MagicBlocks.cap_natural M W old mate)
  have nF := isNaturalMap_tensor nat (isNaturalMap_identity (dim := dim) (n := n) (h := h) W)
  rw [List.append_assoc] at nF
  have nC := isNaturalMap_comp nF nB
  rw [List.append_nil] at nC
  refine isNaturalMap_congr nC fun u w vu vw => ?_
  have lu : u.length = V.length := (List.Forall₂.length_eq vu).symm
  have vwX : Valid dim X (w.take X.length) := Valid.take_append vw
  have vwW : Valid dim W (w.drop X.length) := Valid.drop_append vw
  set wX := w.take X.length with hwX
  set wW := w.drop X.length with hwW
  have lDW : (WordNode.dualWord W).length = W.length := by simp [WordNode.dualWord]
  -- the integrand on the three blocks `m₁ m₂ m₃` of `V W^∨ W`
  have pt : ∀ m₁ m₂ m₃, Valid dim V m₁ → Valid dim (WordNode.dualWord W) m₂ → Valid dim W m₃ →
      ((if u.take V.length = (m₁ ++ (m₂ ++ m₃)).take V.length then (1 : K) else 0) *
        (if u.drop V.length = [] ∧ ((m₁ ++ (m₂ ++ m₃)).drop V.length).drop W.length =
          (((m₁ ++ (m₂ ++ m₃)).drop V.length).take W.length).reverse then (1 : K) else 0)) *
      (Φ ((m₁ ++ (m₂ ++ m₃)).take (V ++ WordNode.dualWord W).length) wX *
        (if (m₁ ++ (m₂ ++ m₃)).drop (V ++ WordNode.dualWord W).length = wW then (1 : K) else 0)) =
      (if u = m₁ then (1 : K) else 0) * ((if m₂ = wW.reverse then (1 : K) else 0) *
        ((if wW = m₃ then (1 : K) else 0) * Φ (m₁ ++ m₂) wX)) := by
    intro m₁ m₂ m₃ v₁ v₂ v₃
    have l₁ : m₁.length = V.length := (List.Forall₂.length_eq v₁).symm
    have l₂ : m₂.length = W.length := by rw [← lDW]; exact (List.Forall₂.length_eq v₂).symm
    have l₁₂ : (m₁ ++ m₂).length = (V ++ WordNode.dualWord W).length := by
      simp only [List.length_append, l₁, l₂, lDW]
    rw [List.take_of_length_le (le_of_eq lu), List.drop_of_length_le (le_of_eq lu), List.take_left' l₁,
      List.drop_left' l₁, List.drop_left' l₂, List.take_left' l₂, ← List.append_assoc, List.take_left' l₁₂,
      List.drop_left' l₁₂]
    simp only [true_and]
    by_cases e₃ : wW = m₃
    · subst e₃
      have e₂ : (wW = m₂.reverse) ↔ (m₂ = wW.reverse) := by
        constructor
        · intro h'; rw [h', List.reverse_reverse]
        · intro h'; rw [h', List.reverse_reverse]
      by_cases h₂ : m₂ = wW.reverse
      · rw [ite_eq_left (e₂.mpr h₂), ite_eq_left h₂, ite_eq_left (rfl : wW = wW)]
        ring
      · rw [ite_eq_right (fun h' => h₂ (e₂.mp h')), ite_eq_right h₂]
        ring
    · rw [ite_eq_right (fun h' : m₃ = wW => e₃ h'.symm), ite_eq_right e₃]
      ring
  -- the three sums close on the three deltas
  rw [sumOver_append_words]
  calc _ = sumOver dim V (fun m₁ => (if u = m₁ then (1 : K) else 0) *
        sumOver dim (WordNode.dualWord W) (fun m₂ => (if m₂ = wW.reverse then (1 : K) else 0) *
          sumOver dim W (fun m₃ => (if wW = m₃ then (1 : K) else 0) * Φ (m₁ ++ m₂) wX))) := by
        refine sumOver_congr _ _ fun m₁ v₁ => ?_
        rw [sumOver_append_words, ← sumOver_mul_left]
        refine sumOver_congr _ _ fun m₂ v₂ => ?_
        rw [← sumOver_mul_left, ← sumOver_mul_left]
        exact sumOver_congr _ _ fun m₃ v₃ => by rw [pt m₁ m₂ m₃ v₁ v₂ v₃]
    _ = sumOver dim V (fun m₁ => (if u = m₁ then (1 : K) else 0) * Φ (m₁ ++ wW.reverse) wX) := by
        refine sumOver_congr _ _ fun m₁ _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | congr 1
        rw [sumOver_congr _ _ fun m₂ _ => by rw [MagicBlocks.sumOver_delta dim W wW vwW (fun _ => Φ (m₁ ++ m₂) wX)]]
        exact sumOver_reverse_delta dim W wW vwW (fun m₂ => Φ (m₁ ++ m₂) wX)
    _ = _ := MagicBlocks.sumOver_delta dim V u vu (fun m₁ => Φ (m₁ ++ wW.reverse) wX)

end Bend

/-- **The disk map of a term of the normal form is natural** (for Theorem 14.10): for a term `J(ω_B ⊗ ω_A)` of
the state of the disk on the reading `U` followed by the dual of the word `W_y` of the stack of the deleted `Q`, natural
for the passage of `L`, with the vacuum of `B` transparent for that passage, the map `A W_y → U` that feeds `ω_B`, reads
`A` (the vacuum having left through the gate) and bends `W_y` onto the input is natural for the passage of `L`. -/
theorem NFTerm.disk_natural {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks ℂ}
    (M : MagicBlocks dim letters n h) (τ : NFTerm) (vac : Letter → ℕ → ℂ) (U Wy : Word)
    (natJ : IsNaturalMap dim n h τ.word (U ++ WordNode.dualWord Wy) τ.J)
    (natB : IsNaturalState dim n h τ.B.toList (vacProd vac τ.B.toList))
    (old : MagicBlocks.OnWord letters (WordNode.dualWord Wy))
    (mate : ∀ x ∈ WordNode.dualWord Wy ++ Wy, ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a) :
    IsNaturalMap dim n h (τ.A.toList ++ Wy) U (fun u w => sumOver dim τ.B.toList (fun b =>
      τ.J (u ++ (w.drop τ.A.toList.length).reverse) (b ++ w.take τ.A.toList.length) *
        vacProd vac τ.B.toList b)) :=
  isNaturalMap_bendTail M τ.A.toList U Wy old mate _
    (isNaturalMap_feed τ.B.toList τ.A.toList _ τ.J (vacProd vac τ.B.toList) natJ natB)

/-- The vacuum of a current natural for a passage is a natural state of the word of the optional current. -/
theorem vacProd_natural {dim : ℕ → ℕ} {n : ℕ} {h : Blocks ℂ} (vac : Letter → ℕ → ℂ) :
    ∀ (B : Option Letter), (∀ N ∈ B, IsNaturalState dim n h [N] (fun l => vac N (l.headD 0))) →
      IsNaturalState dim n h B.toList (vacProd vac B.toList)
  | none, _ => by
      intro i j _ _ y' vy
      cases vy
      by_cases e : j = i <;> simp [sumOver, wordBlock, vacProd, e]
  | some N, hN => by
      intro i j hi hj y' vy
      have h₀ := hN N rfl i j hi hj y' vy
      obtain ⟨a, rfl⟩ : ∃ a, y' = [a] := by
        cases vy with
        | cons _ hr => cases hr; exact ⟨_, rfl⟩
      simp only [Option.toList_some, vacProd, mul_one]
      simp only [List.headD_cons] at h₀
      rw [← h₀]
      refine sumOver_congr dim [N] fun y vy' => ?_
      cases vy' with
      | cons _ hr => cases hr; simp [vacProd]

end SymPlGH.Decision.Even.Open
