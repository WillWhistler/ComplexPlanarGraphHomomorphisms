module

public import SymPlGH.Paper.SmallGadgets.Split

/-!
# Finitely many lines from finitely many lines of the pieces

Split a function `f` on a finite set of arguments into its pieces
`piece key y f`, the restrictions of `f` to the arguments with a given key `y`
(here: the colour of the first terminal), extended by zero; `f` is the sum of
its pieces (`sum_piece`).

Let a family of functions be given such that for each key the pieces of its
members lie on finitely many lines, and such that whenever every piece of one
member `f` is a multiple `λ y` of the piece of another member `φ`, the
quotients `λ y / λ y'` at the keys where `φ` has nonzero pieces lie in one
finite set. Then the family lies on finitely many lines
(`hasFiniteLines_of_pieces`): fix the line of every piece, and a member with
these lines is determined, up to one scalar, by the finitely many quotients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement
open scoped Classical

variable {I Y : Type} [Fintype Y]

/-- The piece of `f` at the key `y`: `f` at the arguments with key `y`, zero
elsewhere. -/
def piece (key : I → Y) (y : Y) (f : I → Qbar) : I → Qbar := fun i => if key i = y then f i else 0

theorem sum_piece (key : I → Y) (f : I → Qbar) : ∑ y, piece key y f = f := by
  funext i
  simp [piece, Finset.sum_apply]

omit [Fintype Y] in
theorem piece_smul (key : I → Y) (y : Y) (c : Qbar) (f : I → Qbar) :
    piece key y (c • f) = c • piece key y f := by
  funext i
  simp only [piece, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **Finitely many lines from the pieces and finitely many quotients.** -/
theorem hasFiniteLines_of_pieces (key : I → Y) (P : (I → Qbar) → Prop)
    (H1 : ∀ y, HasFiniteLines fun g => ∃ f, P f ∧ g = piece key y f) (R : Finset Qbar)
    (H2 : ∀ f φ, P f → P φ → ∀ lam : Y → Qbar, (∀ y, piece key y f = lam y • piece key y φ) →
      ∀ y y', piece key y φ ≠ 0 → piece key y' φ ≠ 0 → piece key y f ≠ 0 → piece key y' f ≠ 0 →
        lam y / lam y' ∈ R) :
    HasFiniteLines P := by
  choose T hT using H1
  have h' : ∀ (f : I → Qbar) (y : Y), ∃ t : I → Qbar, ∃ c : Qbar,
      P f → t ∈ T y ∧ piece key y f = c • t := by
    intro f y
    by_cases hf : P f
    · obtain ⟨t, ht, c, hc⟩ := hT y _ ⟨f, hf, rfl⟩
      exact ⟨t, c, fun _ => ⟨ht, hc⟩⟩
    · exact ⟨0, 0, fun h => absurd h hf⟩
  choose t c ht using h'
  let D : (I → Qbar) → Y → (I → Qbar) × Bool := fun f y => (t f y, decide (piece key y f = 0))
  let Δ := Fintype.piFinset fun y => T y ×ˢ (Finset.univ : Finset Bool)
  let rep : (Y → (I → Qbar) × Bool) → (I → Qbar) := fun δ =>
    if h : ∃ φ, P φ ∧ D φ = δ then h.choose else 0
  refine ⟨Δ.biUnion fun δ => (Fintype.piFinset fun _ : Y => insert 0 R).image
    fun r => ∑ y, r y • piece key y (rep δ), ?_⟩
  intro f hf
  have hD : D f ∈ Δ := Fintype.mem_piFinset.2 fun y =>
    Finset.mem_product.2 ⟨(ht f y hf).1, Finset.mem_univ _⟩
  have hex : ∃ φ, P φ ∧ D φ = D f := ⟨f, hf, rfl⟩
  have hrep : rep (D f) = hex.choose := dite_eq_left hex
  set φ := hex.choose with hφ
  have hPφ : P φ := hex.choose_spec.1
  have hDφ : D φ = D f := hex.choose_spec.2
  have ht_eq : ∀ y, t φ y = t f y := fun y => congrArg Prod.fst (congrFun hDφ y)
  have hz_eq : ∀ y, piece key y φ = 0 ↔ piece key y f = 0 := fun y => by
    have := congrArg Prod.snd (congrFun hDφ y)
    simpa only [D, decide_eq_decide] using this
  let lam : Y → Qbar := fun y => if piece key y φ = 0 then 1 else c f y / c φ y
  have hlam : ∀ y, piece key y f = lam y • piece key y φ := by
    intro y
    by_cases h0 : piece key y φ = 0
    · simp only [lam, h0, ite_true, one_smul]
      exact (hz_eq y).1 h0
    · simp only [lam, h0, ite_false]
      have e1 := (ht f y hf).2
      have e2 := (ht φ y hPφ).2
      rw [ht_eq y] at e2
      have hcφ : c φ y ≠ 0 := fun h => h0 (by rw [e2, h, zero_smul])
      rw [e1, e2, smul_smul, div_mul_cancel₀ _ hcφ]
  have hsum : f = ∑ y, lam y • piece key y φ := by
    conv_lhs => rw [← sum_piece key f]
    exact Finset.sum_congr rfl fun y _ => hlam y
  by_cases hact : ∃ y0, piece key y0 φ ≠ 0
  · obtain ⟨y0, hy0⟩ := hact
    have hlam0 : lam y0 ≠ 0 := by
      intro h
      have := hlam y0
      rw [h, zero_smul] at this
      exact hy0 ((hz_eq y0).2 this)
    let r : Y → Qbar := fun y => if piece key y φ = 0 then 0 else lam y / lam y0
    have hr : r ∈ Fintype.piFinset fun _ : Y => insert 0 R := by
      refine Fintype.mem_piFinset.2 fun y => ?_
      by_cases h0 : piece key y φ = 0
      · simp only [r, h0, ite_true]
        exact Finset.mem_insert_self _ _
      · simp only [r, h0, ite_false]
        exact Finset.mem_insert_of_mem (H2 f φ hf hPφ lam hlam y y0 h0 hy0
          (fun h => h0 ((hz_eq y).2 h)) (fun h => hy0 ((hz_eq y0).2 h)))
    refine ⟨_, Finset.mem_biUnion.2 ⟨D f, hD, Finset.mem_image.2 ⟨r, hr, rfl⟩⟩, lam y0, ?_⟩
    rw [hrep]
    conv_lhs => rw [hsum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h0 : piece key y φ = 0
    · simp [h0]
    · simp only [r, h0, ite_false, smul_smul]
      rw [mul_div_cancel₀ _ hlam0]
  · push Not at hact
    refine ⟨_, Finset.mem_biUnion.2 ⟨D f, hD, Finset.mem_image.2 ⟨0,
      Fintype.mem_piFinset.2 fun _ => Finset.mem_insert_self _ _, rfl⟩⟩, 1, ?_⟩
    rw [hsum]
    simp [hact]

end SymPlGH.Classification
