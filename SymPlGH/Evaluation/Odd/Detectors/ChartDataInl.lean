module

public import SymPlGH.Evaluation.Odd.Detectors.ProbeFamily
public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters
public import SymPlGH.Evaluation.Odd.Detectors.PairPowerCoordinates

/-!
# The chart data and the maps `Ψ` on the words with more letters (Section 15)

Section 15 (the ranges of actual orthogonal projections on words are objects) and Section 44 and
Theorem 44.3 (the chart data, and the maps putting `z_c Y Yᵛ z_c` into the natural category).

For a chain datum `D` of the words in `L` and its reading `D.inl` on the words in `L ⊕ Ξ` (every object read as
before and every map the same map of the readings):

* `ChainData.inlPair`, `inlPsi`: maps of `Y Yᵛ` of `D` read on `D.inl`; `inlHom_coev_false`, `inlHom_coev_true`,
  `inlHom_midCut_false`, `inlHom_midCut_true`, `inlHom_outerCut_false`, `inlHom_outerCut_true`: the coevaluations and
  the cuts of `D.inl` are the images of those of `D`;
* `ChainData.AlgebraChart.inl`, `ChainData.ChartData.inl`: **the chart data of `D` are chart data of `D.inl`**;
* `ChainData.SidePsi.inl`: **the maps `Ψ` of `D` into the product of two probe sides are maps `Ψ` of
  `D.inl`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {L Ξ : Type} {B : L → C} {B' : Ξ → C} {act : ActualClass (dagger B d)} {D : ChainData (dagger B d) act}
  (act' : ActualClass (dagger (Sum.elim B B') d))
  (hact : ∀ {u w : ReadWords.Words B} (f : u ⟶ w), f ∈ act.actual → inlHom (B' := B') f ∈ act'.actual)
  (finite' : ActualFiniteRays act')

local notation "Di" => D.inl act' hact finite'

/-- A map of `Y Yᵛ` of `D`, read on `D.inl`. -/
def inlPair : ∀ b : Bool, (D.letter b ⊗ D.letter (!b) ⟶ D.letter b ⊗ D.letter (!b)) →
    ((Di).letter b ⊗ (Di).letter (!b) ⟶ (Di).letter b ⊗ (Di).letter (!b))
  | false, f => inlHom (B' := B') f
  | true, f => inlHom (B' := B') f

/-- A map of `Y Yᵛ` into a product of two words of `D`, read on `D.inl`. -/
def inlPsi {X Z : ReadWords.Words B} : ∀ b : Bool, (D.letter b ⊗ D.letter (!b) ⟶ X ⊗ Z) →
    ((Di).letter b ⊗ (Di).letter (!b) ⟶ inlWord (Ξ := Ξ) X ⊗ inlWord Z)
  | false, f => inlHom (B' := B') f
  | true, f => inlHom (B' := B') f

/-- The inclusion into words with more letters preserves the coevaluation of the first letter. -/
theorem inlHom_coev_false : inlHom (B' := B') (D.coev false) = (Di).coev false := by
  change inlHom ((dagger B d).adjoint D.cap) = (dagger (Sum.elim B B') d).adjoint (inlHom D.cap)
  exact inlHom_adjoint _

/-- The inclusion into words with more letters preserves the coevaluation of the second letter. -/
theorem inlHom_coev_true : inlHom (B' := B') (D.coev true) = (Di).coev true := rfl

/-- The inclusion preserves the middle cut of the first letter. -/
theorem inlHom_midCut_false (z : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B)) :
    inlHom (B' := B') (D.midCut false z) = (Di).midCut false (inlHom (B' := B') z) := by
  unfold midCut
  rw [inlHom_whiskerRight, inlHom_ract]
  rfl

/-- The inclusion preserves the middle cut of the second letter. -/
theorem inlHom_midCut_true (z : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B)) :
    inlHom (B' := B') (D.midCut true z) = (Di).midCut true (inlHom (B' := B') z) := by
  unfold midCut
  rw [inlHom_whiskerRight, inlHom_ract]
  rfl

/-- The inclusion preserves the outer cut of the first letter. -/
theorem inlHom_outerCut_false (z z' : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B)) :
    inlHom (B' := B') (D.outerCut false z z') =
      (Di).outerCut false (inlHom (B' := B') z) (inlHom (B' := B') z') := by
  unfold outerCut
  rw [inlHom_comp, inlHom_lact, inlHom_ract]
  rfl

/-- The inclusion preserves the outer cut of the second letter. -/
theorem inlHom_outerCut_true (z z' : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B)) :
    inlHom (B' := B') (D.outerCut true z z') =
      (Di).outerCut true (inlHom (B' := B') z) (inlHom (B' := B') z') := by
  unfold outerCut
  rw [inlHom_comp, inlHom_lact, inlHom_ract]
  rfl

/-- The inclusion into words with more letters commutes with scalars. -/
theorem inlHom_smul' {u w : ReadWords.Words B} (c : ℂ) (f : u ⟶ w) :
    inlHom (B' := B') (c • f) = c • inlHom (B' := B') f :=
  (inlHomₗ _ _).map_smul _ _

/-- A nonzero map of words in `L` is nonzero on the words in `L ⊕ Ξ`. -/
theorem inlHom_ne_zero {u w : ReadWords.Words B} {f : u ⟶ w} (hf : f ≠ 0) : inlHom (B' := B') f ≠ 0 :=
  fun h => hf (inlHom_injective (B' := B') (h.trans (inlHom_zero _ _).symm))

/-- **One algebra of the charts of `D` is an algebra of the charts of `D.inl`.** -/
def AlgebraChart.inl {ho hp : ℕ} {zo : Fin ho → (𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B))}
    {zp : Fin hp → (𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B))} (A : D.AlgebraChart zo zp) :
    (Di).AlgebraChart (fun o => inlHom (B' := B') (zo o)) (fun x => inlHom (B' := B') (zp x)) where
  π b := inlPair act' hact finite' b (A.π b)
  π_actual b := by cases b; exacts [hact _ (A.π_actual false), hact _ (A.π_actual true)]
  π_idem b := by
    cases b
    · have h := congrArg (inlHom (B' := B')) (A.π_idem false)
      rw [inlHom_comp] at h
      exact h
    · have h := congrArg (inlHom (B' := B')) (A.π_idem true)
      rw [inlHom_comp] at h
      exact h
  π_sa b := by
    cases b
    · have h := congrArg (inlHom (B' := B')) (A.π_sa false)
      rw [inlHom_adjoint] at h
      exact h
    · have h := congrArg (inlHom (B' := B')) (A.π_sa true)
      rw [inlHom_adjoint] at h
      exact h
  π_coev b := by
    cases b
    · have h := congrArg (inlHom (B' := B')) (A.π_coev false)
      rw [inlHom_comp, inlHom_coev_false act' hact finite'] at h
      exact h
    · have h := congrArg (inlHom (B' := B')) (A.π_coev true)
      rw [inlHom_comp, inlHom_coev_true act' hact finite'] at h
      exact h
  π_mid b i := by
    cases b
    · have h := congrArg (inlHom (B' := B')) (A.π_mid false i)
      rw [inlHom_comp, inlHom_comp, inlHom_midCut_false act' hact finite'] at h
      exact h
    · have h := congrArg (inlHom (B' := B')) (A.π_mid true i)
      rw [inlHom_comp, inlHom_comp, inlHom_midCut_true act' hact finite'] at h
      exact h
  π_exp b x := by
    obtain ⟨c, hc, h⟩ := A.π_exp b x
    refine ⟨c, hc, ?_⟩
    cases b
    · have h' := congrArg (inlHom (B' := B')) h
      rw [inlHom_comp, inlHom_comp, inlHom_midCut_false act' hact finite', inlHom_smul'] at h'
      exact h'
    · have h' := congrArg (inlHom (B' := B')) h
      rw [inlHom_comp, inlHom_comp, inlHom_midCut_true act' hact finite', inlHom_smul'] at h'
      exact h'
  θ := inlHom (B' := B') A.θ
  θ_actual := hact _ A.θ_actual
  θ_left := by
    have h := congrArg (inlHom (B' := B')) A.θ_left
    rw [inlHom_comp, inlHom_adjoint] at h
    exact h
  θ_right := by
    have h := congrArg (inlHom (B' := B')) A.θ_right
    rw [inlHom_comp, inlHom_adjoint] at h
    exact h
  θ_coev := by
    obtain ⟨s, hs, h⟩ := A.θ_coev
    refine ⟨s, hs, ?_⟩
    have h' := congrArg (inlHom (B' := B')) h
    rw [inlHom_comp, inlHom_coev_false act' hact finite', inlHom_smul', inlHom_coev_true act' hact finite'] at h'
    exact h'
  supp b o x x' i p hp1 hp2 hp3 hp4 := by
    set p₀ : 𝟙_ (ReadWords.Words B) ⟶ 𝟙_ (ReadWords.Words B) := InducedCategory.homMk p.hom with hp₀
    have ip : inlHom (B' := B') p₀ = p := inlHom_unitEnd p
    have i1 : p₀ ≫ p₀ = p₀ := inlHom_injective (B' := B') (by rw [inlHom_comp, ip]; exact hp1)
    have i2 : (dagger B d).adjoint p₀ = p₀ := inlHom_injective (B' := B') (by rw [inlHom_adjoint, ip]; exact hp2)
    have i3 : p₀ ≠ 0 := fun h0 => hp3 (by rw [← ip, h0]; exact inlHom_zero _ _)
    have i4 : p₀ ≫ (zo o ≫ zp x') = p₀ :=
      inlHom_injective (B' := B') (by rw [inlHom_comp, inlHom_comp, ip]; exact hp4)
    have hA := inlHom_ne_zero (B' := B') (A.supp b o x x' i p₀ i1 i2 i3 i4)
    cases b
    · rw [inlHom_comp, inlHom_comp, inlHom_comp, inlHom_lact, inlHom_comp, inlHom_midCut_false act' hact finite',
        inlHom_ract, ip] at hA
      exact hA
    · rw [inlHom_comp, inlHom_comp, inlHom_comp, inlHom_lact, inlHom_comp, inlHom_midCut_true act' hact finite',
        inlHom_ract, ip] at hA
      exact hA

variable {X Z : ReadWords.Words B} {c₀ : Fin D.hL × Fin D.hR} (unitX : 𝟙_ (ReadWords.Words B) ⟶ X)
  (unitZ : 𝟙_ (ReadWords.Words B) ⟶ Z)

/-- **A map `Ψ` of `D` read on `D.inl`** (Section 44): supported on the corner of `c₀`, carrying the
coevaluation to a nonzero multiple of the product of the units cut at `c₀`, and isometric up to a positive scalar on
the corner, as the map of `D`. -/
theorem psi_inl (b : Bool) (Ψ : D.letter b ⊗ D.letter (!b) ⟶ X ⊗ Z)
    (hsupp : D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) ≫ Ψ = Ψ)
    (hcoev : ∃ x : ℂ, x ≠ 0 ∧ D.coev b ≫ Ψ = x • ((D.zL c₀.1 ≫ D.zR c₀.2) ≫ (λ_ (𝟙_ _)).inv ≫ (unitX ⊗ₘ unitZ)))
    (hiso : ∃ κ : ℝ, 0 < κ ∧ D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) ≫ Ψ ≫
        (dagger B d).adjoint Ψ ≫ D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2) =
      (κ : ℂ) • D.outerCut b (D.zL c₀.1 ≫ D.zR c₀.2) (D.zL c₀.1 ≫ D.zR c₀.2)) :
    (Di).outerCut b ((Di).zL c₀.1 ≫ (Di).zR c₀.2) ((Di).zL c₀.1 ≫ (Di).zR c₀.2) ≫
        inlPsi act' hact finite' b Ψ = inlPsi act' hact finite' b Ψ ∧
      (∃ x : ℂ, x ≠ 0 ∧ (Di).coev b ≫ inlPsi act' hact finite' b Ψ =
        x • (((Di).zL c₀.1 ≫ (Di).zR c₀.2) ≫ (λ_ (𝟙_ _)).inv ≫
          (inlHom (B' := B') unitX ⊗ₘ inlHom (B' := B') unitZ))) ∧
      (∃ κ : ℝ, 0 < κ ∧ (Di).outerCut b ((Di).zL c₀.1 ≫ (Di).zR c₀.2) ((Di).zL c₀.1 ≫ (Di).zR c₀.2) ≫
          inlPsi act' hact finite' b Ψ ≫ (dagger (Sum.elim B B') d).adjoint (inlPsi act' hact finite' b Ψ) ≫
          (Di).outerCut b ((Di).zL c₀.1 ≫ (Di).zR c₀.2) ((Di).zL c₀.1 ≫ (Di).zR c₀.2) =
        (κ : ℂ) • (Di).outerCut b ((Di).zL c₀.1 ≫ (Di).zR c₀.2) ((Di).zL c₀.1 ≫ (Di).zR c₀.2)) := by
  obtain ⟨x, hx, hc⟩ := hcoev
  obtain ⟨κ, hκ, hi⟩ := hiso
  have hs := congrArg (inlHom (B' := B')) hsupp
  have hc' := congrArg (inlHom (B' := B')) hc
  have hi' := congrArg (inlHom (B' := B')) hi
  cases b
  · simp only [inlHom_comp, inlHom_outerCut_false act' hact finite', inlHom_coev_false act' hact finite',
      inlHom_smul', inlHom_leftUnitor_inv, inlHom_tensorHom', inlHom_adjoint] at hs hc' hi'
    exact ⟨hs, ⟨x, hx, hc'⟩, ⟨κ, hκ, hi'⟩⟩
  · simp only [inlHom_comp, inlHom_outerCut_true act' hact finite', inlHom_coev_true act' hact finite',
      inlHom_smul', inlHom_leftUnitor_inv, inlHom_tensorHom', inlHom_adjoint] at hs hc' hi'
    exact ⟨hs, ⟨x, hx, hc'⟩, ⟨κ, hκ, hi'⟩⟩

omit unitX unitZ in
/-- **The chart data of `D` are chart data of `D.inl`** (Section 15 and Theorem 44.3). -/
def ChartData.inl (CD : D.ChartData c₀) : (Di).ChartData c₀ where
  A := CD.A.inl act' hact finite'
  B := CD.B.inl act' hact finite'
  Ψ b := inlPsi act' hact finite' b (CD.Ψ b)
  Ψ_actual b := by cases b; exacts [hact _ (CD.Ψ_actual false), hact _ (CD.Ψ_actual true)]
  Ψ_supp b := (psi_inl act' hact finite' D.P.unit D.Q.unit b (CD.Ψ b) (CD.Ψ_supp b) (CD.Ψ_coev b) (CD.Ψ_iso b)).1
  Ψ_coev b := (psi_inl act' hact finite' D.P.unit D.Q.unit b (CD.Ψ b) (CD.Ψ_supp b) (CD.Ψ_coev b) (CD.Ψ_iso b)).2.1
  Ψ_iso b := (psi_inl act' hact finite' D.P.unit D.Q.unit b (CD.Ψ b) (CD.Ψ_supp b) (CD.Ψ_coev b) (CD.Ψ_iso b)).2.2

omit unitX unitZ in
/-- **The maps `Ψ` of `D` into the product of two probe sides are maps `Ψ` of `D.inl`**
(Section 44). -/
def SidePsi.inl {s t : D.ProbeSide} (P : D.SidePsi s t c₀) :
    (Di).SidePsi (s.inl act' hact finite') (t.inl act' hact finite') c₀ where
  Ψ b := inlPsi act' hact finite' b (P.Ψ b)
  Ψ_actual b := by cases b; exacts [hact _ (P.Ψ_actual false), hact _ (P.Ψ_actual true)]
  Ψ_supp b := (psi_inl act' hact finite' s.probe.unit t.probe.unit b (P.Ψ b) (P.Ψ_supp b) (P.Ψ_coev b) (P.Ψ_iso b)).1
  Ψ_coev b :=
    (psi_inl act' hact finite' s.probe.unit t.probe.unit b (P.Ψ b) (P.Ψ_supp b) (P.Ψ_coev b) (P.Ψ_iso b)).2.1
  Ψ_iso b :=
    (psi_inl act' hact finite' s.probe.unit t.probe.unit b (P.Ψ b) (P.Ψ_supp b) (P.Ψ_coev b) (P.Ψ_iso b)).2.2

end SymPlGH.Evaluation.Odd.Chains.ChainData
