module

public import SymPlGH.Paper.Section14StepsCrossingRight
public import SymPlGH.Paper.Section14StepsCrossingArray

/-!
# A crossing commutes with the passages of the labels: a displacement wire of the right side
(Lemma 14.42, the square classes and the right colour; Lemma 14.24, Step E)

Let `𝔻` pass the colour wire of a side by `c`, a passage between label wires (its blocks `c_{J'J}` and the exchanged
blocks orthogonal projections), and let `𝕄` be a displacement wire of that side, passed by `𝔻` by the compression of
`ĉ` (Step C) and by the colour by its own passage (14.chart). Then (14.ybfactor) holds with `c^𝕄 = c`
(`crossing_displacement_own`): it is the computation `the wire runs from u to u'` with `ĉ` in place of `κ`
(`array_runsFrom`), its inputs (14.hatprod) (`chat_mul`) and `ĉ_{J'J}(δ_x) = ∑_z c_{J'J}(z, x) δ_z`
(`chat_dlt_of_exchange`). For the right colour and a displacement wire of the right side this is the case of
Lemma 14.42; for the left colour and a displacement wire of the left side it is Step E.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCrossingRightDisp

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsClassChannelAt SymPlGH.Paper.StepsCrossingArray
  SymPlGH.Paper.StepsCrossingLabels SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough
  SymPlGH.Paper.StepsDisplacementRuns
open scoped Kronecker ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **`ĉ_{J'J}(δ_x) = ∑_z c_{J'J}(z, x) δ_z`**, the exchanged blocks being orthogonal projections. -/
theorem chat_dlt_of_exchange {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hb : CheckerboardBlockProjections c)
    (hx : CheckerboardBlockProjections (secondProbeExchange c)) (J' J : Λ) (x : ι) :
    chat (passageBlock c) J' J (dlt x) = ∑ z, passageBlock c J' J z x • dlt z := by
  have hQ : ∀ z w, passageBlock (secondProbeExchange c) z x * passageBlock (secondProbeExchange c) w x =
      if z = w then passageBlock (secondProbeExchange c) z x else 0 := fun z w => hx.columnProduct x z w
  have hQh : ∀ z, (passageBlock (secondProbeExchange c) z x)ᴴ = passageBlock (secondProbeExchange c) z x :=
    fun z => (hx.hermitian z x).eq
  have e1 : ∀ J'' (w : ι), passageBlock c J'' J w x = passageBlock (secondProbeExchange c) w x J'' J :=
    fun _ _ => rfl
  have e2 : ∀ J'' (w : ι), passageBlock c J'' J' x w = passageBlock (secondProbeExchange c) w x J' J'' := by
    intro J'' w
    have h1 := congrFun (congrFun (hb.hermitian J'' J').eq x) w
    have h2 := congrFun (congrFun (hQh w) J') J''
    rw [← h1, conjTranspose_apply, ← h2, conjTranspose_apply]
    rfl
  have key : ∀ (P Q : Matrix ι ι ℂ) (z z' : ι), (P * dlt x * Q) z z' = P z x * Q x z' := by
    intro P Q z z'
    rw [Matrix.mul_apply]
    simp only [mul_dlt_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ext z z'
  simp only [chat, Matrix.sum_apply, key, Matrix.smul_apply, smul_eq_mul, e1, e2]
  have h3 := congrFun (congrFun (hQ z' z) J') J
  rw [Matrix.mul_apply] at h3
  simp only [mul_comm (passageBlock (secondProbeExchange c) z x _ J)] at *
  rw [h3]
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero, and_self]
  by_cases h : z = z'
  · subst h; simp
  · simp only [if_neg (Ne.symm h)]
    exact (Finset.sum_eq_zero fun w _ => if_neg (fun hw => h (hw.1.symm.trans hw.2))).symm

section Disp

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d} [Nonempty ι] (N : DisplacementWire A)

theorem dispBasis_mulVec (c : Fin r → ℂ) : StepsDisplacementFrame.dispBasis N *ᵥ c = StepsFiveWire.vec (elt N c) := by
  funext p
  simp [StepsDisplacementFrame.dispBasis, elt, Matrix.mulVec, dotProduct, StepsFiveWire.vec, Matrix.sum_apply,
    mul_comm]

/-- **On the displacement wire, `ĉ` acts by the compressions**, the blocks of the passage of `𝔻` through `𝕄`. -/
theorem chat_elt_compress {L : Λ → Λ → Matrix ι ι ℂ}
    (mem : ∀ z x g, chat L z x (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) (J' J : Λ) (c : Fin r → ℂ) :
    chat L J' J (elt N c) =
      elt N (passageBlock (dispCompress (inducedPass L) (StepsDisplacementFrame.dispBasis N)) J' J *ᵥ c) := by
  have hmem : chat L J' J (elt N c) ∈ Submodule.span ℂ (Set.range (basis N)) := by
    rw [elt, chat_finsum]
    exact Submodule.sum_mem _ fun g _ => by
      rw [chat_smul]; exact Submodule.smul_mem _ _ (mem J' J g)
  apply StepsFiveWire.vec_injective
  have hI : passageBlock (inducedPass L) J' J *ᵥ StepsFiveWire.vec (elt N c) =
      StepsFiveWire.vec (chat L J' J (elt N c)) := by
    rw [passageBlock_inducedPass, induced_mulVec]; rfl
  calc StepsFiveWire.vec (chat L J' J (elt N c))
      = StepsDisplacementFrame.dispProj N *ᵥ StepsFiveWire.vec (chat L J' J (elt N c)) :=
        (dispProj_mulVec_vec N hmem).symm
    _ = StepsDisplacementFrame.dispBasis N *ᵥ ((StepsDisplacementFrame.dispBasis N)ᴴ *ᵥ
          (passageBlock (inducedPass L) J' J *ᵥ (StepsDisplacementFrame.dispBasis N *ᵥ c))) := by
        rw [dispBasis_mulVec N c, hI, StepsDisplacementFrame.dispProj, Matrix.mulVec_mulVec]
    _ = _ := by
        rw [← dispBasis_mulVec, passageBlock_dispCompress]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Disp

/-- **(14.ybfactor) in the entries**: the relation `F_{BA} (S ⊗ 1) = (1 ⊗ S) F_{AB}` for the successive passages
of `f` and `g` holds when `∑ S(b₁,a₁)(a,b) g_{b'b₁} f_{a'a₁} = ∑ S(b',a')(a₁,b₁) f_{a₁a} g_{b₁b}`. -/
theorem trn_of_entries {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
    [DecidableEq X] {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (h : ∀ a a' b b', ∑ b₁, ∑ a₁, S (b₁, a₁) (a, b) • (passageBlock g b' b₁ * passageBlock f a' a₁) =
      ∑ a₁, ∑ b₁, S (b', a') (a₁, b₁) • (passageBlock f a₁ a * passageBlock g b₁ b)) :
    TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S S := by
  unfold TypedReferenceNatural
  ext ⟨x', b', a'⟩ ⟨⟨a, b⟩, x⟩
  have e := congrFun (congrFun (h a a' b b') x') x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have scp : ∀ {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
      (F : Matrix (X × A') (A' × X) ℂ) (G : Matrix (X × B') (B' × X) ℂ) (x₁ : X) (a₁ a₂ : A') (b₁ b₂ : B') (x₂ : X),
      successiveCablePassage F G (x₁, (a₁, b₁)) ((a₂, b₂), x₂) =
        ∑ j, passageBlock F a₁ a₂ x₁ j * passageBlock G b₁ b₂ j x₂ := by
    intro A' B' _ _ _ _ F G x₁ a₁ a₂ b₁ b₂ x₂
    change (passageBlock F a₁ a₂ * passageBlock G b₁ b₂) x₁ x₂ = _
    rw [Matrix.mul_apply]
  simp only [scp]
  simp only [Finset.mul_sum, Finset.sum_mul] at e ⊢
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    by ring).trans (e.trans ?_)
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

section Crossing

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d} [Nonempty ι] (N : DisplacementWire A)

theorem sum_block_mul_block {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hb : CheckerboardBlockProjections c) (J₁ J₂ : Λ) :
    ∑ J, passageBlock c J₁ J * passageBlock c J₂ J = if J₁ = J₂ then 1 else 0 := by
  simp only [hb.columnProduct]
  split_ifs with h
  · exact hb.rowSum J₁
  · simp

/-- **A displacement wire passed by `𝔻` through the compression of `ĉ` and by its own colour**: (14.ybfactor)
holds with `c^𝕄 = c`. -/
theorem crossing_displacement_own {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hb : CheckerboardBlockProjections c)
    (hx : CheckerboardBlockProjections (secondProbeExchange c))
    (mem : ∀ z x g, chat (passageBlock c) z x (basis N g) ∈ Submodule.span ℂ (Set.range (basis N)))
    {g : Matrix (Fin r × ι) (ι × Fin r) ℂ} (hgb : ∀ z x, passageBlock g z x = pass N z x) :
    TypedReferenceNatural
      (successiveCablePassage (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis N)) g)
      (successiveCablePassage g (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis N)))
      c c := by
  refine trn_of_entries fun a a' b b' => ?_
  have h := array_runsFrom N (sum_block_mul_block hb) (chat_dlt_of_exchange hb hx) _
    (chat_elt_compress N mem) b' a' a b
  simp only [hgb]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a₁ b₁ => c (b', a') (a₁, b₁) • _)]
  exact h

/-- **Lemma 14.42, the square classes and the right colour, `X` a displacement wire of the right side**
(and Step E for the left colour and a displacement wire of the left side): the carried passage is `c` itself. -/
theorem crossing_right_rightDisplacement [Nonempty Λ] {c : Matrix (ι × Λ) (Λ × ι) ℂ}
    (hb : CheckerboardBlockProjections c) (hx : CheckerboardBlockProjections (secondProbeExchange c))
    (mem : ∀ z x g, chat (passageBlock c) z x (basis N g) ∈ Submodule.span ℂ (Set.range (basis N)))
    {g : Matrix (Fin r × ι) (ι × Fin r) ℂ} (hg : CheckerboardBlockProjections g)
    (hgb : ∀ z x, passageBlock g z x = pass N z x) (hS : IsLabelPassage c)
    (finite : CarriedFinite (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis N)) g c) :
    carriedPassage (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis N)) g c = c ∧
      TypedReferenceNatural
        (successiveCablePassage (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis N)) g)
        (successiveCablePassage g (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis N)))
        c c := by
  have h := crossing_displacement_own N hb hx mem hgb
  exact ⟨((crossing_carried (compress_induced_blocks N hb mem) hg hS finite).2.2 c h).symm, h⟩

end Crossing

end SymPlGH.Paper.StepsCrossingRightDisp
