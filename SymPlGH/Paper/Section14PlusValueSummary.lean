module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftAdjoint
public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.Data.Set.Finite.List

/-!
# The summary of the value of a labelled expression (Lemmas 14.36 and 14.37)

The *summary* of a labelled expression over lifted letters (`valSum`) is its source and target, the label at its root
and, at every right lift, the ray of its value at the unit. The summary of a composite and of a tensor product is a
function of the summaries of its two arms and its own label (`valComb_valSum`, `valTens_valSum`): a composite is the
product of the values of its arms or zero, a tensor product the tensor rule at two lifts on the values of its arms or
zero (Lemmas 13.25 and 14.37), and both are bilinear. When the values at every pair of words of length at most `N`
lie on finitely many rays, the summaries of the expressions with such words form a finite set (`valSum_finite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

/-! ## Rays of homogeneous maps -/

section Rays

variable {K : Type} [Field K] {V W V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V'] [Module K V']

/-- **A homogeneous map carries equal rays to equal rays.** -/
theorem ray_congr_hom (F : V → W) (hF : ∀ (c : K) x, F (c • x) = c • F x) {x x' : V}
    (h : projectiveRay K x = projectiveRay K x') : projectiveRay K (F x) = projectiveRay K (F x') := by
  obtain ⟨c, rfl⟩ := (projectiveRay_eq_iff K x x').mp h
  rw [Units.smul_def, hF, projectiveRay_smul_nonzero K _ c.ne_zero]

/-- **A bihomogeneous map carries equal rays to equal rays.** -/
theorem ray_congr_hom₂ (F : V → V' → W) (hF : ∀ (c d : K) x y, F (c • x) (d • y) = (c * d) • F x y) {x x' : V}
    {y y' : V'} (hx : projectiveRay K x = projectiveRay K x') (hy : projectiveRay K y = projectiveRay K y') :
    projectiveRay K (F x y) = projectiveRay K (F x' y') := by
  obtain ⟨c, rfl⟩ := (projectiveRay_eq_iff K x x').mp hx
  obtain ⟨d, rfl⟩ := (projectiveRay_eq_iff K y y').mp hy
  rw [Units.smul_def, Units.smul_def, hF, projectiveRay_smul_nonzero K _ (mul_ne_zero c.ne_zero d.ne_zero)]

end Rays

/-! ## The summary -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (laws : R.Laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {act : H → R.Perms → R.Perms} (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The summaries of labelled expressions**: the source and target, the label at the root and a ray at every right
lift. -/
abbrev ValSum : Type :=
  Σ uv : List (Fin n) × List (Fin n),
    R.Perms × (H → Submodule L.K (Matrix (R.Reg × WordIdx T.dim uv.2) (R.Reg × WordIdx T.dim uv.1) L.K))

/-- **The summary of a labelled expression.** -/
def valSum {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) : ValSum T :=
  ⟨(u, v), (Expr.top e ℓ, fun ρ => projectiveRay L.K (T.unitL laws mat A readers hreaders ρ e ℓ))⟩

variable {T laws mat A readers hreaders}

theorem valSum_parts {u v : List (Fin n)} {e e' : Expr S u v} {ℓ : Expr.Labels R.Perms readers e}
    {ℓ' : Expr.Labels R.Perms readers e'}
    (h : valSum T laws mat A readers hreaders e ℓ = valSum T laws mat A readers hreaders e' ℓ') :
    Expr.top e ℓ = Expr.top e' ℓ' ∧ ∀ ρ, projectiveRay L.K (T.unitL laws mat A readers hreaders ρ e ℓ) =
      projectiveRay L.K (T.unitL laws mat A readers hreaders ρ e' ℓ') := by
  have h2 := eq_of_heq (Sigma.mk.inj h).2
  simp only [Prod.mk.injEq] at h2
  exact ⟨h2.1, fun ρ => congrFun h2.2 ρ⟩

omit [Group H] in
theorem tensorConjVal_smul_smul {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
    [Fintype V'] [DecidableEq V'] (PF PB : RefPassage Λ Y L.K) (c d : L.K) (z : Matrix (Λ × V) (Λ × Y) L.K)
    (x : Matrix (Λ × V') (Λ × Y') L.K) :
    tensorConjVal PF PB (c • z) (d • x) = (c * d) • tensorConjVal PF PB z x := by
  ext p q
  simp only [tensorConjVal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.smul_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **The summary of a composite is determined by the summaries of its arms and its label.** -/
theorem valSum_comp_congr (hA : TwistLaws R A act) {u v w : List (Fin n)} (f₁ f₂ : Expr S u v) (g₁ g₂ : Expr S v w)
    (k : R.Perms) (ℓf₁ : Expr.Labels R.Perms readers f₁) (ℓf₂ : Expr.Labels R.Perms readers f₂)
    (ℓg₁ : Expr.Labels R.Perms readers g₁) (ℓg₂ : Expr.Labels R.Perms readers g₂)
    (hf : valSum T laws mat A readers hreaders f₁ ℓf₁ = valSum T laws mat A readers hreaders f₂ ℓf₂)
    (hg : valSum T laws mat A readers hreaders g₁ ℓg₁ = valSum T laws mat A readers hreaders g₂ ℓg₂) :
    valSum T laws mat A readers hreaders (Expr.comp f₁ g₁) (k, ℓf₁, ℓg₁) =
      valSum T laws mat A readers hreaders (Expr.comp f₂ g₂) (k, ℓf₂, ℓg₂) := by
  obtain ⟨tf, rf⟩ := valSum_parts hf
  obtain ⟨tg, rg⟩ := valSum_parts hg
  unfold valSum
  congr 2
  funext ρ
  rw [T.unitL_comp_ite hA, T.unitL_comp_ite hA, tf, tg]
  split_ifs
  · exact ray_congr_hom₂ (K := L.K) (fun X Y => X * Y) (fun c d X Y => by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]) (rg ρ) (rf ρ)
  · rfl

set_option maxHeartbeats 2000000 in
/-- **The summary of a tensor product is determined by the summaries of its arms and its label.** -/
theorem valSum_tensor_congr (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {u v u' v' : List (Fin n)}
    (f₁ f₂ : Expr S u v) (g₁ g₂ : Expr S u' v') (k : R.Perms) (ℓf₁ : Expr.Labels R.Perms readers f₁)
    (ℓf₂ : Expr.Labels R.Perms readers f₂) (ℓg₁ : Expr.Labels R.Perms readers g₁)
    (ℓg₂ : Expr.Labels R.Perms readers g₂)
    (hf : valSum T laws mat A readers hreaders f₁ ℓf₁ = valSum T laws mat A readers hreaders f₂ ℓf₂)
    (hg : valSum T laws mat A readers hreaders g₁ ℓg₁ = valSum T laws mat A readers hreaders g₂ ℓg₂) :
    valSum T laws mat A readers hreaders (Expr.tensor f₁ g₁) (k, ℓf₁, ℓg₁) =
      valSum T laws mat A readers hreaders (Expr.tensor f₂ g₂) (k, ℓf₂, ℓg₂) := by
  obtain ⟨tf, rf⟩ := valSum_parts hf
  obtain ⟨tg, rg⟩ := valSum_parts hg
  unfold valSum
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun ρ => ?_)))
  dsimp only
  rw [T.unitL_tensor_ite hA hT, T.unitL_tensor_ite hA hT, tf, tg]
  split_ifs
  · rw [tensorConjAt_eq_val, tensorConjAt_eq_val]
    refine ray_congr_hom (K := L.K) (fun X => Matrix.submatrix X _ _) (fun c X => by
      simp [Matrix.submatrix_smul]) ?_
    exact ray_congr_hom₂ (K := L.K) (fun X Y => tensorConjVal _ _ X Y)
      (fun c d X Y => tensorConjVal_smul_smul _ _ c d X Y) (rf _) (rg ρ)
  · rfl

/-! ## The summaries of composites and tensor products -/

/-- The data of a composite. -/
structure ValCompW (S : CouponSignature n) (readers : Fin n → ℕ) (G : Type) where
  u : List (Fin n)
  v : List (Fin n)
  w : List (Fin n)
  f : Expr S u v
  g : Expr S v w
  ℓf : Expr.Labels G readers f
  ℓg : Expr.Labels G readers g

/-- The data of a tensor product. -/
structure ValTensW (S : CouponSignature n) (readers : Fin n → ℕ) (G : Type) where
  u : List (Fin n)
  v : List (Fin n)
  u' : List (Fin n)
  v' : List (Fin n)
  f : Expr S u v
  g : Expr S u' v'
  ℓf : Expr.Labels G readers f
  ℓg : Expr.Labels G readers g

variable (T laws mat A readers hreaders)

/-- **The summary of a composite from the summaries of its arms and its label.** -/
def valComb (s₁ s₂ : ValSum T) (k : R.Perms) : ValSum T :=
  if h : ∃ W : ValCompW S readers R.Perms, valSum T laws mat A readers hreaders W.f W.ℓf = s₁ ∧
      valSum T laws mat A readers hreaders W.g W.ℓg = s₂ then
    valSum T laws mat A readers hreaders (Expr.comp h.choose.f h.choose.g) (k, h.choose.ℓf, h.choose.ℓg)
  else s₁

/-- **The summary of a tensor product from the summaries of its arms and its label.** -/
def valTens (s₁ s₂ : ValSum T) (k : R.Perms) : ValSum T :=
  if h : ∃ W : ValTensW S readers R.Perms, valSum T laws mat A readers hreaders W.f W.ℓf = s₁ ∧
      valSum T laws mat A readers hreaders W.g W.ℓg = s₂ then
    valSum T laws mat A readers hreaders (Expr.tensor h.choose.f h.choose.g) (k, h.choose.ℓf, h.choose.ℓg)
  else s₁

variable {T laws mat A readers hreaders}

theorem valComb_valSum (hA : TwistLaws R A act) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (k : R.Perms) (ℓf : Expr.Labels R.Perms readers f) (ℓg : Expr.Labels R.Perms readers g) :
    valComb T laws mat A readers hreaders (valSum T laws mat A readers hreaders f ℓf)
        (valSum T laws mat A readers hreaders g ℓg) k =
      valSum T laws mat A readers hreaders (Expr.comp f g) (k, ℓf, ℓg) := by
  have hex : ∃ W : ValCompW S readers R.Perms, valSum T laws mat A readers hreaders W.f W.ℓf =
      valSum T laws mat A readers hreaders f ℓf ∧ valSum T laws mat A readers hreaders W.g W.ℓg =
      valSum T laws mat A readers hreaders g ℓg := ⟨⟨u, v, w, f, g, ℓf, ℓg⟩, rfl, rfl⟩
  rw [valComb, dite_cond_eq_true (eq_true hex)]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  generalize hex.choose = W at h1 h2 ⊢
  obtain ⟨u', v', w', f', g', ℓf', ℓg'⟩ := W
  have e1 := congrArg Sigma.fst h1
  have e2 := congrArg Sigma.fst h2
  simp only [valSum, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨-, rfl⟩ := e2
  exact valSum_comp_congr hA f' f g' g k ℓf' ℓf ℓg' ℓg h1 h2

theorem valTens_valSum (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (k : R.Perms) (ℓf : Expr.Labels R.Perms readers f)
    (ℓg : Expr.Labels R.Perms readers g) :
    valTens T laws mat A readers hreaders (valSum T laws mat A readers hreaders f ℓf)
        (valSum T laws mat A readers hreaders g ℓg) k =
      valSum T laws mat A readers hreaders (Expr.tensor f g) (k, ℓf, ℓg) := by
  have hex : ∃ W : ValTensW S readers R.Perms, valSum T laws mat A readers hreaders W.f W.ℓf =
      valSum T laws mat A readers hreaders f ℓf ∧ valSum T laws mat A readers hreaders W.g W.ℓg =
      valSum T laws mat A readers hreaders g ℓg := ⟨⟨u, v, u', v', f, g, ℓf, ℓg⟩, rfl, rfl⟩
  rw [valTens, dite_cond_eq_true (eq_true hex)]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  generalize hex.choose = W at h1 h2 ⊢
  obtain ⟨u₁, v₁, u₂, v₂, f', g', ℓf', ℓg'⟩ := W
  have e1 := congrArg Sigma.fst h1
  have e2 := congrArg Sigma.fst h2
  simp only [valSum, Prod.mk.injEq] at e1 e2
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨rfl, rfl⟩ := e2
  exact valSum_tensor_congr hA hT f' f g' g k ℓf' ℓf ℓg' ℓg h1 h2

/-! ## Finitely many summaries at bounded words -/

variable (T laws mat A readers hreaders)

/-- The summaries of the expressions with source and target of length at most `N`. -/
def valSumSet (N : ℕ) : Set (ValSum T) :=
  {s | ∃ (u v : List (Fin n)) (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e), u.length ≤ N ∧ v.length ≤ N ∧
    valSum T laws mat A readers hreaders e ℓ = s}

variable {T laws mat A readers hreaders}

/-- **Finitely many summaries at bounded words**, when the values at every right lift and every pair of words of
length at most `N` lie on finitely many rays. -/
theorem valSum_finite [Finite H] [Finite R.Perms] (N : ℕ)
    (hR : ∀ (u v : List (Fin n)) (ρ : H), u.length ≤ N → v.length ≤ N →
      (projectiveRay L.K '' {W | ∃ (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
        W = T.unitL laws mat A readers hreaders ρ e ℓ}).Finite) :
    (valSumSet T laws mat A readers hreaders N).Finite := by
  let Bd : Set (List (Fin n) × List (Fin n)) := {uv | uv.1.length ≤ N ∧ uv.2.length ≤ N}
  have hBd : Bd.Finite := by
    refine ((List.finite_length_le (Fin n) N).prod (List.finite_length_le (Fin n) N)).subset ?_
    intro uv huv
    exact ⟨huv.1, huv.2⟩
  let piece : (uv : List (Fin n) × List (Fin n)) → Set (ValSum T) := fun uv =>
    Sigma.mk uv '' ((Set.univ : Set R.Perms) ×ˢ Set.pi Set.univ fun ρ =>
      projectiveRay L.K '' {W | ∃ (e : Expr S uv.1 uv.2) (ℓ : Expr.Labels R.Perms readers e),
        W = T.unitL laws mat A readers hreaders ρ e ℓ})
  have hU : (⋃ uv ∈ Bd, piece uv).Finite := hBd.biUnion fun uv huv =>
    ((Set.finite_univ.prod (Set.Finite.pi fun ρ => hR uv.1 uv.2 ρ huv.1 huv.2))).image _
  refine hU.subset ?_
  rintro _ ⟨u, v, e, ℓ, hu, hv, rfl⟩
  refine Set.mem_biUnion (x := (u, v)) ⟨hu, hv⟩ ?_
  refine ⟨(Expr.top e ℓ, fun ρ => projectiveRay L.K (T.unitL laws mat A readers hreaders ρ e ℓ)), ⟨trivial, ?_⟩, rfl⟩
  intro ρ _
  exact ⟨_, ⟨e, ℓ, rfl⟩, rfl⟩

end SymPlGH.Paper.Section14Record
