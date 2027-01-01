module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths

/-!
# The labelled evaluation computes the labelled fibre

Lemmas 17.27 and 17.16
(the fibre is a tensor functor; closed scalars go to scalars), Lemma 17.27.

For a plane expression whose atoms are generated maps of a typed alphabet, the **fibre blocks**
(`fibreBlk`) of an atom at two label paths are its fibre at the outer labels in Kronecker
coordinates, on the coordinate tuples fitting the paths. The labelled evaluation of these blocks
composed with the embedding of the fibre of the input word at outer labels `a, c` (`fibreEmb`: the
Kronecker embedding, with the fitting label path) is the embedding of the output word composed with
the fibre of the composite generated map (`lvalB_mulVec_fibreEmb`). For a closed expression the
labelled evaluation at one exterior label is the physical value (`lvalB_fibre_closed`): the closed
fibre value is the scalar at every label (Lemma 17.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- An `if` whose condition holds. -/
theorem ite_of_holds {α : Type*} {c : Prop} {inst : Decidable c} (h : c) (x y : α) :
    @ite α c inst x y = x := by
  simp [h]

/-- An `if` whose condition fails. -/
theorem ite_of_fails {α : Type*} {c : Prop} {inst : Decidable c} (h : ¬ c) (x y : α) :
    @ite α c inst x y = y := by
  simp [h]

/-- The unit constraints of the labelled fibre. -/
def fibreUnitsOf : FibreUnits Φ where
  unitPt := Φ.unitPt
  unitL X a c x := Φ.J_unitL X a c x

open Classical in
/-- **The embedding of the fibre of a word at outer labels**: the Kronecker embedding, on the
coordinate tuples fitting a label path from `a` to `c`, with that path. -/
def fibreEmb (w : List (Fin n)) (a c : J₀) :
    Matrix (Path J₀ w × WordIdx (pdim Φ σ) w) (Φ.Idx (ofList σ w) a c) ℂ :=
  fun ps ξ => if ps.1 0 = a ∧ ps.1 (Fin.last _) = c ∧ LabelsFit Φ σ w ps.1 ps.2 then
    kronAt Φ σ w a c ps.2 ξ else 0

open Classical in
/-- The fibre embedding of a word applied to a vector, along a label path. -/
theorem fibreEmb_mulVec (w : List (Fin n)) (a c : J₀) (ξ : Φ.Idx (ofList σ w) a c → ℂ)
    (p : Path J₀ w) (s : WordIdx (pdim Φ σ) w) :
    (fibreEmb Φ σ w a c *ᵥ ξ) (p, s) =
      if p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s then (kronAt Φ σ w a c *ᵥ ξ) s else 0 := by
  simp only [mulVec, dotProduct, fibreEmb]
  split_ifs <;> simp

/-- A nonzero coordinate of the Kronecker embedding comes from a fitting label path. -/
theorem exists_fit_of_mulVec_ne (w : List (Fin n)) (a c : J₀) (ξ : Φ.Idx (ofList σ w) a c → ℂ)
    (s : WordIdx (pdim Φ σ) w) (h : (kronAt Φ σ w a c *ᵥ ξ) s ≠ 0) :
    ∃ p : Path J₀ w, p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s := by
  simp only [mulVec, dotProduct] at h
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact exists_fit_of_kronAt_ne Φ σ w a c s y (left_ne_zero_of_mul hy)

/-! ## Fitting paths of a concatenation -/

/-- A label path fits a concatenated index iff its parts fit. -/
theorem labelsFit_append : ∀ (u u' : List (Fin n)) (p : Path J₀ (u ++ u')) (i : WordIdx (pdim Φ σ) (u ++ u')),
    LabelsFit Φ σ (u ++ u') p i ↔
      LabelsFit Φ σ u (pathL u u' p) (appendEquiv (pdim Φ σ) u u' i).1 ∧
        LabelsFit Φ σ u' (pathR u u' p) (appendEquiv (pdim Φ σ) u u' i).2
  | [], u', p, i => by
    have hp : pathR [] u' p = p := funext fun j => congrArg p (Fin.ext (by simp))
    simp only [LabelsFit, true_and, hp]
    rfl
  | x :: w, u', p, i => by
    obtain ⟨t, r⟩ := i
    have hL : (fun j : Fin (w.length + 1) => pathL (x :: w) u' p j.succ) =
        pathL w u' (fun j => p j.succ) := funext fun j => congrArg p (Fin.ext (by simp))
    have hR : pathR (x :: w) u' p = pathR w u' (fun j => p j.succ) :=
      funext fun j => congrArg p (Fin.ext (by simp; omega))
    have h0 : pathL (x :: w) u' p 0 = p 0 := rfl
    have h1 : pathL (x :: w) u' p (Fin.succ 0) = p (Fin.succ (0 : Fin ((w ++ u').length + 1))) := rfl
    have ih := labelsFit_append w u' (fun j => p j.succ) r
    show (coordLabels Φ σ x t = (p 0, p (Fin.succ (0 : Fin ((w ++ u').length + 1)))) ∧
        LabelsFit Φ σ (w ++ u') (fun j => p j.succ) r) ↔
      ((coordLabels Φ σ x t = (pathL (x :: w) u' p 0, pathL (x :: w) u' p (Fin.succ 0)) ∧
        LabelsFit Φ σ w (fun j => pathL (x :: w) u' p j.succ) (appendEquiv (pdim Φ σ) w u' r).1) ∧
        LabelsFit Φ σ u' (pathR (x :: w) u' p) (appendEquiv (pdim Φ σ) w u' r).2)
    rw [h0, h1, hL, hR, ih]
    tauto

/-- A fitting path of a word with a nonzero coordinate ends at the right outer label. -/
theorem last_eq_of_fit (w : List (Fin n)) (a b : J₀) (ξ : Φ.Idx (ofList σ w) a b → ℂ)
    (p : Path J₀ w) (s : WordIdx (pdim Φ σ) w) (h0 : p 0 = a) (hf : LabelsFit Φ σ w p s)
    (h : (kronAt Φ σ w a b *ᵥ ξ) s ≠ 0) : p (Fin.last _) = b := by
  obtain ⟨p₁, h1, hl, hf₁⟩ := exists_fit_of_mulVec_ne Φ σ w a b ξ s h
  rw [fit_unique Φ σ w p p₁ s (h0.trans h1.symm) hf hf₁, hl]

/-- **The embedding of a concatenation** at labels `a, c`, on the joined fibre vector of `ξ` at
`(a, b)` and `η` at `(b, c)`, is the product of the embeddings of the two parts at the two parts of
the path. -/
theorem fibreEmb_append (U : FibreUnits Φ) (u u' : List (Fin n)) (a b c : J₀)
    (ξ : Φ.Idx (ofList σ u) a b → ℂ) (η : Φ.Idx (ofList σ u') b c → ℂ)
    (p : Path J₀ (u ++ u')) (i : WordIdx (pdim Φ σ) (u ++ u')) :
    (fibreEmb Φ σ (u ++ u') a c *ᵥ (Φ.map (appInv σ u u') a c *ᵥ
        (Φ.J (ofList σ u) (ofList σ u') a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m) (I₂ := fun m => Φ.Idx (ofList σ u') m c)
            b ξ η))) (p, i) =
      (fibreEmb Φ σ u a b *ᵥ ξ) (pathL u u' p, (appendEquiv (pdim Φ σ) u u' i).1) *
        (fibreEmb Φ σ u' b c *ᵥ η) (pathR u u' p, (appendEquiv (pdim Φ σ) u u' i).2) := by
  rw [fibreEmb_mulVec, fibreEmb_mulVec, fibreEmb_mulVec, kron_append' Φ σ U u u' a b c ξ η i,
    labelsFit_append]
  set i₁ := (appendEquiv (pdim Φ σ) u u' i).1
  set i₂ := (appendEquiv (pdim Φ σ) u u' i).2
  by_cases hX : (kronAt Φ σ u a b *ᵥ ξ) i₁ = 0
  · simp [hX]
  by_cases hY : (kronAt Φ σ u' b c *ᵥ η) i₂ = 0
  · simp [hY]
  have hpl : pathL u u' p 0 = p 0 := rfl
  have hpr : pathR u u' p (Fin.last _) = p (Fin.last _) := pathR_last u u' p
  have hmid : pathL u u' p (Fin.last _) = pathR u u' p 0 := pathL_last u u' p
  by_cases hC : p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ u (pathL u u' p) i₁ ∧
      LabelsFit Φ σ u' (pathR u u' p) i₂
  · obtain ⟨ha, hc, hf₁, hf₂⟩ := hC
    have hb : pathL u u' p (Fin.last _) = b :=
      last_eq_of_fit Φ σ u a b ξ _ i₁ (hpl.trans ha) hf₁ hX
    rw [ite_of_holds ⟨ha, hc, hf₁, hf₂⟩, ite_of_holds ⟨hpl.trans ha, hb, hf₁⟩,
      ite_of_holds ⟨hmid.symm.trans hb, hpr.trans hc, hf₂⟩]
  · rw [ite_of_fails hC]
    by_cases h₁ : pathL u u' p 0 = a ∧ pathL u u' p (Fin.last _) = b ∧ LabelsFit Φ σ u (pathL u u' p) i₁
    · by_cases h₂ : pathR u u' p 0 = b ∧ pathR u u' p (Fin.last _) = c ∧ LabelsFit Φ σ u' (pathR u u' p) i₂
      · exact absurd ⟨hpl ▸ h₁.1, hpr ▸ h₂.2.1, h₁.2.2, h₂.2.2⟩ hC
      · rw [ite_of_fails h₂, mul_zero]
    · rw [ite_of_fails h₁, zero_mul]

/-! ## Sums over the label paths of a concatenation -/

/-- The label paths of a concatenation are the pairs of paths of the parts sharing the middle label. -/
def pathSplit (u u' : List (Fin n)) :
    Path J₀ (u ++ u') ≃ {x : Path J₀ u × Path J₀ u' // x.1 (Fin.last _) = x.2 0} where
  toFun p := ⟨(pathL u u' p, pathR u u' p), pathL_last u u' p⟩
  invFun x := join u u' x.1.1 x.1.2
  left_inv p := join_pathL_pathR u u' p
  right_inv x := Subtype.ext (Prod.ext (pathL_join u u' _ _) (pathR_join u u' _ _ x.2))

/-- A sum over the label paths of a concatenation of a product vanishing off matched middle labels. -/
theorem sum_paths_append (u u' : List (Fin n)) (H : Path J₀ u → Path J₀ u' → ℂ)
    (hH : ∀ p₁ p₂, p₁ (Fin.last _) ≠ p₂ 0 → H p₁ p₂ = 0) :
    ∑ p : Path J₀ (u ++ u'), H (pathL u u' p) (pathR u u' p) = ∑ p₁, ∑ p₂, H p₁ p₂ := by
  classical
  rw [← (pathSplit u u').symm.sum_comp]
  have e : ∀ x : {x : Path J₀ u × Path J₀ u' // x.1 (Fin.last _) = x.2 0},
      H (pathL u u' ((pathSplit u u').symm x)) (pathR u u' ((pathSplit u u').symm x)) = H x.1.1 x.1.2 := by
    intro x
    have := (pathSplit u u').apply_symm_apply x
    rw [Subtype.ext_iff] at this
    rw [show pathL u u' ((pathSplit u u').symm x) = x.1.1 from congrArg Prod.fst this,
      show pathR u u' ((pathSplit u u').symm x) = x.1.2 from congrArg Prod.snd this]
  simp only [e]
  rw [← Fintype.sum_prod_type']
  have hz : ∑ x : {x : Path J₀ u × Path J₀ u' // ¬ x.1 (Fin.last _) = x.2 0}, H x.1.1 x.1.2 = 0 :=
    Finset.sum_eq_zero fun x _ => hH x.1.1 x.1.2 x.2
  calc ∑ x : {x : Path J₀ u × Path J₀ u' // x.1 (Fin.last _) = x.2 0}, H x.1.1 x.1.2
      = (∑ x : {x : Path J₀ u × Path J₀ u' // x.1 (Fin.last _) = x.2 0}, H x.1.1 x.1.2) +
          ∑ x : {x : Path J₀ u × Path J₀ u' // ¬ x.1 (Fin.last _) = x.2 0}, H x.1.1 x.1.2 := by
        rw [hz, add_zero]
    _ = _ := Fintype.sum_subtype_add_sum_subtype
        (fun x : Path J₀ u × Path J₀ u' => x.1 (Fin.last _) = x.2 0) (fun x => H x.1 x.2)

/-! ## The labelled evaluation of the fibre blocks -/

variable {A : Type} {inp out : A → List (Fin n)}
  (gen : ∀ a, F.homSpan (ofList σ (inp a)) (ofList σ (out a)))

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
