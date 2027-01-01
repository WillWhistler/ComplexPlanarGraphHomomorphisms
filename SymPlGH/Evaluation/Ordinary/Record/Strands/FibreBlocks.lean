module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RefExpressions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLink
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFrames
/-!
# The labelled evaluation of fibre families of blocks

In a fibre the tensor product joins equal intermediate labels; a reader is a single controlled tensor with columns
given by these operators, and at fixed tags these tracks are deleted (Lemmas 17.16 and 17.27).

The atoms of a plane expression are read in the fibre by any family of label blocks `Ψ k a c`, not
only by the fibres of generated maps: a reader read at an opened point of its code leg is such a
family. The **fibre value** of the expression (`fval`) composes the families and joins a tensor
product by `J` at the middle label (`relKron`). The **fibre blocks** of `Ψ` (`fibreBlkΨ`) are its
blocks in Kronecker coordinates on the coordinate tuples fitting two label paths. Their labelled
evaluation on the embedding of the fibre of the input word is the embedding of the fibre value
(`lvalB_mulVec_fibreEmbΨ`); on a closed expression it is the fibre value at the unit point
(`lvalB_fibreΨ_closed`). With the frames and the configurations of the readers this gives the template
value of a closed plane expression with references as the fibre value of its atoms read at the tags
(`refTemplateValue_eq_fval`). For the fibres of generated maps these are `fibreBlk`, `configuredBlk`
and `ConfiguredAsPhysical`.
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

variable {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- **The fibre value of a plane expression** whose atoms are read by the families of blocks `Ψ`. -/
def fval : ∀ {u v : List (Fin n)}, PExpr A inp out u v → ∀ a c : J₀,
    Matrix (Φ.Idx (ofList σ v) a c) (Φ.Idx (ofList σ u) a c) ℂ
  | _, _, .atom k => Ψ k
  | _, _, .id _ => fun _ _ => 1
  | _, _, .comp f g => fun a c => fval g a c * fval f a c
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => fun a c =>
      Φ.map (appInv (F := F) σ v v') a c * Φ.J (ofList σ v) (ofList σ v') a c *
        relKron Φ (fval f) (fval g) a c * (Φ.J (ofList σ u) (ofList σ u') a c)ᴴ *
          (Φ.map (appInv (F := F) σ u u') a c)ᴴ

open Classical in
/-- **The fibre blocks of a family** at two label paths, in Kronecker coordinates on the coordinate
tuples fitting the paths. -/
def fibreBlkΨ (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) :
    Matrix (WordIdx (pdim Φ σ) (out k)) (WordIdx (pdim Φ σ) (inp k)) ℂ :=
  fun j i => if LabelsFit Φ σ _ q j ∧ LabelsFit Φ σ _ p i then
    (kronAt Φ σ (out k) (p 0) (p (Fin.last _)) * Ψ k (p 0) (p (Fin.last _)) *
      (kronAt Φ σ (inp k) (p 0) (p (Fin.last _)))ᴴ) j i else 0

/-- The block value of an atom applied to a fibre vector. -/
theorem lvalB_atom_mulVecΨ (k : A) (a c : J₀) (ξ : Φ.Idx (ofList σ (inp k)) a c → ℂ) :
    lvalB (fibreBlkΨ Φ σ Ψ) (PExpr.atom (inp := inp) (out := out) k) *ᵥ (fibreEmb Φ σ (inp k) a c *ᵥ ξ) =
      fibreEmb Φ σ (out k) a c *ᵥ (Ψ k a c *ᵥ ξ) := by
  classical
  funext ⟨q, j⟩
  set X := kronAt Φ σ (out k) a c * Ψ k a c * (kronAt Φ σ (inp k) a c)ᴴ
  set V := kronAt Φ σ (inp k) a c *ᵥ ξ
  set Y : WordIdx (pdim Φ σ) (inp k) → ℂ := fun i =>
    if q 0 = a ∧ q (Fin.last _) = c ∧ LabelsFit Φ σ _ q j then X j i * V i else 0
  have hterm : ∀ (p : Path J₀ (inp k)) (i : WordIdx (pdim Φ σ) (inp k)),
      lvalB (fibreBlkΨ Φ σ Ψ) (PExpr.atom (inp := inp) (out := out) k) (q, j) (p, i) *
          (fibreEmb Φ σ (inp k) a c *ᵥ ξ) (p, i) =
        if p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ _ p i then Y i else 0 := by
    intro p i
    rw [fibreEmb_mulVec]
    simp only [lvalB, fibreBlkΨ, Y]
    by_cases hP : p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ _ p i
    · obtain ⟨ha, hc, hf⟩ := hP
      subst ha hc
      simp only [hf, and_self, and_true, ↓reduceIte, X, V]
      by_cases hq : q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) ∧ LabelsFit Φ σ _ q j
      · obtain ⟨hqa, hqc, hqf⟩ := hq
        simp [hqa, hqc, hqf]
      · rw [ite_of_fails hq]
        split_ifs with h1 h2 <;> simp_all
    · rw [ite_of_fails hP, ite_of_fails hP, mul_zero]
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hterm]
  have hY : ∀ i, (∑ p : Path J₀ (inp k), if p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ _ p i then Y i else 0)
      = Y i := fun i => sum_fit_mul Φ σ (inp k) a c i (Y i) (fun hy => by
        apply exists_fit_of_mulVec_ne Φ σ (inp k) a c ξ i
        intro hv
        apply hy
        simp only [Y, V, hv, mul_zero, ite_self])
  simp only [hY, Y]
  rw [fibreEmb_mulVec]
  split_ifs with hq
  · have : X *ᵥ V = kronAt Φ σ (out k) a c *ᵥ (Ψ k a c *ᵥ ξ) := by
      simp only [X, V, Matrix.mulVec_mulVec, Matrix.mul_assoc, kronAt_gram, Matrix.mul_one]
    rw [← this]
    rfl
  · simp

/-- **The labelled evaluation of the fibre blocks computes the fibre value** (Lemmas 17.27 and 17.16):
on the embedding of the fibre of the input word at outer labels `a, c`, it is the embedding of the
output word composed with the fibre value. -/
theorem lvalB_mulVec_fibreEmbΨ : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (a c : J₀)
    (ξ : Φ.Idx (ofList σ u) a c → ℂ),
    lvalB (fibreBlkΨ Φ σ Ψ) e *ᵥ (fibreEmb Φ σ u a c *ᵥ ξ) =
      fibreEmb Φ σ v a c *ᵥ (fval Φ σ Ψ e a c *ᵥ ξ)
  | _, _, .atom k, a, c, ξ => lvalB_atom_mulVecΨ Φ σ Ψ k a c ξ
  | _, _, .id w, a, c, ξ => by
    show (1 : Matrix _ _ ℂ) *ᵥ _ = fibreEmb Φ σ w a c *ᵥ ((1 : Matrix _ _ ℂ) *ᵥ ξ)
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
  | _, _, .comp f g, a, c, ξ => by
    show (lvalB (fibreBlkΨ Φ σ Ψ) g * lvalB (fibreBlkΨ Φ σ Ψ) f) *ᵥ _ =
      fibreEmb Φ σ _ a c *ᵥ ((fval Φ σ Ψ g a c * fval Φ σ Ψ f a c) *ᵥ ξ)
    rw [← Matrix.mulVec_mulVec (M := fval Φ σ Ψ g a c), ← Matrix.mulVec_mulVec, lvalB_mulVec_fibreEmbΨ f a c ξ,
      lvalB_mulVec_fibreEmbΨ g a c]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, a, c, ξ => by
    let U := fibreUnitsOf Φ
    set Q := Φ.map (appInv (F := F) σ u u') a c * Φ.J (ofList σ u) (ofList σ u') a c with hQdef
    have hQ : Q * Qᴴ = 1 := by
      rw [hQdef, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Φ.J _ _ a c),
        (Φ.j_unitary _ _ a c).2, Matrix.one_mul, appInv_unitary]
    have hP : (Φ.map (appInv (F := F) σ u u') a c)ᴴ * Φ.map (appInv (F := F) σ u u') a c = 1 := by
      refine (map_unitary Φ (appInv (F := F) σ u u') ?_ ?_ a c).1
      · change (ofEquiv (appendEquiv' F σ u u').symm)ᴴ * ofEquiv (appendEquiv' F σ u u').symm = 1
        rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_mul_symm]
      · change ofEquiv (appendEquiv' F σ u u').symm * (ofEquiv (appendEquiv' F σ u u').symm)ᴴ = 1
        rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_symm_mul]
    have hQQ : Qᴴ * Q = 1 := by
      rw [hQdef, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Φ.map _ a c), hP,
        Matrix.one_mul, (Φ.j_unitary _ _ a c).1]
    have hval : fval Φ σ Ψ (PExpr.tensor f g) a c * Q =
        Φ.map (appInv (F := F) σ v v') a c * Φ.J (ofList σ v) (ofList σ v') a c *
          relKron Φ (fval Φ σ Ψ f) (fval Φ σ Ψ g) a c := by
      show (Φ.map (appInv (F := F) σ v v') a c * Φ.J (ofList σ v) (ofList σ v') a c *
          relKron Φ (fval Φ σ Ψ f) (fval Φ σ Ψ g) a c * (Φ.J (ofList σ u) (ofList σ u') a c)ᴴ *
            (Φ.map (appInv (F := F) σ u u') a c)ᴴ) * Q = _
      have hQh : (Φ.J (ofList σ u) (ofList σ u') a c)ᴴ * (Φ.map (appInv (F := F) σ u u') a c)ᴴ = Qᴴ := by
        rw [hQdef, Matrix.conjTranspose_mul]
      have key : Φ.map (appInv (F := F) σ v v') a c * Φ.J (ofList σ v) (ofList σ v') a c *
          relKron Φ (fval Φ σ Ψ f) (fval Φ σ Ψ g) a c * (Φ.J (ofList σ u) (ofList σ u') a c)ᴴ *
            (Φ.map (appInv (F := F) σ u u') a c)ᴴ * Q =
          Φ.map (appInv (F := F) σ v v') a c * Φ.J (ofList σ v) (ofList σ v') a c *
            relKron Φ (fval Φ σ Ψ f) (fval Φ σ Ψ g) a c * (Qᴴ * Q) := by
        rw [← hQh]; simp only [Matrix.mul_assoc]
      rw [key, hQQ, Matrix.mul_one]
    -- it suffices to check the vectors `Q e_r`, which span
    suffices hcols : ∀ r, lvalB (fibreBlkΨ Φ σ Ψ) (PExpr.tensor f g) *ᵥ
        (fibreEmb Φ σ (u ++ u') a c *ᵥ (Q *ᵥ Pi.single r 1)) =
        fibreEmb Φ σ (v ++ v') a c *ᵥ (fval Φ σ Ψ (PExpr.tensor f g) a c *ᵥ (Q *ᵥ Pi.single r 1)) by
      have hlin : ∀ ζ : RelIdx Φ (ofList σ u) (ofList σ u') a c → ℂ,
          lvalB (fibreBlkΨ Φ σ Ψ) (PExpr.tensor f g) *ᵥ (fibreEmb Φ σ (u ++ u') a c *ᵥ (Q *ᵥ ζ)) =
          fibreEmb Φ σ (v ++ v') a c *ᵥ (fval Φ σ Ψ (PExpr.tensor f g) a c *ᵥ (Q *ᵥ ζ)) := by
        intro ζ
        have hζ : ζ = ∑ r, ζ r • Pi.single r 1 := by
          funext r'
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hζ]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hcols]
      have hξ : ξ = Q *ᵥ (Qᴴ *ᵥ ξ) := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      rw [hξ]
      exact hlin _
    intro ⟨b, (y, z)⟩
    have hq : Q *ᵥ Pi.single (⟨b, (y, z)⟩ : RelIdx Φ (ofList σ u) (ofList σ u') a c) 1 =
        Φ.map (appInv (F := F) σ u u') a c *ᵥ (Φ.J (ofList σ u) (ofList σ u') a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m)
            (I₂ := fun m => Φ.Idx (ofList σ u') m c) b (Pi.single y 1) (Pi.single z 1)) := by
      rw [relTensorVec_single, hQdef, Matrix.mulVec_mulVec]
    have hright : fval Φ σ Ψ (PExpr.tensor f g) a c *ᵥ (Q *ᵥ Pi.single ⟨b, (y, z)⟩ 1) =
        Φ.map (appInv (F := F) σ v v') a c *ᵥ (Φ.J (ofList σ v) (ofList σ v') a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (ofList σ v) a m) (I₂ := fun m => Φ.Idx (ofList σ v') m c) b
            (fval Φ σ Ψ f a b *ᵥ Pi.single y 1)
            (fval Φ σ Ψ g b c *ᵥ Pi.single z 1)) := by
      rw [Matrix.mulVec_mulVec, hval, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, relKron_mulVec_single]
    rw [hright, hq]
    funext ⟨q, j⟩
    rw [fibreEmb_append Φ σ U v v' a b c, ← lvalB_mulVec_fibreEmbΨ f a b, ← lvalB_mulVec_fibreEmbΨ g b c]
    set G1 := fibreEmb Φ σ u a b *ᵥ (Pi.single y 1 : Φ.Idx (ofList σ u) a b → ℂ) with hG1
    set G2 := fibreEmb Φ σ u' b c *ᵥ (Pi.single z 1 : Φ.Idx (ofList σ u') b c → ℂ) with hG2
    set F1 : Path J₀ u × WordIdx (pdim Φ σ) u → ℂ := fun x =>
      lvalB (fibreBlkΨ Φ σ Ψ) f (pathL v v' q, (appendEquiv (pdim Φ σ) v v' j).1) x * G1 x with hF1
    set F2 : Path J₀ u' × WordIdx (pdim Φ σ) u' → ℂ := fun x =>
      lvalB (fibreBlkΨ Φ σ Ψ) g (pathR v v' q, (appendEquiv (pdim Φ σ) v v' j).2) x * G2 x with hF2
    have hG : ∀ (p : Path J₀ (u ++ u')) (i : WordIdx (pdim Φ σ) (u ++ u')),
        (fibreEmb Φ σ (u ++ u') a c *ᵥ (Φ.map (appInv (F := F) σ u u') a c *ᵥ
          (Φ.J (ofList σ u) (ofList σ u') a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m)
            (I₂ := fun m => Φ.Idx (ofList σ u') m c) b (Pi.single y 1) (Pi.single z 1)))) (p, i) =
          G1 (pathL u u' p, (appendEquiv (pdim Φ σ) u u' i).1) *
            G2 (pathR u u' p, (appendEquiv (pdim Φ σ) u u' i).2) :=
      fun p i => fibreEmb_append Φ σ U u u' a b c _ _ p i
    have step1 : (lvalB (fibreBlkΨ Φ σ Ψ) (PExpr.tensor f g) *ᵥ
        (fibreEmb Φ σ (u ++ u') a c *ᵥ (Φ.map (appInv (F := F) σ u u') a c *ᵥ
          (Φ.J (ofList σ u) (ofList σ u') a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m)
            (I₂ := fun m => Φ.Idx (ofList σ u') m c) b (Pi.single y 1) (Pi.single z 1))))) (q, j) =
        ∑ p : Path J₀ (u ++ u'), ∑ i : WordIdx (pdim Φ σ) (u ++ u'),
          F1 (pathL u u' p, (appendEquiv (pdim Φ σ) u u' i).1) *
            F2 (pathR u u' p, (appendEquiv (pdim Φ σ) u u' i).2) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hG p i]
      simp only [lvalB, hF1, hF2]
      ring
    have step2 : ∀ p : Path J₀ (u ++ u'), ∑ i : WordIdx (pdim Φ σ) (u ++ u'),
        F1 (pathL u u' p, (appendEquiv (pdim Φ σ) u u' i).1) *
          F2 (pathR u u' p, (appendEquiv (pdim Φ σ) u u' i).2) =
        (∑ i₁, F1 (pathL u u' p, i₁)) * ∑ i₂, F2 (pathR u u' p, i₂) := by
      intro p
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type',
        ← (appendEquiv (pdim Φ σ) u u').sum_comp (fun w => F1 (pathL u u' p, w.1) * F2 (pathR u u' p, w.2))]
    rw [step1]
    simp only [step2]
    rw [sum_paths_append u u' (fun p₁ p₂ => (∑ i₁, F1 (p₁, i₁)) * ∑ i₂, F2 (p₂, i₂)) ?_]
    · rw [← Finset.sum_mul_sum, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
    · intro p₁ p₂ hne
      by_cases h₁ : ∀ i₁, G1 (p₁, i₁) = 0
      · simp [hF1, h₁]
      · push Not at h₁
        obtain ⟨i₁, hi₁⟩ := h₁
        have hb : p₁ (Fin.last _) = b := by
          rw [hG1, fibreEmb_mulVec] at hi₁
          split_ifs at hi₁ with hc
          · exact hc.2.1
          · exact absurd rfl hi₁
        have h₂ : ∀ i₂, G2 (p₂, i₂) = 0 := by
          intro i₂
          rw [hG2, fibreEmb_mulVec]
          rw [ite_of_fails]
          rintro ⟨h0, _⟩
          exact hne (hb.trans h0.symm)
        simp [hF2, h₂]

/-- **The labelled evaluation of the fibre blocks at one exterior label is the fibre value at the unit
point.** -/
theorem lvalB_fibreΨ_closed (e : PExpr A inp out [] []) (x : J₀) :
    lvalB (fibreBlkΨ Φ σ Ψ) e (atLabel x, ()) (atLabel x, ()) =
      (fval Φ σ Ψ e x x *ᵥ Pi.single (Φ.unitPt x) 1) (Φ.unitPt x) := by
  classical
  have h := congrFun (lvalB_mulVec_fibreEmbΨ Φ σ Ψ e x x (Pi.single (Φ.unitPt x) 1)) (atLabel x, ())
  have hpath : ∀ p : Path J₀ ([] : List (Fin n)), p 0 = x → p = atLabel x := by
    intro p hp
    funext i
    have : i = 0 := Fin.ext (by
      have h' := i.isLt
      simp only [List.length_nil, zero_add, Nat.lt_one_iff] at h'
      simp)
    subst this
    exact hp
  have hcol : ∀ p : Path J₀ ([] : List (Fin n)),
      (fibreEmb Φ σ [] x x *ᵥ (Pi.single (Φ.unitPt x) 1 : Φ.Idx (ofList σ []) x x → ℂ)) (p, ()) =
        if p = atLabel x then 1 else 0 := by
    intro p
    rw [fibreEmb_mulVec]
    by_cases hp : p 0 = x
    · rw [ite_of_holds ⟨hp, hp, trivial⟩, ite_of_holds (hpath p hp), mulVec_single_one]
      rfl
    · rw [ite_of_fails (fun h => hp h.1), ite_of_fails (fun h => hp (congrFun h 0))]
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (atLabel x)] at h
  · rw [Fintype.sum_unique] at h
    change lvalB (fibreBlkΨ Φ σ Ψ) e (atLabel x, ()) (atLabel x, ()) *
      (fibreEmb Φ σ [] x x *ᵥ (Pi.single (Φ.unitPt x) 1 : Φ.Idx (ofList σ []) x x → ℂ)) (atLabel x, ()) = _ at h
    rw [hcol, ite_of_holds rfl, mul_one] at h
    rw [h, fibreEmb_mulVec, ite_of_holds ⟨rfl, rfl, trivial⟩]
    have hsub : Subsingleton (Φ.Idx (ofList σ []) x x) := unit_subsingleton Φ x x
    rw [mulVec, dotProduct, Fintype.sum_eq_single (Φ.unitPt x) (fun y hy => absurd (Subsingleton.elim y _) hy),
      kronAt_nil, one_mul]
  · intro p _ hp
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hcol, ite_of_fails hp, mul_zero]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp
open Matrix
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {A : Type} {inp out : A → List (Fin n)}

open Classical in
/-- **The configured fibre block of a family**: its fibre block at two label paths related by the law
of its configuration, and zero otherwise. -/
def configuredBlkΨ (law : ∀ a, Path J₀ (inp a) → Option (Path J₀ (out a)))
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ) (a : A)
    (p : Path J₀ (inp a)) (q : Path J₀ (out a)) : Matrix (WordIdx (pdim Φ σ) (out a)) (WordIdx (pdim Φ σ) (inp a)) ℂ :=
  if law a p = some q then fibreBlkΨ Φ σ Ψ a p q else 0

/-- **The configurations are those forced by the readers**, for two families of fibre blocks: on the
closed expression, at every exterior label, the configured blocks of the configured family `Ψc`
evaluate as the blocks of the family `Ψ`. At a guarded role `Ψc` is the role between the projectors of
the readers of its group, elsewhere it is `Ψ`. -/
def ConfiguredAsFibre (law : ∀ a, Path J₀ (inp a) → Option (Path J₀ (out a)))
    (Ψc Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)
    (e : PExpr A inp out [] []) : Prop :=
  ∀ x : J₀, lvalB (configuredBlkΨ Φ σ law Ψc) e (atLabel x, ()) (atLabel x, ()) =
    lvalB (fibreBlkΨ Φ σ Ψ) e (atLabel x, ()) (atLabel x, ())

/-- **Configurations compose with an absorption**: configured blocks evaluating as the blocks of the
configured family, which evaluate as the blocks of a second family, evaluate as the latter. -/
theorem ConfiguredAsFibre.trans {law : ∀ a, Path J₀ (inp a) → Option (Path J₀ (out a))}
    {Ψc Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ}
    {e : PExpr A inp out [] []} (h : ConfiguredAsFibre Φ σ law Ψc Ψc e)
    (habs : ∀ x : J₀, lvalB (fibreBlkΨ Φ σ Ψc) e (atLabel x, ()) (atLabel x, ()) =
      lvalB (fibreBlkΨ Φ σ Ψ) e (atLabel x, ()) (atLabel x, ())) :
    ConfiguredAsFibre Φ σ law Ψc Ψ e := fun x => (h x).trans (habs x)

end SymPlGH.Evaluation.Ordinary.TypedRecord
