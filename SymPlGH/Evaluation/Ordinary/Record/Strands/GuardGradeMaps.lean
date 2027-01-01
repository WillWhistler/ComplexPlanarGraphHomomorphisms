module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardCounit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LegPositions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegs
public import SymPlGH.Evaluation.Ordinary.Record.FibreMatrix

/-!
# The grade laws of the guarded roles from grade readers in the fibre

At the counit the grade projectors are read; a tag specifies a full opened point and is pinned in the fibre, a
pin need not be a map of the original palette, the copy adds the grades of its outputs, and the
unit of `A` lies in the unit grade (Lemma 17.27). In Kronecker coordinates an operator by position
keeping the labels is the
operator at that position of its blocks on the letter there (`kronAt_conj_posOp_blocks`). An operator between
projectors by position vanishes when the projectors lie under operators by position between which it vanishes
(`conj_posOp_sandwich`); on the words of the copy, of the counit and of the root this reads the vanishing of the
fibre block off a vanishing of the fibre between the grade readers at positions (`copy_shape_zero`,
`counit_shape_zero`, `root_shape_zero`).

Let the projectors of the tags of `A` lie under diagonal grade operators in Kronecker coordinates whose blocks on `A`
are grade readers of the fibre (`hGKB`). Then the configured blocks of the copy and of the counit keep the grade laws
of their roles when the family of the copy vanishes between the grade readers off the law of the copy and the family of
the counit vanishes after the grade readers of the grades other than the unit (`guardLaws_of_gradeBlocks`); and a
nonzero entry of the block of the root has its output strands at the unit grade when the family of the root vanishes
before the grade readers of the other grades (`root_unit_of_gradeBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix
open scoped Matrix Kronecker BigOperators

section Algebra

/-- **A product of two operators conjugated by an isometry splits** when the second keeps the range of the isometry
(`hK`). -/
theorem conj_mul_of_absorb {o o' : Type} [Fintype o] [Fintype o'] (K : Matrix o o' ℂ) (P Q : Matrix o o ℂ)
    (hK : K * Kᴴ * Q * K = Q * K) : Kᴴ * (P * Q) * K = Kᴴ * P * K * (Kᴴ * Q * K) := by
  calc Kᴴ * (P * Q) * K = Kᴴ * P * (Q * K) := by simp only [Matrix.mul_assoc]
    _ = Kᴴ * P * (K * Kᴴ * Q * K) := by rw [hK]
    _ = Kᴴ * P * K * (Kᴴ * Q * K) := by simp only [Matrix.mul_assoc]

/-- **A product between projectors vanishes when they lie under projectors between which it vanishes** (in matrices):
the projectors `PF` on the output and `QF` on the input absorb `PG` and `QG`, which keep the ranges of the isometries
`K` and `K'`. -/
theorem sandwich_zero {o o' i i' : Type} [Fintype o] [Fintype o'] [Fintype i] [Fintype i']
    (K : Matrix o o' ℂ) (K' : Matrix i i' ℂ) (PF PG : Matrix o o ℂ) (QF QG : Matrix i i ℂ) (Y : Matrix o' i' ℂ)
    (hK : K * Kᴴ * PG * K = PG * K) (hK' : K'ᴴ * QG * (K' * K'ᴴ) = K'ᴴ * QG)
    (hP : PF * PG = PF) (hQ : QG * QF = QF) (h0 : Kᴴ * PG * K * Y * (K'ᴴ * QG * K') = 0) :
    Kᴴ * PF * K * Y * K'ᴴ * QF * K' = 0 := by
  have eo : Kᴴ * PF * K = Kᴴ * PF * K * (Kᴴ * PG * K) := by
    rw [← conj_mul_of_absorb K PF PG hK, hP]
  have ei : K'ᴴ * QF * K' = K'ᴴ * QG * K' * (K'ᴴ * QF * K') := by
    calc K'ᴴ * QF * K' = K'ᴴ * QG * QF * K' := by rw [Matrix.mul_assoc K'ᴴ QG, hQ]
      _ = K'ᴴ * QG * (K' * K'ᴴ) * QF * K' := by rw [hK']
      _ = K'ᴴ * QG * K' * (K'ᴴ * QF * K') := by simp only [Matrix.mul_assoc]
  calc Kᴴ * PF * K * Y * K'ᴴ * QF * K' = Kᴴ * PF * K * Y * (K'ᴴ * QF * K') := by simp only [Matrix.mul_assoc]
    _ = Kᴴ * PF * K * (Kᴴ * PG * K * Y * (K'ᴴ * QG * K')) * (K'ᴴ * QF * K') := by
        conv_lhs => rw [eo, ei]
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- A product with a vanishing middle factor vanishes at every entry. -/
theorem mul_mid_apply_zero {α β γ δ : Type} [Fintype β] [Fintype γ] (A : Matrix α β ℂ) (M : Matrix β γ ℂ)
    (B : Matrix γ δ ℂ) (h : M = 0) (o : α) (i : δ) : (A * M * B) o i = 0 := by
  rw [h, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

end Algebra

section Lists

variable {n : ℕ}

/-- The letter at a position of a word of one letter. -/
theorem getElem_of_eq_single {w : List (Fin n)} {x : Fin n} (hw : w = [x]) (m : ℕ) (hm : m < w.length) :
    w[m] = x := by
  subst hw
  simp only [List.length_cons, List.length_nil] at hm
  obtain rfl : m = 0 := by omega
  rfl

/-- The letter at a position of a word of one letter repeated. -/
theorem getElem_of_eq_pair {w : List (Fin n)} {x : Fin n} (hw : w = [x, x]) (m : ℕ) (hm : m < w.length) :
    w[m] = x := by
  subst hw
  simp only [List.length_cons, List.length_nil] at hm
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> rfl

end Lists

section Positions

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **An operator by position in Kronecker coordinates is the operator at that position of its blocks**: the operator
by position equal to `P` at a position and to the identity elsewhere, when `P` keeps the labels and its blocks on the
letter at the position, read through the letter columns, are `B`. -/
theorem kronAt_conj_posOp_blocks (P : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hP : ∀ x s s', P x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (B : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
    (u : List (Fin n)) (m : ℕ) (hm : m < u.length) (x : Fin n) (hx : u[m] = x)
    (hPB : ∀ a b, (letterCol Φ σ x a b)ᴴ * P x * letterCol Φ σ x a b = B x a b) (a c : J₀) :
    (kronAt Φ σ u a c)ᴴ * posOp u (PosFam.single m P) * kronAt Φ σ u a c = shapeAt Φ σ B u m a c := by
  subst hx
  rw [kronAt_conj_posOp_single Φ σ P hP u m a c]
  exact congrFun (congrFun (shapeAt_congr Φ σ _ _ u m hm (funext fun a => funext fun b => hPB a b)) a) c

/-- The fibre of a vanishing generated map vanishes. -/
theorem map_eq_zero_of {X Y : Word L} {A : Mat F.dim X Y} (hA : A ∈ F.homSpan X Y) (h : A = 0) (a c : J₀) :
    Φ.map ⟨A, hA⟩ a c = 0 := by
  have e : (⟨A, hA⟩ : F.homSpan X Y) = (0 : ℂ) • ⟨A, hA⟩ := Subtype.ext (by simp [h])
  rw [e, Φ.map_smul, zero_smul]

/-- **An operator between projectors by position vanishes** when the projectors absorb label-diagonal operators by
position (`hP`, `hQ`) between which it vanishes, all read on the fibres through the Kronecker embeddings. -/
theorem conj_posOp_sandwich {wo wi : List (Fin n)} (a c : J₀) (Fo Go Fi Gi : PosFam (pdim Φ σ))
    (hGo : LabelDiag Φ σ Go) (hGi : LabelDiag Φ σ Gi) (hP : posOp wo Fo * posOp wo Go = posOp wo Fo)
    (hQ : posOp wi Gi * posOp wi Fi = posOp wi Fi)
    (Y : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ)
    (h0 : (kronAt Φ σ wo a c)ᴴ * posOp wo Go * kronAt Φ σ wo a c * Y *
      ((kronAt Φ σ wi a c)ᴴ * posOp wi Gi * kronAt Φ σ wi a c) = 0) :
    (kronAt Φ σ wo a c)ᴴ * posOp wo Fo * kronAt Φ σ wo a c * Y * (kronAt Φ σ wi a c)ᴴ * posOp wi Fi *
      kronAt Φ σ wi a c = 0 :=
  sandwich_zero _ _ _ _ _ _ Y (kronAt_posOp Φ σ wo Go hGo a c) (kronAt_conj_posOp Φ σ wi Gi hGi a c) hP hQ h0

/-- A diagonal family by position keeps the labels. -/
theorem labelDiag_single_diag (m : ℕ) (Q : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hQ : ∀ x s s', s ≠ s' → Q x s s' = 0) : LabelDiag Φ σ (PosFam.single m Q) :=
  labelDiag_single Φ σ m Q fun x s s' h => by
    by_cases e : s = s'
    · rw [e]
    · exact absurd (hQ x s s' e) h

/-- A diagonal matrix keeps the labels of the coordinates. -/
theorem coordLabels_of_diag (Q : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hQ : ∀ x s s', s ≠ s' → Q x s s' = 0) (x : Fin n) (s s' : Fin (pdim Φ σ x)) (h : Q x s s' ≠ 0) :
    coordLabels Φ σ x s = coordLabels Φ σ x s' := by
  by_cases e : s = s'
  · rw [e]
  · exact absurd (hQ x s s' e) h

variable {Φ σ}

/-- **The block of a copy vanishes between projectors under grade operators** when its fibre vanishes between the
grade operators at the positions: on the words `[x, x]` and `[x]`, the projectors `Fo` of the outputs lie on the
operators `Q₁`, `Q₂` at their positions and the projector `Fi` of the input under `Q₀`, whose blocks on `x` are `B₁`,
`B₂`, `B₀`. -/
theorem copy_shape_zero {x : Fin n} {wo wi : List (Fin n)} (hwo : wo = [x, x]) (hwi : wi = [x]) (a c : J₀)
    (Fo Fi : PosFam (pdim Φ σ)) (Q₁ Q₂ Q₀ : ∀ y : Fin n, Matrix (Fin (pdim Φ σ y)) (Fin (pdim Φ σ y)) ℂ)
    (hQ₁ : ∀ y s s', s ≠ s' → Q₁ y s s' = 0) (hQ₂ : ∀ y s s', s ≠ s' → Q₂ y s s' = 0)
    (hQ₀ : ∀ y s s', s ≠ s' → Q₀ y s s' = 0)
    (hF₁ : Fo 0 x * Q₁ x = Fo 0 x) (hF₂ : Fo 1 x * Q₂ x = Fo 1 x) (hF₀ : Q₀ x * Fi 0 x = Fi 0 x)
    (B₁ B₂ B₀ : ∀ y : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ y)) a b) (Φ.Idx (.letter (σ y)) a b) ℂ)
    (hB₁ : ∀ a b, (letterCol Φ σ x a b)ᴴ * Q₁ x * letterCol Φ σ x a b = B₁ x a b)
    (hB₂ : ∀ a b, (letterCol Φ σ x a b)ᴴ * Q₂ x * letterCol Φ σ x a b = B₂ x a b)
    (hB₀ : ∀ a b, (letterCol Φ σ x a b)ᴴ * Q₀ x * letterCol Φ σ x a b = B₀ x a b)
    (Y : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ)
    (h0 : shapeAt Φ σ B₁ wo 0 a c * shapeAt Φ σ B₂ wo 1 a c * Y * shapeAt Φ σ B₀ wi 0 a c = 0) :
    (kronAt Φ σ wo a c)ᴴ * posOp wo Fo * kronAt Φ σ wo a c * Y * (kronAt Φ σ wi a c)ᴴ *
      posOp wi Fi * kronAt Φ σ wi a c = 0 := by
  have hlo : wo.length = 2 := by rw [hwo]; rfl
  have hli : wi.length = 1 := by rw [hwi]; rfl
  refine conj_posOp_sandwich Φ σ a c Fo (PosFam.single 0 Q₁ * PosFam.single 1 Q₂) Fi (PosFam.single 0 Q₀)
    ((labelDiag_single_diag Φ σ 0 Q₁ hQ₁).mul Φ σ (labelDiag_single_diag Φ σ 1 Q₂ hQ₂))
    (labelDiag_single_diag Φ σ 0 Q₀ hQ₀) ?_ ?_ _ ?_
  · rw [posOp_mul]
    refine posOp_congr_at _ fun m hm => ?_
    rw [getElem_of_eq_pair hwo m hm]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · show Fo 0 x * ((if (0 : ℕ) = 0 then Q₁ else 1) x * (if (0 : ℕ) = 1 then Q₂ else 1) x) = Fo 0 x
      rw [ite_eq_left rfl, ite_eq_right (by omega), Pi.one_apply, Matrix.mul_one, hF₁]
    · show Fo 1 x * ((if (1 : ℕ) = 0 then Q₁ else 1) x * (if (1 : ℕ) = 1 then Q₂ else 1) x) = Fo 1 x
      rw [ite_eq_right (by omega), ite_eq_left rfl, Pi.one_apply, Matrix.one_mul, hF₂]
  · rw [posOp_mul]
    refine posOp_congr_at _ fun m hm => ?_
    rw [getElem_of_eq_single hwi m hm]
    obtain rfl : m = 0 := by omega
    show (if (0 : ℕ) = 0 then Q₀ else 1) x * Fi 0 x = Fi 0 x
    rw [ite_eq_left rfl, hF₀]
  · rw [← posOp_mul, conj_mul_of_absorb _ _ _
      (kronAt_posOp Φ σ wo _ (labelDiag_single_diag Φ σ 1 Q₂ hQ₂) a c),
      kronAt_conj_posOp_blocks Φ σ Q₁ (coordLabels_of_diag Φ σ Q₁ hQ₁) B₁ wo 0 (by omega) x
        (getElem_of_eq_pair hwo 0 (by omega)) hB₁ a c,
      kronAt_conj_posOp_blocks Φ σ Q₂ (coordLabels_of_diag Φ σ Q₂ hQ₂) B₂ wo 1 (by omega) x
        (getElem_of_eq_pair hwo 1 (by omega)) hB₂ a c,
      kronAt_conj_posOp_blocks Φ σ Q₀ (coordLabels_of_diag Φ σ Q₀ hQ₀) B₀ wi 0 (by omega) x
        (getElem_of_eq_single hwi 0 (by omega)) hB₀ a c]
    exact h0

/-- **The block of a counit vanishes after a projector under a grade operator** when its fibre vanishes after the
grade operator at the position: on the input word `[x]` the projector `Fi` of the input lies under `Q₀`, whose blocks
on `x` are `B₀`. -/
theorem counit_shape_zero {x : Fin n} {wo wi : List (Fin n)} (hwi : wi = [x]) (a c : J₀)
    (Fo Fi : PosFam (pdim Φ σ)) (Q₀ : ∀ y : Fin n, Matrix (Fin (pdim Φ σ y)) (Fin (pdim Φ σ y)) ℂ)
    (hQ₀ : ∀ y s s', s ≠ s' → Q₀ y s s' = 0) (hF₀ : Q₀ x * Fi 0 x = Fi 0 x)
    (B₀ : ∀ y : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ y)) a b) (Φ.Idx (.letter (σ y)) a b) ℂ)
    (hB₀ : ∀ a b, (letterCol Φ σ x a b)ᴴ * Q₀ x * letterCol Φ σ x a b = B₀ x a b)
    (Y : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ) (h0 : Y * shapeAt Φ σ B₀ wi 0 a c = 0) :
    (kronAt Φ σ wo a c)ᴴ * posOp wo Fo * kronAt Φ σ wo a c * Y * (kronAt Φ σ wi a c)ᴴ *
      posOp wi Fi * kronAt Φ σ wi a c = 0 := by
  have hli : wi.length = 1 := by rw [hwi]; rfl
  refine conj_posOp_sandwich Φ σ a c Fo 1 Fi (PosFam.single 0 Q₀) (labelDiag_one Φ σ)
    (labelDiag_single_diag Φ σ 0 Q₀ hQ₀) ?_ ?_ _ ?_
  · rw [posOp_one, Matrix.mul_one]
  · rw [posOp_mul]
    refine posOp_congr_at _ fun m hm => ?_
    rw [getElem_of_eq_single hwi m hm]
    obtain rfl : m = 0 := by omega
    show (if (0 : ℕ) = 0 then Q₀ else 1) x * Fi 0 x = Fi 0 x
    rw [ite_eq_left rfl, hF₀]
  · rw [posOp_one, Matrix.mul_one, kronAt_gram, Matrix.one_mul,
      kronAt_conj_posOp_blocks Φ σ Q₀ (coordLabels_of_diag Φ σ Q₀ hQ₀) B₀ wi 0 (by omega) x
        (getElem_of_eq_single hwi 0 (by omega)) hB₀ a c]
    exact h0

/-- **The block of a root vanishes before a grade operator** when its fibre vanishes before the grade operator at the
position: on the output word `[x]` the operator `Q` at the letter has the blocks `B` on `x`. -/
theorem root_shape_zero {x : Fin n} {wo wi : List (Fin n)} (hwo : wo = [x]) (a c : J₀)
    (Q : ∀ y : Fin n, Matrix (Fin (pdim Φ σ y)) (Fin (pdim Φ σ y)) ℂ) (hQ : ∀ y s s', s ≠ s' → Q y s s' = 0)
    (B : ∀ y : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ y)) a b) (Φ.Idx (.letter (σ y)) a b) ℂ)
    (hB : ∀ a b, (letterCol Φ σ x a b)ᴴ * Q x * letterCol Φ σ x a b = B x a b)
    (Y : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ) (h0 : shapeAt Φ σ B wo 0 a c * Y = 0) :
    posOp wo (PosFam.single 0 Q) * (kronAt Φ σ wo a c * Y * (kronAt Φ σ wi a c)ᴴ) = 0 := by
  have hlo : wo.length = 1 := by rw [hwo]; rfl
  calc posOp wo (PosFam.single 0 Q) * (kronAt Φ σ wo a c * Y * (kronAt Φ σ wi a c)ᴴ) =
        posOp wo (PosFam.single 0 Q) * kronAt Φ σ wo a c * Y * (kronAt Φ σ wi a c)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = kronAt Φ σ wo a c * ((kronAt Φ σ wo a c)ᴴ * posOp wo (PosFam.single 0 Q) * kronAt Φ σ wo a c) * Y *
          (kronAt Φ σ wi a c)ᴴ := by
        rw [← kronAt_posOp Φ σ wo _ (labelDiag_single_diag Φ σ 0 Q hQ) a c]
        simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [kronAt_conj_posOp_blocks Φ σ Q (coordLabels_of_diag Φ σ Q hQ) B wo 0 (by omega) x
          (getElem_of_eq_single hwo 0 (by omega)) hB a c, Matrix.mul_assoc (kronAt Φ σ wo a c), h0,
          Matrix.mul_zero, Matrix.zero_mul]

end Positions

namespace Ribbon

open Strand CodeLegs

section UnitStrands

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {G : Type} [DecidableEq G] [One G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)

/-- **The strands of a coordinate of a word of one letter at the unit grade**: when the diagonal grade operators `Q`
are one at the grade of every coordinate (`hQt`) and an operator vanishes after the grade operators of the grades other
than the unit (`hY`), the strands of the output of a nonzero entry sit at the unit grade. -/
theorem unit_strands_of_posOp {w : List (Fin n)} {x : Fin n} (hw : w = [x]) {β : Type} [Fintype β]
    (Bk : Matrix (WordIdx (pdim Φ σ) w) β ℂ) (Q : G → ∀ y : Fin n, Matrix (Fin (pdim Φ σ y)) (Fin (pdim Φ σ y)) ℂ)
    (hQd : ∀ h y s s', s ≠ s' → Q h y s s' = 0) (hQt : ∀ t, Q (grT Φ σ gr x t) x t t = 1)
    (hY : ∀ h, h ≠ 1 → posOp w (PosFam.single 0 (Q h)) * Bk = 0) (o : WordIdx (pdim Φ σ) w) (i : β)
    (hne : Bk o i ≠ 0) : ∀ c ∈ toListS s w (tupCoords Φ σ crd s gr tup w o), ∃ j, c = crd (1, j) := by
  subst hw
  obtain ⟨t, ⟨⟩⟩ := o
  intro c hc
  rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil] at hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
  refine ⟨tupT Φ σ s tup x t j, ?_⟩
  have h1 : grT Φ σ gr x t = 1 := by
    by_contra h1
    apply hne
    have e := congrFun (congrFun (hY _ h1) ((t, ()) : WordIdx (pdim Φ σ) [x])) i
    rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single ((t, ()) : WordIdx (pdim Φ σ) [x])] at e
    · rw [posOp_cons_apply, posOp_nil_apply] at e
      have hq : PosFam.single 0 (Q (grT Φ σ gr x t)) 0 x t t = 1 := hQt t
      rw [hq, one_mul, one_mul] at e
      exact e
    · rintro ⟨t', ⟨⟩⟩ _ ht'
      have hne' : t ≠ t' := fun h => ht' (by rw [h])
      rw [posOp_cons_apply]
      have hq : PosFam.single 0 (Q (grT Φ σ gr x t)) 0 x t t' = 0 := hQd _ x t t' hne'
      rw [hq, zero_mul, zero_mul]
    · simp
  rw [h1]

end UnitStrands

section Guards

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (GK : G → ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (GB : G → ∀ x : Fin T.letters, ∀ a b : J₀,
    Matrix (Φ.Idx (.letter (someL σ' x)) a b) (Φ.Idx (.letter (someL σ' x)) a b) ℂ)

/-- **The configured blocks of the copy and of the counit keep the grade laws of their roles** (Lemma 17.27), when
the projectors of the tags of `A` lie under the grade operators of their transitions (`hPtR`, `hPtL`, `hPgL`), the grade
operators are diagonal with the grade readers `GB` of the fibre as their blocks on `A` (`hGK`, `hGKB`), the family of
the copy vanishes between the grade readers off the law of the copy (`hcopy`) and the family of the counit vanishes
after the grade readers of the grades other than the unit (`hcounit`). -/
theorem guardLaws_of_gradeBlocks (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hGK : ∀ h x s s', s ≠ s' → GK h x s s' = 0)
    (hGKB : ∀ h a b, (letterCol Φ (someL σ') (ρ.letter .even) a b)ᴴ * GK h (ρ.letter .even) *
      letterCol Φ (someL σ') (ρ.letter .even) a b = GB h (ρ.letter .even) a b)
    (hPtR : ∀ v, Pt (ρ.letter .even) v * GK (tagTr v) (ρ.letter .even) = Pt (ρ.letter .even) v)
    (hPtL : ∀ v, GK (tagTr v) (ρ.letter .even) * Pt (ρ.letter .even) v = Pt (ρ.letter .even) v)
    (hPgL : ∀ v, GK (tagTr v) (ρ.letter .even) * Pg (ρ.letter .even) v = Pg (ρ.letter .even) v)
    (hcopy : ∀ g g₁ g₂ : G, g ≠ g₂ * g₁ → ∀ (z : List (Fin d)) (a c : J₀),
      shapeAt Φ (someL σ') (GB g₁) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))) 0
          a c *
          shapeAt Φ (someL σ') (GB g₂) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy)))
            1 a c *
          Fam z (Fin.castAdd T.letters (ρ.coupon .copy), refs₀) a c *
        shapeAt Φ (someL σ') (GB g) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))) 0
          a c = 0)
    (hcounit : ∀ g : G, g ≠ 1 → ∀ (z : List (Fin d)) (a c : J₀),
      Fam z (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) a c *
        shapeAt Φ (someL σ') (GB g) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))) 0
          a c = 0) :
    GuardLaws ρ roleOf tagTr lineR Pt Pg Fam := by
  refine ⟨fun k τ l o i hne => ?_⟩
  cases k
  all_goals try exact trivial
  case copy =>
    show tagTr τ.1 = tagTr τ.2.2 * tagTr τ.2.1
    by_contra hg
    apply hne
    refine mul_mid_apply_zero _ _ _ ?_ o i
    simp only [cfgFamily, projFamily]
    refine copy_shape_zero (copy_output ρ _ rfl) (copy_input ρ _ rfl) l _ _ _ (GK (tagTr τ.2.1)) (GK (tagTr τ.2.2))
      (GK (tagTr τ.1)) (hGK _) (hGK _) (hGK _) ?_ ?_ ?_ (GB _) (GB _) (GB _) (hGKB _) (hGKB _) (hGKB _) _
      (hcopy _ _ _ hg _ _ _)
    · rw [outPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ, hPtR]
    · rw [outPort_second ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ, hPtR]
    · rw [inPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ, hPtL]
  case counit =>
    show tagTr τ.1 = 1
    by_contra hg
    apply hne
    refine mul_mid_apply_zero _ _ _ ?_ o i
    simp only [cfgFamily, projFamily]
    refine counit_shape_zero (counit_input ρ) l _ _ _ (GK (tagTr τ.1)) (hGK _) ?_ (GB _) (hGKB _) _
      (hcounit _ hg _ _ _)
    rw [counit_inPort ρ roleOf Pt Pg hinj τ, hPgL]

omit [MulAction G J₀] [NeZero d] in
/-- **The output strands of a nonzero entry of the block of the root sit at the unit grade** (Lemma 17.27: the unit
of `A` lies in the unit grade), when the grade operators are diagonal, one at the grade of every coordinate of `A`
(`hGKt`), with the grade readers `GB` of the fibre as their blocks on `A` (`hGKB`), and the family of the root vanishes
before the grade readers of the grades other than the unit (`hroot`). -/
theorem root_unit_of_gradeBlocks {n : ℕ} {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hGK : ∀ h x s s', s ≠ s' → GK h x s s' = 0)
    (hGKt : ∀ t, GK (grT Φ (someL σ') Fr.gr (ρ.letter .even) t) (ρ.letter .even) t t = 1)
    (hGKB : ∀ h a b, (letterCol Φ (someL σ') (ρ.letter .even) a b)ᴴ * GK h (ρ.letter .even) *
      letterCol Φ (someL σ') (ρ.letter .even) a b = GB h (ρ.letter .even) a b)
    (hroot : ∀ h : G, h ≠ 1 → ∀ a c : J₀,
      shapeAt Φ (someL σ') (GB h) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))) 0 a c *
        Fam [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) a c = 0) :
    ∀ (l : J₀) o i, rootBlk ρ Fam l o i ≠ 0 → ∀ c ∈ tupStrands crd Fr tup o, ∃ j, c = crd (1, j) := by
  intro l o i hne
  refine unit_strands_of_posOp crd (sOf ρ) Fr.gr tup (root_output ρ) (rootBlk ρ Fam l) GK hGK hGKt
    (fun h h1 => ?_) o i hne
  unfold rootBlk
  exact root_shape_zero (root_output ρ) l l (GK h) (hGK h) (GB h) (hGKB h) _ (hroot h h1 l l)

end Guards

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
