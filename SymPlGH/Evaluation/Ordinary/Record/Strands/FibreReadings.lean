module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreWords
public import SymPlGH.Evaluation.Odd.Record.ComplexRays
public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The family of fibre readings

Each average is a single physical loop divided by `dim V`, with a separate loop for each factor of a product; the
tags pass these loops and can be copied, tied, pinned, permuted and summed by their code operations, and at the opened
points the passages are literal (Lemmas 17.19 and 17.27); at a fixed arity there are only finitely many signatures,
and a finite union of fixed linear images of finitely many rays again has finite type (Lemma 17.24).

Fix a label `x`. A **fibre reading** of `n` tags is a function whose image under `κ` is, at the tags
`t`, the value of a ray-realized map `M : κ^m → 1` at the opened points read through a map of
positions `pos : Fin m → Fin n`: the conjugate of the coordinate at the unit point of the fibre of `M`
at `(x, x)` applied to the point of the tuple `e ∘ t ∘ pos` (`rval`). The fibre readings form a closed
record family (`readingFamily`):

* the unit is the identity of the empty word;
* a product is the tensor product of the two maps after the splitting of the legs;
* reindexing changes only the map of positions;
* the sum over the last tag inserts a summed leg by the adjoint of the counit and reindexes.

They have finitely many rays at every arity when the alphabet has finitely many rays of diagrams at
every boundary (`readingFamily_rays_finite`): every reading is read through the identity map of
positions after a reindexing, so it is a linear image of a map of the fixed boundary `1 → κ^n`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Problem.CaiChen
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (C : CodeFibre Φ D)

/-- **The value of a map of code legs at opened points**: the conjugate of the coordinate at the unit
point of its fibre at `(x, x)` applied to the point `w`. -/
def rval (x : J₀) {X : Word (Option ι)} (M : Mat F.dim X .empty) (hM : M ∈ F.homSpan X .empty)
    (w : PIdx D X) : ℂ :=
  star ((Φ.map ⟨M, hM⟩ x x *ᵥ ptW C X x w) (Φ.unitPt x))

variable {C}

/-- A vector of the unit fibre is its coordinate at the unit point. -/
theorem unitVec_eq (x : J₀) (v : Φ.Idx .empty x x → ℂ) : v = v (Φ.unitPt x) • Pi.single (Φ.unitPt x) 1 := by
  have hsub : Subsingleton (Φ.Idx .empty x x) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Φ.unit_dim]
    simp
  funext k
  rw [Subsingleton.elim k (Φ.unitPt x)]
  simp

/-- The loop value of a composite `M * N` at `w` is the loop value of `M` at `φ w`. -/
theorem rval_comp (x : J₀) {X Y : Word (Option ι)} {M : Mat F.dim Y .empty} {N : Mat F.dim X Y}
    (hM : M ∈ F.homSpan Y .empty) (hN : N ∈ F.homSpan X Y) {φ : PIdx D X → PIdx D Y}
    (hφ : PtMap C N hN φ) (w : PIdx D X) :
    rval C x (M * N) (F.comp_mem hN hM) w = rval C x M hM (φ w) := by
  unfold rval
  rw [Φ.map_comp ⟨N, hN⟩ ⟨M, hM⟩ x x, ← Matrix.mulVec_mulVec, hφ x w]

/-! ## The family -/

variable (C) {d : ℕ} (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ) (e : Fin d ≃ Fin D) (x : J₀)

/-- **The fibre readings of `n` tags.** -/
def readingFunctions (n : ℕ) : Set ((Fin n → Fin d) → P.K) :=
  {f | ∃ (m : ℕ) (M : Mat F.dim (kWord (ι := ι) m) .empty) (hM : RReal M) (pos : Fin m → Fin n),
    ∀ t, κ (f t) = rval C x M hM.mem ((kIdx ι D m).symm (e ∘ t ∘ pos))}

variable {C P κ e x} {O : CodeOps F}

/-- The constant `1` is a reading function. -/
theorem readingFunctions_one (n : ℕ) : (fun _ => (1 : P.K)) ∈ readingFunctions C P κ e x n := by
  refine ⟨0, (1 : Mat F.dim (.empty : Word (Option ι)) .empty), RReal.one _, Fin.elim0, fun t => ?_⟩
  rw [map_one]
  show (1 : ℂ) = star ((Φ.map (X := .empty) (Y := .empty) ⟨1, F.one_mem _⟩ x x *ᵥ
    ptW C .empty x ()) (Φ.unitPt x))
  rw [Φ.map_one, Matrix.one_mulVec]
  show (1 : ℂ) = star ((Pi.single (Φ.unitPt x) (1 : ℂ) : Φ.Idx .empty x x → ℂ) (Φ.unitPt x))
  simp

/-- Reading functions are closed under reindexing the coordinates. -/
theorem readingFunctions_reindex {n m : ℕ} {f : (Fin n → Fin d) → P.K}
    (hf : f ∈ readingFunctions C P κ e x n) (index : Fin n → Fin m) :
    (fun a => f (a ∘ index)) ∈ readingFunctions C P κ e x m := by
  obtain ⟨k, M, hM, pos, hf⟩ := hf
  exact ⟨k, M, hM, index ∘ pos, fun t => hf (t ∘ index)⟩

/-- The value of the tensor product of two maps on joined points. -/
theorem rval_kron {X Y : Word (Option ι)} {M : Mat F.dim X .empty} {N : Mat F.dim Y .empty}
    (hM : M ∈ F.homSpan X .empty) (hN : N ∈ F.homSpan Y .empty) (u : PIdx D X) (v : PIdx D Y) :
    rval C x (X := .tensor X Y) (ofEquiv (Equiv.uniqueProd (Index F.dim .empty) Unit) * (M ⊗ₖ N) :
        Mat F.dim (.tensor X Y) .empty)
      (F.comp_mem (F.tensor_mem hM hN) (F.read_mem (.unitL .empty))) ((u, v) : PIdx D (.tensor X Y)) =
      rval C x M hM u * rval C x N hN v := by
  unfold rval
  have hc := Φ.map_comp (X := .tensor X Y) (Y := .tensor .empty .empty) (Z := .empty)
    ⟨M ⊗ₖ N, F.tensor_mem hM hN⟩
    ⟨ofEquiv (Equiv.uniqueProd (Index F.dim (.empty : Word (Option ι))) Unit), F.read_mem (.unitL .empty)⟩ x x
  erw [hc]
  rw [← Matrix.mulVec_mulVec]
  rw [ptW_tensor]
  rw [Φ.j_natural ⟨M, hM⟩ ⟨N, hN⟩ x x x]
  rw [unitVec_eq x (Φ.map ⟨M, hM⟩ x x *ᵥ ptW C X x u), unitVec_eq x (Φ.map ⟨N, hN⟩ x x *ᵥ ptW C Y x v),
    relTensorVec_smul_left', relTensorVec_smul_right', Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Φ.J_unitL]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, star_mul']

/-- Reading functions are closed under products. -/
theorem readingFunctions_mul {n : ℕ} {f g : (Fin n → Fin d) → P.K}
    (hf : f ∈ readingFunctions C P κ e x n) (hg : g ∈ readingFunctions C P κ e x n) :
    (fun a => f a * g a) ∈ readingFunctions C P κ e x n := by
  obtain ⟨m, M, hM, pos, hf⟩ := hf
  obtain ⟨m', N, hN, pos', hg⟩ := hg
  obtain ⟨S, hS, hSact⟩ := ptR_split (C := C) (ι := ι) m' m
  have hU : RReal (ofEquiv (Equiv.uniqueProd (Index F.dim (.empty : Word (Option ι))) Unit) :
      Mat F.dim (.tensor .empty .empty) .empty) := RReal.of_diagram (.unitL .empty)
  have hT := (hM.kron hN).comp hU
  refine ⟨m' + m, _, hS.comp hT, appendR pos pos', fun t => ?_⟩
  rw [map_mul, hf t, hg t]
  rw [rval_comp x hT.mem hS.mem hSact,
    show ⇑e ∘ t ∘ appendR pos pos' = appendR (⇑e ∘ t ∘ pos) (⇑e ∘ t ∘ pos') from
      (appendR_comp (⇑e ∘ t) pos pos').symm, splitIdx_appendR]
  exact (rval_kron hM.mem hN.mem _ _).symm

/-- The position of the last tag first. -/
def lastFirst (n : ℕ) : Fin (n + 1) → Fin (n + 1) := Fin.lastCases 0 Fin.succ

/-- Rotating the last coordinate to the front. -/
theorem cons_comp_lastFirst {α : Type} {n : ℕ} (c : α) (w : Fin n → α) :
    Fin.cons c w ∘ lastFirst n = Fin.snoc w c := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [lastFirst]
  · simp [lastFirst]

/-- Reading functions are closed under summing out the last coordinate. -/
theorem readingFunctions_sumLast (hO : OpsLiteral C O) {n : ℕ} {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : f ∈ readingFunctions C P κ e x (n + 1)) :
    (fun a => ∑ c : Fin d, f (Fin.snoc a c)) ∈ readingFunctions C P κ e x n := by
  obtain ⟨m, M, hM, pos, hf⟩ := hf
  obtain ⟨R, hR, hRact⟩ := ptR_reindex (C := C) (ι := ι) hO m (n + 1) (lastFirst n ∘ pos)
  obtain ⟨E, hE, hEact⟩ := ext_sum (C := C) (ι := ι) hO n
  have hMR := hR.comp hM
  refine ⟨n, M * R * E, hE.comp hMR, id, fun t => ?_⟩
  rw [map_sum]
  unfold rval
  rw [Φ.map_comp ⟨E, hE.mem⟩ ⟨M * R, hMR.mem⟩ x x, ← Matrix.mulVec_mulVec, hEact x,
    Matrix.mulVec_sum, Finset.sum_apply, star_sum]
  refine (Fintype.sum_equiv e _ _ fun c => ?_)
  rw [hf, Function.comp_id]
  unfold rval
  rw [Φ.map_comp ⟨R, hR.mem⟩ ⟨M, hM.mem⟩ x x, ← Matrix.mulVec_mulVec]
  erw [hRact x]
  refine congrArg (fun w => star ((Φ.map ⟨M, hM.mem⟩ x x *ᵥ ptW C (kWord m) x w) (Φ.unitPt x))) ?_
  show (kIdx ι D m).symm (⇑e ∘ Fin.snoc t c ∘ pos) =
    (kIdx ι D m).symm (kIdx ι D (n + 1) ((e c, (kIdx ι D n).symm (⇑e ∘ t)) : PIdx D (kWord (ι := ι) (n + 1))) ∘
      (lastFirst n ∘ pos))
  rw [kIdx_succ, Equiv.apply_symm_apply]
  congr 1
  funext i
  have h1 := congrFun (cons_comp_lastFirst (e c) (⇑e ∘ t)) (pos i)
  simp only [Function.comp_apply] at h1 ⊢
  rw [h1]
  exact congrFun (Fin.comp_snoc (⇑e) t c) (pos i)

variable (C O P κ e x) in
/-- **The closed record family of fibre readings** (Lemma 17.24). -/
def readingFamily (hO : OpsLiteral C O) : ClosedRecordFamily P where
  functions n := readingFunctions C P κ e x n
  one n := readingFunctions_one n
  mul hf hg := readingFunctions_mul hf hg
  reindex hf index := readingFunctions_reindex hf index
  sumLast hf := readingFunctions_sumLast hO hf

/-! ## Finitely many rays -/

/-- **The value of a map of code legs is the pairing of the point with its adjoint state.** -/
theorem rval_eq_pair {X : Word (Option ι)} (M : Mat F.dim X .empty) (hM : M ∈ F.homSpan X .empty)
    (w : PIdx D X) :
    rval C x M hM w = ∑ k, star (ptW C X x w k) *
      (Φ.map ⟨Mᴴ, F.adjoint_mem hM⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1) k := by
  unfold rval
  rw [Φ.map_adjoint ⟨M, hM⟩ x x]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_sum, star_mul']
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The pairing of the point of a tuple of tags with a state of the code legs, zero off the generated
maps. -/
def pairState (n : ℕ) (N : Mat F.dim .empty (kWord (ι := ι) n)) : (Fin n → Fin d) → ℂ := by
  classical
  exact fun t => if h : N ∈ F.homSpan .empty (kWord n) then ∑ k, star (ptW C (kWord n) x ((kIdx ι D n).symm (e ∘ t)) k) *
      (Φ.map ⟨N, h⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1) k else 0

/-- The pair state is homogeneous. -/
theorem pairState_smul (n : ℕ) (u : ℂ) (N : Mat F.dim .empty (kWord (ι := ι) n)) :
    pairState (C := C) (e := e) (x := x) n (u • N) = u • pairState (C := C) (e := e) (x := x) n N := by
  classical
  funext t
  unfold pairState
  by_cases hu : u = 0
  · subst hu
    rw [zero_smul, zero_smul, Pi.zero_apply, dite_eq_left (Submodule.zero_mem _)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : Φ.map (⟨0, Submodule.zero_mem _⟩ : F.homSpan .empty (kWord (ι := ι) n)) x x = 0 := by
      have := Φ.map_smul (X := .empty) (Y := kWord (ι := ι) n) 0 0 x x
      simp only [zero_smul] at this
      exact this
    rw [h0, Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
  · by_cases hN : N ∈ F.homSpan .empty (kWord n)
    · have huN : u • N ∈ F.homSpan .empty (kWord n) := Submodule.smul_mem _ u hN
      rw [dite_eq_left huN, Pi.smul_apply, dite_eq_left hN, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := Φ.map_smul u ⟨N, hN⟩ x x
      rw [show (Φ.map ⟨u • N, huN⟩ x x) = Φ.map (u • ⟨N, hN⟩) x x from rfl, this, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      ring
    · have huN : u • N ∉ F.homSpan .empty (kWord n) := fun h => hN (by
        have := Submodule.smul_mem _ u⁻¹ h
        rwa [smul_smul, inv_mul_cancel₀ hu, one_smul] at this)
      rw [dite_eq_right huN, Pi.smul_apply, dite_eq_right hN, smul_zero]

/-- **Every fibre reading is the pairing with a ray-realized state of the fixed boundary `1 → κ^n`.** -/
theorem exists_state (hO : OpsLiteral C O) {n : ℕ} {f : (Fin n → Fin d) → P.K}
    (hf : f ∈ readingFunctions C P κ e x n) :
    ∃ N : Mat F.dim .empty (kWord (ι := ι) n), RReal N ∧
      (fun t => κ (f t)) = pairState (C := C) (e := e) (x := x) n N := by
  classical
  obtain ⟨m, M, hM, pos, hf⟩ := hf
  obtain ⟨R, hR, hRact⟩ := ptR_reindex (C := C) (ι := ι) hO m n pos
  have hMR := hR.comp hM
  refine ⟨(M * R)ᴴ, hMR.adj, funext fun t => ?_⟩
  rw [hf t]
  unfold pairState
  rw [dite_eq_left (F.adjoint_mem hMR.mem), ← rval_eq_pair, rval_comp x hM.mem hR.mem hRact,
    Equiv.apply_symm_apply]
  · rfl
  · exact hMR.mem

/-- **The fibre readings have finitely many rays at every arity** (Lemma 17.24) when
the alphabet has finitely many rays of diagrams at every boundary. -/
theorem readingFamily_rays_finite (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (n : ℕ) : (projectiveRay P.K '' (readingFamily C P κ e x O hO).functions n).Finite := by
  classical
  let S := (readingFamily C P κ e x O hO).functions n
  let Ψ := pairState (C := C) (e := e) (x := x) n
  let good : ((Fin n → Fin d) → P.K) → Mat F.dim .empty (kWord (ι := ι) n) → Prop := fun f N =>
    RReal N ∧ (fun t => κ (f t)) = Ψ N
  have hgood : ∀ f ∈ S, ∃ N, good f N := fun f hf => exists_state hO hf
  let T : Set (Submodule ℂ (Mat F.dim .empty (kWord (ι := ι) n))) :=
    insert ⊥ (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen .empty (kWord n) → _))
  have hT : T.Finite := (finite _ _).insert ⊥
  have hray : ∀ N : Mat F.dim .empty (kWord (ι := ι) n), RReal N → projectiveRay ℂ N ∈ T := by
    rintro N ⟨c, Dg, rfl⟩
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, projectiveRay_zero]
      exact Set.mem_insert _ _
    · rw [projectiveRay_smul_nonzero ℂ c hc]
      exact Set.mem_insert_of_mem _ ⟨_, ⟨Dg, rfl⟩, rfl⟩
  let g : Submodule ℂ (Mat F.dim .empty (kWord (ι := ι) n)) → Submodule P.K ((Fin n → Fin d) → P.K) := fun ρ =>
    if h : ∃ f ∈ S, ∃ N, good f N ∧ projectiveRay ℂ N = ρ then projectiveRay P.K (Classical.choose h) else ⊥
  refine (hT.image g).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨N, hNr, hfN⟩ := hgood f hf
  refine ⟨projectiveRay ℂ N, hray N hNr, ?_⟩
  have h : ∃ f' ∈ S, ∃ N', good f' N' ∧ projectiveRay ℂ N' = projectiveRay ℂ N := ⟨f, hf, N, ⟨hNr, hfN⟩, rfl⟩
  show g (projectiveRay ℂ N) = projectiveRay P.K f
  simp only [g]
  rw [dite_eq_left h]
  obtain ⟨-, N0, ⟨-, hF0⟩, hN0⟩ := Classical.choose_spec h
  exact SymPlGH.Evaluation.Odd.Record.RecordCodeLegs.projectiveRay_eq_of_complex κ Ψ
    (fun u N => pairState_smul n u N) hF0 hfN hN0

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
