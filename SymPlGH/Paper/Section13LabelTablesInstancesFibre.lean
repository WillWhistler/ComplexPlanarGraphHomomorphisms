module

public import SymPlGH.Paper.Section13LabelTablesInstances
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreReadings

/-!
# The family of fibre readings as a label-table scheme

The closed record family of fibre readings (`readingFamily`), the family of the evaluator of the
nonbipartite problem, is an instance of the label-table scheme of 13.20 (`fibreScheme`,
`fibreScheme_functions`):

* a diagram of `n` legs is a ray-realized map `M : κ^m → 1` of code legs with a map of positions
  `pos : Fin m → Fin n`, together with its table with values in `P.K` (`ReadingDiagram`);
* the boundary is the space of generated maps `1 → κ^n` (`F.homSpan .empty (kWord n)`);
* the reading pairs the point of the tuple of tags with the state of the map at the unit point of
  the fibre at `(x, x)` (`fibreRead`, the linear form of `pairState`);
* the value of a diagram is the adjoint of the map after the reindexing of its legs to the fixed
  boundary (`exists_state`), a ray-realized state, so the values lie on finitely many lines when the
  diagrams of the alphabet do.

The family of tables of the scheme is `readingFamily` itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.LabelTables

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (C : CodeFibre Φ D) {d : ℕ} (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ)
  (e : Fin d ≃ Fin D) (x : J₀)

/-- **A diagram of `n` tags**: a ray-realized map of `m` code legs to the empty word, a map of
positions of its legs among the tags, and its table with values in `P.K`. -/
structure ReadingDiagram (n : ℕ) where
  m : ℕ
  M : Mat F.dim (kWord (ι := ι) m) .empty
  real : RReal M
  pos : Fin m → Fin n
  table : (Fin n → Fin d) → P.K
  table_eq : ∀ t, κ (table t) = rval C x M real.mem ((kIdx ι D m).symm (e ∘ t ∘ pos))

/-- **The fixed reading of the boundary of `n` tags**: a generated state `1 → κ^n` is paired with
the point of the tuple of tags at the unit point of the fibre at `(x, x)`. -/
def fibreRead (n : ℕ) : F.homSpan .empty (kWord (ι := ι) n) →ₗ[ℂ] ((Fin n → Fin d) → ℂ) where
  toFun v t := ∑ k, star (ptW C (kWord n) x ((kIdx ι D n).symm (e ∘ t)) k) *
    (Φ.map v x x *ᵥ Pi.single (Φ.unitPt x) 1) k
  map_add' v w := by
    funext t
    simp only [Φ.map_add, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext t
    simp only [Φ.map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem pairState_eq_fibreRead (n : ℕ) (N : Mat F.dim .empty (kWord (ι := ι) n))
    (h : N ∈ F.homSpan .empty (kWord n)) :
    pairState (C := C) (e := e) (x := x) n N = fibreRead C e x n ⟨N, h⟩ := by
  classical
  funext t
  unfold pairState
  rw [dite_eq_left h]
  rfl

/-- **The values at the boundary**: the ray-realized states. -/
def fibreValues (n : ℕ) : Set (F.homSpan .empty (kWord (ι := ι) n)) := {v | RReal v.1}

theorem fibreValues_finite
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range
      (F.read' : Diagram F.Gen X Y → _)).Finite)
    (n : ℕ) : (projectiveRay ℂ '' fibreValues (ι := ι) (F := F) n).Finite := by
  refine rays_finite_of_injective (F.homSpan .empty (kWord (ι := ι) n)).subtype
    Subtype.val_injective
    ((rays_finite_multiples (finite .empty (kWord n))).subset (Set.image_mono ?_))
  rintro _ ⟨v, ⟨c, Dg, hv⟩, rfl⟩
  exact Or.inr ⟨c, _, ⟨Dg, rfl⟩, hv⟩

variable {O : CodeOps F}

/-- **The family of fibre readings as a label-table scheme** (13.20): its diagrams are the
ray-realized maps of code legs with their maps of positions, read at the fixed boundary `1 → κ^n`
after the reindexing of their legs. -/
def fibreScheme (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range
      (F.read' : Diagram F.Gen X Y → _)).Finite) :
    LabelTableScheme d :=
  LabelTableScheme.ofReadings (readingFamily C P κ e x O hO) κ (ReadingDiagram C P κ e x)
    (fun _ G => G.table) (fun _ G => ⟨G.m, G.M, G.real, G.pos, G.table_eq⟩)
    (fun _ _ ⟨m, M, hM, pos, h⟩ => ⟨⟨m, M, hM, pos, _, h⟩, rfl⟩)
    (fun n => F.homSpan .empty (kWord (ι := ι) n)) (fibreRead C e x) fibreValues
      (fibreValues_finite finite)
    (fun n G => by
      obtain ⟨N, hN, h⟩ := exists_state hO (⟨G.m, G.M, G.real, G.pos, G.table_eq⟩ :
        G.table ∈ readingFunctions C P κ e x n)
      exact ⟨⟨N, hN.mem⟩, hN, by rw [← pairState_eq_fibreRead]; exact h.symm⟩)

/-- **The family of tables of `fibreScheme` is the family of fibre readings.** -/
theorem fibreScheme_functions (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range
      (F.read' : Diagram F.Gen X Y → _)).Finite)
    (n : ℕ) :
    ((fibreScheme C P κ e x hO finite).family P κ).functions n =
      (readingFamily C P κ e x O hO).functions n :=
  LabelTableScheme.ofReadings_functions _ _ _ _ _ _ _ _ _ _ _ n

/-- **The family of fibre readings is covered by the label-table scheme** (13.20, the instance of
the nonbipartite evaluator): its members are exactly the tables of a label-table scheme, so its
finite type is that of the scheme. -/
theorem readingFamily_eq_labelTables (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range
      (F.read' : Diagram F.Gen X Y → _)).Finite) :
    ∃ S : LabelTableScheme d, ∀ n,
      (S.family P κ).functions n = (readingFamily C P κ e x O hO).functions n :=
  ⟨fibreScheme C P κ e x hO finite, fibreScheme_functions C P κ e x hO finite⟩

end SymPlGH.Paper.LabelTables
