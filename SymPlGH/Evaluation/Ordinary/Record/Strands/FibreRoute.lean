module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCross
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Routing the code legs of a plane expression at the opened points

Lemmas 17.27 and 17.24 (Routing).

Every atom `k` of a plane expression over a word of letters carries a ray-realized map with free code
legs on the right of its output, `G k : inp k → out k ⊗ κ^(legs k)`, whose fibre **decomposes at the
opened points** (`LegDecomp`): it is the sum over the points `j` of the legs of the joined vectors of
`Ψ k j` applied to the input and the point `j` at the right label. The legs of an expression are the
legs of its atom occurrences (`legCountP`). The **routed map** of the expression (`routed_exists`) composes and
tensors the maps of its atoms, joins the legs (`joinIdx`) and passes the legs of a left factor of a
tensor product across the letters of the right one (`passageK_exists`). Its fibre decomposes at the
opened points with the fibre value of the expression whose atom occurrences are read at the points of
their legs (`fvalL`, `routed_exists`). At the points of a reading of every atom (`occIdx`) this is the
fibre value of the expression with every atom read there (`fvalL_occ`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## Joining code words -/

/-- The joining of the point indices of `κ^m ⊗ κ^m'` into those of `κ^(m' + m)`. -/
def joinIdx (m' : ℕ) : ∀ m : ℕ, PIdx D (kWord (ι := ι) m) × PIdx D (kWord (ι := ι) m') → PIdx D (kWord (ι := ι) (m' + m))
  | 0, p => p.2
  | m + 1, p => ((p.1.1, joinIdx m' m (p.1.2, p.2)) : PIdx D (kWord (ι := ι) (m' + m + 1)))

/-- Splitting a joined index recovers the parts. -/
theorem splitIdx_joinIdx (m' : ℕ) : ∀ (m : ℕ) (p : PIdx D (kWord (ι := ι) m) × PIdx D (kWord (ι := ι) m')),
    splitIdx m' m (joinIdx m' m p) = p
  | 0, ⟨_, _⟩ => rfl
  | m + 1, ⟨⟨c, i⟩, i'⟩ => by
    show (((c, (splitIdx m' m (joinIdx m' m (i, i'))).1) : PIdx D (kWord (ι := ι) (m + 1))),
      (splitIdx m' m (joinIdx m' m (i, i'))).2) = _
    rw [splitIdx_joinIdx m' m (i, i')]
    rfl

/-- Joining a split index recovers it. -/
theorem joinIdx_splitIdx (m' : ℕ) : ∀ (m : ℕ) (j : PIdx D (kWord (ι := ι) (m' + m))),
    joinIdx m' m (splitIdx m' m j) = j
  | 0, _ => rfl
  | m + 1, ⟨c, j⟩ => by
    show ((c, joinIdx m' m (splitIdx m' m j)) : PIdx D (kWord (ι := ι) (m' + m + 1))) = (c, j)
    rw [joinIdx_splitIdx m' m j]

/-- The joining as a bijection. -/
def joinEquivP (m' m : ℕ) :
    PIdx D (kWord (ι := ι) m) × PIdx D (kWord (ι := ι) m') ≃ PIdx D (kWord (ι := ι) (m' + m)) where
  toFun := joinIdx m' m
  invFun := splitIdx m' m
  left_inv := splitIdx_joinIdx m' m
  right_inv := joinIdx_splitIdx m' m

variable {C : CodeFibre Φ D}

/-- **The joining of `κ^m ⊗ κ^m'` into `κ^(m' + m)`.** -/
theorem ptR_join (m' : ℕ) : ∀ m : ℕ,
    PtR C (X := .tensor (kWord m) (kWord m')) (Y := kWord (ι := ι) (m' + m)) (joinIdx m' m)
  | 0 => (ptR_unitL (C := C) (kWord m')).congr (funext fun ⟨_, _⟩ => rfl)
  | m + 1 => by
    refine ((ptR_assoc (C := C) codeLetter (kWord m) (kWord m')).comp
      ((ptR_one (C := C) codeLetter).kron (ptR_join m' m))).congr ?_
    funext ⟨⟨c, i⟩, i'⟩
    rfl

/-! ## Decomposition at the opened points -/

/-- The index set of the empty code word has exactly one element. -/
instance uniquePIdxKWordZero : Unique (PIdx D (kWord (ι := ι) 0)) := inferInstanceAs (Unique Unit)

variable (C) in
/-- **The fibre of a map with free code legs decomposes at the opened points** with the families `Ψ j`
indexed by the points of the legs. -/
def LegDecomp {X Y : Word (Option ι)} {m : ℕ} (M : Mat F.dim X (.tensor Y (kWord m))) (hM : M ∈ F.homSpan _ _)
    (Ψ : PIdx D (kWord (ι := ι) m) → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ) : Prop :=
  ∀ (a c : J₀) (ξ : Φ.Idx X a c → ℂ), Φ.map ⟨M, hM⟩ a c *ᵥ ξ =
    ∑ j, Φ.J Y (kWord m) a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx Y a b) (I₂ := fun b => Φ.Idx (kWord m) b c) c
      (Ψ j a c *ᵥ ξ) (ptW C (kWord m) c j)

/-- **A generated map without legs** decomposes with its fibre. -/
theorem legDecomp_noLeg {X Y : Word (Option ι)} {g : Mat F.dim X Y} (hg : RReal g) :
    LegDecomp C (m := 0) (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit).symm * g)
      (F.comp_mem hg.mem (mem_unitR_symm Y)) (fun _ a c => Φ.map ⟨g, hg.mem⟩ a c) := by
  intro a c ξ
  refine (map_mul_mulVec hg.mem (mem_unitR_symm Y) (F.comp_mem hg.mem (mem_unitR_symm Y)) a c ξ).trans ?_
  rw [unitR_symm_mulVec, Fintype.sum_unique]
  rfl

/-- The component along an opened point as a matrix. -/
def codeCompMat {X : Word (Option ι)} (C : CodeFibre Φ D) (a c : J₀) (i : Fin D) :
    Matrix (Φ.Idx X a c) (Φ.Idx (.tensor codeLetter X) a c) ℂ :=
  Matrix.of fun k v => ∑ k₁, star (C.pv a i k₁) * (Φ.J codeLetter X a c)ᴴ ⟨a, (k₁, k)⟩ v

/-- The code component of a vector is a matrix applied to it. -/
theorem codeComp_eq_mulVec {X : Word (Option ι)} (a c : J₀) (i : Fin D)
    (v : Φ.Idx (.tensor codeLetter X) a c → ℂ) : codeComp C a c i v = codeCompMat C a c i *ᵥ v := by
  funext k
  simp only [codeComp, codeCompMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The component along an opened point of the image of a map. -/
def codeCompOf {X Y : Word (Option ι)} (C : CodeFibre Φ D) (R : F.homSpan X (.tensor codeLetter Y)) (a c : J₀)
    (i : Fin D) : Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ :=
  Matrix.of fun k x => ∑ v, codeCompMat C a c i k v * Φ.map R a c v x

/-- The code component of the image of a map with a code leg. -/
theorem codeCompOf_mulVec {X Y : Word (Option ι)} (R : F.homSpan X (.tensor codeLetter Y)) (a c : J₀)
    (i : Fin D) (ξ : Φ.Idx X a c → ℂ) :
    codeCompOf C R a c i *ᵥ ξ = codeComp C a c i (Φ.map R a c *ᵥ ξ) := by
  rw [codeComp_eq_mulVec]
  funext k
  simp only [codeCompOf, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **A map with one code leg on the left** of its output, followed by the passage of the code past
the output word, decomposes with the components of its fibre along the opened points. -/
theorem legDecomp_codeLeft {X Y : Word (Option ι)} {R : Mat F.dim X (.tensor codeLetter Y)} (hR : RReal R)
    {M : Mat F.dim (.tensor codeLetter Y) (.tensor Y codeLetter)} (hM : RReal M) (hp : Passage C M hM.mem) :
    LegDecomp C (m := 1)
      (((1 : Mat F.dim Y Y) ⊗ₖ (ofEquiv (Equiv.prodUnique (Index F.dim (codeLetter : Word (Option ι))) Unit).symm :
        Mat F.dim codeLetter (.tensor codeLetter .empty))) * (M * R))
      (F.comp_mem (F.comp_mem hR.mem hM.mem) (F.tensor_mem (F.one_mem Y) (mem_unitR_symm codeLetter)))
      (fun j a c => codeCompOf C ⟨R, hR.mem⟩ a c j.1) := by
  intro a c ξ
  refine (map_mul_mulVec (F.comp_mem hR.mem hM.mem) (F.tensor_mem (F.one_mem Y) (mem_unitR_symm codeLetter))
    (F.comp_mem (F.comp_mem hR.mem hM.mem) (F.tensor_mem (F.one_mem Y) (mem_unitR_symm codeLetter))) a c ξ).trans ?_
  rw [map_mul_mulVec hR.mem hM.mem]
  rw [codeLeft_expand (C := C) a c (Φ.map ⟨R, hR.mem⟩ a c *ᵥ ξ)]
  simp only [Matrix.mulVec_sum]
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Fintype.sum_unique _).symm
  rw [hp a c i, one_kron_mulVec ⟨_, mem_unitR_symm codeLetter⟩ a c c, unitR_symm_mulVec,
    codeCompOf_mulVec]
  rfl


/-- Leg decompositions are invariant under equality of the leg maps. -/
theorem LegDecomp.congr {X Y : Word (Option ι)} {m : ℕ} {M : Mat F.dim X (.tensor Y (kWord m))}
    {hM : M ∈ F.homSpan _ _} {Ψ Ψ' : PIdx D (kWord (ι := ι) m) → ∀ a c : J₀, Matrix (Φ.Idx Y a c) (Φ.Idx X a c) ℂ}
    (h : LegDecomp C M hM Ψ) (e : ∀ j a c, Ψ j a c = Ψ' j a c) : LegDecomp C M hM Ψ' := by
  intro a c ξ
  rw [h a c ξ]
  simp only [e]

/-! ## Expressions with legs -/

variable {n : ℕ} (σ' : Fin n → ι) {A : Type} {inp out : A → List (Fin n)} (legs : A → ℕ)

/-- The letters of the code alphabet read from the letters of an expression. -/
abbrev someL : Fin n → Option ι := fun x => some (σ' x)

/-- The number of legs of an expression: the legs of its atom occurrences. -/
def legCountP : ∀ {u v : List (Fin n)}, PExpr A inp out u v → ℕ
  | _, _, .atom a => legs a
  | _, _, .id _ => 0
  | _, _, .comp f g => legCountP f + legCountP g
  | _, _, .tensor f g => legCountP g + legCountP f

variable (Φ) {σ'} {legs}
variable (Ψ : ∀ a, PIdx D (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
  Matrix (Φ.Idx (ofList (someL σ') (out a)) b c) (Φ.Idx (ofList (someL σ') (inp a)) b c) ℂ)

/-- **The fibre value of an expression with its atom occurrences read at the points of their legs.** -/
def fvalL : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PIdx D (kWord (ι := ι) (legCountP legs e)) →
    ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ
  | _, _, .atom a, j => Ψ a j
  | _, _, .id _, _ => fun _ _ => 1
  | _, _, .comp f g, j => fun b c =>
      fvalL g (splitIdx (legCountP legs f) (legCountP legs g) j).1 b c *
        fvalL f (splitIdx (legCountP legs f) (legCountP legs g) j).2 b c
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, j => fun b c =>
      Φ.map (appInv (F := F) (someL σ') v v') b c * Φ.J (ofList (someL σ') v) (ofList (someL σ') v') b c *
        relKron Φ (fvalL f (splitIdx (legCountP legs g) (legCountP legs f) j).1)
          (fvalL g (splitIdx (legCountP legs g) (legCountP legs f) j).2) b c *
        (Φ.J (ofList (someL σ') u) (ofList (someL σ') u') b c)ᴴ *
          (Φ.map (appInv (F := F) (someL σ') u u') b c)ᴴ

variable (legs) in
/-- The points of the legs of every occurrence, read from points of the legs of every atom. -/
def occIdx (tagOf : ∀ a, PIdx D (kWord (ι := ι) (legs a))) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PIdx D (kWord (ι := ι) (legCountP legs e))
  | _, _, .atom a => tagOf a
  | _, _, .id _ => ()
  | _, _, .comp f g => joinIdx (legCountP legs f) (legCountP legs g) (occIdx tagOf g, occIdx tagOf f)
  | _, _, .tensor f g => joinIdx (legCountP legs g) (legCountP legs f) (occIdx tagOf f, occIdx tagOf g)

/-- **At the points of a reading of every atom the occurrence value is the fibre value.** -/
theorem fvalL_occ (tagOf : ∀ a, PIdx D (kWord (ι := ι) (legs a))) : ∀ {u v : List (Fin n)}
    (e : PExpr A inp out u v), fvalL Φ Ψ e (occIdx legs tagOf e) = fval Φ (someL σ') (fun k => Ψ k (tagOf k)) e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    funext b c
    show fvalL Φ Ψ g (splitIdx _ _ (joinIdx _ _ (occIdx legs tagOf g, occIdx legs tagOf f))).1 b c *
      fvalL Φ Ψ f (splitIdx _ _ (joinIdx _ _ (occIdx legs tagOf g, occIdx legs tagOf f))).2 b c = _
    rw [splitIdx_joinIdx, fvalL_occ tagOf f, fvalL_occ tagOf g]
    rfl
  | _, _, .tensor f g => by
    funext b c
    show Φ.map _ b c * Φ.J _ _ b c * relKron Φ
      (fvalL Φ Ψ f (splitIdx _ _ (joinIdx _ _ (occIdx legs tagOf f, occIdx legs tagOf g))).1)
      (fvalL Φ Ψ g (splitIdx _ _ (joinIdx _ _ (occIdx legs tagOf f, occIdx legs tagOf g))).2) b c *
        _ * _ = _
    rw [splitIdx_joinIdx, fvalL_occ tagOf f, fvalL_occ tagOf g]
    rfl


/-- The fibre value of a composite, joined along the middle. -/
theorem fvalL_comp_join {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w)
    (j : PIdx D (kWord (ι := ι) (legCountP legs g))) (j' : PIdx D (kWord (ι := ι) (legCountP legs f))) (b c : J₀) :
    fvalL Φ Ψ (.comp f g) (joinIdx (legCountP legs f) (legCountP legs g) (j, j')) b c =
      fvalL Φ Ψ g j b c * fvalL Φ Ψ f j' b c := by
  show fvalL Φ Ψ g (splitIdx _ _ (joinIdx _ _ (j, j'))).1 b c * fvalL Φ Ψ f (splitIdx _ _ (joinIdx _ _ (j, j'))).2 b c = _
  rw [splitIdx_joinIdx]

/-- The fibre map of a fourfold product applied to a vector. -/
theorem map_mul4_mulVec {X₀ X₁ X₂ X₃ X₄ : Word (Option ι)} {A₁ : Mat F.dim X₀ X₁} {A₂ : Mat F.dim X₁ X₂}
    {A₃ : Mat F.dim X₂ X₃} {A₄ : Mat F.dim X₃ X₄}
    (h₁ : A₁ ∈ F.homSpan _ _) (h₂ : A₂ ∈ F.homSpan _ _) (h₃ : A₃ ∈ F.homSpan _ _) (h₄ : A₄ ∈ F.homSpan _ _)
    (h : A₄ * (A₃ * (A₂ * A₁)) ∈ F.homSpan X₀ X₄) (a c : J₀) (v : Φ.Idx X₀ a c → ℂ) :
    Φ.map ⟨A₄ * (A₃ * (A₂ * A₁)), h⟩ a c *ᵥ v =
      Φ.map ⟨A₄, h₄⟩ a c *ᵥ (Φ.map ⟨A₃, h₃⟩ a c *ᵥ (Φ.map ⟨A₂, h₂⟩ a c *ᵥ (Φ.map ⟨A₁, h₁⟩ a c *ᵥ v))) := by
  have g₂ := F.comp_mem h₁ h₂
  have g₃ := F.comp_mem g₂ h₃
  rw [map_mul_mulVec g₃ h₄, map_mul_mulVec g₂ h₃, map_mul_mulVec h₁ h₂]

/-- **The routed map of a composition** decomposes when the factors do. -/
theorem legDecomp_comp {u v w : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out v w)
    {Mf : Mat F.dim (ofList (someL σ') u) (.tensor (ofList (someL σ') v) (kWord (legCountP legs f)))} (hf : RReal Mf)
    (df : LegDecomp C Mf hf.mem (fvalL Φ Ψ f))
    {Mg : Mat F.dim (ofList (someL σ') v) (.tensor (ofList (someL σ') w) (kWord (legCountP legs g)))} (hg : RReal Mg)
    (dg : LegDecomp C Mg hg.mem (fvalL Φ Ψ g)) :
    ∃ (M : Mat F.dim (ofList (someL σ') u) (.tensor (ofList (someL σ') w) (kWord (legCountP legs (.comp f g)))))
      (hM : RReal M), LegDecomp C M hM.mem (fvalL Φ Ψ (.comp f g)) := by
  obtain ⟨Jn, hJ, hJact⟩ := ptR_join (C := C) (ι := ι) (legCountP legs f) (legCountP legs g)
  have hA₂ := hg.kron (RReal.one (kWord (ι := ι) (legCountP legs f)))
  have hA₄ := (RReal.one (ofList (someL σ') w)).kron hJ
  have hM := ((hf.comp hA₂).comp (rreal_assoc _ _ _)).comp hA₄
  refine ⟨_, hM, fun a c ξ => ?_⟩
  refine (map_mul4_mulVec Φ hf.mem hA₂.mem (rreal_assoc _ _ _).mem hA₄.mem hM.mem a c ξ).trans ?_
  rw [df a c ξ]
  simp only [Matrix.mulVec_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (joinEquivP (ι := ι) (D := D) (legCountP legs f) (legCountP legs g)) _)
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [kron_one_mulVec ⟨Mg, hg.mem⟩ a c c, dg a c, relTensorVec_sum_left', Matrix.mulVec_sum, Matrix.mulVec_sum,
    Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Φ.J_assoc _ _ _ a c c c, one_kron_mulVec ⟨Jn, hJ.mem⟩ a c c, ← ptW_tensor, hJact c (j, j')]
  show _ = Φ.J _ _ a c *ᵥ relTensorVec (I₁ := fun b => Φ.Idx (ofList (someL σ') w) a b)
    (I₂ := fun b => Φ.Idx (kWord (legCountP legs f + legCountP legs g)) b c) c
    (fvalL Φ Ψ (.comp f g) (joinIdx (legCountP legs f) (legCountP legs g) (j, j')) a c *ᵥ ξ)
    (ptW C (kWord (legCountP legs f + legCountP legs g)) c (joinIdx (legCountP legs f) (legCountP legs g) (j, j')))
  rw [fvalL_comp_join, ← Matrix.mulVec_mulVec]


/-! ## Tensor products -/

omit [Fintype J₀] [DecidableEq J₀] in
/-- The append isomorphisms are real. -/
theorem rreal_appendIso (τ : Fin n → Option ι) : ∀ u u' : List (Fin n),
    RReal (ofEquiv (appendEquiv' F τ u u') :
      Mat F.dim (ofList τ (u ++ u')) (.tensor (ofList τ u) (ofList τ u')))
  | [], u' => by
    have h : appendEquiv' F τ [] u' = (Equiv.uniqueProd (Index F.dim (ofList τ u')) Unit).symm := by
      refine Equiv.ext fun x => Prod.ext rfl ?_
      change wordEquiv F τ u' ((wordEquiv F τ u').symm x) = x
      exact Equiv.apply_symm_apply _ _
    rw [h]
    exact (RReal.of_diagram (.adjoint (.unitL _))).congr (ofEquiv_adj _)
  | a :: w, u' => by
    have h : appendEquiv' F τ (a :: w) u' =
        (Equiv.prodCongr (Equiv.refl (Fin (F.dim (τ a)))) (appendEquiv' F τ w u')).trans
          (Equiv.prodAssoc (Fin (F.dim (τ a))) (Index F.dim (ofList τ w))
            (Index F.dim (ofList τ u'))).symm := Equiv.ext fun _ => rfl
    rw [h, ← ofEquiv_trans, ← ofEquiv_prod]
    exact (((RReal.one (.letter (τ a))).congr ofEquiv_refl.symm).kron (rreal_appendIso τ w u')).comp
      (rreal_assoc_symm _ _ _)

omit [Fintype J₀] [DecidableEq J₀] in
/-- The inverse append isomorphisms are real. -/
theorem rreal_appInv (τ : Fin n → Option ι) (u u' : List (Fin n)) :
    RReal (ofEquiv (appendEquiv' F τ u u').symm :
      Mat F.dim (.tensor (ofList τ u) (ofList τ u')) (ofList τ (u ++ u'))) :=
  (rreal_appendIso τ u u').adj.congr (ofEquiv_adj _)

/-- The fibre value of a tensor product, joined. -/
theorem fvalL_tensor_join {u v u' v' : List (Fin n)} (f : PExpr A inp out u v) (g : PExpr A inp out u' v')
    (j₁ : PIdx D (kWord (ι := ι) (legCountP legs f))) (j₂ : PIdx D (kWord (ι := ι) (legCountP legs g))) (b c : J₀) :
    fvalL Φ Ψ (.tensor f g) (joinIdx (legCountP legs g) (legCountP legs f) (j₁, j₂)) b c =
      Φ.map (appInv (F := F) (someL σ') v v') b c * Φ.J (ofList (someL σ') v) (ofList (someL σ') v') b c *
        relKron Φ (fvalL Φ Ψ f j₁) (fvalL Φ Ψ g j₂) b c *
        (Φ.J (ofList (someL σ') u) (ofList (someL σ') u') b c)ᴴ *
          (Φ.map (appInv (F := F) (someL σ') u u') b c)ᴴ := by
  show Φ.map _ b c * Φ.J _ _ b c * relKron Φ
      (fvalL Φ Ψ f (splitIdx _ _ (joinIdx _ _ (j₁, j₂))).1)
      (fvalL Φ Ψ g (splitIdx _ _ (joinIdx _ _ (j₁, j₂))).2) b c * _ * _ = _
  rw [splitIdx_joinIdx]


variable {O : CodeOps F}

/-- **The routed map of a tensor product** decomposes when the factors do: the legs of the left
factor pass the letters of the right one. -/
theorem legDecomp_tensor (hO : OpsLiteral C O) {u v u' v' : List (Fin n)} (f : PExpr A inp out u v)
    (g : PExpr A inp out u' v')
    {Mf : Mat F.dim (ofList (someL σ') u) (.tensor (ofList (someL σ') v) (kWord (legCountP legs f)))} (hf : RReal Mf)
    (df : LegDecomp C Mf hf.mem (fvalL Φ Ψ f))
    {Mg : Mat F.dim (ofList (someL σ') u') (.tensor (ofList (someL σ') v') (kWord (legCountP legs g)))}
    (hg : RReal Mg) (dg : LegDecomp C Mg hg.mem (fvalL Φ Ψ g)) :
    ∃ (M : Mat F.dim (ofList (someL σ') (u ++ u'))
        (.tensor (ofList (someL σ') (v ++ v')) (kWord (legCountP legs (.tensor f g)))))
      (hM : RReal M), LegDecomp C M hM.mem (fvalL Φ Ψ (.tensor f g)) := by
  classical
  obtain ⟨M₁, h₁, hp₁⟩ := passage_ofList (C := C) hO σ' v'
  obtain ⟨XK, hX, hpX⟩ := passageK_exists h₁ hp₁ (legCountP legs f)
  obtain ⟨Jn, hJ, hJact⟩ := ptR_join (C := C) (ι := ι) (legCountP legs g) (legCountP legs f)
  have hB₁ := rreal_appendIso (F := F) (someL σ') u u'
  have hB₂ := hf.kron hg
  have hB₃ := rreal_assoc (F := F) (ofList (someL σ') v) (kWord (ι := ι) (legCountP legs f))
    (.tensor (ofList (someL σ') v') (kWord (ι := ι) (legCountP legs g)))
  have hB₄ := (RReal.one (F := F) (ofList (someL σ') v)).kron
    (rreal_assoc_symm (F := F) (kWord (ι := ι) (legCountP legs f)) (ofList (someL σ') v') (kWord (ι := ι) (legCountP legs g)))
  have hB₅ := (RReal.one (F := F) (ofList (someL σ') v)).kron (hX.kron (RReal.one (F := F) (kWord (ι := ι) (legCountP legs g))))
  have hB₆ := (RReal.one (F := F) (ofList (someL σ') v)).kron
    (rreal_assoc (F := F) (ofList (someL σ') v') (kWord (ι := ι) (legCountP legs f)) (kWord (ι := ι) (legCountP legs g)))
  have hB₇ := rreal_assoc_symm (F := F) (ofList (someL σ') v) (ofList (someL σ') v')
    (.tensor (kWord (ι := ι) (legCountP legs f)) (kWord (ι := ι) (legCountP legs g)))
  have hB₈ := (rreal_appInv (F := F) (someL σ') v v').kron hJ
  have hN₁ := ((hB₁.comp hB₂).comp hB₃).comp hB₄
  have hN₂ := ((hB₅.comp hB₆).comp hB₇).comp hB₈
  refine ⟨_, hN₁.comp hN₂, fun a c ξ => ?_⟩
  set P := Φ.map (appInv (F := F) (someL σ') u u') a c with hPdef
  have hPP : P * Pᴴ = 1 := appInv_unitary Φ (someL σ') u u' a c
  have hP' : Pᴴ * P = 1 := by
    refine (map_unitary Φ (appInv (F := F) (someL σ') u u') ?_ ?_ a c).1
    · change (ofEquiv (appendEquiv' F (someL σ') u u').symm)ᴴ * ofEquiv (appendEquiv' F (someL σ') u u').symm = 1
      rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_mul_symm]
    · change ofEquiv (appendEquiv' F (someL σ') u u').symm * (ofEquiv (appendEquiv' F (someL σ') u u').symm)ᴴ = 1
      rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_symm_mul]
  have key : ∀ (b : J₀) (x₀ : Φ.Idx (ofList (someL σ') u) a b) (y₀ : Φ.Idx (ofList (someL σ') u') b c),
      Φ.map ⟨_, (hN₁.comp hN₂).mem⟩ a c *ᵥ (P *ᵥ (Φ.J (ofList (someL σ') u) (ofList (someL σ') u') a c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx (ofList (someL σ') u) a m)
          (I₂ := fun m => Φ.Idx (ofList (someL σ') u') m c) b (Pi.single x₀ 1) (Pi.single y₀ 1))) =
      ∑ j, Φ.J (ofList (someL σ') (v ++ v')) (kWord (legCountP legs (.tensor f g))) a c *ᵥ relTensorVec
        (I₁ := fun m => Φ.Idx (ofList (someL σ') (v ++ v')) a m)
        (I₂ := fun m => Φ.Idx (kWord (legCountP legs (.tensor f g))) m c) c
        (fvalL Φ Ψ (.tensor f g) j a c *ᵥ (P *ᵥ (Φ.J (ofList (someL σ') u) (ofList (someL σ') u') a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (ofList (someL σ') u) a m)
            (I₂ := fun m => Φ.Idx (ofList (someL σ') u') m c) b (Pi.single x₀ 1) (Pi.single y₀ 1))))
        (ptW C (kWord (legCountP legs (.tensor f g))) c j) := by
    intro b x₀ y₀
    refine (map_mul_mulVec hN₁.mem hN₂.mem (hN₁.comp hN₂).mem a c _).trans ?_
    rw [map_mul4_mulVec Φ hB₁.mem hB₂.mem hB₃.mem hB₄.mem hN₁.mem,
      map_mul4_mulVec Φ hB₅.mem hB₆.mem hB₇.mem hB₈.mem hN₂.mem]
    rw [hPdef, map_inv_mulVec (appInv (F := F) (someL σ') u u') ⟨_, hB₁.mem⟩ (ofEquiv_mul_symm _) a c]
    rw [Φ.j_natural ⟨Mf, hf.mem⟩ ⟨Mg, hg.mem⟩ a c b, df a b, dg b c, relTensorVec_sum_left']
    simp only [relTensorVec_sum_right', Matrix.mulVec_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (joinEquivP (ι := ι) (D := D) (legCountP legs g) (legCountP legs f)) _)
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Φ.J_assoc (ofList (someL σ') v) (kWord (legCountP legs f)) (.tensor (ofList (someL σ') v') (kWord (legCountP legs g))) a b b c]
    rw [one_kron_mulVec ⟨_, mem_assoc_symm _ _ _⟩ a b c,
      assoc_symm_mulVec (kWord (legCountP legs f)) (ofList (someL σ') v') (kWord (legCountP legs g)) b b c c]
    rw [one_kron_mulVec ⟨_, F.tensor_mem hX.mem (F.one_mem _)⟩ a b c, kron_one_mulVec ⟨XK, hX.mem⟩ b c c,
      hpX b c j₁]
    rw [one_kron_mulVec ⟨_, mem_assoc' _ _ _⟩ a b c,
      Φ.J_assoc (ofList (someL σ') v') (kWord (legCountP legs f)) (kWord (legCountP legs g)) b c c c]
    rw [assoc_symm_mulVec (ofList (someL σ') v) (ofList (someL σ') v') (.tensor (kWord (legCountP legs f)) (kWord (legCountP legs g))) a b c c]
    rw [Φ.j_natural ⟨_, (rreal_appInv (F := F) (someL σ') v v').mem⟩ ⟨Jn, hJ.mem⟩ a c c, ← ptW_tensor,
      hJact c (j₁, j₂)]
    show _ = Φ.J _ _ a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (ofList (someL σ') (v ++ v')) a m)
        (I₂ := fun m => Φ.Idx (kWord ((legCountP legs g) + (legCountP legs f))) m c) c
        (fvalL Φ Ψ (.tensor f g) (joinIdx (legCountP legs g) (legCountP legs f) (j₁, j₂)) a c *ᵥ (P *ᵥ (Φ.J (ofList (someL σ') u)
          (ofList (someL σ') u') a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (ofList (someL σ') u) a m)
            (I₂ := fun m => Φ.Idx (ofList (someL σ') u') m c) b (Pi.single x₀ 1) (Pi.single y₀ 1))))
        (ptW C (kWord ((legCountP legs g) + (legCountP legs f))) c (joinIdx (legCountP legs g) (legCountP legs f) (j₁, j₂)))
    rw [fvalL_tensor_join]
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec (M := Pᴴ) (N := P), hP', Matrix.one_mulVec,
      Matrix.mulVec_mulVec (M := (Φ.J (ofList (someL σ') u) (ofList (someL σ') u') a c)ᴴ),
      (Φ.j_unitary _ _ a c).1, Matrix.one_mulVec, relTensorVec_single Φ b x₀ y₀, relKron_mulVec_single]
    rfl
  have hξ : ξ = ∑ r : (Σ b : J₀, Φ.Idx (ofList (someL σ') u) a b × Φ.Idx (ofList (someL σ') u') b c),
      ((Φ.J (ofList (someL σ') u) (ofList (someL σ') u') a c)ᴴ *ᵥ (Pᴴ *ᵥ ξ)) r •
        (P *ᵥ (Φ.J (ofList (someL σ') u) (ofList (someL σ') u') a c *ᵥ relTensorVec
          (I₁ := fun m => Φ.Idx (ofList (someL σ') u) a m) (I₂ := fun m => Φ.Idx (ofList (someL σ') u') m c)
          r.1 (Pi.single r.2.1 1) (Pi.single r.2.2 1))) := by
    conv_lhs => rw [show ξ = P *ᵥ (Pᴴ *ᵥ ξ) by rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]]
    conv_lhs => rw [J_combination (ofList (someL σ') u) (ofList (someL σ') u') a c (Pᴴ *ᵥ ξ)]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hξ]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, relTensorVec_sum_left', relTensorVec_smul_left']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.smul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  exact key r.1 r.2.1 r.2.2


/-! ## The routed map of an expression -/

/-- **The routed map of an expression decomposes at the opened points** with the occurrence values,
when the maps with legs of its atoms do. -/
theorem routed_exists (hO : OpsLiteral C O)
    (G : ∀ a, Mat F.dim (ofList (someL σ') (inp a)) (.tensor (ofList (someL σ') (out a)) (kWord (legs a))))
    (hG : ∀ a, RReal (G a)) (hdec : ∀ a, LegDecomp C (G a) (hG a).mem (Ψ a)) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      ∃ (M : Mat F.dim (ofList (someL σ') u) (.tensor (ofList (someL σ') v) (kWord (legCountP legs e))))
        (hM : RReal M), LegDecomp C M hM.mem (fvalL Φ Ψ e)
  | _, _, .atom a => ⟨G a, hG a, hdec a⟩
  | _, _, .id w => by
    have h1 := RReal.one (F := F) (ofList (someL σ') w)
    have hU := (RReal.of_diagram (F := F) (.adjoint (.unitR (ofList (someL σ') w)))).congr (ofEquiv_adj _)
    refine ⟨_, h1.comp hU, ?_⟩
    refine (legDecomp_noLeg (C := C) h1).congr fun _ a c => ?_
    exact Φ.map_one _ a c
  | _, _, .comp f g => by
    obtain ⟨Mf, hf, df⟩ := routed_exists hO G hG hdec f
    obtain ⟨Mg, hg, dg⟩ := routed_exists hO G hG hdec g
    exact legDecomp_comp Φ Ψ f g hf df hg dg
  | _, _, .tensor f g => by
    obtain ⟨Mf, hf, df⟩ := routed_exists hO G hG hdec f
    obtain ⟨Mg, hg, dg⟩ := routed_exists hO G hG hdec g
    exact legDecomp_tensor Φ Ψ hO f g hf df hg dg

/-- **A closed expression is read by a costate of its legs**: the value at the opened point `w` of the
adjoint of its routed state is the fibre value of the expression with its occurrences read at `w`. -/
theorem closed_rval {m : ℕ} {M : Mat F.dim (.empty : Word (Option ι)) (.tensor .empty (kWord m))} (hM : RReal M)
    {Ψ₀ : PIdx D (kWord (ι := ι) m) → ∀ a c : J₀, Matrix (Φ.Idx (.empty : Word (Option ι)) a c)
      (Φ.Idx (.empty : Word (Option ι)) a c) ℂ}
    (hdec : LegDecomp C M hM.mem Ψ₀) (x : J₀) (w : PIdx D (kWord (ι := ι) m)) :
    rval C x ((ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit) * M)ᴴ)
        (F.adjoint_mem (F.comp_mem hM.mem (mem_unitL' _))) w =
      (Ψ₀ w x x *ᵥ Pi.single (Φ.unitPt x) 1) (Φ.unitPt x) := by
  rw [rval_eq_pair, map_congr' (Matrix.conjTranspose_conjTranspose _) _ (F.comp_mem hM.mem (mem_unitL' _)) x x,
    map_mul_mulVec hM.mem (mem_unitL' _), hdec x x]
  simp only [Matrix.mulVec_sum]
  have hs : ∀ j, Φ.map ⟨_, mem_unitL' (kWord (ι := ι) m)⟩ x x *ᵥ (Φ.J .empty (kWord m) x x *ᵥ relTensorVec
      (I₁ := fun b => Φ.Idx (.empty : Word (Option ι)) x b) (I₂ := fun b => Φ.Idx (kWord m) b x) x
      (Ψ₀ j x x *ᵥ Pi.single (Φ.unitPt x) 1) (ptW C (kWord m) x j)) =
      (Ψ₀ j x x *ᵥ Pi.single (Φ.unitPt x) 1) (Φ.unitPt x) • ptW C (kWord m) x j := by
    intro j
    rw [unitVec_eq x (Ψ₀ j x x *ᵥ Pi.single (Φ.unitPt x) 1), relTensorVec_smul_left', Matrix.mulVec_smul,
      Matrix.mulVec_smul, Φ.J_unitL]
    simp
  simp only [hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have ho : ∀ j, ∑ k, star (ptW C (kWord m) x w k) *
      ((Ψ₀ j x x *ᵥ Pi.single (Φ.unitPt x) 1) (Φ.unitPt x) * ptW C (kWord m) x j k) =
      (Ψ₀ j x x *ᵥ Pi.single (Φ.unitPt x) 1) (Φ.unitPt x) * (if w = j then 1 else 0) := by
    intro j
    rw [← ptW_kWord_orthonormal x m w j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
