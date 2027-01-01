module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePoints

/-!
# Copying, deleting, permuting and summing opened points of code words

See Section 17.

The word `κ^m` (`kWord m`) carries at every label the opened points indexed by tuples of `m` points
(`kIdx`). A map is **ray-realized** (`RReal`) when it is a multiple of the reading of a typed diagram;
`PtR φ` says that a ray-realized map acts on points by `φ`. From the copy, the counit and the passage
of two codes (`CodeOps`, acting literally by `CodeFibreLiteral`) and the coherence maps:

* the deletion of all legs (`ptR_del`);
* the copy of the leg `k` to the front (`ptR_ext`);
* the reindexing of the legs along any map of positions (`ptR_reindex`): the point of the tuple `w`
  goes to the point of `w ∘ π`;
* the splitting of `κ^(m' + m)` into `κ^m ⊗ κ^m'` (`ptR_split`), at the tuple `appendR u v`;
* the insertion of a summed leg in front (`ext_sum`): the point of `w` goes to the sum over `c` of
  the points of `Fin.cons c w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## Ray-realized maps -/

/-- A map is a multiple of the reading of a typed diagram. -/
def RReal {X Y : Word (Option ι)} (M : Mat F.dim X Y) : Prop :=
  ∃ (c : ℂ) (Dg : Diagram F.Gen X Y), M = c • F.read' Dg

namespace RReal

variable {X Y Z X' Y' : Word (Option ι)}

/-- Real maps lie in the span. -/
theorem mem {M : Mat F.dim X Y} (h : RReal M) : M ∈ F.homSpan X Y := by
  obtain ⟨c, Dg, rfl⟩ := h
  exact (F.homSpan X Y).smul_mem c (F.read_mem Dg)

/-- Readings of diagrams are real. -/
theorem of_diagram (Dg : Diagram F.Gen X Y) : RReal (F.read' Dg) := ⟨1, Dg, (one_smul ℂ _).symm⟩

/-- Identities are real. -/
theorem one (X : Word (Option ι)) : RReal (1 : Mat F.dim X X) := ⟨1, .id X, (one_smul ℂ _).symm⟩

/-- Real maps are closed under composition. -/
theorem comp {M : Mat F.dim X Y} {N : Mat F.dim Y Z} (hM : RReal M) (hN : RReal N) : RReal (N * M) := by
  obtain ⟨c, Dg, rfl⟩ := hM
  obtain ⟨c', Eg, rfl⟩ := hN
  exact ⟨c' * c, .comp Dg Eg, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl⟩

/-- Real maps are closed under Kronecker products. -/
theorem kron {M : Mat F.dim X Y} {N : Mat F.dim X' Y'} (hM : RReal M) (hN : RReal N) :
    RReal (X := .tensor X X') (Y := .tensor Y Y') (M ⊗ₖ N) := by
  obtain ⟨c, Dg, rfl⟩ := hM
  obtain ⟨c', Eg, rfl⟩ := hN
  exact ⟨c * c', .tensor Dg Eg, by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]; rfl⟩

/-- Real maps are closed under adjoints. -/
theorem adj {M : Mat F.dim X Y} (hM : RReal M) : RReal (Mᴴ : Mat F.dim Y X) := by
  obtain ⟨c, Dg, rfl⟩ := hM
  exact ⟨star c, .adjoint Dg, by rw [Matrix.conjTranspose_smul]; rfl⟩

/-- Being real is invariant under equality of maps. -/
theorem congr {M M' : Mat F.dim X Y} (h : RReal M) (e : M = M') : RReal M' := e ▸ h

/-- Real maps are closed under scalar multiples. -/
theorem smul {M : Mat F.dim X Y} (hM : RReal M) (r : ℂ) : RReal (r • M) := by
  obtain ⟨c, Dg, rfl⟩ := hM
  exact ⟨r * c, Dg, by rw [smul_smul]⟩

end RReal

/-- **The code maps** of an alphabet with a code letter: the copy, the counit, the passage of two codes
and the passage of the code past every letter, each a multiple of the reading of a typed diagram. -/
structure CodeOps (F : Alphabet (Option ι)) where
  copy : Mat F.dim codeLetter (.tensor codeLetter codeLetter)
  counit : Mat F.dim codeLetter .empty
  crossKK : Mat F.dim (.tensor codeLetter codeLetter) (.tensor codeLetter codeLetter)
  crossKY : ∀ y : ι, Mat F.dim (.tensor codeLetter (.letter (some y))) (.tensor (.letter (some y)) codeLetter)
  copy_real : RReal copy
  counit_real : RReal counit
  crossKK_real : RReal crossKK
  crossKY_real : ∀ y, RReal (crossKY y)

namespace CodeOps

variable (O : CodeOps F)

/-- The copy as a generated map. -/
def copyH : F.homSpan codeLetter (.tensor codeLetter codeLetter) := ⟨O.copy, O.copy_real.mem⟩
/-- The counit as a generated map. -/
def counitH : F.homSpan codeLetter .empty := ⟨O.counit, O.counit_real.mem⟩
/-- The passage of two codes as a generated map. -/
def crossKKH : F.homSpan (.tensor codeLetter codeLetter) (.tensor codeLetter codeLetter) :=
  ⟨O.crossKK, O.crossKK_real.mem⟩
/-- The passage of the code past a letter as a generated map. -/
def crossKYH (y : ι) :
    F.homSpan (.tensor codeLetter (.letter (some y))) (.tensor (.letter (some y)) codeLetter) :=
  ⟨O.crossKY y, (O.crossKY_real y).mem⟩

end CodeOps

/-- **The code maps are literal at opened points `C`.** -/
structure OpsLiteral (C : CodeFibre Φ D) (O : CodeOps F) : Prop where
  crossKY : ∀ y, CrossKYLiteral C y (O.crossKYH y)
  crossKK : CrossKKLiteral C O.crossKKH
  copy : CopyLiteral C O.copyH
  counit : CounitLiteral C O.counitH

/-! ## Ray-realized point maps -/

variable (C : CodeFibre Φ D)

/-- **A ray-realized map acting on points by `φ`.** -/
def PtR {X Y : Word (Option ι)} (φ : PIdx D X → PIdx D Y) : Prop :=
  ∃ (M : Mat F.dim X Y) (hM : RReal M), PtMap C M hM.mem φ

variable {C}

/-- Real point maps are invariant under equality of the index maps. -/
theorem PtR.congr {X Y : Word (Option ι)} {φ φ' : PIdx D X → PIdx D Y} (h : PtR C φ) (e : φ = φ') :
    PtR C φ' := e ▸ h

/-- Real point maps compose. -/
theorem PtR.comp {X Y Z : Word (Option ι)} {φ : PIdx D X → PIdx D Y} {ψ : PIdx D Y → PIdx D Z}
    (h₁ : PtR C φ) (h₂ : PtR C ψ) : PtR C (ψ ∘ φ) := by
  obtain ⟨M, hM, hφ⟩ := h₁
  obtain ⟨N, hN, hψ⟩ := h₂
  exact ⟨N * M, hM.comp hN, hφ.comp hψ⟩

/-- Real point maps tensor. -/
theorem PtR.kron {X Y X' Y' : Word (Option ι)} {φ : PIdx D X → PIdx D Y} {ψ : PIdx D X' → PIdx D Y'}
    (h₁ : PtR C φ) (h₂ : PtR C ψ) : PtR C (X := .tensor X X') (Y := .tensor Y Y') (Prod.map φ ψ) := by
  obtain ⟨M, hM, hφ⟩ := h₁
  obtain ⟨N, hN, hψ⟩ := h₂
  exact ⟨M ⊗ₖ N, hM.kron hN, hφ.kron hψ⟩

/-- The identity point map is real. -/
theorem ptR_one (X : Word (Option ι)) : PtR C (X := X) (Y := X) id :=
  ⟨1, RReal.one X, ptMap_one X⟩

/-- The reassociation point map is real. -/
theorem ptR_assoc (X Y Z : Word (Option ι)) :
    PtR C (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (Equiv.prodAssoc (PIdx D X) (PIdx D Y) (PIdx D Z)) :=
  ⟨_, RReal.of_diagram (.assoc X Y Z), ptMap_assoc X Y Z⟩

/-- The inverse reassociation point map is real. -/
theorem ptR_assoc_symm (X Y Z : Word (Option ι)) :
    PtR C (X := .tensor X (.tensor Y Z)) (Y := .tensor (.tensor X Y) Z)
      (Equiv.prodAssoc (PIdx D X) (PIdx D Y) (PIdx D Z)).symm :=
  ⟨_, (RReal.of_diagram (.adjoint (.assoc X Y Z))).congr (ofEquiv_adj _), ptMap_assoc_symm X Y Z⟩

/-- The left unit point map is real. -/
theorem ptR_unitL (X : Word (Option ι)) :
    PtR C (X := .tensor .empty X) (Y := X) (Equiv.uniqueProd (PIdx D X) Unit) :=
  ⟨_, RReal.of_diagram (.unitL X), ptMap_unitL X⟩

/-- The inverse left unit point map is real. -/
theorem ptR_unitL_symm (X : Word (Option ι)) :
    PtR C (X := X) (Y := .tensor .empty X) (Equiv.uniqueProd (PIdx D X) Unit).symm :=
  ⟨_, (RReal.of_diagram (.adjoint (.unitL X))).congr (ofEquiv_adj _), ptMap_unitL_symm X⟩

variable {O : CodeOps F}

/-- The copy point map is real. -/
theorem ptR_copy (h : OpsLiteral C O) :
    PtR C (X := codeLetter) (Y := .tensor codeLetter codeLetter) (fun i => (i, i)) :=
  ⟨O.copy, O.copy_real, ptMap_copy h.copy⟩

/-- The counit point map is real. -/
theorem ptR_counit (h : OpsLiteral C O) : PtR C (X := codeLetter) (Y := .empty) (fun _ => ()) :=
  ⟨O.counit, O.counit_real, ptMap_counit h.counit⟩

/-- The code crossing point map is real. -/
theorem ptR_crossKK (h : OpsLiteral C O) :
    PtR C (X := .tensor codeLetter codeLetter) (Y := .tensor codeLetter codeLetter) Prod.swap :=
  ⟨O.crossKK, O.crossKK_real, ptMap_crossKK h.crossKK⟩

/-! ## Code words -/

/-- The word `κ^m`. -/
def kWord : ℕ → Word (Option ι)
  | 0 => .empty
  | m + 1 => .tensor codeLetter (kWord m)

variable (ι D) in
/-- The point indices of `κ^m` are the tuples of `m` points. -/
def kIdx : ∀ m : ℕ, PIdx D (kWord (ι := ι) m) ≃ (Fin m → Fin D)
  | 0 =>
    { toFun := fun _ i => i.elim0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun i => i.elim0 }
  | m + 1 => (Equiv.prodCongr (Equiv.refl (Fin D)) (kIdx m)).trans (Fin.consEquiv fun _ => Fin D)

/-- The code index of `m + 1` legs splits off the first leg. -/
theorem kIdx_succ (m : ℕ) (c : Fin D) (i : PIdx D (kWord (ι := ι) m)) :
    kIdx ι D (m + 1) ((c, i) : PIdx D (kWord (ι := ι) (m + 1))) = Fin.cons c (kIdx ι D m i) := rfl

/-- The inverse code index of `m + 1` legs. -/
theorem kIdx_succ_symm (m : ℕ) (w : Fin (m + 1) → Fin D) :
    (kIdx ι D (m + 1)).symm w = ((w 0, (kIdx ι D m).symm (Fin.tail w)) : PIdx D (kWord (ι := ι) (m + 1))) := by
  apply (kIdx ι D (m + 1)).injective
  rw [Equiv.apply_symm_apply, kIdx_succ, Equiv.apply_symm_apply, Fin.cons_self_tail]

/-- **The deletion of all legs** by the counits. -/
theorem ptR_del (h : OpsLiteral C O) : ∀ n : ℕ, PtR C (X := kWord (ι := ι) n) (Y := .empty) (fun _ => ())
  | 0 => (ptR_one (C := C) .empty).congr rfl
  | n + 1 => ((ptR_counit h).kron (ptR_del h n)).comp (ptR_unitL (C := C) .empty)

/-- **The copy of the leg `k` to the front.** -/
theorem ptR_ext (h : OpsLiteral C O) : ∀ (n : ℕ) (k : Fin n),
    PtR C (X := kWord (ι := ι) n) (Y := .tensor codeLetter (kWord n)) (fun i => (kIdx ι D n i k, i))
  | 0, k => k.elim0
  | n + 1, k => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · refine (((ptR_copy h).kron (ptR_one (C := C) (kWord n))).comp
        (ptR_assoc (C := C) codeLetter codeLetter (kWord n))).congr ?_
      funext ⟨c, i⟩
      rfl
    · have h1 := ((ptR_one (C := C) codeLetter).kron (ptR_ext h n k')).comp
        (ptR_assoc_symm (C := C) codeLetter codeLetter (kWord n))
      have h2 := (h1.comp ((ptR_crossKK h).kron (ptR_one (C := C) (kWord n)))).comp
        (ptR_assoc (C := C) codeLetter codeLetter (kWord n))
      refine h2.congr ?_
      funext ⟨c, i⟩
      rfl

/-- **The reindexing of the legs**: the point of the tuple `w` goes to the point of `w ∘ π`. -/
theorem ptR_reindex (h : OpsLiteral C O) : ∀ (m n : ℕ) (π : Fin m → Fin n),
    PtR C (X := kWord (ι := ι) n) (Y := kWord m) (fun i => (kIdx ι D m).symm (kIdx ι D n i ∘ π))
  | 0, n, π => (ptR_del h n).congr rfl
  | m + 1, n, π => by
    refine ((ptR_ext h n (π 0)).comp ((ptR_one (C := C) codeLetter).kron
      (ptR_reindex h m n (π ∘ Fin.succ)))).congr ?_
    funext i
    rw [kIdx_succ_symm]
    rfl

/-! ## Splitting a code word -/

/-- The tuple of `m' + m` entries whose first `m` entries are `u` and the rest `v`. -/
def appendR {α : Type} {m' : ℕ} : ∀ {m : ℕ}, (Fin m → α) → (Fin m' → α) → (Fin (m' + m) → α)
  | 0, _, v => v
  | _ + 1, u, v => Fin.cons (u 0) (appendR (Fin.tail u) v)

/-- Appending commutes with postcomposition. -/
theorem appendR_comp {α β : Type} {m' : ℕ} (w : α → β) : ∀ {m : ℕ} (p : Fin m → α) (q : Fin m' → α),
    appendR (w ∘ p) (w ∘ q) = w ∘ appendR p q
  | 0, _, _ => rfl
  | m + 1, p, q => by
    show Fin.cons (w (p 0)) (appendR (Fin.tail (w ∘ p)) (w ∘ q)) = w ∘ Fin.cons (p 0) (appendR (Fin.tail p) q)
    rw [show Fin.tail (w ∘ p) = w ∘ Fin.tail p from rfl, appendR_comp w (Fin.tail p) q, Fin.comp_cons]

/-- The splitting of the point indices of `κ^(m' + m)`. -/
def splitIdx (m' : ℕ) : ∀ m : ℕ, PIdx D (kWord (ι := ι) (m' + m)) → PIdx D (kWord (ι := ι) m) × PIdx D (kWord (ι := ι) m')
  | 0, i => ((), i)
  | m + 1, i => (((i.1, (splitIdx m' m i.2).1) : PIdx D (kWord (ι := ι) (m + 1))), (splitIdx m' m i.2).2)

/-- The first `m` entries of a tuple of `m' + m` entries. -/
def takeR {α : Type} {m' : ℕ} : ∀ {m : ℕ}, (Fin (m' + m) → α) → Fin m → α
  | 0, _ => Fin.elim0
  | m + 1, w => Fin.cons (w (0 : Fin (m' + m + 1))) (takeR (Fin.tail (n := m' + m) w))

/-- The last `m'` entries of a tuple of `m' + m` entries. -/
def dropR {α : Type} {m' : ℕ} : ∀ {m : ℕ}, (Fin (m' + m) → α) → Fin m' → α
  | 0, w => w
  | m + 1, w => dropR (Fin.tail (n := m' + m) w)

/-- Taking the first part of an appended tuple. -/
theorem takeR_appendR {α : Type} {m' : ℕ} : ∀ {m : ℕ} (u : Fin m → α) (v : Fin m' → α),
    takeR (appendR u v) = u
  | 0, u, _ => funext fun i => i.elim0
  | m + 1, u, v => by
    show Fin.cons (u 0) (takeR (appendR (Fin.tail u) v)) = u
    rw [takeR_appendR (Fin.tail u) v, Fin.cons_self_tail]

/-- Dropping the first part of an appended tuple. -/
theorem dropR_appendR {α : Type} {m' : ℕ} : ∀ {m : ℕ} (u : Fin m → α) (v : Fin m' → α),
    dropR (appendR u v) = v
  | 0, _, _ => rfl
  | m + 1, u, v => by
    show dropR (appendR (Fin.tail u) v) = v
    exact dropR_appendR (Fin.tail u) v

/-- The split of a code index. -/
theorem splitIdx_eq (m' : ℕ) : ∀ (m : ℕ) (i : PIdx D (kWord (ι := ι) (m' + m))),
    splitIdx m' m i = ((kIdx ι D m).symm (takeR (kIdx ι D (m' + m) i)), (kIdx ι D m').symm (dropR (kIdx ι D (m' + m) i)))
  | 0, i => by
    show (((), i) : PIdx D (kWord (ι := ι) 0) × _) = ((kIdx ι D 0).symm _, (kIdx ι D m').symm (kIdx ι D m' i))
    rw [Equiv.symm_apply_apply]
    rfl
  | m + 1, ⟨c, j⟩ => by
    have ih := splitIdx_eq m' m j
    have hk : kIdx ι D (m' + m + 1) ((c, j) : PIdx D (kWord (ι := ι) (m' + m + 1))) =
        Fin.cons c (kIdx ι D (m' + m) j) := kIdx_succ (m' + m) c j
    show (((c, (splitIdx m' m j).1) : PIdx D (kWord (ι := ι) (m + 1))), (splitIdx m' m j).2) =
      ((kIdx ι D (m + 1)).symm (takeR (m := m + 1) (kIdx ι D (m' + m + 1) (c, j))),
        (kIdx ι D m').symm (dropR (m := m + 1) (kIdx ι D (m' + m + 1) (c, j))))
    rw [hk, ih, kIdx_succ_symm]
    show _ = ((((Fin.cons c (kIdx ι D (m' + m) j) : Fin (m' + m + 1) → Fin D) 0,
        (kIdx ι D m).symm (Fin.tail (takeR (m := m + 1) (Fin.cons c (kIdx ι D (m' + m) j))))) :
          PIdx D (kWord (ι := ι) (m + 1))),
      (kIdx ι D m').symm (dropR (m := m) (Fin.tail (n := m' + m) (α := fun _ => Fin D)
        (Fin.cons c (kIdx ι D (m' + m) j)))))
    simp only [Fin.cons_zero, Fin.tail_cons]
    rfl

/-- Splitting the index of an appended tuple. -/
theorem splitIdx_appendR (m' m : ℕ) (u : Fin m → Fin D) (v : Fin m' → Fin D) :
    splitIdx (ι := ι) m' m ((kIdx ι D (m' + m)).symm (appendR u v)) = ((kIdx ι D m).symm u, (kIdx ι D m').symm v) := by
  rw [splitIdx_eq, Equiv.apply_symm_apply, takeR_appendR, dropR_appendR]

/-- **The splitting of `κ^(m' + m)` into `κ^m ⊗ κ^m'`.** -/
theorem ptR_split (m' : ℕ) : ∀ m : ℕ,
    PtR C (X := kWord (ι := ι) (m' + m)) (Y := .tensor (kWord m) (kWord m')) (splitIdx m' m)
  | 0 => (ptR_unitL_symm (C := C) (kWord m')).congr rfl
  | m + 1 => by
    refine (((ptR_one (C := C) codeLetter).kron (ptR_split m' m)).comp
      (ptR_assoc_symm (C := C) codeLetter (kWord m) (kWord m'))).congr ?_
    funext ⟨c, i⟩
    rfl

/-! ## A summed leg -/

/-- **The insertion of a summed leg in front**: a ray-realized map sending the point of `w` to the sum
over `c` of the points of `Fin.cons c w`. -/
theorem ext_sum (h : OpsLiteral C O) (n : ℕ) :
    ∃ (M : Mat F.dim (kWord (ι := ι) n) (kWord (n + 1))) (hM : RReal M), ∀ (x : J₀) (i : PIdx D (kWord (ι := ι) n)),
      Φ.map ⟨M, hM.mem⟩ x x *ᵥ ptW C (kWord n) x i =
        ∑ c : Fin D, ptW C (kWord (n + 1)) x ((c, i) : PIdx D (kWord (ι := ι) (n + 1))) := by
  obtain ⟨U, hU, hUact⟩ := ptR_unitL_symm (C := C) (kWord (ι := ι) n)
  have hK : RReal (X := .tensor .empty (kWord (ι := ι) n)) (Y := .tensor codeLetter (kWord n))
      (O.counitᴴ ⊗ₖ (1 : Mat F.dim (kWord (ι := ι) n) (kWord n))) :=
    O.counit_real.adj.kron (RReal.one _)
  refine ⟨_, hU.comp hK, fun x i => ?_⟩
  refine (congrArg (· *ᵥ ptW C (kWord n) x i) (Φ.map_comp ⟨U, hU.mem⟩ ⟨_, hK.mem⟩ x x)).trans ?_
  rw [← Matrix.mulVec_mulVec, hUact x i]
  have e := Φ.j_natural ⟨O.counitᴴ, F.adjoint_mem O.counit_real.mem⟩ ⟨1, F.one_mem (kWord n)⟩ x x x
    (Pi.single (Φ.unitPt x) 1) (ptW C (kWord n) x i)
  refine e.trans ?_
  rw [Φ.map_one, Matrix.one_mulVec]
  have hc : Φ.map ⟨O.counitᴴ, F.adjoint_mem O.counit_real.mem⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1 =
      ∑ i, C.pv x i := cocounit_mulVec (C := C) (counit := O.counitH) h.counit x
  change Φ.J codeLetter (kWord n) x x *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter x m)
      (I₂ := fun m => Φ.Idx (kWord n) m x) x
      (Φ.map ⟨O.counitᴴ, F.adjoint_mem O.counit_real.mem⟩ x x *ᵥ Pi.single (Φ.unitPt x) 1)
      (ptW C (kWord n) x i) = _
  rw [hc, relTensorVec_sum_left', Matrix.mulVec_sum]
  rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
