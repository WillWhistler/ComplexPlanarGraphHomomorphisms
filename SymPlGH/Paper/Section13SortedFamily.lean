module

public import SymPlGH.Paper.Section13SortedLabels
public import SymPlGH.Paper.Section13FamilyOfLabelWires
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# Lemma 13.31 for a family of label wires

Let `F` be a family of label wires (`CodeFamily σ`) as in Lemma 13.29, with the slots of the list
wire listed by `sort`, as many numbers as labels in each wire (`full`), and the algebra of numberings
`N` (`famAlg R`). The label set is the disjoint union `Σ s, Fin |L_s|` of the numbers of the wires.

A diagram whose legs are label legs, read from its last leg, is a tensor on `Legs F ws`, the word
`ws` listing the sorts of its legs from the last one (`ws = s :: r`: the last leg has the sort `s`).
`FamilyDiagrams F` records the diagrams of `ℋ` at such boundaries: the realisable tensors of each
word, which contain the empty diagram and the vector `1` of each wire, are closed under putting two
diagrams side by side, passing two adjacent legs through one another, tying two adjacent legs of one
sort by the adjoint of the copying tensor, and closing the last leg by `1^*`, and commute with the
passages of the wires of the family.

With a numbering adjoined, the leg `t` taken at the numbered wire `j_t` gives the element
`numEl = ∑_a T(a) γ_{j_1}(e_{a_1}) ⋯ γ_{j_k}(e_{a_k})` of `N` (`numEl`); it is central (`numEl_central`). A
base point, a simple summand of `N` given by matrix units, gives the reading (`baseReading`), linear on
`N` and multiplicative on its centre. The table of a diagram is the reading of `numEl`.

* `sortedLegDiagrams`: the diagrams of the family, with these tables, as an input of the step
  "Several sorts of labels";
* `sorted_family`: **Lemma 13.31** for the family: (a) the tables of the sorted diagrams form a
  closed family on the label set, (b) its members with `k` positions lie on finitely many lines if
  the diagrams at every boundary of at most `k` label legs do, and it has finite type when they do
  at `|L|²` legs, (c) the sorted diagrams form a scheme of label tables whose family is that of (a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.SortedFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

/-! ### Bilinearity of the product of an algebra of numberings -/

section Algebra

variable {K : Type} [Fintype K] [DecidableEq K] (A : NumAlg K)

theorem numAlg_mul_add_left (x x' y : K → ℂ) : A.mul (x + x') y = A.mul x y + A.mul x' y := by
  funext t; simp only [NumAlg.mul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem numAlg_mul_add_right (x y y' : K → ℂ) : A.mul x (y + y') = A.mul x y + A.mul x y' := by
  funext t; simp only [NumAlg.mul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem numAlg_mul_smul_left (c : ℂ) (x y : K → ℂ) : A.mul (c • x) y = c • A.mul x y := by
  funext t
  simp only [NumAlg.mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem numAlg_mul_smul_right (c : ℂ) (x y : K → ℂ) : A.mul x (c • y) = c • A.mul x y := by
  funext t
  simp only [NumAlg.mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem numAlg_mul_zero_left (y : K → ℂ) : A.mul 0 y = 0 := by
  funext t; simp [NumAlg.mul]

theorem numAlg_mul_zero_right (x : K → ℂ) : A.mul x 0 = 0 := by
  funext t; simp [NumAlg.mul]

theorem numAlg_mul_sum_left {ι : Type} (s : Finset ι) (f : ι → K → ℂ) (y : K → ℂ) :
    A.mul (∑ i ∈ s, f i) y = ∑ i ∈ s, A.mul (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numAlg_mul_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, numAlg_mul_add_left, ih]

theorem numAlg_mul_sum_right {ι : Type} (s : Finset ι) (x : K → ℂ) (f : ι → K → ℂ) :
    A.mul x (∑ i ∈ s, f i) = ∑ i ∈ s, A.mul x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numAlg_mul_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, numAlg_mul_add_right, ih]

theorem numAlg_mul_assoc (x y z : K → ℂ) : A.mul (A.mul x y) z = A.mul x (A.mul y z) := by
  rw [← lmul_vec A (A.mul x y), ← lmul_mul, ← Matrix.mulVec_mulVec, lmul_vec, lmul_vec]

end Algebra

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-! ### The legs of a diagram -/

/-- **The legs of a word of sorts**, read from the last leg: `Legs (s :: r) = Legs r × L_s`. -/
def Legs : List σ → Type
  | [] => Unit
  | s :: r => Legs r × F.X s

instance instFintypeLegs : (ws : List σ) → Fintype (Legs F ws)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: r => @instFintypeProd _ _ (instFintypeLegs r) _

instance instDecEqLegs : (ws : List σ) → DecidableEq (Legs F ws)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: r => @instDecidableEqProd _ _ (instDecEqLegs r) _

instance instUniqueLegsNil : Unique (Legs F []) := inferInstanceAs (Unique Unit)

/-- **The legs as a carrier of the family**: the wires of the family pass the legs one after the
other. -/
def legCarrier : (ws : List σ) → F.Carrier (Legs F ws)
  | [] => CodeFamily.Carrier.unitC F
  | s :: r => (legCarrier r).tensor (F.lineCarrier s)

variable {F}

/-- An operation on the legs below a prefix `A` of legs, which are kept. -/
def liftAlong {ws ws' : List σ} (op : (Legs F ws → ℂ) → (Legs F ws' → ℂ)) :
    (A : List σ) → (Legs F (A ++ ws) → ℂ) → (Legs F (A ++ ws') → ℂ)
  | [], v => op v
  | _ :: A, v => fun p => liftAlong op A (fun y => v (y, p.2)) p.1

/-- **The passage of the last two legs through one another**: the leg of the sort `t` before the
last passes the last leg, of the sort `s`, by the passage `P_{ts}`. -/
def swapHead {s t : σ} {r : List σ} (v : Legs F (s :: t :: r) → ℂ) : Legs F (t :: s :: r) → ℂ :=
  fun p => ∑ xt : F.X t, ∑ xs : F.X s, F.cross t s (p.1.2, p.2) (xt, xs) * v ((p.1.1, xt), xs)

/-- **The last two legs, of one sort, tied by the adjoint of the copying tensor.** -/
def joinHead {s : σ} {r : List σ} (v : Legs F (s :: s :: r) → ℂ) : Legs F (s :: r) → ℂ :=
  fun p => v ((p.1, p.2), p.2)

/-- **The last leg closed by `1^*`.** -/
def legCloseHead {s : σ} {r : List σ} (v : Legs F (s :: r) → ℂ) : Legs F r → ℂ :=
  fun y => ∑ x, v (y, x)

/-- **Two diagrams side by side**, the legs of the second after those of the first. -/
def legJuxt {r : List σ} (v : Legs F r → ℂ) : (r' : List σ) → (Legs F r' → ℂ) → (Legs F (r' ++ r) → ℂ)
  | [], v' => fun y => v' () * v y
  | _ :: r', v' => fun p => legJuxt v r' (fun y => v' (y, p.2)) p.1

/-- A tensor of one word read in an equal word. -/
def legRecast {ws ws' : List σ} (h : ws = ws') (v : Legs F ws → ℂ) : Legs F ws' → ℂ := h ▸ v

variable (F) in
/-- **The diagrams of `ℋ` whose legs are label legs of the family.** For every word of sorts, the
realisable tensors at its legs: the empty diagram and the vector `1` of every wire are realisable;
the realisable tensors are closed under putting two diagrams side by side, passing two adjacent legs
through one another, tying two adjacent legs of one sort by the adjoint of the copying tensor, and
closing the last leg by `1^*`; and every realisable tensor commutes with the passages of the wires of
the family. -/
structure FamilyDiagrams where
  real : (ws : List σ) → Set (Legs F ws → ℂ)
  empty : (fun _ => (1 : ℂ)) ∈ real []
  ones : ∀ s : σ, (fun _ => (1 : ℂ)) ∈ real [s]
  legJuxt : ∀ {r r' : List σ} {v : Legs F r → ℂ} {v' : Legs F r' → ℂ}, v ∈ real r → v' ∈ real r' →
    legJuxt v r' v' ∈ real (r' ++ r)
  swap : ∀ (A : List σ) {s t : σ} {r : List σ} {v : Legs F (A ++ s :: t :: r) → ℂ},
    v ∈ real (A ++ s :: t :: r) → liftAlong swapHead A v ∈ real (A ++ t :: s :: r)
  join : ∀ (A : List σ) {s : σ} {r : List σ} {v : Legs F (A ++ s :: s :: r) → ℂ},
    v ∈ real (A ++ s :: s :: r) → liftAlong joinHead A v ∈ real (A ++ s :: r)
  close : ∀ {s : σ} {r : List σ} {v : Legs F (s :: r) → ℂ}, v ∈ real (s :: r) → legCloseHead v ∈ real r
  commutes : ∀ {ws : List σ} {v : Legs F ws → ℂ}, v ∈ real ws →
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (legCarrier F ws) (Matrix.of fun y (_ : Unit) => v y)

theorem FamilyDiagrams.recast_mem (D : FamilyDiagrams F) {ws ws' : List σ} (h : ws = ws')
    {v : Legs F ws → ℂ} (hv : v ∈ D.real ws) : legRecast h v ∈ D.real ws' := by
  subst h; exact hv

/-! ### The numbered element of a diagram -/

section Numbered

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

variable (F sort) in
/-- The labels of the family: a number of the sort of one wire. -/
abbrev Lab : Type := Σ s : σ, Fin (F.slotCount sort s)

/-- The image of a point at a slot of the list wire, in the algebra of numberings. -/
def img (c : F.Pt) (i : Fin (n + 2)) : Fin k → ℂ := fun t => F.compSlotImage sort R c i t ()

/-- `γ^{(s)}_j(e_x)` for the label `z = (s, j)`; it is zero at a label of another sort. -/
def legGam (s : σ) (x : F.X s) (z : Lab F sort) : Fin k → ℂ := img R ⟨s, x⟩ ((slotSigma sort).symm z)

theorem gam_mk (s : σ) (j : Fin (F.slotCount sort s)) (x : F.X s) :
    legGam R s x ⟨s, j⟩ = famγ R s j x := rfl

theorem img_mul (c c' : F.Pt) (i i' : Fin (n + 2)) :
    (famAlg R).mul (img R c i) (img R c' i') =
      fun t => (F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R c i)
        (F.compSlotImage sort R c' i')) t () := by
  funext t
  simp only [NumAlg.mul, famAlg, img, Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gam_mul_same (s : σ) (x x' : F.X s) (z : Lab F sort) :
    (famAlg R).mul (legGam R s x z) (legGam R s x' z) = if x = x' then legGam R s x z else 0 := by
  rw [legGam, legGam, img_mul, R.compSlotImage_mul_slot]
  by_cases h : x = x'
  · subst h; simp only [ite_true]; rfl
  · have h' : (⟨s, x⟩ : F.Pt) ≠ ⟨s, x'⟩ := fun e => h (eq_of_heq (Sigma.mk.inj e).2)
    simp only [h, h', ite_false]; rfl

theorem sum_fusedCross {M : Type} [AddCommMonoid M] [Module ℂ M] (t s : σ) (xt : F.X t) (xs : F.X s)
    (G : F.Pt → F.Pt → M) :
    ∑ b' : F.Pt, ∑ a' : F.Pt, F.fusedCross (b', a') (⟨t, xt⟩, ⟨s, xs⟩) • G b' a' =
      ∑ y : F.X s, ∑ a : F.X t, F.cross t s (y, a) (xt, xs) • G ⟨s, y⟩ ⟨t, a⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [CodeFamily.fusedCross_mk]
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [F.fusedCross_eq_zero _ _ (Or.inl (Ne.symm ht')), zero_smul]
    · simp
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    rw [F.fusedCross_eq_zero _ _ (Or.inr (Ne.symm hs')), zero_smul]
  · simp

/-- **Passing two numbered wires through one another** (Lemma 13.29(b)):
`γ^{(t)}(e_{x_t}) γ^{(s)}(e_{x_s}) = ∑ P_{ts}(e_{x_t} ⊗ e_{x_s})_{(y, a)} γ^{(s)}(e_y) γ^{(t)}(e_a)`, the
numbers kept. -/
theorem gam_braid (t s : σ) (xt : F.X t) (xs : F.X s) (z₁ z₂ : Lab F sort) :
    (famAlg R).mul (legGam R t xt z₂) (legGam R s xs z₁) =
      ∑ y : F.X s, ∑ a : F.X t, F.cross t s (y, a) (xt, xs) • (famAlg R).mul (legGam R s y z₁) (legGam R t a z₂) := by
  have h := R.compSlotImage_mul_braided ⟨t, xt⟩ ⟨s, xs⟩ ((slotSigma sort).symm z₂) ((slotSigma sort).symm z₁)
  have e := sum_fusedCross (F := F) t s xt xs (fun b' a' => (famAlg R).mul (img R b' ((slotSigma sort).symm z₁))
    (img R a' ((slotSigma sort).symm z₂)))
  simp only [legGam]
  rw [← e]
  funext p
  have hp := congrFun (congrFun h p) ()
  simp only [img_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hp]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem famAlg_unit_mul (x : Fin k → ℂ) : (famAlg R).mul (famAlg R).u x = x := by
  funext t
  have h := fun b => (famAlg R).unit_left t b
  simp only [NumAlg.mul]
  rw [Finset.sum_comm]
  calc ∑ b, ∑ a, (famAlg R).m t (a, b) * (famAlg R).u a * x b
      = ∑ b, (∑ a, (famAlg R).m t (a, b) * (famAlg R).u a) * x b := by
        refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_mul]
    _ = x t := by
        simp only [h]
        simp [famAlg, Matrix.one_apply]

theorem famAlg_mul_unit (x : Fin k → ℂ) : (famAlg R).mul x (famAlg R).u = x := by
  funext t
  have h := fun b => (famAlg R).unit_right t b
  simp only [NumAlg.mul]
  calc ∑ a, ∑ b, (famAlg R).m t (a, b) * x a * (famAlg R).u b
      = ∑ a, (∑ b, (famAlg R).m t (a, b) * (famAlg R).u b) * x a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = x t := by
        simp only [h]
        simp [famAlg, Matrix.one_apply]

/-- **The numbered element of a diagram**: the legs taken at the numbered wires of the labels `zs`,
listed from the last leg, `∑_a T(a) γ_{z_1}(e_{a_1}) ⋯ γ_{z_k}(e_{a_k})`. -/
def numEl : (ws : List σ) → (Legs F ws → ℂ) → List (Lab F sort) → (Fin k → ℂ)
  | [], v, _ => v () • (famAlg R).u
  | _ :: _, _, [] => 0
  | s :: r, v, z :: zs => ∑ x : F.X s, (famAlg R).mul (numEl r (fun y => v (y, x)) zs) (legGam R s x z)

theorem numEl_add : ∀ (ws : List σ) (v v' : Legs F ws → ℂ) (zs : List (Lab F sort)),
    numEl R ws (v + v') zs = numEl R ws v zs + numEl R ws v' zs
  | [], v, v', zs => by show (v () + v' ()) • _ = _; rw [add_smul]; rfl
  | _ :: _, _, _, [] => by simp only [numEl, add_zero]
  | s :: r, v, v', z :: zs => by
    simp only [numEl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← numAlg_mul_add_left]
    congr 1
    exact numEl_add r _ _ zs

theorem numEl_smul : ∀ (ws : List σ) (c : ℂ) (v : Legs F ws → ℂ) (zs : List (Lab F sort)),
    numEl R ws (c • v) zs = c • numEl R ws v zs
  | [], c, v, zs => by show (c * v ()) • _ = _; rw [mul_smul]; rfl
  | _ :: _, _, _, [] => by simp only [numEl, smul_zero]
  | s :: r, c, v, z :: zs => by
    simp only [numEl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← numAlg_mul_smul_left]
    congr 1
    exact numEl_smul r c _ zs

theorem numEl_sum {ι : Type} (S : Finset ι) (ws : List σ) (f : ι → Legs F ws → ℂ) (zs : List (Lab F sort)) :
    numEl R ws (∑ i ∈ S, f i) zs = ∑ i ∈ S, numEl R ws (f i) zs := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := numEl_smul R ws 0 (0 : Legs F ws → ℂ) zs
    simp only [zero_smul] at h
    simpa using h
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, numEl_add, ih]

/-- The numbered element as a linear map of the tensor. -/
def evL (ws : List σ) (zs : List (Lab F sort)) : (Legs F ws → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun v := numEl R ws v zs
  map_add' v v' := numEl_add R ws v v' zs
  map_smul' c v := numEl_smul R ws c v zs

theorem numEl_recast {ws ws' : List σ} (h : ws = ws') (v : Legs F ws → ℂ) (zs : List (Lab F sort)) :
    numEl R ws' (legRecast h v) zs = numEl R ws v zs := by
  subst h; rfl

/-- An operation below a prefix of legs is read below the labels of the prefix. -/
theorem numEl_liftAlong {ws ws' : List σ} (op : (Legs F ws → ℂ) → (Legs F ws' → ℂ))
    (f : List (Lab F sort) → List (Lab F sort))
    (hop : ∀ v zs, numEl R ws' (op v) zs = numEl R ws v (f zs)) :
    ∀ (A : List σ) (ZA : List (Lab F sort)), ZA.length = A.length →
      ∀ (v : Legs F (A ++ ws) → ℂ) (zs : List (Lab F sort)),
        numEl R (A ++ ws') (liftAlong op A v) (ZA ++ zs) = numEl R (A ++ ws) v (ZA ++ f zs)
  | [], [], _, v, zs => hop v zs
  | _ :: A, z :: ZA, hl, v, zs => by
    simp only [List.cons_append, numEl]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact numEl_liftAlong op f hop A ZA (by simpa using hl) (fun y => v (y, x)) zs
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

theorem numEl_cons (s : σ) (r : List σ) (v : Legs F (s :: r) → ℂ) (z : Lab F sort) (zs : List (Lab F sort)) :
    numEl R (s :: r) v (z :: zs) = ∑ x : F.X s, (famAlg R).mul (numEl R r (fun y => v (y, x)) zs) (legGam R s x z) :=
  rfl

theorem sum_four_reverse_order {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.2, p.2.2.1, p.2.1, p.1), fun q => (q.2.2.2, q.2.2.1, q.2.1, q.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

theorem numEl_swapHead {s t : σ} {r : List σ} (v : Legs F (s :: t :: r) → ℂ) (z₁ z₂ : Lab F sort)
    (zs : List (Lab F sort)) :
    numEl R (t :: s :: r) (swapHead v) (z₁ :: z₂ :: zs) = numEl R (s :: t :: r) v (z₂ :: z₁ :: zs) := by
  let E : F.X t → F.X s → Fin k → ℂ := fun xt xs => numEl R r (fun y => v ((y, xt), xs)) zs
  have hs : ∀ (xt' : F.X t) (xs' : F.X s), (fun y => swapHead v ((y, xs'), xt')) =
      ∑ xt : F.X t, ∑ xs : F.X s, F.cross t s (xs', xt') (xt, xs) • (fun y => v ((y, xt), xs)) := by
    intro xt' xs'
    funext y
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun xt _ => ?_
    rw [Finset.sum_apply]
    rfl
  have lhs : numEl R (t :: s :: r) (swapHead v) (z₁ :: z₂ :: zs) =
      ∑ xt' : F.X t, ∑ xs' : F.X s, ∑ xt : F.X t, ∑ xs : F.X s, F.cross t s (xs', xt') (xt, xs) •
        (famAlg R).mul (E xt xs) ((famAlg R).mul (legGam R s xs' z₂) (legGam R t xt' z₁)) := by
    rw [numEl_cons]
    refine Finset.sum_congr rfl fun xt' _ => ?_
    rw [numEl_cons, numAlg_mul_sum_left]
    refine Finset.sum_congr rfl fun xs' _ => ?_
    rw [hs, numEl_sum, numAlg_mul_sum_left, numAlg_mul_sum_left]
    refine Finset.sum_congr rfl fun xt _ => ?_
    rw [numEl_sum, numAlg_mul_sum_left, numAlg_mul_sum_left]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [numEl_smul, numAlg_mul_smul_left, numAlg_mul_smul_left, numAlg_mul_assoc]
  have rhs : numEl R (s :: t :: r) v (z₂ :: z₁ :: zs) =
      ∑ xs : F.X s, ∑ xt : F.X t, ∑ xs' : F.X s, ∑ xt' : F.X t, F.cross t s (xs', xt') (xt, xs) •
        (famAlg R).mul (E xt xs) ((famAlg R).mul (legGam R s xs' z₂) (legGam R t xt' z₁)) := by
    rw [numEl_cons]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [numEl_cons, numAlg_mul_sum_left]
    refine Finset.sum_congr rfl fun xt _ => ?_
    rw [numAlg_mul_assoc, gam_braid R t s xt xs z₂ z₁, numAlg_mul_sum_right]
    refine Finset.sum_congr rfl fun xs' _ => ?_
    rw [numAlg_mul_sum_right]
    refine Finset.sum_congr rfl fun xt' _ => ?_
    rw [numAlg_mul_smul_right]
  rw [lhs, rhs]
  exact sum_four_reverse_order _

theorem numEl_nil_labels (s : σ) (r : List σ) (v : Legs F (s :: r) → ℂ) : numEl R (s :: r) v [] = 0 := rfl

theorem numEl_joinHead {s : σ} {r : List σ} (v : Legs F (s :: s :: r) → ℂ) (z : Lab F sort)
    (zs : List (Lab F sort)) :
    numEl R (s :: r) (joinHead v) (z :: zs) = numEl R (s :: s :: r) v (z :: z :: zs) := by
  rw [numEl_cons, numEl_cons]
  have h : ∀ x₂ : F.X s, (famAlg R).mul (numEl R (s :: r) (fun y => v (y, x₂)) (z :: zs)) (legGam R s x₂ z) =
      (famAlg R).mul (numEl R r (fun y => v ((y, x₂), x₂)) zs) (legGam R s x₂ z) := by
    intro x₂
    rw [numEl_cons, numAlg_mul_sum_left]
    simp only [numAlg_mul_assoc, gam_mul_same]
    rw [Finset.sum_eq_single x₂]
    · rw [if_pos rfl]
    · intro x₁ _ hx
      rw [if_neg hx, numAlg_mul_zero_right]
    · simp
  rw [Finset.sum_congr rfl fun x₂ _ => h x₂]
  rfl

/-- The last leg closed by `1^*` is the sum over the numbers of the last leg. -/
theorem numEl_closeHead (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {s : σ} {r : List σ}
    (v : Legs F (s :: r) → ℂ) (zs : List (Lab F sort)) :
    numEl R r (legCloseHead v) zs = ∑ j : Fin (F.slotCount sort s), numEl R (s :: r) v (⟨s, j⟩ :: zs) := by
  simp only [numEl_cons]
  rw [Finset.sum_comm]
  have hc : legCloseHead v = ∑ x : F.X s, (fun y => v (y, x)) := by
    funext y; rw [Finset.sum_apply]; rfl
  rw [hc, numEl_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← numAlg_mul_sum_right]
  have hs : ∑ j : Fin (F.slotCount sort s), legGam R s x ⟨s, j⟩ = (famAlg R).u :=
    (famWires R full).sum_j s x
  rw [hs, famAlg_mul_unit]

/-- Two diagrams side by side: the product of the numbered elements, the first on the left. -/
theorem numEl_juxt {r : List σ} (v : Legs F r → ℂ) (zs : List (Lab F sort)) :
    ∀ (r' : List σ) (v' : Legs F r' → ℂ) (zs' : List (Lab F sort)), zs'.length = r'.length →
      numEl R (r' ++ r) (legJuxt v r' v') (zs' ++ zs) = (famAlg R).mul (numEl R r v zs) (numEl R r' v' zs')
  | [], v', [], _ => by
    have h : legJuxt v [] v' = v' () • v := by funext y; rfl
    simp only [List.nil_append]
    rw [h, numEl_smul]
    show _ = (famAlg R).mul _ (v' () • (famAlg R).u)
    rw [numAlg_mul_smul_right, famAlg_mul_unit]
  | s :: r', v', z :: zs', hl => by
    simp only [List.cons_append]
    rw [numEl_cons, numEl_cons, numAlg_mul_sum_right]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← numAlg_mul_assoc]
    congr 1
    exact numEl_juxt v zs r' (fun y => v' (y, x)) zs' (by simpa using hl)
  | [], _, _ :: _, hl => by simp at hl
  | _ :: _, _, [], hl => by simp at hl

/-- The labels of a word: a label of the sort of each leg. -/
def Sorted (ws : List σ) (zs : List (Lab F sort)) : Prop := zs.map Sigma.fst = ws

/-- The legs each ending in the vector `1`: `γ_j(1) = 1_N`. -/
theorem numEl_ones (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    ∀ (ws : List σ) (zs : List (Lab F sort)), Sorted ws zs →
      numEl R ws (fun _ => (1 : ℂ)) zs = (famAlg R).u
  | [], _, _ => by show (1 : ℂ) • _ = _; rw [one_smul]
  | s :: r, z :: zs, h => by
    simp only [Sorted, List.map_cons, List.cons.injEq] at h
    obtain ⟨hz, hzs⟩ := h
    rw [numEl_cons]
    have e : numEl R r (fun _ => (1 : ℂ)) zs = (famAlg R).u := numEl_ones full r zs hzs
    simp only [e, famAlg_unit_mul]
    obtain ⟨s', j⟩ := z
    simp only at hz
    subst hz
    exact (famWires R full).sum_x s' j
  | _ :: _, [], h => by simp [Sorted] at h

/-! ### Moving the last leg down past others -/

theorem recast_cons_prefix (A0 : List σ) (a : σ) (L : List σ) : A0 ++ a :: L = (A0 ++ [a]) ++ L := by
  simp

/-- The last leg `h` moved down past the legs of `A`, below the prefix `A0`, by passages. -/
def legMove {h : σ} {ws : List σ} : (A0 A : List σ) →
    (Legs F (A0 ++ h :: (A ++ ws)) → ℂ) → (Legs F (A0 ++ (A ++ h :: ws)) → ℂ)
  | _, [], v => v
  | A0, a :: A, v => legRecast (recast_cons_prefix A0 a (A ++ h :: ws)).symm
      (legMove (A0 ++ [a]) A (legRecast (recast_cons_prefix A0 a (h :: (A ++ ws)))
        (liftAlong swapHead A0 v)))

theorem FamilyDiagrams.move_mem (D : FamilyDiagrams F) {h : σ} {ws : List σ} :
    ∀ (A0 A : List σ) {v : Legs F (A0 ++ h :: (A ++ ws)) → ℂ}, v ∈ D.real (A0 ++ h :: (A ++ ws)) →
      legMove A0 A v ∈ D.real (A0 ++ (A ++ h :: ws))
  | _, [], _, hv => hv
  | A0, a :: A, _, hv => D.recast_mem _ (D.move_mem (A0 ++ [a]) A (D.recast_mem _ (D.swap A0 hv)))

/-- The swap of two labels at the head. -/
def labSwap : List (Lab F sort) → List (Lab F sort)
  | z₁ :: z₂ :: zs => z₂ :: z₁ :: zs
  | l => l

theorem numEl_swapHead_all {s t : σ} {r : List σ} (v : Legs F (s :: t :: r) → ℂ) (zs : List (Lab F sort)) :
    numEl R (t :: s :: r) (swapHead v) zs = numEl R (s :: t :: r) v (labSwap zs) := by
  match zs with
  | [] => rfl
  | [z] =>
    show numEl R (t :: s :: r) (swapHead v) [z] = numEl R (s :: t :: r) v [z]
    rw [numEl_cons, numEl_cons]
    simp only [numEl_nil_labels, numAlg_mul_zero_left, Finset.sum_const_zero]
  | z₁ :: z₂ :: zs => exact numEl_swapHead R v z₁ z₂ zs

theorem numEl_move {h : σ} {ws : List σ} :
    ∀ (A0 A : List σ) (ZA0 ZA : List (Lab F sort)), ZA0.length = A0.length → ZA.length = A.length →
      ∀ (v : Legs F (A0 ++ h :: (A ++ ws)) → ℂ) (z : Lab F sort) (zs : List (Lab F sort)),
        numEl R (A0 ++ (A ++ h :: ws)) (legMove A0 A v) (ZA0 ++ (ZA ++ z :: zs)) =
          numEl R (A0 ++ h :: (A ++ ws)) v (ZA0 ++ z :: (ZA ++ zs))
  | _, [], _, [], _, _, _, _, _ => rfl
  | A0, a :: A, ZA0, y :: ZA, h0, hA, v, z, zs => by
    simp only [legMove]
    rw [numEl_recast]
    have e1 : ZA0 ++ ((y :: ZA) ++ z :: zs) = (ZA0 ++ [y]) ++ (ZA ++ z :: zs) := by simp
    rw [e1, numEl_move (A0 ++ [a]) A (ZA0 ++ [y]) ZA (by simp [h0]) (by simpa using hA), numEl_recast]
    have e2 : (ZA0 ++ [y]) ++ z :: (ZA ++ zs) = ZA0 ++ labSwap (z :: y :: (ZA ++ zs)) := by simp [labSwap]
    rw [e2, numEl_liftAlong R swapHead labSwap (fun v zs => numEl_swapHead_all R v zs) A0 ZA0 h0]
    simp [labSwap]
  | _, [], _, _ :: _, _, hA, _, _, _ => by simp at hA
  | _, _ :: _, _, [], _, hA, _, _, _ => by simp at hA

/-- The duplication of the head label. -/
def labDup : List (Lab F sort) → List (Lab F sort)
  | z :: zs => z :: z :: zs
  | [] => []

theorem numEl_joinHead_all {s : σ} {r : List σ} (v : Legs F (s :: s :: r) → ℂ) (zs : List (Lab F sort)) :
    numEl R (s :: r) (joinHead v) zs = numEl R (s :: s :: r) v (labDup zs) := by
  match zs with
  | [] => rfl
  | z :: zs => exact numEl_joinHead R v z zs


/-! ### The numbered element is central -/

theorem ofFn_prod_ite' {N : ℕ} {C : Fin N → Type} [∀ i, DecidableEq (C i)] (a c : ∀ i, C i) :
    (List.ofFn fun i => if a i = c i then (1 : Matrix Unit Unit ℂ) else 0).prod =
      if a = c then 1 else 0 := by
  by_cases h : a = c
  · subst h
    rw [if_pos rfl]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [hi]⟩)

/-- The passage of the list wire through the unit carrier is the identity. -/
theorem passageBlock_compPass_unitC_family (l' l : Fin k) :
    passageBlock (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) l' l =
      if l' = l then 1 else 0 := by
  rw [CodeFamily.passageBlock_compPass]
  have hb : ∀ A C : F.Tup sort,
      passageBlock (F.framePassage (CodeFamily.Carrier.unitC F) sort) A C =
        if A = C then 1 else 0 := by
    intro A C
    rw [Evaluation.Odd.Opened.passageBlock_cablePass, Evaluation.Odd.Opened.cableBlocks]
    simp only [CodeFamily.Carrier.unitC_block]
    exact ofFn_prod_ite' A C
  have e : ∑ x, star (R.ι x l') * R.ι x l = if l' = l then 1 else 0 := by
    have := congrFun (congrFun R.iso l') l
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] using this
  simp only [hb, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, e]
  split_ifs <;> simp

theorem listPv_unitC (w : Fin k → ℂ) :
    listPv (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) () () w = w := by
  funext t
  simp only [listPv, Matrix.conjTranspose_apply]
  have h : ∀ h' : Fin k, (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) ((), h') (t, ()) =
      if h' = t then 1 else 0 := fun h' => by
    have e := congrFun (congrFun (passageBlock_compPass_unitC_family R h' t) ()) ()
    by_cases hh : h' = t <;> simp only [hh, ite_true, ite_false, passageBlock] at e ⊢ <;> simpa using e
  simp only [h, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The map `N ⊗ (legs) → N` of the numbered wires of the labels `zs`. -/
def evB : (ws : List σ) → List (Lab F sort) → Matrix (Fin k) (Fin k × Legs F ws) ℂ
  | [], _ => Matrix.of fun t q => if q.1 = t then 1 else 0
  | _ :: _, [] => 0
  | s :: r, z :: zs => Matrix.of fun t q =>
      (rightMulM (famAlg R).m (legGam R s q.2.2 z) * rowBlock (evB r zs) q.2.1) t q.1

theorem sum_four_swap_pairs {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

theorem numEl_eq_evB : ∀ (ws : List σ) (v : Legs F ws → ℂ) (zs : List (Lab F sort)),
    numEl R ws v zs = fun t => ∑ q : Fin k × Legs F ws, evB R ws zs t q * ((famAlg R).u q.1 * v q.2)
  | [], v, zs => by
    funext t
    change (v () • (famAlg R).u) t =
      ∑ q : Fin k × Unit, (if q.1 = t then (1 : ℂ) else 0) * ((famAlg R).u q.1 * v q.2)
    simp [Fintype.sum_prod_type, mul_comm]
  | _ :: _, v, [] => by
    funext t
    simp [numEl, evB]
  | s :: r, v, z :: zs => by
    funext t
    have lhs : numEl R (s :: r) v (z :: zs) t = ∑ x : F.X s, ∑ t' : Fin k, ∑ η : Fin k, ∑ y : Legs F r,
        rightMulM (famAlg R).m (legGam R s x z) t t' * (evB R r zs t' (η, y) * ((famAlg R).u η * v (y, x))) := by
      rw [numEl_cons, Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← rmul_vec (famAlg R), numEl_eq_evB r]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    have rhs : (∑ q : Fin k × Legs F (s :: r), evB R (s :: r) (z :: zs) t q * ((famAlg R).u q.1 * v q.2)) =
        ∑ η : Fin k, ∑ y : Legs F r, ∑ x : F.X s, ∑ t' : Fin k,
          rightMulM (famAlg R).m (legGam R s x z) t t' * (evB R r zs t' (η, y) * ((famAlg R).u η * v (y, x))) := by
      have ea : ∀ (η : Fin k) (y : Legs F r) (x : F.X s), evB R (s :: r) (z :: zs) t (η, (y, x)) =
          ∑ t' : Fin k, rightMulM (famAlg R).m (legGam R s x z) t t' * evB R r zs t' (η, y) := by
        intro η y x
        simp [evB, Matrix.mul_apply, rowBlock]
      change (∑ q : Fin k × (Legs F r × F.X s), evB R (s :: r) (z :: zs) t q * ((famAlg R).u q.1 * v q.2)) = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      erw [ea η y x]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [lhs, rhs, sum_four_swap_pairs]

theorem evB_props (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    ∀ (ws : List σ) (zs : List (Lab F sort)), Sorted ws zs →
      (∀ a w, rowBlock (evB R ws zs) a * leftMulM (famAlg R).m w =
        leftMulM (famAlg R).m w * rowBlock (evB R ws zs) a) ∧
      (∀ a v, (famAlg R).InNum v → ∑ a', rowBlock (evB R ws zs) a' *
          rightMulM (famAlg R).m (listPv (F.compPass (legCarrier F ws) sort R.ι) a' a v) =
        rightMulM (famAlg R).m v * rowBlock (evB R ws zs) a)
  | [], zs, _ => by
    have h1 : ∀ a, rowBlock (evB R [] zs) a = 1 := by
      intro a
      ext t η
      simp [rowBlock, evB, Matrix.one_apply, eq_comm]
    refine ⟨fun a w => by rw [h1, Matrix.one_mul, Matrix.mul_one], fun a v _ => ?_⟩
    rw [Fintype.sum_unique, h1, h1, Matrix.one_mul, Matrix.mul_one]
    show rightMulM (famAlg R).m (listPv (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) () () v) = _
    rw [listPv_unitC]
  | s :: r, z :: zs, h => by
    simp only [Sorted, List.map_cons, List.cons.injEq] at h
    obtain ⟨hz, hzs⟩ := h
    obtain ⟨s', j⟩ := z
    simp only at hz
    subst hz
    obtain ⟨left, slide⟩ := evB_props full r zs hzs
    have e : evB R (s' :: r) (⟨s', j⟩ :: zs) = (famWires R full).cons (evB R r zs) s' j := rfl
    rw [e]
    exact (famWires R full).cons_props (evB R r zs) s' j (F.compPass (legCarrier F r) sort R.ι)
      (F.compPass (F.lineCarrier s') sort R.ι) (F.compPass (legCarrier F (s' :: r)) sort R.ι)
      (fam_selfEq R full s' j) left slide (fun _ _ _ => by simp [NumAlg.InNum, famAlg])
      (fun a a' x' x w _ => by
        show listPv (F.compPass ((legCarrier F r).tensor (F.lineCarrier s')) sort R.ι) _ _ w = _
        rw [CodeFamily.compPass_tensor R, NumWires.pv_successive])
  | _ :: _, [], h => by simp [Sorted] at h

/-- **The numbered element of a realisable diagram is central** (the paragraph "The table of a
diagram" before the step "The family"): with the numbered wires at its legs, a diagram is a map of
`N` that commutes with both actions. -/
theorem numEl_central (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (D : FamilyDiagrams F)
    {ws : List σ} {v : Legs F ws → ℂ} (hv : v ∈ D.real ws) (zs : List (Lab F sort)) (hz : Sorted ws zs) :
    (famAlg R).IsCentralNum (numEl R ws v zs) := by
  obtain ⟨left, slide⟩ := evB_props R full ws zs hz
  have inN : ∀ w : Fin k → ℂ, (famAlg R).InNum w := fun w => by simp [NumAlg.InNum, famAlg]
  let col : Matrix (Legs F ws) Unit ℂ := Matrix.of fun y _ => v y
  let B := evB R ws zs
  let M := B * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ col)
  let uu : Fin k × Unit → ℂ := fun q => (famAlg R).u q.1
  have hK : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ col) *ᵥ uu = fun q => (famAlg R).u q.1 * v q.2 := by
    funext q
    simp [col, uu, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  have hM : numEl R ws v zs = M *ᵥ uu := by
    rw [← Matrix.mulVec_mulVec, hK, numEl_eq_evB]
    rfl
  have hl : ∀ w, M * (famAlg R).lact w = leftMulM (famAlg R).m w * M := fun w => by
    have h1 := (rowBlocks_commute (famAlg R) B _ left slide w (inN w)).1
    have h2 := (fam_carrierMap R (CodeFamily.Carrier.unitC F) (legCarrier F ws) col (D.commutes hv) w).1
    simp only [M]
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have hr : ∀ w, M * (famAlg R).ract (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) w =
      rightMulM (famAlg R).m w * M := fun w => by
    have h1 := (rowBlocks_commute (famAlg R) B _ left slide w (inN w)).2
    have h2 := (fam_carrierMap R (CodeFamily.Carrier.unitC F) (legCarrier F ws) col (D.commutes hv) w).2
    simp only [M]
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have la : ∀ w, (famAlg R).lact w *ᵥ uu = fun q => w q.1 := fun w => by
    funext q
    have e := congrFun (lmul_vec (famAlg R) w (famAlg R).u) q.1
    rw [famAlg_mul_unit] at e
    rw [← e]
    simp only [NumAlg.lact, uu, Matrix.mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, mul_one]
    simp
  have ra : ∀ w, (famAlg R).ract (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) w *ᵥ uu =
      fun q => w q.1 := fun w => by
    funext q
    have e := congrFun (rmul_vec (famAlg R) w (famAlg R).u) q.1
    rw [famAlg_unit_mul] at e
    rw [← e]
    have blk := blk_ract (famAlg R) (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) w () ()
    rw [listPv_unitC] at blk
    simp only [uu, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.univ_unit,
      Finset.sum_singleton]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← blk]
    rfl
  refine ⟨inN _, fun w _ => ?_⟩
  have e1 : (famAlg R).mul (numEl R ws v zs) w = M *ᵥ (fun q => w q.1) := by
    rw [← rmul_vec (famAlg R), hM, Matrix.mulVec_mulVec, ← hr, ← Matrix.mulVec_mulVec, ra]
  have e2 : (famAlg R).mul w (numEl R ws v zs) = M *ᵥ (fun q => w q.1) := by
    rw [← lmul_vec (famAlg R), hM, Matrix.mulVec_mulVec, ← hl, ← Matrix.mulVec_mulVec, la]
  rw [e1, e2]

/-! ### The reading at a base point -/

section Reading

variable (W : Wedderburn (famAlg R)) (b : W.B)

/-- The minimal projection `e_b(0,0)` of the base point. -/
def sortedBaseE : Fin k → ℂ := W.e b ⟨0, W.size_pos b⟩ ⟨0, W.size_pos b⟩

theorem baseE_sandwich (x : Fin k → ℂ) :
    ∃ c : ℂ, (famAlg R).mul ((famAlg R).mul (sortedBaseE R W b) x) (sortedBaseE R W b) = c • sortedBaseE R W b := by
  obtain ⟨c, hx⟩ := W.span x (by simp [NumAlg.InNum, famAlg])
  let o : Fin (W.size b) := ⟨0, W.size_pos b⟩
  refine ⟨c b o o, ?_⟩
  rw [hx]
  simp only [numAlg_mul_sum_right, numAlg_mul_sum_left, numAlg_mul_smul_right, numAlg_mul_smul_left]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single o]
      · rw [sortedBaseE, W.mul_same, W.mul_same]
      · intro j _ hj
        rw [sortedBaseE, W.mul_same, W.mul_idx b o j o o hj, smul_zero]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [sortedBaseE, W.mul_idx b o o i j (Ne.symm hi), numAlg_mul_zero_left, smul_zero]
    · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [sortedBaseE, W.mul_blk b b' o o i j (Ne.symm hb'), numAlg_mul_zero_left, smul_zero]
  · simp

theorem exists_baseIndex : ∃ t, sortedBaseE R W b t ≠ 0 := Function.ne_iff.mp (W.ne _ _ _)

/-- **The reading at the base point**: `e x e = ρ(x) e` for the minimal projection `e` of the base
point; linear on `N` and, on the centre, the character of the base point. -/
def baseReading : (Fin k → ℂ) →ₗ[ℂ] ℂ where
  toFun x := (famAlg R).mul ((famAlg R).mul (sortedBaseE R W b) x) (sortedBaseE R W b)
      (Classical.choose (exists_baseIndex R W b)) / sortedBaseE R W b (Classical.choose (exists_baseIndex R W b))
  map_add' x y := by
    rw [numAlg_mul_add_right, numAlg_mul_add_left, Pi.add_apply, add_div]
  map_smul' c x := by
    rw [numAlg_mul_smul_right, numAlg_mul_smul_left, Pi.smul_apply, smul_eq_mul, mul_div_assoc, RingHom.id_apply,
      smul_eq_mul]

theorem baseReading_eq {x : Fin k → ℂ} {c : ℂ}
    (h : (famAlg R).mul ((famAlg R).mul (sortedBaseE R W b) x) (sortedBaseE R W b) = c • sortedBaseE R W b) :
    baseReading R W b x = c := by
  have ht := Classical.choose_spec (exists_baseIndex R W b)
  show _ / _ = c
  rw [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self ht, mul_one]

theorem baseReading_sandwich (x : Fin k → ℂ) :
    (famAlg R).mul ((famAlg R).mul (sortedBaseE R W b) x) (sortedBaseE R W b) = baseReading R W b x • sortedBaseE R W b := by
  obtain ⟨c, hc⟩ := baseE_sandwich R W b x
  rw [hc, baseReading_eq R W b hc]

theorem baseReading_unit : baseReading R W b (famAlg R).u = 1 := by
  apply baseReading_eq
  rw [famAlg_mul_unit, sortedBaseE, W.mul_same, one_smul]

theorem baseReading_mul {z : Fin k → ℂ} (hz : (famAlg R).IsCentralNum z) (z' : Fin k → ℂ) :
    baseReading R W b ((famAlg R).mul z z') = baseReading R W b z * baseReading R W b z' := by
  have ee : (famAlg R).mul (sortedBaseE R W b) (sortedBaseE R W b) = sortedBaseE R W b := W.mul_same _ _ _ _
  have inN : ∀ w : Fin k → ℂ, (famAlg R).InNum w := fun w => by simp [NumAlg.InNum, famAlg]
  have hze : (famAlg R).mul z (sortedBaseE R W b) = baseReading R W b z • sortedBaseE R W b := by
    rw [← baseReading_sandwich, ← ee, ← numAlg_mul_assoc, hz.2 _ (inN _), ee]
  apply baseReading_eq
  rw [← numAlg_mul_assoc, ← hz.2 _ (inN _), hze, numAlg_mul_smul_left, numAlg_mul_smul_left, baseReading_sandwich, smul_smul]

end Reading

/-! ### Reindexing the legs -/

theorem list_split {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]

theorem FamilyDiagrams.ones_mem (D : FamilyDiagrams F) : ∀ ws : List σ, (fun _ => (1 : ℂ)) ∈ D.real ws
  | [] => D.empty
  | s :: r => by
    have h := D.legJuxt (D.ones_mem r) (D.ones s)
    have e : SymPlGH.Paper.SortedFamily.legJuxt (r := r) (fun _ : Legs F r => (1 : ℂ)) [s]
        (fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) := by
      funext p; show (1 : ℂ) * 1 = 1; rw [one_mul]
    exact e ▸ h

/-- **Reindexing the legs of a diagram**: the legs of `ofFn a ++ ofFn b`, the source legs above the
target legs, each source leg `q` led to the target leg `g q` of its sort and tied to it. -/
theorem FamilyDiagrams.relabel_lists (D : FamilyDiagrams F) :
    ∀ (m : ℕ) (a : Fin m → σ) {m' : ℕ} (b : Fin m' → σ) (g : Fin m → Fin m'), (∀ q, a q = b (g q)) →
      ∀ c ∈ D.real (List.ofFn a ++ List.ofFn b), ∃ c' ∈ D.real (List.ofFn b),
        ∀ zt : Fin m' → Lab F sort, numEl R (List.ofFn b) c' (List.ofFn zt) =
          numEl R (List.ofFn a ++ List.ofFn b) c (List.ofFn (zt ∘ g) ++ List.ofFn zt)
  | 0, a, m', b, g, _, c, hc => by
    have e : List.ofFn a ++ List.ofFn b = List.ofFn b := by simp
    refine ⟨legRecast e c, D.recast_mem e hc, fun zt => ?_⟩
    have hz : List.ofFn (zt ∘ g) = [] := by simp
    rw [numEl_recast, hz, List.nil_append]
  | m + 1, a, m', b, g, hg, c, hc => by
    let p := g 0
    have hp : a 0 = (List.ofFn b)[p.1]'(by simp) := by rw [List.getElem_ofFn]; exact hg 0
    let TA := (List.ofFn b).take p.1
    let tt := (List.ofFn b)[p.1]'(by simp)
    let TB := (List.ofFn b).drop (p.1 + 1)
    have hb : List.ofFn b = TA ++ tt :: TB := list_split _ _ (by simp)
    let src' := List.ofFn fun i : Fin m => a i.succ
    have ha : List.ofFn a = a 0 :: src' := List.ofFn_succ (f := a)
    let A := src' ++ TA
    have e1 : List.ofFn a ++ List.ofFn b = [] ++ a 0 :: (A ++ tt :: TB) := by
      rw [ha]; conv_lhs => rw [hb]
      simp [A]
    let c1 := legRecast e1 c
    let c2 := legMove (h := a 0) (ws := tt :: TB) [] A c1
    have e2 : [] ++ (A ++ a 0 :: tt :: TB) = A ++ tt :: tt :: TB := by rw [hp]; rfl
    let c3 := liftAlong joinHead A (legRecast e2 c2)
    have e3 : A ++ tt :: TB = List.ofFn (fun i : Fin m => a i.succ) ++ List.ofFn b := by
      conv_rhs => rw [hb]
      simp [A, src']
    let c4 := legRecast e3 c3
    have hc4 : c4 ∈ D.real _ :=
      D.recast_mem e3 (D.join A (D.recast_mem e2 (D.move_mem [] A (D.recast_mem e1 hc))))
    obtain ⟨c', hc', hev⟩ := FamilyDiagrams.relabel_lists D m (fun i => a i.succ) b (fun i => g i.succ)
      (fun q => hg q.succ) c4 hc4
    refine ⟨c', hc', fun zt => ?_⟩
    rw [hev zt]
    let ZTA := (List.ofFn zt).take p.1
    let z := zt p
    let ZTB := (List.ofFn zt).drop (p.1 + 1)
    have hzt : List.ofFn zt = ZTA ++ z :: ZTB := by
      have h := list_split (List.ofFn zt) p.1 (by simp)
      rw [List.getElem_ofFn] at h
      exact h
    let ZA := List.ofFn (zt ∘ fun i : Fin m => g i.succ) ++ ZTA
    have hZA : ZA.length = A.length := by simp [ZA, A, ZTA, TA, src']
    have l1 : List.ofFn (zt ∘ fun i : Fin m => g i.succ) ++ List.ofFn zt = ZA ++ z :: ZTB := by
      conv_lhs => rw [hzt]
      simp [ZA]
    have l2 : List.ofFn (zt ∘ g) ++ List.ofFn zt = [] ++ z :: (ZA ++ z :: ZTB) := by
      rw [List.ofFn_succ, ← l1]
      rfl
    rw [l1, l2, numEl_recast, numEl_liftAlong R joinHead labDup (fun v zs => numEl_joinHead_all R v zs) A ZA hZA,
      numEl_recast]
    show numEl R ([] ++ (A ++ a 0 :: tt :: TB)) (legMove [] A c1) ([] ++ (ZA ++ z :: z :: ZTB)) = _
    rw [numEl_move R [] A [] ZA rfl hZA, numEl_recast]

end Numbered

/-! ### The diagrams of the family as an input of the step "Several sorts of labels" -/

section Sorted

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (D : FamilyDiagrams F)
  (W : Wedderburn (famAlg R)) (b : W.B)

/-- The word of a tuple of sorts, read from the last position. -/
def sortWord {m : ℕ} (w : Fin m → σ) : List σ := List.ofFn (w ∘ Fin.rev)

/-- The labels of a tuple, read from the last position. -/
def labs {m : ℕ} (z : Fin m → Lab F sort) : List (Lab F sort) := List.ofFn (z ∘ Fin.rev)

theorem labs_sorted {m : ℕ} {w : Fin m → σ} {z : Fin m → Lab F sort} (hz : ∀ t, (z t).1 = w t) :
    Sorted (sortWord w) (labs z) := by
  simp only [Sorted, sortWord, labs, List.map_ofFn]
  congr 1
  funext t
  exact hz _

theorem sortWord_snoc {m : ℕ} (w : Fin (m + 1) → σ) :
    sortWord w = w (Fin.last m) :: sortWord (fun t => w t.castSucc) := by
  simp only [sortWord]
  rw [List.ofFn_succ]
  refine List.cons_eq_cons.mpr ⟨by simp, congrArg List.ofFn (funext fun i => by simp [Fin.rev_succ])⟩

theorem labs_snoc {m : ℕ} (z : Fin m → Lab F sort) (c : Lab F sort) :
    labs (Fin.snoc z c : Fin (m + 1) → Lab F sort) = c :: labs z := by
  simp only [labs]
  rw [List.ofFn_succ]
  refine List.cons_eq_cons.mpr ⟨by simp, congrArg List.ofFn (funext fun i => by simp [Fin.rev_succ])⟩

theorem length_sortWord {m : ℕ} (w : Fin m → σ) : (sortWord w).length = m := by simp [sortWord]

theorem length_labs {m : ℕ} (z : Fin m → Lab F sort) : (labs z).length = m := by simp [labs]

include full in
/-- The relabelling of a diagram along a map of positions, read in words. -/
theorem relabel_word {m m' : ℕ} {w : Fin m → σ} {w' : Fin m' → σ} (index : Fin m → Fin m')
    (hw : ∀ t, w' (index t) = w t) {v : Legs F (sortWord w) → ℂ} (hv : v ∈ D.real (sortWord w)) :
    ∃ c' ∈ D.real (sortWord w'), ∀ z : Fin m' → Lab F sort, (∀ t, (z t).1 = w' t) →
      numEl R (sortWord w') c' (labs z) = numEl R (sortWord w) v (labs (z ∘ index)) := by
  have hc := D.legJuxt (D.ones_mem (sortWord w')) hv
  obtain ⟨c', hc', hev⟩ := D.relabel_lists R m (w ∘ Fin.rev) (w' ∘ Fin.rev)
    (Fin.rev ∘ index ∘ Fin.rev) (fun q => by simp [hw]) _ hc
  refine ⟨c', hc', fun z hz => ?_⟩
  have h := hev (z ∘ Fin.rev)
  have e : (z ∘ Fin.rev) ∘ (Fin.rev ∘ index ∘ Fin.rev) = (z ∘ index) ∘ Fin.rev := by
    funext q; simp
  rw [e] at h
  change numEl R (sortWord w') c' (labs z) = numEl R (sortWord w ++ sortWord w') (legJuxt _ (sortWord w) v)
    (labs (z ∘ index) ++ labs z) at h
  rw [h, numEl_juxt R _ (labs z) (sortWord w) v (labs (z ∘ index)) (by rw [length_labs, length_sortWord]),
    numEl_ones R full (sortWord w') (labs z) (labs_sorted hz), famAlg_unit_mul]

/-- **The diagrams of the family whose legs are label legs**, with the table of a diagram the
reading at the base point of its numbered element, as an input of the step "Several sorts of
labels". -/
def sortedLegDiagrams : SortedLabels.SortedLegDiagrams (F.slotCount sort) where
  Diagram w := {v : Legs F (sortWord w) → ℂ // v ∈ D.real (sortWord w)}
  V w := Legs F (sortWord w) → ℂ
  value _ d := d.1
  read w :=
    { toFun := fun v z => baseReading R W b (numEl R (sortWord w) v (labs z))
      map_add' := fun v v' => by funext z; simp only [numEl_add, map_add, Pi.add_apply]
      map_smul' := fun c v => by
        funext z; simp only [numEl_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  empty := by
    have hw : sortWord (Fin.elim0 : Fin 0 → σ) = [] := by simp [sortWord]
    refine ⟨⟨legRecast hw.symm (fun _ => (1 : ℂ)), D.recast_mem hw.symm D.empty⟩, fun z => ?_⟩
    show baseReading R W b (numEl R (sortWord Fin.elim0) (legRecast hw.symm (fun _ => (1 : ℂ))) (labs z)) = 1
    rw [numEl_recast]
    show baseReading R W b ((1 : ℂ) • (famAlg R).u) = 1
    rw [one_smul, baseReading_unit]
  product := by
    intro m w d e
    have hc := D.legJuxt (D.legJuxt (D.ones_mem (sortWord w)) d.2) e.2
    have hcast : sortWord w ++ (sortWord w ++ sortWord w) = List.ofFn (Fin.append (w ∘ Fin.rev) (w ∘ Fin.rev)) ++
        List.ofFn (w ∘ Fin.rev) := by
      rw [List.ofFn_fin_append]; simp [sortWord]
    obtain ⟨c', hc', hev⟩ := D.relabel_lists R (m + m) (Fin.append (w ∘ Fin.rev) (w ∘ Fin.rev))
      (w ∘ Fin.rev) (Fin.append id id) (fun q => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) q
        · simp only [Fin.append_left, Function.comp_apply, id]
        · simp only [Fin.append_right, Function.comp_apply, id]) _ (D.recast_mem hcast hc)
    refine ⟨⟨c', hc'⟩, fun z hz => ?_⟩
    show baseReading R W b (numEl R (sortWord w) c' (labs z)) =
      baseReading R W b (numEl R (sortWord w) d.1 (labs z)) * baseReading R W b (numEl R (sortWord w) e.1 (labs z))
    have h := hev (z ∘ Fin.rev)
    rw [numEl_recast] at h
    have l : List.ofFn ((z ∘ Fin.rev) ∘ Fin.append id id) ++ List.ofFn (z ∘ Fin.rev) =
        labs z ++ (labs z ++ labs z) := by
      have : (z ∘ Fin.rev) ∘ (Fin.append id id : Fin (m + m) → Fin m) =
          Fin.append (z ∘ Fin.rev) (z ∘ Fin.rev) := by
        funext q; refine Fin.addCases (fun i => ?_) (fun i => ?_) q
        · simp only [Fin.append_left, Function.comp_apply, id]
        · simp only [Fin.append_right, Function.comp_apply, id]
      rw [this, List.ofFn_fin_append]; simp [labs]
    change numEl R (sortWord w) c' (labs z) = _ at h
    rw [h, l, numEl_juxt R _ _ (sortWord w) e.1 (labs z) (by rw [length_labs, length_sortWord]),
      numEl_juxt R _ _ (sortWord w) d.1 (labs z) (by rw [length_labs, length_sortWord]),
      numEl_ones R full (sortWord w) (labs z) (labs_sorted hz), famAlg_unit_mul,
      baseReading_mul R W b (numEl_central R full D d.2 _ (labs_sorted hz))]
  relabel := by
    intro m m' w w' d index hw
    obtain ⟨c', hc', hev⟩ := relabel_word R full D index hw d.2
    exact ⟨⟨c', hc'⟩, fun z hz => by
      show baseReading R W b (numEl R (sortWord w') c' (labs z)) = baseReading R W b (numEl R (sortWord w) d.1 (labs (z ∘ index)))
      rw [hev z hz]⟩
  close := by
    intro m w d
    have hw := sortWord_snoc w
    refine ⟨⟨legCloseHead (legRecast hw d.1), D.close (D.recast_mem hw d.2)⟩, fun z _ => ?_⟩
    show baseReading R W b (numEl R (sortWord fun t => w t.castSucc) (legCloseHead (legRecast hw d.1)) (labs z)) =
      ∑ j, baseReading R W b (numEl R (sortWord w) d.1 (labs (Fin.snoc z ⟨w (Fin.last m), j⟩)))
    rw [numEl_closeHead R full, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [labs_snoc, numEl_recast]

end Sorted

/-! ### Lemma 13.31 for the family -/

section Lemma

open SymPlGH.Problem.CaiChen SymPlGH.Paper.LabelTables

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (D : FamilyDiagrams F)
  (W : Wedderburn (famAlg R)) (b : W.B)

theorem range_value {m : ℕ} (w : Fin m → σ) :
    Set.range ((sortedLegDiagrams R full D W b).value w) = D.real (sortWord w) :=
  Subtype.range_coe

/-- The scheme of label tables of the sorted diagrams of the family, when the diagrams at every
boundary of label legs lie on finitely many lines. -/
def familyScheme (hfin : ∀ (m : ℕ) (w : Fin m → σ), (projectiveRay ℂ '' D.real (sortWord w)).Finite) :
    LabelTableScheme (Fintype.card (SortedLabels.LabelSet (F.slotCount sort))) :=
  (sortedLegDiagrams R full D W b).scheme fun m w => by
    rw [range_value]; exact hfin m w

/-- **Lemma 13.31 (several sorts of labels)**, for a family of label wires as in Lemma 13.29 and
the disjoint union of the sets of their numbers as label set, the table of a diagram being read at
a base point:
(a) the tables of the sorted diagrams form a closed family on the label set, its members with `m`
positions being the tables of the sorted diagrams with `m` positions;
(b) if the diagrams at each boundary of at most `m` label legs of wires of the family lie on finitely
many lines, the members with `m` positions lie on finitely many lines, and for `m = |L|²` the family
has finite type;
(c) if the diagrams at all these boundaries lie on finitely many lines, the sorted diagrams form a
scheme of label tables whose family is that of (a). -/
theorem sorted_family (P : SymPlGH.Statement.Presentation (Fintype.card (SortedLabels.LabelSet (F.slotCount sort))))
    (κ : P.K →+* ℂ) :
    (∀ (m : ℕ) (f : (Fin m → Fin (Fintype.card (SortedLabels.LabelSet (F.slotCount sort)))) → P.K),
      f ∈ ((sortedLegDiagrams R full D W b).family P κ).functions m ↔
        ∃ d : (sortedLegDiagrams R full D W b).SortedDiagram m, ∀ a, κ (f a) = d.tableFin a) ∧
    (∀ m : ℕ, (∀ m' ≤ m, ∀ w : Fin m' → σ, (projectiveRay ℂ '' D.real (sortWord w)).Finite) →
      (projectiveRay P.K '' ((sortedLegDiagrams R full D W b).family P κ).functions m).Finite) ∧
    ((∀ m' ≤ Fintype.card (SortedLabels.LabelSet (F.slotCount sort)) *
        Fintype.card (SortedLabels.LabelSet (F.slotCount sort)),
        ∀ w : Fin m' → σ, (projectiveRay ℂ '' D.real (sortWord w)).Finite) →
      (projectiveRay P.K '' ((sortedLegDiagrams R full D W b).family P κ).functions
        (Fintype.card (SortedLabels.LabelSet (F.slotCount sort)) *
          Fintype.card (SortedLabels.LabelSet (F.slotCount sort)))).Finite) ∧
    (∀ hfin : ∀ (m : ℕ) (w : Fin m → σ), (projectiveRay ℂ '' D.real (sortWord w)).Finite,
      (familyScheme R full D W b hfin).family P κ = (sortedLegDiagrams R full D W b).family P κ) := by
  refine ⟨fun m f => (sortedLegDiagrams R full D W b).mem_family_iff P κ m f, fun m hfin => ?_,
    fun hfin => ?_, fun hfin => (sortedLegDiagrams R full D W b).scheme_family P κ _⟩
  · exact (sortedLegDiagrams R full D W b).family_rays_finite_of_le P κ m fun m' hm' w => by
      rw [range_value]; exact hfin m' hm' w
  · exact (sortedLegDiagrams R full D W b).family_finiteType P κ fun m' hm' w => by
      rw [range_value]; exact hfin m' hm' w

end Lemma

end SymPlGH.Paper.SortedFamily
