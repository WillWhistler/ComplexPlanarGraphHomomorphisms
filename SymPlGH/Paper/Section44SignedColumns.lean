module

public import SymPlGH.Paper.Section44PairIsometry
public import SymPlGH.Decision.Spaces.Pair.IsoList

/-!
# Central words into words of the exchangeable wire, with at most one odd buffer

The general form of the column of the pair criterion (Lemma 43.6(a); Theorem 44.4, Step 1),
over any index family `Ι` of central letters (for the print: the wires `Z_P` and their duals, an
index family kept apart from the generating wires).

Data (`SignedAlphabet`): central letters `z i`, each split by isometries into an even part
`pos i` and an odd part `neg i` (`split`); a wire `D` with an isometric inclusion of every even
part and orthonormal inclusions of every product `neg i ⊗ neg j`; the odd buffer `L`, the
orthogonal sum of the odd parts; and a unitary passage of `L` through every object.

Reading a central word from the left: an even part goes into a new letter `D` in front; an odd
part with no pending buffer goes into `L` and is moved to the end; an odd part with a pending
buffer goes into `L` and the two buffers are mapped into `D` in front by the one isometry
`J : L ⊗ L ⟶ D` (`pairIsometry`). Every step is one map, so a word of `m` central letters has a
column of exactly `2^m` isometric terms (`centralColumnS_length`, `isoColumn_centralColumnS`),
each into `D^a ⊗ L^δ` with `a + δ ≤ m` (`centralColumnS_count`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **A signed alphabet**: central letters split into even and odd parts, a wire `D` containing
the even parts and the products of two odd parts, and the odd buffer `L` with its passage. -/
structure SignedAlphabet (Ι : Type) where
  z : Ι → C
  pos : Ι → C
  neg : Ι → C
  posInc : ∀ i, pos i ⟶ z i
  negInc : ∀ i, neg i ⟶ z i
  split : ∀ i, d.adjoint (posInc i) ≫ posInc i + d.adjoint (negInc i) ≫ negInc i = 𝟙 (z i)
  D : C
  posD : ∀ i, pos i ⟶ D
  posD_iso : ∀ i, posD i ≫ d.adjoint (posD i) = 𝟙 _
  /-- The number of odd summands of `L`. -/
  nL : ℕ
  /-- The odd parts, enumerated. -/
  oddEnum : Ι ≃ Fin nL
  L : C
  Ldecomp : OrthDecomp d L nL fun k => neg (oddEnum.symm k)
  nnD : ∀ i j, neg i ⊗ neg j ⟶ D
  nnD_iso : ∀ i j, nnD i j ≫ d.adjoint (nnD i j) = 𝟙 _
  nnD_orth : ∀ i j i' j', (i, j) ≠ (i', j') → nnD i j ≫ d.adjoint (nnD i' j') = 0
  pass : ∀ X : C, L ⊗ X ⟶ X ⊗ L
  pass_iso : ∀ X, pass X ≫ d.adjoint (pass X) = 𝟙 _
  pass_iso' : ∀ X, d.adjoint (pass X) ≫ pass X = 𝟙 _

namespace SignedAlphabet

variable {d} {Ι : Type} (S : SignedAlphabet d Ι)

/-- The parts of a central letter: even (`true`) and odd (`false`). -/
def signPart (i : Ι) : Bool → C
  | true => S.pos i
  | false => S.neg i

theorem adjoint_eqToHom_sa {A B : C} (h : A = B) : d.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h
  simp [d.adjoint_id]

/-- The inclusion of an odd part into `L`. -/
def negι (i : Ι) : S.neg i ⟶ S.L :=
  eqToHom (by rw [Equiv.symm_apply_apply]) ≫ S.Ldecomp.ι (S.oddEnum i)

theorem negι_iso (i : Ι) : S.negι i ≫ d.adjoint (S.negι i) = 𝟙 _ := by
  simp only [negι, d.adjoint_comp, adjoint_eqToHom_sa, Category.assoc]
  rw [← Category.assoc (S.Ldecomp.ι _), S.Ldecomp.iso, Category.id_comp, eqToHom_trans,
    eqToHom_refl]

theorem adjoint_pass_isIsometry (X : C) : IsIsometry d (d.adjoint (S.pass X)) := by
  unfold IsIsometry
  rw [d.adjoint_adjoint]
  exact S.pass_iso' X

/-- **The map `J : L ⊗ L ⟶ D`.** -/
def pairJS : S.L ⊗ S.L ⟶ S.D :=
  pairIsometry S.Ldecomp fun k k' => S.nnD (S.oddEnum.symm k) (S.oddEnum.symm k')

theorem pairJS_isIsometry : IsIsometry d S.pairJS :=
  pairIsometry_isIsometry S.Ldecomp _ (fun k k' => S.nnD_iso _ _) fun k k' j j' h =>
    S.nnD_orth _ _ _ _ (by
      intro e
      simp only [Prod.mk.injEq] at e
      exact h (Prod.ext (S.oddEnum.symm.injective e.1) (S.oddEnum.symm.injective e.2)))

/-- `D^a`, nested to the right. -/
def Dpow (a : ℕ) : C := listObj (fun _ : Unit => S.D) (List.replicate a ())

/-- `L^δ`. -/
def bufPow : Bool → C
  | false => 𝟙_ C
  | true => S.L

/-- The column of a central letter: its even and odd parts. -/
def letterColumn (i : Ι) : List (Σ b : Bool, S.z i ⟶ S.signPart i b) :=
  [⟨true, d.adjoint (S.posInc i)⟩, ⟨false, d.adjoint (S.negInc i)⟩]

theorem isoColumn_letterColumn (i : Ι) : IsoColumn d (S.letterColumn i) := by
  unfold IsoColumn letterColumn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  erw [d.adjoint_adjoint, d.adjoint_adjoint]
  exact S.split i

/-- **One step**: a part of a central letter in front of `D^a ⊗ L^δ`; one map in every case. -/
def stepMap (i : Ι) : (p : Bool × (ℕ × Bool)) →
    Σ t : ℕ × Bool, S.signPart i p.1 ⊗ (S.Dpow p.2.1 ⊗ S.bufPow p.2.2) ⟶ S.Dpow t.1 ⊗ S.bufPow t.2
  | (true, (a, δ)) => ⟨(a + 1, δ), S.posD i ▷ _ ≫ (α_ _ _ _).inv⟩
  | (false, (a, false)) => ⟨(a, true),
      _ ◁ (ρ_ _).hom ≫ S.negι i ▷ _ ≫ S.pass (S.Dpow a)⟩
  | (false, (a, true)) => ⟨(a + 1, false),
      S.negι i ▷ _ ≫ S.L ◁ d.adjoint (S.pass (S.Dpow a)) ≫ (α_ _ _ _).inv ≫ S.pairJS ▷ _ ≫ (ρ_ _).inv⟩

theorem stepMap_isIsometry (i : Ι) (p : Bool × (ℕ × Bool)) : IsIsometry d (S.stepMap i p).2 := by
  match p with
  | (true, (a, δ)) =>
    exact IsIsometry.comp (IsIsometry.whiskerRight (S.posD_iso i) _)
      (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
  | (false, (a, false)) =>
    exact IsIsometry.comp
      (IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_hom _)))
      (IsIsometry.comp (IsIsometry.whiskerRight (S.negι_iso i) _) (S.pass_iso _))
  | (false, (a, true)) =>
    exact IsIsometry.comp (IsIsometry.whiskerRight (S.negι_iso i) _)
      (IsIsometry.comp (IsIsometry.whiskerLeft _ (S.adjoint_pass_isIsometry _))
        (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
          (IsIsometry.comp (IsIsometry.whiskerRight S.pairJS_isIsometry _)
            (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))))

/-- **The column of a central word** into the objects `D^a ⊗ L^δ`. -/
def centralColumnS : (zs : List Ι) →
    List (Σ t : ℕ × Bool, listObj S.z zs ⟶ S.Dpow t.1 ⊗ S.bufPow t.2)
  | [] => [⟨(0, false), (λ_ _).inv⟩]
  | i :: zs => bindColumn (tensorColumn (S.letterColumn i) (centralColumnS zs))
      fun p => [S.stepMap i p]

theorem isoColumn_centralColumnS : ∀ zs : List Ι, IsoColumn d (S.centralColumnS zs)
  | [] => IsoColumn.single _ _ (IsIsometry.of_unitary (LetterPassages.isUnitary_leftUnitor_inv _))
  | i :: zs => IsoColumn.bind (IsoColumn.tensor (S.isoColumn_letterColumn i)
      (isoColumn_centralColumnS zs)) fun p => IsoColumn.single _ _ (S.stepMap_isIsometry i p)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A central word of `m` letters has a column of exactly `2^m` terms.** -/
theorem centralColumnS_length : ∀ zs : List Ι, (S.centralColumnS zs).length = 2 ^ zs.length
  | [] => rfl
  | i :: zs => by
    have h := centralColumnS_length zs
    simp only [centralColumnS, bindColumn, tensorColumn, letterColumn, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_flatMap, List.length_map, List.length_cons,
      List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_append, h]
    rw [pow_succ]
    ring

theorem stepMap_count (i : Ι) (b : Bool) (a : ℕ) (δ : Bool) (m : ℕ)
    (h : a + (if δ then 1 else 0) ≤ m) :
    (S.stepMap i (b, (a, δ))).1.1 + (if (S.stepMap i (b, (a, δ))).1.2 then 1 else 0) ≤ m + 1 := by
  cases b <;> cases δ <;> simp only [stepMap, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;> omega

/-- **Each term of the column of a word of `m` central letters goes into `D^a ⊗ L^δ` with
`a + δ ≤ m`**: at most `m` letters of `D` and the buffer together. -/
theorem centralColumnS_count : ∀ (zs : List Ι), ∀ x ∈ S.centralColumnS zs,
    x.1.1 + (if x.1.2 then 1 else 0) ≤ zs.length
  | [], x, hx => by
    simp only [centralColumnS, List.mem_singleton] at hx
    subst hx
    simp
  | i :: zs, x, hx => by
    simp only [centralColumnS, bindColumn, tensorColumn, List.mem_flatMap, List.mem_map,
      List.mem_singleton] at hx
    obtain ⟨p, ⟨y, -, ⟨q, hq, rfl⟩⟩, hx⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hx
    subst ht
    simp only [List.length_cons]
    exact S.stepMap_count i y.1 q.1.1 q.1.2 zs.length (centralColumnS_count zs q hq)

end SignedAlphabet

end SymPlGH.Tensor.Symmetry
