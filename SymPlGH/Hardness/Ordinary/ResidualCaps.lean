module

public import SymPlGH.FiniteType.Pump

@[expose] public section

attribute [local simp] Function.swap

/-!
# Finite type of a plane calculus from the two tests of Lemma 26.4

Lemma 26.4 (in a plane
palette with COPY and conjugate reflections all the tests are legal),
as used for Theorem 36.5 for the residual
calculus on `F`-code words.

A `PlaneCalculus C` is a family of tensors on words over the colours `C`
(lists of a given length) closed under the plane operations of Section 7:
disjoint products on consecutive arcs, adjacent caps, rotation and
conjugate reflection, and containing the three-slot equality (`COPY`).
Assume its values lie in a number field and that

* no real binary of the calculus is a pump (two distinct positive
  eigenvalues of a nonnegative positive semidefinite matrix), and
* every unary of the calculus has torsion ratios.

Then the calculus has finitely many rays at every word
(`finiteRays_of_planeCalculus`). The proof shows that the four-slot
tensor `R` of Lemma 7.9 at every cap of every comparison is a member,
hence so are the two readings `B`, `D`, the pump candidates `B Bᵗ` and
`D ∘ D̄` and the unary tests at the cap; `finite_rays_or_pump`
then concludes.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Residual

open SymPlGH.FiniteType SymPlGH
open scoped ComplexConjugate BigOperators Classical Matrix

variable {C : Type} [Fintype C]

/-- The three-slot equality. -/
def eqThree : List C → ℂ
  | [a, b, c] => if a = b ∧ b = c then 1 else 0
  | _ => 0

/-- **A plane calculus** on words over `C` (Section 7): tensors on words
of each length, closed under disjoint products on consecutive arcs,
adjacent caps, rotation and conjugate reflection, with the three-slot
equality. -/
structure PlaneCalculus (C : Type) [Fintype C] where
  mem : ℕ → Set (List C → ℂ)
  congr : ∀ {n : ℕ} {f g : List C → ℂ}, f ∈ mem n →
    (∀ l : List C, l.length = n → f l = g l) → g ∈ mem n
  juxt : ∀ {m n : ℕ} {f g : List C → ℂ}, f ∈ mem m → g ∈ mem n →
    (fun l => f (l.take m) * g (l.drop m)) ∈ mem (m + n)
  contract : ∀ {m k : ℕ} {f : List C → ℂ}, f ∈ mem (m + 2 + k) →
    (fun l => ∑ z : C, f (l.take m ++ z :: z :: l.drop m)) ∈ mem (m + k)
  rotate : ∀ {n : ℕ} {f : List C → ℂ}, f ∈ mem n → (fun l => f (l.rotate 1)) ∈ mem n
  mirror : ∀ {n : ℕ} {f : List C → ℂ}, f ∈ mem n → (fun l => conj (f l.reverse)) ∈ mem n
  equality : eqThree ∈ mem 3

namespace PlaneCalculus

variable (P : PlaneCalculus C)

/-- A member of arity `n` is a member of any equal arity. -/
theorem mem_cast {n n' : ℕ} {f : List C → ℂ} (h : f ∈ P.mem n) (e : n = n') : f ∈ P.mem n' :=
  e ▸ h

/-- Every rotation of a member of the calculus is a member. -/
theorem rotateN {n : ℕ} {f : List C → ℂ} (h : f ∈ P.mem n) :
    ∀ j : ℕ, (fun l => f (l.rotate j)) ∈ P.mem n
  | 0 => P.congr h fun l _ => by simp
  | j + 1 => by
    have := P.rotate (rotateN h j)
    refine P.congr this fun l _ => ?_
    simp only [List.rotate_rotate]
    rw [Nat.add_comm]

/-- A binary of the calculus, read as a matrix. -/
def IsBin (A : Matrix C C ℂ) : Prop := ∃ f ∈ P.mem 2, ∀ x y, f [x, y] = A x y

/-- A unary of the calculus. -/
def IsUn (u : C → ℂ) : Prop := ∃ f ∈ P.mem 1, ∀ x, f [x] = u x

/-- A ternary of the calculus. -/
def IsTri (T : C → C → C → ℂ) : Prop := ∃ f ∈ P.mem 3, ∀ x y z, f [x, y, z] = T x y z

/-- A four-slot tensor of the calculus. -/
def IsQuad (R : C → C → C → C → ℂ) : Prop :=
  ∃ f ∈ P.mem 4, ∀ x y z w, f [x, y, z, w] = R x y z w

/-- A double sum restricted to the diagonal point `v` is the value at `(v, v)`. -/
theorem sum_sum_diag (g : C → C → ℂ) (v : C) :
    (∑ x, ∑ y, if y = x ∧ x = v then g x y else 0) = g v v := by
  simp only [ite_and]
  simp

/-- The transpose of a binary of the calculus is a binary of the calculus. -/
theorem isBin_swap {A : Matrix C C ℂ} (h : P.IsBin A) : P.IsBin (fun x y => A y x) := by
  obtain ⟨f, hf, read⟩ := h
  exact ⟨_, P.rotate hf, fun x y => by simp [read]⟩

/-- The all-ones unary (the one-slot equality). -/
theorem isUn_one : P.IsUn (fun _ => 1) := by
  refine ⟨_, P.mem_cast (P.contract (m := 1) (k := 0) (P.mem_cast P.equality rfl)) rfl, ?_⟩
  intro x
  simp [eqThree]

/-- The transpose of a binary of the calculus is a binary of the calculus. -/
theorem isBin_transpose {A : Matrix C C ℂ} (h : P.IsBin A) : P.IsBin Aᵀ := by
  obtain ⟨f, hf, read⟩ := h
  exact ⟨_, P.rotate hf, fun x y => by simp [read]⟩

/-- The conjugate of a binary of the calculus is a binary of the calculus. -/
theorem isBin_conj {A : Matrix C C ℂ} (h : P.IsBin A) : P.IsBin (A.map conj) := by
  obtain ⟨f, hf, read⟩ := P.isBin_transpose h
  exact ⟨_, P.mirror hf, fun x y => by simp [read]⟩

/-- The product of two binaries of the calculus is a binary of the calculus. -/
theorem isBin_mul {A B : Matrix C C ℂ} (hA : P.IsBin A) (hB : P.IsBin B) : P.IsBin (A * B) := by
  obtain ⟨f, hf, rf⟩ := hA
  obtain ⟨g, hg, rg⟩ := hB
  have j := P.juxt hf hg
  have c := P.contract (m := 1) (k := 1) (P.mem_cast j rfl)
  refine ⟨_, c, fun x y => ?_⟩
  simp [rf, rg, Matrix.mul_apply]

/-- The row sums of a binary of the calculus form a unary of the calculus. -/
theorem isUn_rowSum {A : Matrix C C ℂ} (hA : P.IsBin A) : P.IsUn (fun x => ∑ y, A x y) := by
  obtain ⟨f, hf, rf⟩ := hA
  obtain ⟨o, ho, ro⟩ := P.isUn_one
  have j := P.juxt hf ho
  have c := P.contract (m := 1) (k := 0) (P.mem_cast j rfl)
  refine ⟨_, c, fun x => ?_⟩
  simp [rf, ro]

/-- The product of two binaries on the outer and inner pairs is a quaternary of the calculus. -/
theorem isQuad_pair {A B : Matrix C C ℂ} (hA : P.IsBin A) (hB : P.IsBin B) :
    P.IsQuad (fun x y z w => A x y * B w z) := by
  obtain ⟨f, hf, rf⟩ := hA
  obtain ⟨g, hg, rg⟩ := P.isBin_transpose hB
  exact ⟨_, P.juxt hf hg, fun x y z w => by simp [rf, rg]⟩

/-- Rotating a quaternary of the calculus gives a quaternary of the calculus. -/
theorem isQuad_rotate {R : C → C → C → C → ℂ} (h : P.IsQuad R) :
    P.IsQuad (fun x y z w => R y z w x) := by
  obtain ⟨f, hf, rf⟩ := h
  exact ⟨_, P.rotate hf, fun x y z w => by simp [rf]⟩

/-- Identify the last two slots of a four-slot tensor. -/
theorem isTri_merge {R : C → C → C → C → ℂ} (h : P.IsQuad R) :
    P.IsTri (fun a b v => R a b v v) := by
  obtain ⟨f, hf, rf⟩ := h
  have j := P.juxt hf P.equality
  have c1 := P.contract (m := 3) (k := 2) (P.mem_cast j rfl)
  have c2 := P.contract (m := 2) (k := 1) (P.mem_cast c1 rfl)
  refine ⟨_, c2, fun a b v => ?_⟩
  simp [rf, eqThree]
  exact sum_sum_diag (fun x y => R a b x y) v

/-- Identify the last two slots of a three-slot tensor. -/
theorem isBin_merge {T : C → C → C → ℂ} (h : P.IsTri T) : P.IsBin (fun v w => T v w w) := by
  obtain ⟨f, hf, rf⟩ := h
  have j := P.juxt hf P.equality
  have c1 := P.contract (m := 2) (k := 2) (P.mem_cast j rfl)
  have c2 := P.contract (m := 1) (k := 1) (P.mem_cast c1 rfl)
  refine ⟨_, c2, fun v w => ?_⟩
  simp [rf, eqThree]
  exact sum_sum_diag (fun x y => T v x y) w

/-- The second reading pattern `R(x, x, x', x')`. -/
theorem isBin_readPairs {R : C → C → C → C → ℂ} (h : P.IsQuad R) :
    P.IsBin (fun x x' => R x x x' x') := by
  obtain ⟨f, hf, rf⟩ := P.isTri_merge h
  have r : P.IsTri (fun v a b => R a b v v) := ⟨_, P.rotate hf, fun v a b => by simp [rf]⟩
  have m := P.isBin_merge r
  exact P.isBin_swap m

/-- The first reading pattern `R(x, y, y, x)`. -/
theorem isBin_readCross {R : C → C → C → C → ℂ} (h : P.IsQuad R) :
    P.IsBin (fun x y => R x y y x) := by
  have r := P.isQuad_rotate (P.isQuad_rotate (P.isQuad_rotate h))
  have p := P.isBin_readPairs r
  exact P.isBin_swap p

/-- The entrywise product of two binaries of the calculus is a binary of the calculus. -/
theorem isBin_hadamard {A B : Matrix C C ℂ} (hA : P.IsBin A) (hB : P.IsBin B) :
    P.IsBin (fun x y => A x y * B x y) := by
  have q := P.isQuad_pair hA hB
  simpa using P.isBin_readCross q

/-- Every positive entrywise power of a binary of the calculus is a binary of the calculus. -/
theorem isBin_pow {A : Matrix C C ℂ} (hA : P.IsBin A) :
    ∀ k : ℕ, 0 < k → P.IsBin (fun x y => A x y ^ k)
  | 1, _ => by simpa using hA
  | k + 2, _ => by
    have h := P.isBin_hadamard (isBin_pow hA (k + 1) (Nat.succ_pos k)) hA
    simpa [pow_succ] using h

/-- Sums over the caps of `j` nested pairs of slots in the middle of a
word. -/
theorem capsMiddle {p k : ℕ} :
    ∀ (j : ℕ) {f : List C → ℂ}, f ∈ P.mem (p + j + j + k) →
      (fun l => ∑ s : Fin j → C, f (l.take p ++ List.ofFn s ++ (List.ofFn s).reverse ++ l.drop p))
        ∈ P.mem (p + k)
  | 0, f, hf => P.congr (P.mem_cast hf (show p + 0 + 0 + k = p + k by omega)) fun l _ => by simp
  | j + 1, f, hf => by
    have g := P.contract (m := p + j) (k := j + k) (P.mem_cast hf (show p + (j + 1) + (j + 1) + k = p + j + 2 + (j + k) by omega))
    have ih := capsMiddle j (P.mem_cast g (show p + j + (j + k) = p + j + j + k by omega))
    refine P.congr ih fun l hl => ?_
    rw [sum_snoc]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro z _
    have take : (List.take p l ++ List.ofFn s ++ (List.ofFn s).reverse ++ List.drop p l).take (p + j) =
        List.take p l ++ List.ofFn s := by
      have hp : (List.take p l).length = p := by simp; omega
      rw [List.append_assoc, List.append_assoc, List.take_append, hp]
      simp
    have drop : (List.take p l ++ List.ofFn s ++ (List.ofFn s).reverse ++ List.drop p l).drop (p + j) =
        (List.ofFn s).reverse ++ List.drop p l := by
      have hp : (List.take p l).length = p := by simp; omega
      rw [List.append_assoc, List.append_assoc, List.drop_append, hp]
      simp
    rw [take, drop]
    congr 1
    rw [List.ofFn_succ']
    simp [Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype C] in
/-- The list of a tuple with an entry appended is the list of the tuple followed by that entry. -/
theorem ofFn_snoc {m : ℕ} (a : Fin m → C) (c : C) :
    List.ofFn (Fin.snoc a c : Fin (m + 1) → C) = List.ofFn a ++ [c] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype C] in
/-- The list of a reversed tuple is the reversed list. -/
theorem ofFn_rev {m : ℕ} (b : Fin m → C) :
    List.ofFn (fun i => b (Fin.rev i)) = (List.ofFn b).reverse := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  congr 1
  ext
  simp [Fin.rev]
  simp at h1
  omega

/-- A disk is **represented** in the calculus by a member on the word
formed by its forward word followed by its reflected word. -/
def Represents {m : ℕ} (X : Disk C m) : Prop :=
  ∃ f ∈ P.mem (m + m), ∀ a b, X a b = f (List.ofFn a ++ (List.ofFn b).reverse)

/-- Two members of the same arity represent their paired disk. -/
theorem represents_pairDisk {w : ℕ} {F G : (Fin w → C) → ℂ} {f g : List C → ℂ}
    (hf : f ∈ P.mem w) (hg : g ∈ P.mem w) (rf : ∀ a, F a = f (List.ofFn a))
    (rg : ∀ a, G a = g (List.ofFn a)) : P.Represents (pairDisk F G) := by
  refine ⟨_, P.juxt hf (P.mirror hg), fun a b => ?_⟩
  simp [pairDisk, rf, rg]

/-- Capping the last pair of a represented disk gives a represented disk. -/
theorem represents_capLast {m : ℕ} {X : Disk C (m + 1)} (h : P.Represents X) :
    P.Represents (capLast X) := by
  obtain ⟨f, hf, rf⟩ := h
  have c := P.contract (m := m) (k := m) (P.mem_cast hf (show m + 1 + (m + 1) = m + 2 + m by omega))
  refine ⟨_, c, fun a b => ?_⟩
  simp only [capLast, rf, ofFn_snoc]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  simp

/-- The four-slot tensor `R(x, y, y', x')` of Lemma 7.9 at the last cap
of a represented disk is a member. -/
theorem isQuad_of_represents {m : ℕ} {X : Disk C (m + 1)} (h : P.Represents X) :
    P.IsQuad (fun x y y' x' => ∑ a : Fin m → C, ∑ b : Fin m → C,
      X (Fin.snoc a x) (Fin.snoc b y) * conj (X (Fin.snoc a x') (Fin.snoc b y'))) := by
  obtain ⟨f, hf, rf⟩ := h
  have hr := P.rotateN hf (m + 2)
  have j := P.juxt hr (P.mirror hr)
  have caps := P.capsMiddle (p := 2) (k := 2) (m + m)
    (P.mem_cast j (show m + 1 + (m + 1) + (m + 1 + (m + 1)) = 2 + (m + m) + (m + m) + 2 by omega))
  refine ⟨_, caps, fun x y y' x' => ?_⟩
  have term : ∀ (u v : Fin m → C),
      f ((List.take (m + 1 + (m + 1)) (List.take 2 [x, y, y', x'] ++ List.ofFn (Fin.append u v) ++
          (List.ofFn (Fin.append u v)).reverse ++ List.drop 2 [x, y, y', x'])).rotate (m + 2)) *
        conj (f ((List.drop (m + 1 + (m + 1)) (List.take 2 [x, y, y', x'] ++ List.ofFn (Fin.append u v) ++
          (List.ofFn (Fin.append u v)).reverse ++ List.drop 2 [x, y, y', x'])).reverse.rotate (m + 2))) =
      f (List.ofFn v ++ [x, y] ++ List.ofFn u) * conj (f (List.ofFn v ++ [x', y'] ++ List.ofFn u)) := by
    intro u v
    rw [List.ofFn_fin_append]
    have hu : (List.ofFn u).length = m := List.length_ofFn
    have hv : (List.ofFn v).length = m := List.length_ofFn
    have rot : ∀ p q : C, ([p, q] ++ (List.ofFn u ++ List.ofFn v)).rotate (m + 2) =
        List.ofFn v ++ [p, q] ++ List.ofFn u := fun p q => by
      have hl : ([p, q] ++ List.ofFn u).length = m + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil, hu]; omega
      rw [← List.append_assoc, ← hl, List.rotate_append_length_eq, List.append_assoc]
    have tk : List.take (m + 1 + (m + 1)) ([x, y] ++ (List.ofFn u ++ List.ofFn v) ++
        (List.ofFn u ++ List.ofFn v).reverse ++ [y', x']) = [x, y] ++ (List.ofFn u ++ List.ofFn v) := by
      rw [List.append_assoc, List.take_left' (by simp [hu, hv]; omega)]
    have dr : List.drop (m + 1 + (m + 1)) ([x, y] ++ (List.ofFn u ++ List.ofFn v) ++
        (List.ofFn u ++ List.ofFn v).reverse ++ [y', x']) = (List.ofFn u ++ List.ofFn v).reverse ++ [y', x'] := by
      rw [List.append_assoc, List.drop_left' (by simp [hu, hv]; omega)]
    have rv : ((List.ofFn u ++ List.ofFn v).reverse ++ [y', x']).reverse = [x', y'] ++ (List.ofFn u ++ List.ofFn v) := by
      simp
    simp only [List.take, List.drop] at *
    rw [tk, dr, rv, rot, rot]
  rw [← Fintype.sum_equiv (Fin.appendEquiv m m) _ _ (fun _ => rfl), Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let e : (Fin m → C) ≃ (Fin m → C) :=
    { toFun := fun b i => b (Fin.rev i), invFun := fun b i => b (Fin.rev i),
      left_inv := fun b => by funext i; simp, right_inv := fun b => by funext i; simp }
  refine Fintype.sum_equiv e.symm _ _ (fun u => ?_)
  have ae : (Fin.appendEquiv m m) (u, a) = Fin.append u a :=
    funext fun i => Fin.appendEquiv_apply m m (u, a) i
  rw [ae, term]
  have hrev : List.ofFn u = (List.ofFn (e.symm u)).reverse := by
    rw [← ofFn_rev]
    congr 1
    funext i
    simp [e]
  simp only [rf, ofFn_snoc, List.reverse_append, List.reverse_singleton, hrev]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end PlaneCalculus

section Finite

variable (P : PlaneCalculus C) {K : Type} [Field K] (ι : K →+* ℂ)

/-- If all binary values lie in the range of `ι`, every binary of the calculus is realized by `ι`. -/
theorem realizedBy_of_isBin (vals : ∀ f ∈ P.mem 2, ∀ x y, f [x, y] ∈ Set.range ι)
    {A : Matrix C C ℂ} (h : P.IsBin A) : RealizedBy ι Set.univ A := by
  obtain ⟨f, hf, rf⟩ := h
  refine ⟨Matrix.of fun x y => Classical.choose (vals f hf x y), Set.mem_univ _, 1, ?_⟩
  ext x y
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, one_smul]
  rw [Classical.choose_spec (vals f hf x y), rf]

/-- If all unary members have torsion ratios, so does every unary of the calculus. -/
theorem torsion_of_isUn (torsion : ∀ u ∈ P.mem 1, HasTorsionRatios (fun x => u [x]))
    {v : C → ℂ} (h : P.IsUn v) : HasTorsionRatios v := by
  obtain ⟨u, hu, ru⟩ := h
  have := torsion u hu
  simpa [ru] using this

/-- **The chain of caps of a represented disk**: at every cap the two
readings are members over the field, the unary tests pass,
and no cap has a pump. -/
theorem capChain (vals : ∀ f ∈ P.mem 2, ∀ x y, f [x, y] ∈ Set.range ι)
    (noPump : ∀ f ∈ P.mem 2, ∀ Q : Matrix C C ℝ, (∀ x y, f [x, y] = (Q x y : ℂ)) → ¬ IsPump Q)
    (torsion : ∀ u ∈ P.mem 1, HasTorsionRatios (fun x => u [x])) :
    ∀ (m : ℕ) (X : Disk C m), P.Represents X →
      ReadingsIn (RealizedBy ι Set.univ) m X ∧ AtCaps (fun _ Z => S46Unaries Z) m X ∧
        ¬ SomeCap PumpAt m X
  | 0, _, _ => ⟨trivial, trivial, id⟩
  | m + 1, X, h => by
    have q := P.isQuad_of_represents h
    have hB : P.IsBin (readB X) := by
      obtain ⟨f, hf, r⟩ := P.isBin_readCross q
      exact ⟨f, hf, fun x y => by rw [r]; rfl⟩
    have hD : P.IsBin (readD X) := by
      obtain ⟨f, hf, r⟩ := P.isBin_readPairs q
      exact ⟨f, hf, fun x y => by rw [r]; rfl⟩
    obtain ⟨ihR, ihU, ihP⟩ := capChain vals noPump torsion m (capLast X) (P.represents_capLast h)
    refine ⟨⟨fun _ => ⟨realizedBy_of_isBin P ι vals hB, realizedBy_of_isBin P ι vals hD⟩, ihR⟩,
      ⟨fun _ => ?_, ihU⟩, ?_⟩
    · refine ⟨torsion_of_isUn P torsion (P.isUn_rowSum hB), ?_, ?_, fun k hk _ => ?_⟩
      · exact torsion_of_isUn P torsion (P.isUn_rowSum (P.isBin_transpose hB))
      · exact torsion_of_isUn P torsion (P.isUn_rowSum (P.isBin_pow hB 2 two_pos))
      · exact torsion_of_isUn P torsion (P.isUn_rowSum (P.isBin_pow hD k hk))
    · rintro (⟨_, pump⟩ | rest)
      · rcases pump with pump | pump
        · obtain ⟨f, hf, r⟩ := P.isBin_mul hB (P.isBin_transpose hB)
          refine noPump f hf (gramB X) (fun x y => ?_) pump
          rw [r]
          simp [gramB, Matrix.mul_apply, readB_eq_readBre]
        · obtain ⟨f, hf, r⟩ := P.isBin_hadamard hD (P.isBin_conj hD)
          refine noPump f hf (schurD X) (fun x y => ?_) pump
          rw [r]
          simp [schurD, Complex.mul_conj]
      · exact ihP rest

/-- **(Theorem 36.5 and Lemma 26.6) on a plane calculus** (Theorem 36.5 and Lemma 26.6):
if the binaries of a plane calculus have values in a number field, no
real binary of it is a pump and every unary has torsion ratios, then
at every word the members have finitely many rays. -/
theorem finiteRays_of_planeCalculus [NumberField K]
    (vals : ∀ f ∈ P.mem 2, ∀ x y, f [x, y] ∈ Set.range ι)
    (noPump : ∀ f ∈ P.mem 2, ∀ Q : Matrix C C ℝ, (∀ x y, f [x, y] = (Q x y : ℂ)) → ¬ IsPump Q)
    (torsion : ∀ u ∈ P.mem 1, HasTorsionRatios (fun x => u [x])) (w : ℕ) :
    (projectiveRay ℂ '' {F : (Fin w → C) → ℂ | ∃ f ∈ P.mem w, ∀ a, F a = f (List.ofFn a)}).Finite := by
  let S := {F : (Fin w → C) → ℂ | ∃ f ∈ P.mem w, ∀ a, F a = f (List.ofFn a)}
  have rep : ∀ F ∈ S, ∀ G ∈ S, P.Represents (pairDisk F G) := by
    rintro F ⟨f, hf, rf⟩ G ⟨g, hg, rg⟩
    exact P.represents_pairDisk hf hg rf rg
  rcases finite_rays_or_pump ι Set.univ S
      (fun F hF G hG => (capChain P ι vals noPump torsion w _ (rep F hF G hG)).1)
      (fun F hF G hG => (capChain P ι vals noPump torsion w _ (rep F hF G hG)).2.1) with h | h
  · exact h.1
  · obtain ⟨F, hF, G, hG, pump⟩ := h
    exact absurd pump (capChain P ι vals noPump torsion w _ (rep F hF G hG)).2.2

end Finite

/-- **Finite rays through an injection** (Theorem 36.5 and Lemma 26.6, mixed `F/O`
words through `L = J_F^* J_O`): an injective linear map carrying a set
of tensors into a set with finitely many rays carries finitely many
rays. -/
theorem finite_rays_of_injective {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (φ : V →ₗ[ℂ] W) (inj : Function.Injective φ) (S : Set V) (T : Set W)
    (into : ∀ v ∈ S, φ v ∈ T) (fin : (projectiveRay ℂ '' T).Finite) :
    (projectiveRay ℂ '' S).Finite := by
  have mapRay : ∀ v : V, (projectiveRay ℂ v).map φ = projectiveRay ℂ (φ v) := fun v => by
    simp [projectiveRay, Submodule.map_span, Set.image_singleton]
  refine Set.Finite.of_finite_image (f := fun U => U.map φ) ?_ ?_
  · refine fin.subset ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨φ v, into v hv, (mapRay v).symm⟩
  · intro U _ U' _ e
    exact Submodule.map_injective_of_injective inj e

end SymPlGH.Hardness.Ordinary.Residual
