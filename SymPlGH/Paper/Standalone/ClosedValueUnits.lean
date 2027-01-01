module

public import SymPlGH.Hardness.Ordinary.ClosedUnits

/-!
# Closed values of a signature set of finite type are units

Theorem 30.3. Let `B` be a finite set
of signatures on a finite alphabet, closed under conjugate reflection, and suppose that the
gadgets of `B` (plane networks: disjoint unions on consecutive arcs, contraction of two adjacent
legs, rotation of the legs, the three-leg equality) have finite type: at every arity their
values fall into finitely many projective rays. Then there is a ring `R ⊆ ℂ`, finitely generated
over `ℤ` and closed under complex conjugation, that contains every entry of every gadget and in
which every nonzero closed value (gadget of arity zero) is a unit
(`exists_subring_isUnit_closedValue`).

A closed plane network is contracted by juxtaposition and adjacent caps alone, and each cap
multiplies the squared norm by one of finitely many ratios read from the four-leg gadgets; the
squared norm `z · conj z` of a nonzero closed value `z` is therefore inverted in a fixed
finitely generated ring, and `z⁻¹ = conj z · (z · conj z)⁻¹`. The gadgets here are formed
without the conjugate mirror; for a set closed under conjugate reflection the conjugate mirror
of a gadget is again a gadget (`Gadget.mirror`), so they coincide with the plane closure of
`SymPlGH.Hardness.Ordinary.Residual.planeClosure`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone

open SymPlGH.Hardness.Ordinary.Residual SymPlGH.FiniteType
open scoped ComplexConjugate

variable {A : Type} [Fintype A]

/-- **Gadgets** of a family of signatures `Gen` on words over `A` (`Gen n` holds the
signatures of arity `n`, read on words of length `n` in the cyclic order of the legs): the
plane networks built from the signatures and the three-leg equality by placing two networks
side by side on consecutive arcs, contracting two cyclically adjacent legs, and rotating the
legs. -/
inductive Gadget (Gen : ℕ → Set (List A → ℂ)) : ℕ → (List A → ℂ) → Prop
  | gen {n : ℕ} {f : List A → ℂ} : f ∈ Gen n → Gadget Gen n f
  | congr {n : ℕ} {f g : List A → ℂ} : Gadget Gen n f →
      (∀ l : List A, l.length = n → f l = g l) → Gadget Gen n g
  | juxt {m n : ℕ} {f g : List A → ℂ} : Gadget Gen m f → Gadget Gen n g →
      Gadget Gen (m + n) (fun l => f (l.take m) * g (l.drop m))
  | contract {m k : ℕ} {f : List A → ℂ} : Gadget Gen (m + 2 + k) f →
      Gadget Gen (m + k) (fun l => ∑ z : A, f (l.take m ++ z :: z :: l.drop m))
  | rotate {n : ℕ} {f : List A → ℂ} : Gadget Gen n f → Gadget Gen n (fun l => f (l.rotate 1))
  | equality : Gadget Gen 3 eqThree

/-- The **conjugate reflection** of a signature: the reflected drawing with conjugated
values. -/
def conjReflect (f : List A → ℂ) : List A → ℂ := fun l => conj (f l.reverse)

/-- A family of signatures is **closed under conjugate reflection**. -/
def ConjReflectClosed (Gen : ℕ → Set (List A → ℂ)) : Prop :=
  ∀ n, ∀ f ∈ Gen n, conjReflect f ∈ Gen n

/-- The gadget values of arity `n`, read on functions of the legs. -/
def gadgetArrays (Gen : ℕ → Set (List A → ℂ)) (n : ℕ) : Set ((Fin n → A) → ℂ) :=
  {F | ∃ f, Gadget Gen n f ∧ ∀ a, F a = f (List.ofFn a)}

/-- The gadgets of `Gen` have **finite type**: at every arity their values lie on finitely many
projective rays (the zero array is its own ray). -/
def GadgetsFiniteType (Gen : ℕ → Set (List A → ℂ)) : Prop :=
  ∀ n, (projectiveRay ℂ '' gadgetArrays Gen n).Finite

/-- The family `Gen` is finite: finitely many signatures in all. -/
def FiniteSignatureSet (Gen : ℕ → Set (List A → ℂ)) : Prop :=
  {p : ℕ × (List A → ℂ) | p.2 ∈ Gen p.1}.Finite

namespace Gadget

variable {Gen : ℕ → Set (List A → ℂ)}

theorem cast {n n' : ℕ} {f : List A → ℂ} (h : Gadget Gen n f) (e : n = n') : Gadget Gen n' f :=
  e ▸ h

theorem rotateN {n : ℕ} {f : List A → ℂ} (h : Gadget Gen n f) :
    ∀ j : ℕ, Gadget Gen n (fun l => f (l.rotate j))
  | 0 => h.congr fun l _ => by simp
  | j + 1 => by
    refine (rotate (rotateN h j)).congr fun l _ => ?_
    simp only [List.rotate_rotate]
    rw [Nat.add_comm]

omit [Fintype A] in
theorem reverse_rotate_one (l : List A) :
    l.reverse.rotate 1 = (l.rotate (l.length - 1)).reverse := by
  rw [List.rotate_reverse]
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · have h1 : 1 % (a :: b :: t).length = 1 := Nat.mod_eq_of_lt (by simp)
    rw [h1]

/-- **The conjugate reflection of a gadget** of a family closed under conjugate reflection is
a gadget. -/
theorem conjReflect (hGen : ConjReflectClosed Gen) {n : ℕ} {f : List A → ℂ}
    (hf : Gadget Gen n f) : Gadget Gen n (Standalone.conjReflect f) := by
  induction hf with
  | gen h => exact gen (hGen _ _ h)
  | congr _ h ih =>
    refine ih.congr fun l hl => ?_
    simp only [Standalone.conjReflect]
    rw [h _ (by simp [hl])]
  | @juxt m n f g _ _ ihf ihg =>
    refine ((juxt ihg ihf).cast (Nat.add_comm n m)).congr fun l hl => ?_
    simp only [Standalone.conjReflect, List.take_reverse, List.drop_reverse, hl, map_mul,
      Nat.add_sub_cancel_left]
    ring
  | @contract m k f _ ih =>
    refine ((contract (ih.cast (show m + 2 + k = k + 2 + m by omega))).cast
      (Nat.add_comm k m)).congr fun l hl => ?_
    simp only [Standalone.conjReflect, map_sum, List.take_reverse, List.drop_reverse, hl,
      List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      Nat.add_sub_cancel_left]
  | @rotate n f _ ih =>
    refine (ih.rotateN (n - 1)).congr fun l hl => ?_
    simp only [Standalone.conjReflect]
    rw [reverse_rotate_one, hl]
  | equality =>
    refine equality.congr fun l hl => ?_
    match l, hl with
    | [a, b, c], _ =>
      simp only [Standalone.conjReflect, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, eqThree]
      by_cases h : a = b ∧ b = c
      · have h' : c = b ∧ b = a := ⟨h.2.symm, h.1.symm⟩
        simp only [show (a = b ∧ b = c) = True from eq_true h, show (c = b ∧ b = a) =
          True from eq_true h',
          ↓reduceIte, map_one]
      · have h' : ¬ (c = b ∧ b = a) := fun h' => h ⟨h'.2.symm, h'.1.symm⟩
        simp only [show (a = b ∧ b = c) = False from eq_false h,
          show (c = b ∧ b = a) = False from eq_false h', ↓reduceIte, map_zero]

theorem to_plane_gen {n : ℕ} {f : List A → ℂ} (hf : Gadget Gen n f) : PlaneGen Gen n f := by
  induction hf with
  | gen h => exact PlaneGen.gen h
  | congr _ h ih => exact PlaneGen.congr ih h
  | juxt _ _ ihf ihg => exact PlaneGen.juxt ihf ihg
  | contract _ ih => exact PlaneGen.contract ih
  | rotate _ ih => exact PlaneGen.rotate ih
  | equality => exact PlaneGen.equality

theorem of_planeGen (hGen : ConjReflectClosed Gen) {n : ℕ} {f : List A → ℂ}
    (hf : PlaneGen Gen n f) : Gadget Gen n f := by
  induction hf with
  | gen h => exact gen h
  | congr _ h ih => exact ih.congr h
  | juxt _ _ ihf ihg => exact juxt ihf ihg
  | contract _ ih => exact contract ih
  | rotate _ ih => exact rotate ih
  | mirror _ ih => exact ih.conjReflect hGen
  | equality => exact equality

end Gadget

/-- For a family closed under conjugate reflection, the gadgets are the members of the plane
closure. -/
theorem gadget_iff_planeGen {Gen : ℕ → Set (List A → ℂ)} (hGen : ConjReflectClosed Gen)
    {n : ℕ} {f : List A → ℂ} : Gadget Gen n f ↔ f ∈ (planeClosure Gen).mem n :=
  ⟨Gadget.to_plane_gen, Gadget.of_planeGen hGen⟩

theorem subring_closure_conj {T : Set ℂ} (hT : ∀ z ∈ T, conj z ∈ T) :
    ∀ z ∈ Subring.closure T, conj z ∈ Subring.closure T := by
  intro z hz
  have hle : Subring.closure T ≤ (Subring.closure T).comap (starRingEnd ℂ) :=
    Subring.closure_le.mpr fun t ht => Subring.subset_closure (hT t ht)
  exact hle hz

theorem finiteType_subring_closure {T : Set ℂ} (hT : T.Finite) :
    Algebra.FiniteType ℤ (Subring.closure T) := by
  have hfg : (Algebra.adjoin ℤ T).FG := by
    have := Subalgebra.fg_adjoin_finset (R := ℤ) hT.toFinset
    rwa [Set.Finite.coe_toFinset] at this
  have : Algebra.FiniteType ℤ (Algebra.adjoin ℤ T) := (Subalgebra.fg_iff_finiteType _).mp hfg
  exact Algebra.FiniteType.equiv this (Subring.closureEquivAdjoinInt T).symm

/-- **Closed values of a signature set of finite type are units.** Let `Gen` be a finite set of
signatures on a finite alphabet, closed under conjugate reflection, whose gadgets have finite
type. Then there is a subring `R` of `ℂ`, finitely generated over `ℤ` and closed under complex
conjugation, containing every entry of every gadget, in which every nonzero closed value is a
unit. -/
theorem exists_subring_isUnit_closedValue {Gen : ℕ → Set (List A → ℂ)}
    (hfin : FiniteSignatureSet Gen) (hconj : ConjReflectClosed Gen)
    (hft : GadgetsFiniteType Gen) :
    ∃ R : Subring ℂ, Algebra.FiniteType ℤ R ∧ (∀ z ∈ R, conj z ∈ R) ∧
      (∀ n f, Gadget Gen n f → ∀ l : List A, l.length = n → f l ∈ R) ∧
      ∀ f, Gadget Gen 0 f → f [] ≠ 0 → ∃ u : Rˣ, (u : ℂ) = f [] := by
  have rays4 : (projectiveRay ℂ '' quadMembers Gen).Finite := by
    have hq : quadMembers Gen = gadgetArrays Gen 4 := by
      ext F
      simp only [quadMembers, gadgetArrays, Set.mem_ofPred_eq]
      exact ⟨fun ⟨f, hf, h⟩ => ⟨f, (gadget_iff_planeGen hconj).mpr hf, h⟩,
        fun ⟨f, hf, h⟩ => ⟨f, (gadget_iff_planeGen hconj).mp hf, h⟩⟩
    rw [hq]
    exact hft 4
  obtain ⟨T, hT, hvals, hinv⟩ := exists_closedValue_units Gen hfin rays4
  let T' : Set ℂ := T ∪ (fun z => conj z) '' T
  have hT' : T'.Finite := hT.union (hT.image _)
  have conjT' : ∀ z ∈ T', conj z ∈ T' := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact Or.inr ⟨z, hz, rfl⟩
    · rw [Complex.conj_conj]; exact Or.inl hw
  have hle : Subring.closure T ≤ Subring.closure T' :=
    Subring.closure_mono Set.subset_union_left
  refine ⟨Subring.closure T', finiteType_subring_closure hT', subring_closure_conj conjT',
    fun n f hf l hl => hle (hvals n f ((gadget_iff_planeGen hconj).mp hf) l hl), ?_⟩
  intro f hf hz
  have h1 : f [] ∈ Subring.closure T' := hle (hvals 0 f ((gadget_iff_planeGen hconj).mp hf) [] rfl)
  have h2 : (f [])⁻¹ ∈ Subring.closure T' := hle (hinv f ((gadget_iff_planeGen hconj).mp hf) hz)
  refine ⟨⟨⟨f [], h1⟩, ⟨(f [])⁻¹, h2⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_inv_cancel₀ hz)
  · exact Subtype.ext (inv_mul_cancel₀ hz)

end SymPlGH.Paper.Standalone
