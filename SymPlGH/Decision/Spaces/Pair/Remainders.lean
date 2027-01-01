module

public import SymPlGH.Decision.Spaces.Pair.CentralColumn
public import SymPlGH.Decision.Spaces.Words.Encode

/-!
# The decompositions `R_i R_l → ⊕ R_k B` of the pair criterion

See Lemma 43.6 and Section 44. The remainders are
`R_{S,ε} = L^ε ⊗ P_S` for the subsets `S` of the letters, read in increasing order, and
`ε` at most one extra `L`. A product `R_i R_l` is rearranged so that its `L`'s stand in front
of its letters (`exists_front`); the letters reduce to a central word followed by an increasing
word (`Words.exists_reduction`, lifted to the self-adjoint ranges by `lift_pair_data`); the
central word decomposes into words in `D` with at most one `L` (`centralColumn`); the `L`'s in
front pair with the remaining one into summands of `D` (`lColumn`); and the word in `D` moves to
the right by its half-braiding. All comparisons are isometries (`exists_decompositions`). The words
of the blocks have length at most `2|Γ| + 2` and there are at most `blockBound |Γ|` blocks
(`exists_decompositionsL`), counted through the lengths of the columns (`length_centralColumn_le`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

variable (d) in
/-- An object of the target as the range of its identity. -/
def incl (X : C) : TargetRanges d := ⟨(toKaroubi C).obj X, d.adjoint_id X⟩

/-- A map between ranges of identities. -/
def fullMap {A B : TargetRanges d} (hA : A.obj.p = 𝟙 _) (hB : B.obj.p = 𝟙 _)
    (f : A.obj.X ⟶ B.obj.X) : A ⟶ B :=
  ObjectProperty.homMk (⟨f, by rw [hA, hB, Category.id_comp, Category.comp_id]⟩ : A.obj ⟶ B.obj)

/-- An isometry between full ranges is an isometry of target ranges. -/
theorem fullMap_isometry {A B : TargetRanges d} (hA : A.obj.p = 𝟙 _) (hB : B.obj.p = 𝟙 _)
    {f : A.obj.X ⟶ B.obj.X} (hf : f ≫ d.adjoint f = 𝟙 _) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) (fullMap hA hB f) := by
  apply DaggerKaroubi.underlying_injective
  change f ≫ d.adjoint f = A.obj.p
  rw [hf, hA]

/-- A unitary between full ranges is a unitary of target ranges. -/
theorem fullMap_unitary {A B : TargetRanges d} (hA : A.obj.p = 𝟙 _) (hB : B.obj.p = 𝟙 _)
    {f : A.obj.X ⟶ B.obj.X} (hf : IsUnitary d f) :
    IsUnitary (DaggerKaroubi.monoidalDagger d) (fullMap hA hB f) := by
  refine ⟨fullMap_isometry hA hB hf.1, ?_⟩
  apply DaggerKaroubi.underlying_injective
  change d.adjoint f ≫ f = B.obj.p
  rw [hf.2, hB]

/-- The tensor of two included objects has the identity as projection. -/
theorem incl_tensor_p (X Y : C) : (incl d X ⊗ incl d Y).obj.p = 𝟙 _ :=
  id_tensorHom_id X Y

/-- **The pair data in the self-adjoint ranges.** -/
theorem lift_pair_data {Ltr : Type} [LinearOrder Ltr] {Pc Zc : Ltr → C} (h : PairData d Pc Zc) :
    PairData (DaggerKaroubi.monoidalDagger d) (fun p => incl d (Pc p)) (fun p => incl d (Zc p)) where
  J p := by
    obtain ⟨j, hj⟩ := h.J p
    exact ⟨fullMap (incl_tensor_p _ _) (incl_tensor_p _ _) j, fullMap_isometry _ _ hj⟩
  swap p q := by
    obtain ⟨j, hj⟩ := h.swap p q
    exact ⟨fullMap (incl_tensor_p _ _) (incl_tensor_p _ _) j, fullMap_unitary _ _ hj⟩
  half z p := by
    obtain ⟨j, hj⟩ := h.half z p
    exact ⟨fullMap (incl_tensor_p _ _) (incl_tensor_p _ _) j, fullMap_unitary _ _ hj⟩

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- The half-braidings of `L^ε`. -/
def Lhb : ∀ b, HalfBraiding (DaggerKaroubi.monoidalDagger d) (U.Lpow lt sums b)
  | false => rangeHalfBraiding (𝟙_ (CentralRanges U.Z))
  | true => HalfBraiding.ofDecomp (U.Ldecomp lt sums)
      (fun k => rangeHalfBraiding (U.negObj (lt ((letterEquiv (Γ := Γ)).symm k))))

/-- The column of `L^ε` in front of `real D B ⊗ L^δ`: each summand of `L` is a negative part. -/
def lColumn : (b : Bool) → (s : Word Bool × Bool) →
    List (Σ t : Word Bool × Bool, U.Lpow lt sums b ⊗
      (real (U.letter lt sums) s.1 ⊗ U.Lpow lt sums s.2) ⟶
        real (U.letter lt sums) t.1 ⊗ U.Lpow lt sums t.2)
  | false, s => [⟨s, (λ_ _).hom⟩]
  | true, s => bindColumn
      (tensorColumn (decompColumn (U.Ldecomp lt sums))
        (T' := fun _ : Unit => real (U.letter lt sums) s.1 ⊗ U.Lpow lt sums s.2) [⟨(), 𝟙 _⟩])
      (fun p => U.stepColumn lt sums ((letterEquiv (Γ := Γ)).symm p.1) (false, s))

/-- Every letter column is isometric. -/
theorem isoColumn_lColumn (b : Bool) (s : Word Bool × Bool) :
    IsoColumn (DaggerKaroubi.monoidalDagger d) (U.lColumn lt sums b s) := by
  cases b with
  | false => exact IsoColumn.single _ _ (IsIsometry.of_unitary (LetterPassages.isUnitary_leftUnitor_hom _))
  | true =>
    unfold lColumn
    refine IsoColumn.bind (d := DaggerKaroubi.monoidalDagger d)
      (IsoColumn.tensor (d := DaggerKaroubi.monoidalDagger d) (IsoColumn.ofDecomp _)
        (IsoColumn.single (d := DaggerKaroubi.monoidalDagger d) _ _ ?_)) fun p => ?_
    · rw [Category.id_comp, (DaggerKaroubi.monoidalDagger d).adjoint_id]
    · exact U.isoColumn_stepColumn lt sums _ _

end PairSetup

/-- Identifications between equal objects are isometries. -/
theorem isIsometry_eqToHom {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K]
    [Linear ℂ K] [MonoidalPreadditive K] [MonoidalLinear ℂ K] {e : MonoidalDagger K} {X Y : K}
    (h : X = Y) : IsIsometry e (eqToHom h) := by
  unfold IsIsometry
  rw [adjoint_eqToHom, eqToHom_trans, eqToHom_refl]

/-- The adjoint of a unitary half braiding is an isometry. -/
theorem isIsometry_adjoint_hb {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K]
    [Linear ℂ K] [MonoidalPreadditive K] [MonoidalLinear ℂ K] {e : MonoidalDagger K} {X : K}
    (h : HalfBraiding e X) (Y : K) : IsIsometry e (e.adjoint (h.hb Y)) := by
  unfold IsIsometry
  rw [e.adjoint_adjoint]
  exact h.unitary Y

/-- The identity forms an isometric column. -/
theorem isoColumn_id {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K]
    [Linear ℂ K] [MonoidalPreadditive K] [MonoidalLinear ℂ K] {e : MonoidalDagger K} (A : K) :
    IsoColumn e (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩] :=
  IsoColumn.single _ _ ((Category.id_comp _).trans (e.adjoint_id _))

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
  (sums : HasOrthSums d) (Pc : Γ → C)

/-- **The remainders** `R_{S,ε} = L^ε ⊗ P_S`, the letters of `S` in increasing order. -/
def remObj (x : Finset Γ × Bool) : TargetRanges d :=
  U.Lpow lt sums x.2 ⊗ listObj (fun p => incl d (Pc p)) (x.1.sort (· ≤ ·))

/-- The number of `L`'s and the letters of a remainder. -/
def remWord : Option (Finset Γ × Bool) → Bool × List Γ
  | none => (false, [])
  | some x => (x.2, x.1.sort (· ≤ ·))

/-- The `L`'s of a product of two remainders move in front of its letters. -/
theorem exists_front (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ∃ f : rem (U.remObj lt sums Pc) i ⊗ U.remObj lt sums Pc l ⟶
      U.Lpow lt sums (remWord i).1 ⊗ (U.Lpow lt sums l.2 ⊗
        listObj (fun p => incl d (Pc p)) ((remWord i).2 ++ l.1.sort (· ≤ ·))),
      IsIsometry (DaggerKaroubi.monoidalDagger d) f := by
  rcases i with _ | ⟨S, a⟩
  · exact ⟨𝟙 _, (Category.id_comp _).trans ((DaggerKaroubi.monoidalDagger d).adjoint_id _)⟩
  · obtain ⟨j, hj⟩ := exists_joinZ (Zc := fun p => incl d (Pc p))
      (d := DaggerKaroubi.monoidalDagger d) (S.sort (· ≤ ·)) (l.1.sort (· ≤ ·)) (𝟙_ _)
    refine ⟨(α_ _ _ _).hom ≫ U.Lpow lt sums a ◁ ((α_ _ _ _).inv ≫
      (DaggerKaroubi.monoidalDagger d).adjoint ((U.Lhb lt sums l.2).hb _) ▷ _ ≫ (α_ _ _ _).hom ≫
        U.Lpow lt sums l.2 ◁ (_ ◁ (ρ_ _).inv ≫ j ≫ (ρ_ _).hom)), ?_⟩
    exact IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
      (IsIsometry.whiskerLeft _ (IsIsometry.comp
        (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
        (IsIsometry.comp (IsIsometry.whiskerRight (isIsometry_adjoint_hb _ _) _)
          (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
            (IsIsometry.whiskerLeft _ (IsIsometry.comp (IsIsometry.whiskerLeft _
              (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))
              (IsIsometry.comp hj
                (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_hom _)))))))))

/-! ### Word lengths of the decompositions (Section 44) -/

/-- Every target of a bound column is a target of one of the inner columns. -/
theorem fst_mem_bindColumn {K : Type u} [Category.{v} K] {τ σ : Type*} {T : τ → K} {T' : σ → K} {A : K}
    {l : List (Σ t, A ⟶ T t)} {c : ∀ t, List (Σ s, T t ⟶ T' s)} {x : Σ s, A ⟶ T' s}
    (hx : x ∈ bindColumn l c) : ∃ y ∈ l, ∃ z ∈ c y.1, x.1 = z.1 := by
  unfold bindColumn at hx
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hx
  obtain ⟨z, hz, hzx⟩ := List.mem_map.1 hz
  exact ⟨y, hy, z, hz, by rw [← hzx]⟩

/-- Every target of a tensor column is a pair of targets of the two columns. -/
theorem fst_mem_tensorColumn {K : Type u} [Category.{v} K] [MonoidalCategory K] {τ σ : Type*} {T : τ → K}
    {T' : σ → K} {A A' : K} {l : List (Σ t, A ⟶ T t)} {l' : List (Σ s, A' ⟶ T' s)}
    {x : Σ p : τ × σ, A ⊗ A' ⟶ T p.1 ⊗ T' p.2} (hx : x ∈ tensorColumn l l') :
    ∃ y ∈ l, ∃ z ∈ l', x.1 = (y.1, z.1) := by
  unfold tensorColumn at hx
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hx
  obtain ⟨z, hz, hzx⟩ := List.mem_map.1 hz
  exact ⟨y, hy, z, hz, by rw [← hzx]⟩

/-- A bound column is at most the outer length times the inner length bound. -/
theorem length_bindColumn_le {K : Type u} [Category.{v} K] {τ σ : Type*} {T : τ → K} {T' : σ → K} {A : K}
    (l : List (Σ t, A ⟶ T t)) (c : ∀ t, List (Σ s, T t ⟶ T' s)) {B : ℕ} (h : ∀ t, (c t).length ≤ B) :
    (bindColumn l c).length ≤ l.length * B := by
  unfold bindColumn
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ B fun x hx => ?_).trans (by simp)
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simpa using h y.1

/-- A tensor column has the product of the lengths. -/
theorem length_tensorColumn {K : Type u} [Category.{v} K] [MonoidalCategory K] {τ σ : Type*} {T : τ → K}
    {T' : σ → K} {A A' : K} (l : List (Σ t, A ⟶ T t)) (l' : List (Σ s, A' ⟶ T' s)) :
    (tensorColumn l l').length = l.length * l'.length := by
  induction l with
  | nil => simp [tensorColumn]
  | cons a l ih =>
    simp only [tensorColumn, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons]; ring

/-- Every step column has at most `|Γ| + 1` entries. -/
theorem length_stepColumn_le (g : Γ) :
    ∀ p : Bool × (Word Bool × Bool), (U.stepColumn lt sums g p).length ≤ Fintype.card Γ + 1
  | (true, (B, δ)) => by simp [stepColumn]
  | (false, (B, false)) => by simp [stepColumn]
  | (false, (B, true)) => by
    simp only [stepColumn]
    refine (length_bindColumn_le _ _ (B := 1) fun _ => by simp).trans ?_
    simp [length_tensorColumn, decompColumn]

/-- The central column of a list has at most `(2(|Γ| + 1))^|zs|` entries. -/
theorem length_centralColumn_le : ∀ zs : List Γ,
    (U.centralColumn lt sums zs).length ≤ (2 * (Fintype.card Γ + 1)) ^ zs.length
  | [] => by simp [centralColumn]
  | g :: zs => by
    simp only [centralColumn]
    refine (length_bindColumn_le _ _ (U.length_stepColumn_le lt sums g)).trans ?_
    have h1 := (length_tensorColumn (U.letterColumn lt g) (U.centralColumn lt sums zs)).le
    have h2 := length_centralColumn_le zs
    have h3 : (U.letterColumn lt g).length = 2 := rfl
    rw [h3] at h1
    rw [List.length_cons, pow_succ]
    calc _ ≤ (2 * (2 * (Fintype.card Γ + 1)) ^ zs.length) * (Fintype.card Γ + 1) :=
          Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h2))
      _ = _ := by ring

/-- Every letter column has at most `(|Γ| + 1)²` entries. -/
theorem length_lColumn_le : ∀ (b : Bool) (t : Word Bool × Bool),
    (U.lColumn lt sums b t).length ≤ (Fintype.card Γ + 1) ^ 2
  | false, t => by simp only [lColumn, List.length_singleton]; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  | true, t => by
    simp only [lColumn]
    refine (length_bindColumn_le _ _ (B := Fintype.card Γ + 1) fun p => ?_).trans ?_
    · exact U.length_stepColumn_le lt sums _ _
    simp only [length_tensorColumn, decompColumn, List.length_map, List.length_finRange,
      List.length_singleton, mul_one]
    nlinarith

/-- Every entry of a step column has at most one more letter than its input word. -/
theorem wlen_stepColumn (g : Γ) :
    ∀ (p : Bool × (Word Bool × Bool)), ∀ x ∈ U.stepColumn lt sums g p,
      Fibres.wlen x.1.1 ≤ Fibres.wlen p.2.1 + 1
  | (true, (B, δ)), x, hx => by
    simp only [stepColumn, List.mem_singleton] at hx
    subst hx; simp [Fibres.wlen]; omega
  | (false, (B, false)), x, hx => by
    simp only [stepColumn, List.mem_singleton] at hx
    subst hx; simp
  | (false, (B, true)), x, hx => by
    simp only [stepColumn] at hx
    obtain ⟨y, -, z, hz, hx1⟩ := fst_mem_bindColumn hx
    simp only [List.mem_singleton] at hz
    subst hz
    rw [hx1]; simp [Fibres.wlen]

/-- Every target word of the central column of `zs` has length at most `|zs|`. -/
theorem wlen_centralColumn : ∀ (zs : List Γ), ∀ x ∈ U.centralColumn lt sums zs,
    Fibres.wlen x.1.1 ≤ zs.length
  | [], x, hx => by
    simp only [centralColumn, List.mem_singleton] at hx
    subst hx; simp [Fibres.wlen]
  | g :: zs, x, hx => by
    obtain ⟨y, hy, z, hz, hx1⟩ := fst_mem_bindColumn hx
    obtain ⟨a, -, b, hb, hy1⟩ := fst_mem_tensorColumn hy
    have h1 := U.wlen_stepColumn lt sums g y.1 z hz
    have h2 := wlen_centralColumn zs b hb
    have h3 : Fibres.wlen y.1.2.1 = Fibres.wlen b.1.1 := by rw [hy1]
    rw [hx1]
    simp only [List.length_cons]
    omega

/-- Every target word of a letter column has length at most one more than the input word. -/
theorem wlen_lColumn : ∀ (b : Bool) (t : Word Bool × Bool), ∀ x ∈ U.lColumn lt sums b t,
    Fibres.wlen x.1.1 ≤ Fibres.wlen t.1 + 1
  | false, t, x, hx => by
    simp only [lColumn, List.mem_singleton] at hx
    subst hx; simp
  | true, t, x, hx => by
    simp only [lColumn] at hx
    obtain ⟨y, -, z, hz, hx1⟩ := fst_mem_bindColumn hx
    have := U.wlen_stepColumn lt sums _ (false, t) z hz
    rw [hx1]; exact this

/-- The word of every remainder has at most `|Γ|` letters. -/
theorem length_remWord_le (i : Option (Finset Γ × Bool)) : (remWord i).2.length ≤ Fintype.card Γ := by
  rcases i with _ | ⟨S, a⟩
  · simp [remWord]
  · simp only [remWord, Finset.length_sort]; exact Finset.card_le_univ S

/-- The bound `(2(n+1))^{2n} (n+1)^4` on the number of blocks of a decomposition of a product of two
remainders, `n` the number of generators. -/
def blockBound (n : ℕ) : ℕ := (2 * (n + 1)) ^ (2 * n) * (n + 1) ^ 4

local notation "dK" => DaggerKaroubi.monoidalDagger d

/-- **The decomposition of a product of two remainders** into remainders followed by words
in `D`, as an isometric column. -/
theorem exists_blockColumnL (hPD : PairData d Pc (fun p => Zl (lt p)))
    (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ∃ c : List (Σ q : Option (Finset Γ × Bool) × Word Bool,
      rem (U.remObj lt sums Pc) i ⊗ U.remObj lt sums Pc l ⟶
        rem (U.remObj lt sums Pc) q.1 ⊗ real (U.letter lt sums) q.2),
      IsoColumn (DaggerKaroubi.monoidalDagger d) c ∧
        (∀ x ∈ c, Fibres.wlen x.1.2 ≤ ((remWord i).2 ++ l.1.sort (· ≤ ·)).length + 2) ∧
        c.length ≤ blockBound (Fintype.card Γ) := by
  obtain ⟨f1, hf1⟩ := U.exists_front lt sums Pc i l
  obtain ⟨zs, T, f2, hf2, hT, hzs⟩ :=
    exists_reductionL (lift_pair_data hPD) ((remWord i).2 ++ l.1.sort (· ≤ ·))
  have hsort : T = T.toFinset.sort (· ≤ ·) :=
    ((List.toFinset_sort (· ≤ ·) (hT.imp ne_of_lt)).2 (hT.imp le_of_lt)).symm
  let A := U.Lpow lt sums (remWord i).1
  let B := U.Lpow lt sums l.2
  let PT := listObj (fun p => incl d (Pc p)) T
  let Dl := U.letter lt sums
  let g0 : rem (U.remObj lt sums Pc) i ⊗ U.remObj lt sums Pc l ⟶
      A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)) := f1 ≫ A ◁ B ◁ f2
  let c1 := tensorColumn (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩]
    (tensorColumn (T := fun _ : Unit => B) [⟨(), 𝟙 B⟩]
      (tensorColumn (U.centralColumn lt sums zs) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩]))
  let c2 : ∀ t : Unit × (Unit × ((Word Bool × Bool) × Unit)),
      List (Σ t' : Unit × ((Word Bool × Bool) × Unit),
        A ⊗ (B ⊗ ((real Dl t.2.2.1.1 ⊗ U.Lpow lt sums t.2.2.1.2) ⊗ PT)) ⟶
          A ⊗ ((real Dl t'.2.1.1 ⊗ U.Lpow lt sums t'.2.1.2) ⊗ PT)) := fun t =>
    bindColumn (T := fun _ : Unit => A ⊗ ((B ⊗ (real Dl t.2.2.1.1 ⊗ U.Lpow lt sums t.2.2.1.2)) ⊗ PT))
      [⟨(), A ◁ (α_ _ _ _).inv⟩] fun _ =>
        tensorColumn (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩]
          (tensorColumn (U.lColumn lt sums l.2 t.2.2.1) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩])
  let c3 : ∀ t : Unit × ((Word Bool × Bool) × Unit),
      List (Σ t' : (Word Bool × Bool) × Unit,
        A ⊗ ((real Dl t.2.1.1 ⊗ U.Lpow lt sums t.2.1.2) ⊗ PT) ⟶
          (real Dl t'.1.1 ⊗ U.Lpow lt sums t'.1.2) ⊗ PT) := fun t =>
    bindColumn (T := fun _ : Unit => (A ⊗ (real Dl t.2.1.1 ⊗ U.Lpow lt sums t.2.1.2)) ⊗ PT)
      [⟨(), (α_ _ _ _).inv⟩] fun _ =>
        tensorColumn (U.lColumn lt sums (remWord i).1 t.2.1) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩]
  let c4 : ∀ t : (Word Bool × Bool) × Unit,
      List (Σ q : Option (Finset Γ × Bool) × Word Bool,
        (real Dl t.1.1 ⊗ U.Lpow lt sums t.1.2) ⊗ PT ⟶
          rem (U.remObj lt sums Pc) q.1 ⊗ real Dl q.2) := fun t =>
    [⟨(some (T.toFinset, t.1.2), t.1.1), (α_ _ _ _).hom ≫
      (U.pairLetters lt sums).crossing t.1.1 _ ≫
        (U.Lpow lt sums t.1.2 ◁ eqToHom (congrArg (listObj (fun p => incl d (Pc p))) hsort)) ▷ _⟩]
  refine ⟨bindColumn (bindColumn (bindColumn
    (bindColumn (T := fun _ : Unit => A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)))
      [⟨(), g0⟩] fun _ => c1) c2) c3) c4, ?_, ?_, ?_⟩
  rotate_left
  · intro x hx
    obtain ⟨y3, hy3, z4, hz4, hx4⟩ := fst_mem_bindColumn hx
    simp only [c4, List.mem_singleton] at hz4
    obtain ⟨y2, hy2, z3, hz3, hy3e⟩ := fst_mem_bindColumn hy3
    simp only [c3] at hz3
    obtain ⟨_, _, w3, hw3, hz3e⟩ := fst_mem_bindColumn hz3
    obtain ⟨u3, hu3, _, _, hw3e⟩ := fst_mem_tensorColumn hw3
    obtain ⟨y1, hy1, z2, hz2, hy2e⟩ := fst_mem_bindColumn hy2
    simp only [c2] at hz2
    obtain ⟨_, _, w2, hw2, hz2e⟩ := fst_mem_bindColumn hz2
    obtain ⟨_, _, v2, hv2, hw2e⟩ := fst_mem_tensorColumn hw2
    obtain ⟨u2, hu2, _, _, hv2e⟩ := fst_mem_tensorColumn hv2
    obtain ⟨y0, _, z1, hz1, hy1e⟩ := fst_mem_bindColumn hy1
    simp only [c1] at hz1
    obtain ⟨_, _, a1, ha1, hz1e⟩ := fst_mem_tensorColumn hz1
    obtain ⟨_, _, b1, hb1, ha1e⟩ := fst_mem_tensorColumn ha1
    obtain ⟨t1, ht1, _, _, hb1e⟩ := fst_mem_tensorColumn hb1
    have l1 := U.wlen_centralColumn lt sums zs t1 ht1
    have l2 := U.wlen_lColumn lt sums l.2 _ u2 hu2
    have l3 := U.wlen_lColumn lt sums (remWord i).1 _ u3 hu3
    have e1 : Fibres.wlen y1.1.2.2.1.1 = Fibres.wlen t1.1.1 := by
      rw [hy1e, hz1e, ha1e, hb1e]
    have e2 : Fibres.wlen y2.1.2.1.1 = Fibres.wlen u2.1.1 := by
      rw [hy2e, hz2e, hw2e, hv2e]
    have e3 : Fibres.wlen y3.1.1.1 = Fibres.wlen u3.1.1 := by
      rw [hy3e, hz3e, hw3e]
    have e4 : Fibres.wlen x.1.2 = Fibres.wlen y3.1.1.1 := by
      rw [hx4, hz4]
    omega
  · have hzs' : zs.length ≤ 2 * Fintype.card Γ := by
      have h1 := length_remWord_le i
      have h2 : (l.1.sort (· ≤ ·)).length ≤ Fintype.card Γ := by
        rw [Finset.length_sort]; exact Finset.card_le_univ _
      simp only [List.length_append] at hzs; omega
    have hp : (2 * (Fintype.card Γ + 1)) ^ zs.length ≤ (2 * (Fintype.card Γ + 1)) ^ (2 * Fintype.card Γ) :=
      Nat.pow_le_pow_right (by omega) hzs'
    have hc := (U.length_centralColumn_le lt sums zs).trans hp
    refine (length_bindColumn_le _ _ (B := 1) fun _ => by simp [c4]).trans ?_
    refine (Nat.mul_le_mul_right _ (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2)
      fun t => ?_)).trans ?_
    · simp only [c3]
      refine (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2) fun _ => ?_).trans (by simp)
      simp only [length_tensorColumn, List.length_singleton, mul_one]
      exact U.length_lColumn_le lt sums _ _
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (length_bindColumn_le _ _
      (B := (Fintype.card Γ + 1) ^ 2) fun t => ?_))).trans ?_
    · simp only [c2]
      refine (length_bindColumn_le _ _ (B := (Fintype.card Γ + 1) ^ 2) fun _ => ?_).trans (by simp)
      simp only [length_tensorColumn, List.length_singleton, one_mul, mul_one]
      exact U.length_lColumn_le lt sums _ _
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (length_bindColumn_le _ _
      (B := (2 * (Fintype.card Γ + 1)) ^ (2 * Fintype.card Γ)) fun _ => ?_)))).trans ?_
    · simp only [c1, length_tensorColumn, List.length_singleton, one_mul, mul_one]
      exact hc
    simp only [List.length_singleton, one_mul, mul_one]
    exact le_of_eq (by unfold blockBound; ring)
  refine IsoColumn.bind (d := dK) (IsoColumn.bind (d := dK) (IsoColumn.bind (d := dK)
    (IsoColumn.bind (d := dK) (IsoColumn.single (d := dK) _ _ ?_) fun _ => ?_) fun t => ?_)
      fun t => ?_) fun t => ?_
  · exact IsIsometry.comp hf1 (IsIsometry.whiskerLeft _ (IsIsometry.whiskerLeft _ hf2))
  · exact IsoColumn.tensor (d := dK) (isoColumn_id _) (IsoColumn.tensor (d := dK) (isoColumn_id _)
      (IsoColumn.tensor (d := dK) (U.isoColumn_centralColumn lt sums zs) (isoColumn_id _)))
  · dsimp only [c2]
    refine IsoColumn.bind (d := dK) (IsoColumn.single (d := dK) () _ ?_) fun _ => ?_
    · exact IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
    exact IsoColumn.tensor (d := dK) (isoColumn_id _)
      (IsoColumn.tensor (d := dK) (U.isoColumn_lColumn lt sums _ _) (isoColumn_id _))
  · dsimp only [c3]
    refine IsoColumn.bind (d := dK) (IsoColumn.single (d := dK) () _ ?_) fun _ => ?_
    · exact IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _)
    exact IsoColumn.tensor (d := dK) (U.isoColumn_lColumn lt sums _ _) (isoColumn_id _)
  · exact IsoColumn.single (d := dK) _ _
      (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
        (IsIsometry.comp (crossing_comp_adjoint (U.pairLetters lt sums) _ _)
          (IsIsometry.whiskerRight (IsIsometry.whiskerLeft _ (isIsometry_eqToHom _)) _)))

/-- **The isometric decompositions `R_i R_l → ⊕ R_k B`** of the pair criterion, with words of length
at most `2|Γ| + 2` and at most `blockBound |Γ|` blocks (Section 44). -/
theorem exists_decompositionsL (hPD : PairData d Pc (fun p => Zl (lt p))) :
    ∃ E : Decompositions (Finset Γ × Bool) Bool (U.remObj lt sums Pc) (U.letter lt sums),
      E.Isometric (DaggerKaroubi.monoidalDagger d) ∧
        (∀ i l, ∀ x ∈ E.blocks i l, Fibres.wlen x.2.1 ≤ 2 * Fintype.card Γ + 2) ∧
        ∀ i l, (E.blocks i l).length ≤ blockBound (Fintype.card Γ) := by
  choose c hc hl hn using U.exists_blockColumnL lt sums Pc hPD
  refine ⟨⟨fun i l => (c i l).map fun x => ⟨x.1.1, x.1.2, x.2⟩⟩, fun i l => ?_, fun i l x hx => ?_,
    fun i l => (List.length_map _).trans_le (hn i l)⟩
  · unfold IsIsometryList
    rw [List.map_map]
    exact hc i l
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have h := hl i l y hy
    show Fibres.wlen y.1.2 ≤ _
    have h1 := length_remWord_le i
    have h2 : (l.1.sort (· ≤ ·)).length ≤ Fintype.card Γ := by
      rw [Finset.length_sort]; exact Finset.card_le_univ _
    simp only [List.length_append] at h
    omega

/-- For pair data, isometric decompositions of the remainders exist. -/
theorem exists_decompositions (hPD : PairData d Pc (fun p => Zl (lt p))) :
    ∃ E : Decompositions (Finset Γ × Bool) Bool (U.remObj lt sums Pc) (U.letter lt sums),
      E.Isometric (DaggerKaroubi.monoidalDagger d) :=
  (U.exists_decompositionsL lt sums Pc hPD).imp fun _ h => h.1

end PairSetup

end SymPlGH.Decision.Spaces.Pair
