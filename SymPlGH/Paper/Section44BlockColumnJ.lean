module

public import SymPlGH.Paper.Section44CentralColumnJ
public import SymPlGH.Paper.Section44CommonReduction

/-!
# The comparisons of one corner at a common reduction, with fixed tags (Theorem 44.4, Step 2)

In the comparison of a product `R_i R_l` of two remainders of a corner, the two odd buffers `L^ε`
of the remainders are moved behind the central word by one map each (`lColumnJ`): `L` passes the
exchangeable wires by its half-braiding and, when the buffer is occupied, the two `L`'s go into
the exchangeable wire `D` by the isometry `J : L ⊗ L ⟶ D`. Together with the central column with
`J` (`centralColumnJ`), the only branching is the choice of the two signs at each of the `|zs|`
central letters of the reduction, so the comparison is an isometric column of exactly `2^{|zs|}`
maps (`exists_blockColumnJO`).

When the reduction `A ++ B ⟶ Z_{zs} P_T` is chosen once in the uncut category (Section
44CommonReduction), the targets `(R_{T,δ}, V)` of the column are determined by `zs`, `T` and the
two odd bits alone (`blockTagJ`, through the combinatorial lists `tagsJ`), not by the corner. The
words have at most `|zs| + 2` exchangeable wires (`wlen_blockTagJ_le`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Fibres

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-! ### The tags -/

/-- The tag after one step of the central column with `J`. -/
def stepTagJ : Bool × (Word Bool × Bool) → Word Bool × Bool
  | (true, (B, δ)) => (.tensor (.letter true) B, δ)
  | (false, (B, false)) => (B, true)
  | (false, (B, true)) => (.tensor B (.letter true), false)

/-- **The tags of the central column with `J`** of a central word of `m` letters. -/
def tagsJ : ℕ → List (Word Bool × Bool)
  | 0 => [(.empty, false)]
  | m + 1 => [true, false].flatMap fun b => (tagsJ m).map fun t => stepTagJ (b, t)

/-- The tag after moving `L^b` behind `real D B ⊗ L^δ`. -/
def lTagJ : Bool → Word Bool × Bool → Word Bool × Bool
  | false, s => s
  | true, (B, false) => (B, true)
  | true, (B, true) => (.tensor B (.letter true), false)

/-- The count of an exchangeable word with an odd buffer: its wires, and one for the buffer. -/
def tagWireCount (t : Word Bool × Bool) : ℕ := wlen t.1 + if t.2 then 1 else 0

theorem tagCount_stepTagJ (p : Bool × (Word Bool × Bool)) : tagWireCount (stepTagJ p) ≤ tagWireCount p.2 + 1 := by
  match p with
  | (true, (B, δ)) => cases δ <;> simp [stepTagJ, tagWireCount, wlen] <;> omega
  | (false, (B, false)) => simp [stepTagJ, tagWireCount]
  | (false, (B, true)) => simp [stepTagJ, tagWireCount, wlen]

theorem tagCount_tagsJ : ∀ (m : ℕ), ∀ t ∈ tagsJ m, tagWireCount t ≤ m
  | 0, t, ht => by simp [tagsJ] at ht; subst ht; simp [tagWireCount, wlen]
  | m + 1, t, ht => by
    simp only [tagsJ, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact (tagCount_stepTagJ _).trans (Nat.add_le_add_right (tagCount_tagsJ m s hs) 1)
    · exact (tagCount_stepTagJ _).trans (Nat.add_le_add_right (tagCount_tagsJ m s hs) 1)

theorem length_tagsJ : ∀ m : ℕ, (tagsJ m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    simp only [tagsJ, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map,
      length_tagsJ m, pow_succ]
    ring

theorem tagCount_lTagJ (b : Bool) (s : Word Bool × Bool) : tagWireCount (lTagJ b s) ≤ tagWireCount s + if b then 1 else 0 := by
  match b, s with
  | false, s => simp [lTagJ]
  | true, (B, false) => simp [lTagJ, tagWireCount]
  | true, (B, true) => simp [lTagJ, tagWireCount, wlen]

/-- **The tag of a comparison block**: the remainder `R_{T,δ}` and the exchangeable word, after the
odd buffers `L^{ε_l}` and `L^{ε_i}` are moved behind the central column tag `t`. -/
def blockTagJ {Γ : Type} [LinearOrder Γ] (T : List Γ) (εi εl : Bool) (t : Word Bool × Bool) :
    Option (Finset Γ × Bool) × Word Bool :=
  (some (T.toFinset, (lTagJ εi (lTagJ εl t)).2), (lTagJ εi (lTagJ εl t)).1)

/-- **The words of the comparison blocks have at most `|zs| + 2` exchangeable wires.** -/
theorem wlen_blockTagJ_le {Γ : Type} [LinearOrder Γ] (T : List Γ) (εi εl : Bool) {m : ℕ}
    {t : Word Bool × Bool} (ht : t ∈ tagsJ m) : wlen (blockTagJ T εi εl t).2 ≤ m + 2 := by
  have h1 := tagCount_tagsJ m t ht
  have h2 := tagCount_lTagJ εl t
  have h3 := tagCount_lTagJ εi (lTagJ εl t)
  unfold blockTagJ
  simp only
  have h4 : wlen (lTagJ εi (lTagJ εl t)).1 ≤ tagWireCount (lTagJ εi (lTagJ εl t)) := Nat.le_add_right _ _
  split_ifs at h2 h3 <;> omega

/-! ### The columns of the fst components -/

section Fst

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K]

theorem map_fst_bindColumn {τ σ : Type*} {T : τ → K} {T' : σ → K} {A : K} (l : List (Σ t, A ⟶ T t))
    (c : ∀ t, List (Σ s, T t ⟶ T' s)) :
    (bindColumn l c).map Sigma.fst = l.flatMap fun x => (c x.1).map Sigma.fst := by
  unfold bindColumn
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem map_fst_tensorColumn {τ σ : Type*} {T : τ → K} {T' : σ → K} {A A' : K} (l : List (Σ t, A ⟶ T t))
    (l' : List (Σ s, A' ⟶ T' s)) :
    (tensorColumn l l').map Sigma.fst = l.flatMap fun x => l'.map fun y => (x.1, y.1) := by
  unfold tensorColumn
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem flatMap_sigmaFst_eq {τ β : Type*} {T : τ → K} {X : K} (L : List (Σ t, X ⟶ T t)) (g : τ → List β) :
    L.flatMap (fun x => g x.1) = (L.map Sigma.fst).flatMap g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem flatMap_eq_map_of {α β : Type*} (f : α → List β) (g : α → β) (h : ∀ a, f a = [g a]) :
    ∀ l : List α, l.flatMap f = l.map g
  | [] => rfl
  | a :: l => by simp [h a, flatMap_eq_map_of f g h l]

theorem flatMap_singleton_eq_map {α β : Type*} (f : α → β) : ∀ l : List α, l.flatMap (fun a => [f a]) = l.map f
  | [] => rfl
  | a :: l => by simp [flatMap_singleton_eq_map f l]

end Fst

/-! ### The odd buffers behind the central column -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C}

namespace PairSetup

variable (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums d)

/-- **The odd buffer `L^b` moved behind `real D B ⊗ L^δ`**, by one map: the half-braiding of `L`,
and `J : L ⊗ L ⟶ D` when the buffer is occupied. -/
def lColumnJ : (b : Bool) → (s : Word Bool × Bool) →
    (U.Lpow lt sums b ⊗ (real (U.letter lt sums) s.1 ⊗ U.Lpow lt sums s.2) ⟶
      real (U.letter lt sums) (lTagJ b s).1 ⊗ U.Lpow lt sums (lTagJ b s).2)
  | false, _ => (λ_ _).hom
  | true, (B, false) => _ ◁ (ρ_ _).hom ≫ (U.Lhb lt sums true).hb (real (U.letter lt sums) B)
  | true, (B, true) => (α_ _ _ _).inv ≫ (U.Lhb lt sums true).hb (real (U.letter lt sums) B) ▷ _ ≫
      (α_ _ _ _).hom ≫ real (U.letter lt sums) B ◁ U.pairJ lt sums ≫ (ρ_ _).inv

theorem lColumnJ_isIsometry : ∀ (b : Bool) (s : Word Bool × Bool),
    IsIsometry (DaggerKaroubi.monoidalDagger d) (U.lColumnJ lt sums b s)
  | false, _ => IsIsometry.of_unitary (LetterPassages.isUnitary_leftUnitor_hom _)
  | true, (_, false) => IsIsometry.comp
      (IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_hom _)))
      ((U.Lhb lt sums true).unitary' _)
  | true, (_, true) => IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
      (IsIsometry.comp (IsIsometry.whiskerRight ((U.Lhb lt sums true).unitary' _) _)
        (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
          (IsIsometry.comp (IsIsometry.whiskerLeft _ (U.pairJ_isIsometry lt sums))
            (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))))

theorem map_fst_stepColumnJ (g : Γ) (p : Bool × (Word Bool × Bool)) :
    (U.stepColumnJ lt sums g p).map Sigma.fst = [stepTagJ p] := by
  match p with
  | (true, (B, δ)) => rfl
  | (false, (B, false)) => rfl
  | (false, (B, true)) => rfl

/-- **The tags of the central column with `J`** depend only on the number of central letters. -/
theorem map_fst_centralColumnJ : ∀ zs : List Γ, (U.centralColumnJ lt sums zs).map Sigma.fst = tagsJ zs.length
  | [] => rfl
  | g :: zs => by
    rw [centralColumnJ, map_fst_bindColumn]
    simp only [map_fst_stepColumnJ]
    have h := map_fst_centralColumnJ zs
    simp only [tensorColumn, letterColumn, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
      List.flatMap_map, List.length_cons, tagsJ]
    rw [← h]
    simp only [List.map_map, flatMap_singleton_eq_map]
    rfl

end PairSetup

/-! ### The column of one corner -/

variable {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

local notation "dKo" => DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))

namespace PairSetup

variable {Zc : Λ → TargetRanges d}
  (U : PairSetup (Corner.dagger (d := d) (o := o)) (fun l => cmp o (Zc l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (sums : HasOrthSums (Corner.dagger (d := d) (o := o)))
  (Pc : Γ → TargetRanges d)

/-- **The comparison of a product of two restricted remainders at a given reduction**: for an
isometry `g : o P_{A++B} o ⟶ Z_{zs} ⊗ o P_T o` with `T` strictly increasing (`A` the letters of
`i`, `B` those of `l`), an isometric column of `2^{|zs|}` maps into the restricted remainders
followed by words in `D`, whose targets are `blockTagJ T ε_i ε_l` of the tags `tagsJ |zs|`. -/
theorem exists_blockColumnJO (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) {zs T : List Γ}
    (hT : T.Pairwise (· < ·))
    (g : cword o Pc ((remWord i).2 ++ l.1.sort (· ≤ ·)) ⟶ listObj (U.zObj lt) zs ⊗ cword o Pc T)
    (hg : IsIsometry dKo g) :
    ∃ c : List (Σ q : Option (Finset Γ × Bool) × Word Bool,
      rem (U.remObjO lt sums Pc) i ⊗ U.remObjO lt sums Pc l ⟶
        rem (U.remObjO lt sums Pc) q.1 ⊗ real (U.letter lt sums) q.2),
      IsoColumn dKo c ∧ c.map Sigma.fst = (tagsJ zs.length).map (blockTagJ T (remWord i).1 l.2) := by
  obtain ⟨f1, hf1⟩ := U.exists_frontO lt sums Pc i l
  have hsort : T = T.toFinset.sort (· ≤ ·) :=
    ((List.toFinset_sort (· ≤ ·) (hT.imp ne_of_lt)).2 (hT.imp le_of_lt)).symm
  let A := U.Lpow lt sums (remWord i).1
  let B := U.Lpow lt sums l.2
  let PT := cword o Pc T
  let Dl := U.letter lt sums
  let g0 : rem (U.remObjO lt sums Pc) i ⊗ U.remObjO lt sums Pc l ⟶
      A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)) := f1 ≫ A ◁ B ◁ g
  let c1 := tensorColumn (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩]
    (tensorColumn (T := fun _ : Unit => B) [⟨(), 𝟙 B⟩]
      (tensorColumn (U.centralColumnJ lt sums zs) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩]))
  let k : ∀ t : Unit × (Unit × ((Word Bool × Bool) × Unit)),
      List (Σ q : Option (Finset Γ × Bool) × Word Bool,
        A ⊗ (B ⊗ ((real Dl t.2.2.1.1 ⊗ U.Lpow lt sums t.2.2.1.2) ⊗ PT)) ⟶
          rem (U.remObjO lt sums Pc) q.1 ⊗ real Dl q.2) := fun t =>
    [⟨blockTagJ T (remWord i).1 l.2 t.2.2.1,
      A ◁ (α_ _ _ _).inv ≫ A ◁ (U.lColumnJ lt sums l.2 t.2.2.1 ▷ PT) ≫ (α_ _ _ _).inv ≫
        (U.lColumnJ lt sums (remWord i).1 (lTagJ l.2 t.2.2.1) ▷ PT) ≫ (α_ _ _ _).hom ≫
          (U.pairLetters lt sums).crossing (lTagJ (remWord i).1 (lTagJ l.2 t.2.2.1)).1 _ ≫
            (U.Lpow lt sums (lTagJ (remWord i).1 (lTagJ l.2 t.2.2.1)).2 ◁
              eqToHom (congrArg (cword o Pc) hsort)) ▷ _⟩]
  refine ⟨bindColumn (bindColumn (T := fun _ : Unit => A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)))
      [⟨(), g0⟩] fun _ => c1) k, ?_, ?_⟩
  · refine IsoColumn.bind (d := dKo) (IsoColumn.bind (d := dKo) (IsoColumn.single (d := dKo) _ _ ?_)
      fun _ => ?_) fun t => ?_
    · exact IsIsometry.comp hf1 (IsIsometry.whiskerLeft _ (IsIsometry.whiskerLeft _ hg))
    · exact IsoColumn.tensor (d := dKo) (isoColumn_id _) (IsoColumn.tensor (d := dKo) (isoColumn_id _)
        (IsoColumn.tensor (d := dKo) (U.isoColumn_centralColumnJ lt sums zs) (isoColumn_id _)))
    · exact IsoColumn.single (d := dKo) _ _
        (IsIsometry.comp (IsIsometry.whiskerLeft _ (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _)))
          (IsIsometry.comp (IsIsometry.whiskerLeft _ (IsIsometry.whiskerRight (U.lColumnJ_isIsometry lt sums _ _) _))
            (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_inv _ _ _))
              (IsIsometry.comp (IsIsometry.whiskerRight (U.lColumnJ_isIsometry lt sums _ _) _)
                (IsIsometry.comp (IsIsometry.of_unitary (LetterPassages.isUnitary_assoc_hom _ _ _))
                  (IsIsometry.comp (crossing_comp_adjoint (U.pairLetters lt sums) _ _)
                    (IsIsometry.whiskerRight (IsIsometry.whiskerLeft _ (isIsometry_eqToHom _)) _)))))))
  · have e1 : (bindColumn (T := fun _ : Unit => A ⊗ (B ⊗ (listObj (U.zObj lt) zs ⊗ PT)))
        [⟨(), g0⟩] fun _ => c1).map Sigma.fst = c1.map Sigma.fst := by
      rw [map_fst_bindColumn]; simp
    have e2 : c1.map Sigma.fst = (U.centralColumnJ lt sums zs).map (fun x => ((), ((), (x.1, ())))) := by
      show (tensorColumn (T := fun _ : Unit => A) [⟨(), 𝟙 A⟩]
        (tensorColumn (T := fun _ : Unit => B) [⟨(), 𝟙 B⟩]
          (tensorColumn (U.centralColumnJ lt sums zs) (T' := fun _ : Unit => PT) [⟨(), 𝟙 PT⟩]))).map Sigma.fst = _
      unfold tensorColumn
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
        List.map_flatMap]
      induction (U.centralColumnJ lt sums zs) with
      | nil => rfl
      | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih] at *
    have e3 : ∀ t, (k t).map Sigma.fst = [blockTagJ T (remWord i).1 l.2 t.2.2.1] := fun t => rfl
    clear_value k c1 g0
    rw [map_fst_bindColumn, flatMap_sigmaFst_eq _ (fun t => (k t).map Sigma.fst), e1, e2, List.flatMap_map]
    rw [flatMap_eq_map_of _ (fun a => blockTagJ T (remWord i).1 l.2 a.1) (fun a => e3 _),
      ← U.map_fst_centralColumnJ lt sums zs, List.map_map]
    rfl

end PairSetup

end SymPlGH.Decision.Spaces.Pair
