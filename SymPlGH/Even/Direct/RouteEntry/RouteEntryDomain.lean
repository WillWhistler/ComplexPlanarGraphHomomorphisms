module

public import SymPlGH.Even.Direct.RecordTextVariables

/-!
# The domain of the entry of the record at the lifts

Lemmas 14.34, 14.36 and 14.37 (membership in `Z_*` is checked, and the entry is zero outside it).
The record of the text at the lifts is a sum over the labellings of the expansion that are
consistent at the lifts and read the tuple of labels of the variables. A labelling reads at every occurrence variable a
member and at every start variable a slot of its letter, and a consistent one carries the identity at every
occurrence whose coupon is natural at the right lift of the occurrence. The domain of the entry (`RouteDom`) is the
set of tuples with these three properties: one label per variable (`CExpr.varKinds`), every label decoding at the kind
of its variable (`LabelDecodesL`, the letter of a start variable having `readers a` slots at every lift), and the label
of every occurrence natural at its right lift the identity. The right lift of every occurrence is read off the
expression from the root lift `1` (`CExpr.occLifts`): a composite keeps the right lift for both arms, and in a tensor
product the first arm is read at the right lift after the output of the second arm. This is one instance of the reading
of states moved by the words (`CExpr.occAt`, `CExpr.occLifts_eq_occAt`); the classes of the component of the exterior
pair (Section 14) are another.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

namespace CExpr

/-- **The occurrences of the variables read from a state moved by the words**: at every variable of a compressed
expression read at the state `β`, the coupon of an occurrence variable with the state at its occurrence, nothing at a
start variable; a composite keeps the state for both arms, and in a tensor product the first arm is read at the state
`act g β` moved by the output of the second arm `g`. The right lifts (`occLifts`) and the classes of the component of
the exterior pair (Section 14, by applying the class functions along a walk) are two instances. -/
def occAt {B : Type} (act : CExpr S → B → B) : B → CExpr S → List (Option (Fin S.coupons × B))
  | β, .occ k => [some (k, β)]
  | _, .read _ => [none]
  | _, .table _ _ _ => []
  | _, .identity _ => []
  | _, .cup _ => []
  | _, .cap _ => []
  | _, .select ls => ls.map fun _ => none
  | β, .comp f g => occAt act β f ++ occAt act β g
  | β, .tensor f g => occAt act (act g β) f ++ occAt act β g

section Action

variable {B : Type} (act : CExpr S → B → B)

/-- Every variable has an entry. -/
theorem length_occAt : ∀ (β : B) (c : CExpr S), (occAt act β c).length = (varKinds c).length
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .table _ _ _ => rfl
  | _, .identity _ => rfl
  | _, .cup _ => rfl
  | _, .cap _ => rfl
  | _, .select ls => by simp [occAt, varKinds]
  | β, .comp f g => by
      simp only [occAt, varKinds, List.length_append, length_occAt β f, length_occAt β g]
  | β, .tensor f g => by
      simp only [occAt, varKinds, List.length_append, length_occAt (act g β) f, length_occAt β g]

/-- The entry of a variable is an occurrence exactly at the occurrence variables. -/
theorem occAt_isSome : ∀ (β : B) (c : CExpr S) (j : ℕ) (o : Option (Fin S.coupons × B)),
    (occAt act β c)[j]? = some o → ((varKinds c)[j]? = some none ↔ o.isSome)
  | β, .occ _, j, o, h => by
      rcases j with _ | j
      · simp only [occAt, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simp [varKinds]
      · simp [occAt] at h
  | _, .read _, j, o, h => by
      rcases j with _ | j
      · simp only [occAt, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simp [varKinds]
      · simp [occAt] at h
  | _, .table _ _ _, _, _, h => by simp [occAt] at h
  | _, .identity _, _, _, h => by simp [occAt] at h
  | _, .cup _, _, _, h => by simp [occAt] at h
  | _, .cap _, _, _, h => by simp [occAt] at h
  | _, .select ls, j, o, h => by
      simp only [occAt, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      simp [varKinds, List.getElem?_map, ha]
  | β, .comp f g, j, o, h => by
      simp only [occAt, varKinds] at h ⊢
      by_cases hj : j < (occAt act β f).length
      · rw [List.getElem?_append_left hj] at h
        rw [List.getElem?_append_left (by rwa [← length_occAt act β f])]
        exact occAt_isSome β f j o h
      · rw [List.getElem?_append_right (by omega)] at h
        rw [List.getElem?_append_right (by rw [← length_occAt act β f]; omega), ← length_occAt act β f]
        exact occAt_isSome β g _ o h
  | β, .tensor f g, j, o, h => by
      simp only [occAt, varKinds] at h ⊢
      by_cases hj : j < (occAt act (act g β) f).length
      · rw [List.getElem?_append_left hj] at h
        rw [List.getElem?_append_left (by rwa [← length_occAt act (act g β) f])]
        exact occAt_isSome _ f j o h
      · rw [List.getElem?_append_right (by omega)] at h
        rw [List.getElem?_append_right (by rw [← length_occAt act (act g β) f]; omega),
          ← length_occAt act (act g β) f]
        exact occAt_isSome β g _ o h

/-- **Every occurrence variable has an occurrence entry.** -/
theorem exists_occAt_of_varKinds (β : B) (c : CExpr S) {j : ℕ} (hj : (varKinds c)[j]? = some none) :
    ∃ k b, (occAt act β c)[j]? = some (some (k, b)) := by
  have hlt : j < (occAt act β c).length := by
    rw [length_occAt]
    exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨o, ho⟩ : ∃ o, (occAt act β c)[j]? = some o := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨⟨k, b⟩, rfl⟩ := Option.isSome_iff_exists.mp ((occAt_isSome act β c j o ho).mp hj)
  exact ⟨k, b, ho⟩

/-- **The coupons of the occurrences do not depend on the action or on the state at the root.** -/
theorem map_fst_occAt {B' : Type} (act' : CExpr S → B' → B') :
    ∀ (β : B) (β' : B') (c : CExpr S),
      (occAt act β c).map (Option.map Prod.fst) = (occAt act' β' c).map (Option.map Prod.fst)
  | _, _, .occ _ => rfl
  | _, _, .read _ => rfl
  | _, _, .table _ _ _ => rfl
  | _, _, .identity _ => rfl
  | _, _, .cup _ => rfl
  | _, _, .cap _ => rfl
  | _, _, .select ls => by simp [occAt]
  | β, β', .comp f g => by
      simp only [occAt, List.map_append, map_fst_occAt act' β β' f, map_fst_occAt act' β β' g]
  | β, β', .tensor f g => by
      simp only [occAt, List.map_append, map_fst_occAt act' (act g β) (act' g β') f, map_fst_occAt act' β β' g]

/-- Two readings carry the same coupon at every occurrence variable. -/
theorem occAt_coupon_eq {B' : Type} (act' : CExpr S → B' → B') (β : B) (β' : B') (c : CExpr S) {j : ℕ}
    {k k' : Fin S.coupons} {b : B} {b' : B'} (h : (occAt act β c)[j]? = some (some (k, b)))
    (h' : (occAt act' β' c)[j]? = some (some (k', b'))) : k = k' := by
  have e := congrArg (fun l => l[j]?) (map_fst_occAt act act' β β' c)
  simp only [List.getElem?_map, h, h', Option.map_some] at e
  exact Option.some.inj (Option.some.inj e)

end Action

/-- **The occurrences of the variables at the lifts**: at every variable of a compressed expression read at the right
lift `ρ`, the coupon of an occurrence variable with the right lift of its occurrence, nothing at a start variable; a
composite keeps the right lift for both arms, and in a tensor product the first arm is read at the right lift after
the output of the second arm, `outP` being the permutation of the output word. -/
def occLifts (outP : CExpr S → H) : H → CExpr S → List (Option (Fin S.coupons × H))
  | ρ, .occ k => [some (k, ρ)]
  | _, .read _ => [none]
  | _, .table _ _ _ => []
  | _, .identity _ => []
  | _, .cup _ => []
  | _, .cap _ => []
  | _, .select ls => ls.map fun _ => none
  | ρ, .comp f g => occLifts outP ρ f ++ occLifts outP ρ g
  | ρ, .tensor f g => occLifts outP ((outP g)⁻¹ * ρ) f ++ occLifts outP ρ g

/-- **The right lifts are the reading of the states moved by the words**, a word moving a right lift to the right lift
before it by the inverse of its permutation. -/
theorem occLifts_eq_occAt (outP : CExpr S → H) : ∀ (ρ : H) (c : CExpr S),
    occLifts outP ρ c = occAt (fun g ρ => (outP g)⁻¹ * ρ) ρ c
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .table _ _ _ => rfl
  | _, .identity _ => rfl
  | _, .cup _ => rfl
  | _, .cap _ => rfl
  | _, .select _ => rfl
  | ρ, .comp f g => by
      simp only [occLifts, occAt, occLifts_eq_occAt outP ρ f, occLifts_eq_occAt outP ρ g]
  | ρ, .tensor f g => by
      simp only [occLifts, occAt, occLifts_eq_occAt outP ((outP g)⁻¹ * ρ) f, occLifts_eq_occAt outP ρ g]

/-- Every variable has an entry. -/
theorem length_occLifts (outP : CExpr S → H) : ∀ (ρ : H) (c : CExpr S),
    (occLifts outP ρ c).length = (varKinds c).length := fun ρ c => by
  rw [occLifts_eq_occAt]
  exact length_occAt _ ρ c

/-- The entry of a variable is an occurrence exactly at the occurrence variables. -/
theorem occLifts_isSome (outP : CExpr S → H) : ∀ (ρ : H) (c : CExpr S) (j : ℕ) (o : Option (Fin S.coupons × H)),
    (occLifts outP ρ c)[j]? = some o → ((varKinds c)[j]? = some none ↔ o.isSome) := fun ρ c j o h => by
  rw [occLifts_eq_occAt] at h
  exact occAt_isSome _ ρ c j o h

end CExpr

variable {d : ℕ} {G : Type}

/-- **A label decodes at the kind of its variable at the lifts**: the code of a member at an occurrence variable, a
slot of the letter at a start variable, the letter `a` having `readers a` slots at every lift. -/
def LabelDecodesL (readers : Fin n → ℕ) (code : G ↪ Fin d) : Option (Fin n) → Fin d → Prop
  | none, t => ∃ g, code g = t
  | some a, t => t.val < readers a

/-- **The domain of the entry at the lifts** (Lemmas 14.36 and 14.37): the tuple has one label per variable of the
text, every label decodes at the kind of its variable, and the label of every occurrence whose coupon is natural at
the right lift of the occurrence, read from the root lift `1`, is the code of the identity. -/
def RouteDom [One G] (readers : Fin n → ℕ) (code : G ↪ Fin d) (natural : Fin S.coupons → H → Prop)
    (outP : CExpr S → H) (c : CExpr S) (y : List (Fin d)) : Prop :=
  y.length = (CExpr.varKinds c).length ∧
    (∀ (j : ℕ) (k : Option (Fin n)) (t : Fin d), (CExpr.varKinds c)[j]? = some k → y[j]? = some t →
      LabelDecodesL readers code k t) ∧
    ∀ (j : ℕ) (k : Fin S.coupons) (ρ : H), (CExpr.occLifts outP 1 c)[j]? = some (some (k, ρ)) → natural k ρ →
      y[j]? = some (code 1)

end SymPlGH.Record.Direct
