module

public import SymPlGH.Algebra.SuperPoly.SortedProducts

/-!
# Reordering sorted products of even tensors

See Section 15.

A `Factor` is a tensor on a class sequence. Factors are multiplied by concatenation (`Factor.tensor`)
and compared through their sorted embeddings part by part of fixed class parities (`Factor.Rel`). The
sorted embedding of a part of a tensor product is a sum of products of the sorted embeddings of the parts
of the factors (`sortEmbed_parProj_tensor`). Hence the relation is compatible with tensor products,
associative and unital, and exchanging two even factors multiplies every part by the same sign
`(-1)^{Σ_c ε_c k_c l_c}` (`Factor.rel_swap`): the parts of even tensors have `Σ_c π_c = 0`, so
`crossExp_swap` gives a sign independent of the parts. So a permutation of a list of even factors changes
the sorted embedding of their product by a scalar (`exists_rel_of_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2} {ε : C → ZMod 2}

variable (C W) in
/-- A tensor on a class sequence. -/
structure Factor where
  len : ℕ
  col : Fin len → C
  vec : (Fin len → W) → ℂ

variable (C W) in
/-- The unit factor of length zero. -/
def Factor.unit : Factor C W := ⟨0, Fin.elim0, fun _ => 1⟩

/-- The product of two factors: concatenation. -/
def Factor.tensor (F G : Factor C W) : Factor C W :=
  ⟨F.len + G.len, Fin.append F.col G.col, tensorVec F.vec G.vec⟩

variable (cls) in
/-- A factor is supported on its class sequence. -/
def Factor.Supp (F : Factor C W) : Prop := Supported cls F.col F.vec

variable (cls p) in
/-- A factor is even: its tuples have total parity zero. -/
def Factor.Even (F : Factor C W) : Prop := ∀ v, F.vec v ≠ 0 → ∑ c, parZ cls p v c = 0

variable (cls p ε) in
/-- The sorted embedding of the part of class parities `π` of a factor. -/
def Factor.part (F : Factor C W) (π : C → ZMod 2) : FreeSuper (tupleVars cls p ε) :=
  sortEmbed cls p ε F.col (parProj cls p π F.vec)

variable (cls p ε) in
/-- Two factors whose parts have proportional sorted embeddings, with one constant. -/
def Factor.Rel (F G : Factor C W) (c : ℂ) : Prop := ∀ π, F.part cls p ε π = c • G.part cls p ε π

/-- The class counts of an appended colouring are the sums of the class counts. -/
theorem countZ_append {n m : ℕ} (c₁ : Fin n → C) (c₂ : Fin m → C) :
    countZ (Fin.append c₁ c₂) = countZ c₁ + countZ c₂ := by
  funext c
  simp only [countZ, Pi.add_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The tensor product of supported factors is supported. -/
theorem Factor.supp_tensor {F G : Factor C W} (hF : F.Supp cls) (hG : G.Supp cls) :
    (F.tensor G).Supp cls := by
  intro u hu
  simp only [Factor.tensor, tensorVec] at hu
  have h1 := hF _ (left_ne_zero_of_mul hu)
  have h2 := hG _ (right_ne_zero_of_mul hu)
  funext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp only [Factor.tensor, Fin.append_left]; exact congrFun h1 i
  · simp only [Factor.tensor, Fin.append_right]; exact congrFun h2 j

/-- The unit factor is supported. -/
theorem Factor.supp_unit : (Factor.unit C W).Supp cls := fun _ _ => funext fun i => i.elim0

/-- **The parts of a tensor product of factors.** -/
theorem Factor.part_tensor {F G : Factor C W} (hF : F.Supp cls) (hG : G.Supp cls) (π : C → ZMod 2) :
    (F.tensor G).part cls p ε π = ∑ π₁, bitSign (crossExp ε (countZ F.col) π₁ (countZ G.col) (π - π₁)) •
      (F.part cls p ε π₁ * G.part cls p ε (π - π₁)) := by
  simp only [Factor.part, Factor.tensor]
  rw [parProj_tensorVec]
  have hsum : ∀ (s : Finset (C → ZMod 2)) (f : (C → ZMod 2) → (Fin (F.len + G.len) → W) → ℂ),
      sortEmbed cls p ε (Fin.append F.col G.col) (∑ π₁ ∈ s, f π₁) =
        ∑ π₁ ∈ s, sortEmbed cls p ε (Fin.append F.col G.col) (f π₁) := by
    intro s f
    simp [sortEmbed, map_sum]
  rw [hsum]
  refine Finset.sum_congr rfl fun π₁ _ => ?_
  exact sortEmbed_tensor F.col G.col _ _ π₁ (π - π₁) (parProj_support π₁ hF)
    (parProj_support (π - π₁) hG)

/-- The parity parts of a factor sum to its sorted embedding. -/
theorem Factor.sum_part (F : Factor C W) :
    ∑ π, F.part cls p ε π = sortEmbed cls p ε F.col F.vec := by
  simp only [Factor.part, sortEmbed]
  rw [← map_sum, ← map_sum, sum_parProj]

/-- Related factors have proportional sorted embeddings, with the relation's scalar. -/
theorem Factor.Rel.sortEmbed_eq {F G : Factor C W} {c : ℂ} (h : F.Rel cls p ε G c) :
    sortEmbed cls p ε F.col F.vec = c • sortEmbed cls p ε G.col G.vec := by
  rw [← F.sum_part, ← G.sum_part, Finset.smul_sum]
  exact Finset.sum_congr rfl fun π _ => h π

/-- The scalar relation between factors is transitive, with the scalars multiplying. -/
theorem Factor.Rel.trans {F G H : Factor C W} {c d : ℂ} (h₁ : F.Rel cls p ε G c)
    (h₂ : G.Rel cls p ε H d) : F.Rel cls p ε H (c * d) := fun π => by
  rw [h₁ π, h₂ π, smul_smul]

/-- Every factor is related to itself with scalar one. -/
theorem Factor.Rel.refl (F : Factor C W) : F.Rel cls p ε F 1 := fun _ => (one_smul _ _).symm

/-- **Products respect the relation**, for factors with equal class counts. -/
theorem Factor.Rel.tensor {F F' G G' : Factor C W} {c d : ℂ} (hF : F.Supp cls) (hF' : F'.Supp cls)
    (hG : G.Supp cls) (hG' : G'.Supp cls) (hkF : countZ F.col = countZ F'.col)
    (hkG : countZ G.col = countZ G'.col) (h₁ : F.Rel cls p ε F' c) (h₂ : G.Rel cls p ε G' d) :
    (F.tensor G).Rel cls p ε (F'.tensor G') (c * d) := fun π => by
  rw [Factor.part_tensor hF hG, Factor.part_tensor hF' hG', Finset.smul_sum]
  refine Finset.sum_congr rfl fun π₁ _ => ?_
  rw [h₁ π₁, h₂ (π - π₁), hkF, hkG, smul_mul_smul_comm, smul_comm]

/-! ### Units, associativity and exchange -/

/-- The cross exponent vanishes when its first pair of arguments is zero. -/
theorem crossExp_zero_left (k π : C → ZMod 2) : crossExp ε 0 0 k π = 0 := by
  simp [crossExp]

/-- The empty colouring has zero class counts. -/
theorem countZ_elim0 : countZ (Fin.elim0 : Fin 0 → C) = 0 := by
  funext c; simp [countZ]

/-- The embedding of a tensor with no positions is its value times the unit. -/
theorem embed_zero (x : (Fin 0 → W) → ℂ) :
    embed cls p ε 0 x = x default • (1 : FreeSuper (tupleVars cls p ε)) := by
  simp only [embed, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique]
  congr 1
  simp [twistExp, tupleMono]

/-- The part of the unit factor of parity `π` is one for `π = 0` and zero otherwise. -/
theorem Factor.part_unit (π : C → ZMod 2) :
    (Factor.unit C W).part cls p ε π = if π = 0 then 1 else 0 := by
  have hmono : Monotone (Fin.elim0 : Fin 0 → C) := fun i => i.elim0
  simp only [Factor.part, Factor.unit]
  rw [sortEmbed_of_monotone hmono, embed_zero]
  have hp : parZ cls p (default : Fin 0 → W) = 0 := by funext c; simp [parZ]
  simp only [parProj, hp]
  by_cases h : π = 0
  · simp [h]
  · simp [Ne.symm h, h]

/-- Tensoring a supported factor with the unit on the left gives a factor related to it with sign
    one. -/
theorem Factor.rel_unit_tensor {F : Factor C W} (hF : F.Supp cls) :
    ((Factor.unit C W).tensor F).Rel cls p ε F 1 := fun π => by
  rw [Factor.part_tensor Factor.supp_unit hF, Finset.sum_eq_single 0]
  · rw [Factor.part_unit]
    simp [Factor.unit, countZ_elim0, crossExp_zero_left]
  · intro π₁ _ h
    simp [Factor.part_unit, h]
  · simp

/-- The colour counts of a tensor product of factors add. -/
theorem Factor.countZ_tensor (F G : Factor C W) :
    countZ (F.tensor G).col = countZ F.col + countZ G.col := countZ_append F.col G.col

/-- **Associativity of the product of factors.** -/
theorem Factor.rel_assoc {F G H : Factor C W} (hF : F.Supp cls) (hG : G.Supp cls) (hH : H.Supp cls) :
    ((F.tensor G).tensor H).Rel cls p ε (F.tensor (G.tensor H)) 1 := fun π => by
  rw [one_smul, Factor.part_tensor (Factor.supp_tensor hF hG) hH,
    Factor.part_tensor hF (Factor.supp_tensor hG hH)]
  simp only [Factor.part_tensor hF hG, Factor.part_tensor hG hH, Factor.countZ_tensor,
    Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π₂ _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft π₂)]
  refine Finset.sum_congr rfl fun π₃ _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [smul_mul_assoc, smul_smul, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  swap
  · rw [show π₂ + π₃ - π₂ = π₃ by ring, show π - π₂ - π₃ = π - (π₂ + π₃) by ring]
  · rw [← bitSign_add, ← bitSign_add]
    congr 1
    have e1 := crossExp_add_left (ε := ε) (countZ F.col) π₂ (countZ G.col) π₃ (countZ H.col)
      (π - (π₂ + π₃))
    have e2 := crossExp_add_right (ε := ε) (countZ F.col) π₂ (countZ G.col) π₃ (countZ H.col)
      (π - (π₂ + π₃))
    rw [show π - π₂ = π₃ + (π - (π₂ + π₃)) by ring, e2, show π₂ + π₃ - π₂ = π₃ by ring, e1,
      show π₃ + (π - (π₂ + π₃)) - π₃ = π - (π₂ + π₃) by ring]
    ring

/-- The twisted degree of a tuple is the sum over classes of its class parities plus the class
    twists times the class counts. -/
theorem tupleDeg_eq {n : ℕ} (v : Fin n → W) :
    tupleDeg cls p ε v = ∑ c, (parZ cls p v c + ε c * countZ (fun i => cls (v i)) c) := by
  unfold tupleDeg parZ countZ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp

/-- **Parts of factors supercommute.** -/
theorem Factor.part_comm {F G : Factor C W} (hF : F.Supp cls) (hG : G.Supp cls)
    (π π' : C → ZMod 2) :
    F.part cls p ε π * G.part cls p ε π' =
      bitSign ((∑ c, (π c + ε c * countZ F.col c)) * (∑ c, (π' c + ε c * countZ G.col c))) •
        (G.part cls p ε π' * F.part cls p ε π) := by
  have hdeg : ∀ (H : Factor C W), H.Supp cls → ∀ (ρ : C → ZMod 2) w,
      permVec p (lexSort H.col) (parProj cls p ρ H.vec) w ≠ 0 →
        tupleDeg cls p ε w = ∑ c, (ρ c + ε c * countZ H.col c) := by
    intro H hH ρ w hw
    obtain ⟨h1, h2⟩ := permVec_support (parProj_support ρ hH) (lexSort H.col) w hw
    rw [tupleDeg_eq, h1, h2, countZ_perm]
  exact embed_comm _ _ _ _ (hdeg F hF π) (hdeg G hG π')

/-- The part of an even factor of odd total parity vanishes. -/
theorem Factor.part_eq_zero_of_even {F : Factor C W} (hF : F.Even cls p) {π : C → ZMod 2}
    (hπ : ∑ c, π c ≠ 0) : F.part cls p ε π = 0 := by
  have : parProj cls p π F.vec = 0 := by
    funext v
    simp only [parProj, Pi.zero_apply]
    split_ifs with h
    · by_contra hv
      exact hπ (by rw [← h]; exact hF v hv)
    · rfl
  simp [Factor.part, this, sortEmbed]

/-- **Exchanging two even factors.** -/
theorem Factor.rel_swap {a b R : Factor C W} (ha : a.Supp cls) (hb : b.Supp cls) (hR : R.Supp cls)
    (hae : a.Even cls p) (hbe : b.Even cls p) :
    (a.tensor (b.tensor R)).Rel cls p ε (b.tensor (a.tensor R))
      (bitSign (∑ c, ε c * countZ a.col c * countZ b.col c)) := fun π => by
  rw [Factor.part_tensor ha (Factor.supp_tensor hb hR), Factor.part_tensor hb (Factor.supp_tensor ha hR)]
  simp only [Factor.part_tensor hb hR, Factor.part_tensor ha hR, Factor.countZ_tensor,
    Finset.mul_sum, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_congr rfl fun π₂ _ => ?_
  by_cases h1 : ∑ c, π₁ c = 0
  swap
  · simp [Factor.part_eq_zero_of_even hae h1]
  by_cases h2 : ∑ c, π₂ c = 0
  swap
  · simp [Factor.part_eq_zero_of_even hbe h2]
  rw [show π - π₂ - π₁ = π - π₁ - π₂ by ring]
  rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    Factor.part_comm hb ha π₂ π₁, smul_mul_assoc, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [← bitSign_add]
  congr 1
  have e1 := crossExp_add_right (ε := ε) (countZ a.col) π₁ (countZ b.col) π₂ (countZ R.col)
    (π - π₁ - π₂)
  have e2 := crossExp_add_right (ε := ε) (countZ b.col) π₂ (countZ a.col) π₁ (countZ R.col)
    (π - π₁ - π₂)
  have hs := crossExp_swap (ε := ε) (countZ b.col) π₂ (countZ a.col) π₁
  rw [show π₂ + (π - π₁ - π₂) = π - π₁ by ring] at e1
  rw [show π₁ + (π - π₁ - π₂) = π - π₂ by ring] at e2
  rw [h1, h2, zero_mul, zero_add] at hs
  have h2' : (2 : ZMod 2) = 0 := by decide
  have hcomm : (∑ c, ε c * countZ b.col c * countZ a.col c) = ∑ c, ε c * countZ a.col c * countZ b.col c :=
    Finset.sum_congr rfl fun c _ => by ring
  rw [hcomm] at hs
  linear_combination e1 - e2 - hs + (crossExp ε (countZ a.col) π₁ (countZ b.col) π₂ -
    ∑ c, ε c * countZ a.col c * countZ b.col c) * h2'

/-! ### Lists of factors -/

variable (C W) in
/-- The product of a list of factors, nested to the right and closed by the unit. -/
def nestedF : List (Factor C W) → Factor C W
  | [] => Factor.unit C W
  | F :: l => F.tensor (nestedF l)

/-- The nested product of supported factors is supported. -/
theorem nestedF_supp : ∀ {l : List (Factor C W)}, (∀ F ∈ l, F.Supp cls) → (nestedF C W l).Supp cls
  | [], _ => Factor.supp_unit
  | F :: _, h => Factor.supp_tensor (h F (List.mem_cons_self ..))
      (nestedF_supp fun G hG => h G (List.mem_cons_of_mem _ hG))

/-- The colour counts of a nested product are the sum of the colour counts of the factors. -/
theorem countZ_nestedF (l : List (Factor C W)) :
    countZ (nestedF C W l).col = (l.map fun F => countZ F.col).sum := by
  induction l with
  | nil => exact countZ_elim0
  | cons F l ih => rw [nestedF, Factor.countZ_tensor, ih, List.map_cons, List.sum_cons]

/-- **A permutation of a list of even factors multiplies the sorted embedding of their product by a
scalar**, part by part. -/
theorem exists_rel_of_perm {l l' : List (Factor C W)} (h : l.Perm l')
    (hl : ∀ F ∈ l, F.Supp cls ∧ F.Even cls p) : ∃ c, (nestedF C W l).Rel cls p ε (nestedF C W l') c := by
  induction h with
  | nil => exact ⟨1, Factor.Rel.refl _⟩
  | @cons F l₁ l₂ h ih =>
    obtain ⟨c, hc⟩ := ih fun G hG => hl G (List.mem_cons_of_mem _ hG)
    have hF := (hl F (List.mem_cons_self ..)).1
    have hsupp : ∀ G ∈ l₁, G.Supp cls := fun G hG => (hl G (List.mem_cons_of_mem _ hG)).1
    refine ⟨1 * c, Factor.Rel.tensor hF hF (nestedF_supp hsupp)
      (nestedF_supp fun G hG => hsupp G (h.mem_iff.mpr hG)) rfl ?_ (Factor.Rel.refl F) hc⟩
    rw [countZ_nestedF, countZ_nestedF]
    exact (h.map _).sum_eq
  | swap F G l =>
    have hG := hl G (List.mem_cons_self ..)
    have hF := hl F (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hR := nestedF_supp (l := l) fun H hH =>
      (hl H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hH))).1
    exact ⟨_, Factor.rel_swap hG.1 hF.1 hR hG.2 hF.2⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁ hl
    obtain ⟨d, hd⟩ := ih₂ fun G hG => hl G (h₁.mem_iff.mpr hG)
    exact ⟨c * d, hc.trans hd⟩

/-- The product of two products of lists is the product of the concatenated list. -/
theorem rel_nestedF_append {l₁ l₂ : List (Factor C W)} (h₁ : ∀ F ∈ l₁, F.Supp cls)
    (h₂ : ∀ F ∈ l₂, F.Supp cls) :
    ((nestedF C W l₁).tensor (nestedF C W l₂)).Rel cls p ε (nestedF C W (l₁ ++ l₂)) 1 := by
  induction l₁ with
  | nil => exact Factor.rel_unit_tensor (nestedF_supp h₂)
  | cons F l₁ ih =>
    have hF := h₁ F (List.mem_cons_self ..)
    have h₁' : ∀ G ∈ l₁, G.Supp cls := fun G hG => h₁ G (List.mem_cons_of_mem _ hG)
    have hassoc := Factor.rel_assoc (p := p) (ε := ε) hF (nestedF_supp h₁') (nestedF_supp h₂)
    have hcongr := Factor.Rel.tensor (p := p) (ε := ε) hF hF
      (Factor.supp_tensor (nestedF_supp h₁') (nestedF_supp h₂))
      (nestedF_supp (l := l₁ ++ l₂) fun G hG => by
        rcases List.mem_append.mp hG with h | h
        · exact h₁' G h
        · exact h₂ G h) rfl
      (by rw [Factor.countZ_tensor, countZ_nestedF, countZ_nestedF, countZ_nestedF, List.map_append,
        List.sum_append]) (Factor.Rel.refl F) (ih h₁')
    have := hassoc.trans hcongr
    rw [one_mul, one_mul] at this
    exact this

end SymPlGH.Algebra.SuperPoly
