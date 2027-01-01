module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.LabelledPhase

/-!
# The labelled integrand is quadratic on its support coset

See Lemma 10.8.

The support of the integrand, read on coordinate assignments, is the coset `a₀ + labK` of the
assignments whose blocks lie in their supports (`mem_support_iff_sub`). On it the integrand is the
sign of the reorderings times the coset-quadratic coordinates of the first list and the conjugated
ones of the second (`readValue_on_support`). Relative to `a₀`, each coordinate is a root-quadratic
function times a character of the block coordinates; the parities are affine in the coordinates by
`TerminalForm.parity_affine`, so the sign has additive second difference. Hence the integrand is an
easy mark (`lab_easy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Core SymPlGH.Algorithm.Pfaffian
open PlanarCounting.Statement (ExactFieldPresentation)
open Koszul
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {spinors : SpinorList L S}
  (nf : TerminalForm spinors) {u : List (Fin S.types)} {A B : List (Block spinors.size)}

/-- The data of the blocks when the support is nonempty. -/
theorem exists_labData_of_supp {k : Fin spinors.size} (hk : ∀ f ∈ spinors.sites k, nf.paired f = false)
    {v : Fin ((spinors.sites k).length * labWidth nf) → ZMod nf.modulus} (hv : v ∈ labSupp nf k) :
    Nonempty (LabData nf k) := by
  rcases zero_or_labData nf hk with hz | hd
  · obtain ⟨ℓ, _, _, hne⟩ := hv
    exact absurd (hz ℓ) hne
  · exact hd

section Support

variable (hl : LabelledBlocks nf (u, A, B))
  (dat : ∀ β ∈ A ++ B, LabData nf β.1)

include hl in
/-- **The direction subgroup of the support.** -/
def labK : AddSubgroup (Fin (u.length * labWidth nf) → ZMod nf.modulus) where
  carrier := {k | ∀ β (hβ : β ∈ A ++ B),
    blockSlice nf β.2 (spinors.sites β.1).length k ∈ labH nf (hl β hβ) (dat β hβ)}
  zero_mem' := fun β hβ => by rw [map_zero]; exact AddSubgroup.zero_mem _
  add_mem' := fun {a b} ha hb β hβ => by rw [map_add]; exact AddSubgroup.add_mem _ (ha β hβ) (hb β hβ)
  neg_mem' := fun {a} ha β hβ => by rw [map_neg]; exact AddSubgroup.neg_mem _ (ha β hβ)

/-- Given one point of the support, a vector lies in the support exactly when its difference lies
    in the kernel. -/
theorem mem_support_iff_sub {a₀ : Fin (u.length * labWidth nf) → ZMod nf.modulus}
    (h₀ : ∀ β ∈ A ++ B, blockSlice nf β.2 (spinors.sites β.1).length a₀ ∈ labSupp nf β.1)
    (a : Fin (u.length * labWidth nf) → ZMod nf.modulus) :
    (∀ β ∈ A ++ B, blockSlice nf β.2 (spinors.sites β.1).length a ∈ labSupp nf β.1) ↔
      a - a₀ ∈ labK nf hl dat := by
  constructor
  · intro h β hβ
    rw [map_sub, ← mem_labSupp_iff_sub nf (hl β hβ) (dat β hβ) (h₀ β hβ)]
    exact h β hβ
  · intro h β hβ
    have := h β hβ
    rw [map_sub, ← mem_labSupp_iff_sub nf (hl β hβ) (dat β hβ) (h₀ β hβ)] at this
    exact this

end Support

/-! ### Additive second differences -/

/-- The second difference of `f` is additive in its first argument. -/
def AddSecond {G : Type*} [AddCommGroup G] (f : G → ZMod 2) : Prop :=
  ∀ x y z, secondDiff f (x + y) z = secondDiff f x z + secondDiff f y z

section AddSecond

variable {G : Type*} [AddCommGroup G]

/-- Functions with additive second difference are closed under sums. -/
theorem addSecond_add {f g : G → ZMod 2} (hf : AddSecond f) (hg : AddSecond g) :
    AddSecond (fun k => f k + g k) := by
  intro x y z
  have h1 := hf x y z
  have h2 := hg x y z
  unfold secondDiff at h1 h2 ⊢
  linear_combination h1 + h2

/-- The zero function has additive second difference. -/
theorem addSecond_zero : AddSecond (fun _ : G => (0 : ZMod 2)) := by
  intro x y z; simp [secondDiff]

/-- Functions with additive second difference are closed under finite sums. -/
theorem addSecond_sum {ι : Type*} (s : Finset ι) (F : ι → G → ZMod 2) (h : ∀ i ∈ s, AddSecond (F i)) :
    AddSecond (fun k => ∑ i ∈ s, F i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (addSecond_zero (G := G))
  | @insert i s hi ih =>
    have := addSecond_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using this

/-- A function with additive second difference stays so when switched off by a condition. -/
theorem addSecond_ite (c : Prop) [Decidable c] {f : G → ZMod 2} (hf : AddSecond f) :
    AddSecond (fun k => if c then f k else 0) := by
  by_cases h : c
  · simpa [h] using hf
  · simpa [h] using (addSecond_zero (G := G))

/-- The product of two affine functions has additive second difference. -/
theorem addSecond_mul_affine {P Q : G → ZMod 2} (hP : ∀ x y, secondDiff P x y = 0)
    (hQ : ∀ x y, secondDiff Q x y = 0) : AddSecond (fun k => P k * Q k) := by
  intro x y z
  rw [secondDiff_prod_affine P Q hP hQ, secondDiff_prod_affine P Q hP hQ,
    secondDiff_prod_affine P Q hP hQ]
  have ep : P (x + y) - P 0 = (P x - P 0) + (P y - P 0) := by
    have := hP x y; unfold secondDiff at this; linear_combination this
  have eq : Q (x + y) - Q 0 = (Q x - Q 0) + (Q y - Q 0) := by
    have := hQ x y; unfold secondDiff at this; linear_combination this
  rw [ep, eq]
  ring

/-- The Koszul exponent of affine parities has additive second difference. -/
theorem addSecond_kz (P : ℕ → G → ZMod 2) (hP : ∀ p x y, secondDiff (P p) x y = 0) (l : List ℕ) :
    AddSecond (fun k => kz (fun p => P p k) l) := by
  have e : (fun k => kz (fun p => P p k) l) = fun k => ∑ a : Fin l.length, ∑ b : Fin l.length,
      if a < b ∧ l[b] < l[a] then P l[a] k * P l[b] k else 0 := by
    funext k; exact Koszul.kz_eq_sum _ l
  rw [e]
  exact addSecond_sum _ _ fun a _ => addSecond_sum _ _ fun b _ =>
    addSecond_ite _ (addSecond_mul_affine (hP _) (hP _))

end AddSecond

/-! ### The parity of a position is affine on the support -/

/-- The sign character `z ↦ (M/2) z` from `ZMod 2` to `ZMod M`. -/
def labIota : ZMod 2 →+ ZMod nf.modulus where
  toFun z := ((nf.modulus / 2 : ℕ) : ZMod nf.modulus) * (z.val : ZMod nf.modulus)
  map_zero' := by simp
  map_add' a b := by
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · simp
    · simp
    · simp
    · rw [zmod2_one_add_one]
      have h2 : (nf.modulus / 2 : ℕ) + (nf.modulus / 2 : ℕ) = nf.modulus := by
        have := Nat.div_mul_cancel nf.modulus_even; omega
      have : ((nf.modulus / 2 : ℕ) : ZMod nf.modulus) + ((nf.modulus / 2 : ℕ) : ZMod nf.modulus) = 0 := by
        rw [← Nat.cast_add, h2, ZMod.natCast_self]
      simp only [ZMod.val_zero, ZMod.val_one, Nat.cast_zero, mul_zero, Nat.cast_one, mul_one]
      exact this.symm

/-- The embedding of `ZMod 2` sends one to half the modulus. -/
theorem labIota_one : labIota nf 1 = ((nf.modulus / 2 : ℕ) : ZMod nf.modulus) := by
  show _ * ((1 : ℕ) : ZMod nf.modulus) = _
  simp

/-- The embedding of `ZMod 2` sends zero to zero. -/
theorem labIota_zero' : labIota nf 0 = 0 := map_zero _

/-- The embedding of `ZMod 2` into the modulus is injective. -/
theorem labIota_injective : Function.Injective (labIota nf) := by
  intro a b h
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · exfalso
    have hM := modulus_two_le nf
    have : ((nf.modulus / 2 : ℕ) : ZMod nf.modulus) = 0 := by
      rw [← labIota_one nf, ← h, labIota_zero']
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    have := Nat.div_lt_self (by omega : 0 < nf.modulus) (by omega : 1 < 2)
    omega
  · exfalso
    have hM := modulus_two_le nf
    have : ((nf.modulus / 2 : ℕ) : ZMod nf.modulus) = 0 := by
      rw [← labIota_one nf, h, labIota_zero']
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    have := Nat.div_lt_self (by omega : 0 < nf.modulus) (by omega : 1 < 2)
    omega
  · rfl

/-- A function whose embedding is affine has zero second difference. -/
theorem secondDiff_eq_zero_of_iota {G : Type*} [AddCommGroup G] (P : G → ZMod 2) (c : ZMod nf.modulus)
    (g : G →+ ZMod nf.modulus) (h : ∀ k, labIota nf (P k) = c + g k) (x y : G) :
    secondDiff P x y = 0 := by
  apply labIota_injective nf
  rw [map_zero]
  unfold secondDiff
  rw [map_add, map_sub, map_sub, h, h, h, h, map_add, map_zero]
  ring

/-- On the support, the coordinates of the decoded letters are the entries of the coordinate
    vector. -/
theorem coord_on_support (hu : AllLabelled nf u) (a : Fin (u.length * labWidth nf) → ZMod nf.modulus)
    (hval : lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) = true)
    {p : ℕ} (hp : p < u.length) {i : ℕ} (hi : i < nf.rank u[p]) :
    nf.coord u[p] ((decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)).getD p 0) ⟨i, hi⟩ =
      a ⟨p * labWidth nf + i, by
        have hiR : i < labWidth nf := lt_of_lt_of_le hi (rank_le_labWidth nf _)
        calc p * labWidth nf + i < p * labWidth nf + labWidth nf := by omega
          _ = (p + 1) * labWidth nf := by ring
          _ ≤ u.length * labWidth nf := Nat.mul_le_mul_right _ hp⟩ := by
  have hiR : i < labWidth nf := lt_of_lt_of_le hi (rank_le_labWidth nf _)
  conv_rhs => rw [← labEncode_decode nf hu a hval]
  rw [labEncode_apply nf _ _ hp hiR rfl]
  simp [labVec, hi]

/-- **The parity of a position is affine in the coordinates on valid assignments.** -/
theorem parL_iota (hu : AllLabelled nf u) (p : ℕ) :
    ∃ (c : ZMod nf.modulus) (g : (Fin (u.length * labWidth nf) → ZMod nf.modulus) →+ ZMod nf.modulus),
      ∀ a, lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) = true →
        labIota nf (parL u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) p) = c + g a := by
  by_cases hp : p < u.length
  · have hf := hu _ (List.getElem_mem hp)
    obtain ⟨e, c, he⟩ := nf.parity_affine u[p] hf
    have hbound : ∀ i : Fin (nf.rank u[p]), p * labWidth nf + i.val < u.length * labWidth nf := by
      intro i
      have hiR : i.val < labWidth nf := lt_of_lt_of_le i.isLt (rank_le_labWidth nf _)
      calc p * labWidth nf + i.val < p * labWidth nf + labWidth nf := by omega
        _ = (p + 1) * labWidth nf := by ring
        _ ≤ u.length * labWidth nf := Nat.mul_le_mul_right _ hp
    let g : (Fin (u.length * labWidth nf) → ZMod nf.modulus) →+ ZMod nf.modulus :=
      { toFun := fun a => ∑ i : Fin (nf.rank u[p]), e i * a ⟨p * labWidth nf + i.val, hbound i⟩
        map_zero' := by simp
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib] }
    refine ⟨c, g, fun a hval => ?_⟩
    have hyp := (lettersValid_iff u _).mp hval p hp
    have hpar : parL u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) p =
        S.parity u[p] ((decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)).getD p 0) := by
      simp [parL, hp]
    rw [hpar]
    have := he _ hyp
    change ((nf.modulus / 2 : ℕ) : ZMod nf.modulus) * _ = _
    rw [this]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_on_support nf hu a hval hp i.isLt]
  · refine ⟨0, 0, fun a _ => ?_⟩
    simp [parL, hp]

/-- **The integrand on its support**: the sign times the conjugated coordinates of the second list
times the coordinates of the first. -/
theorem mark_on_support (conj : L.K →+* L.K)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
    (hv : OverlapValid spinors (u, A, B))
    (a : Fin (u.length * labWidth nf) → ZMod nf.modulus)
    (hval : lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) = true) :
    L.complexEmbedding (readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors)
        (labVals spinors) (labCVals spinors conj) (u, A, B) (labWord nf a)) =
      sgnC (kz (parL u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a))) (positions B) +
          kz (parL u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a))) (positions A)) *
        ((B.map fun β => starRingEnd ℂ (L.complexEmbedding (spinors.coeff β.1
          (β.2.map fun p => (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)).getD p 0)))).prod *
        (A.map fun β => L.complexEmbedding (spinors.coeff β.1
          (β.2.map fun p => (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)).getD p 0))).prod) := by
  rw [readValue_of_valid nf conj hv _ hval]
  have hs : ∀ e : ZMod 2, L.complexEmbedding (signOf L e) = sgnC e := by
    intro e; rcases zmod2_cases e with rfl | rfl <;> simp [signOf, sgnC]
  have hst : ∀ e : ZMod 2, starRingEnd ℂ (sgnC e) = sgnC e := by
    intro e; rcases zmod2_cases e with rfl | rfl <;> simp [sgnC]
  unfold productValueL
  rw [map_mul, hconj, map_mul, map_mul, map_mul, hs, hs, hst, map_list_prod, map_list_prod, map_list_prod,
    List.map_map, List.map_map, List.map_map, sgnC_add]
  simp only [Function.comp_def]
  ring

/-- **The coordinate of a block on the support**, from its coset-quadratic data. -/
theorem coeff_on_support (hv : OverlapValid spinors (u, A, B)) (hl : LabelledBlocks nf (u, A, B))
    (a : Fin (u.length * labWidth nf) → ZMod nf.modulus)
    (hS : ∀ β ∈ A ++ B, blockSlice nf β.2 (spinors.sites β.1).length a ∈ labSupp nf β.1)
    {β : Block spinors.size} (hβ : β ∈ A ++ B) (d : LabData nf β.1) :
    labCompact nf (spinors.sites β.1) (blockSlice nf β.2 (spinors.sites β.1).length a) - d.o ∈ d.J ∧
      spinors.coeff β.1
          (β.2.map fun p => (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)).getD p 0) =
        d.c * d.q (labCompact nf (spinors.sites β.1) (blockSlice nf β.2 (spinors.sites β.1).length a) - d.o) := by
  classical
  have hu := allLabelled_of nf hv hl
  have hval := valid_of_supports nf hv hl a fun γ hγ => hS γ (List.mem_append_left _ hγ)
  set y := decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)
  have hy := decode_mem_validLists nf u _ hval
  have ha : a = labEncode nf u y := (labEncode_decode nf hu a hval).symm
  set ℓ := β.2.map fun p => y.getD p 0
  have hℓ : ℓ ∈ Factor.validLists (spinors.sites β.1) := letters_mem_fits hy (fit_of_mem hv hβ)
  have hsl : blockSlice nf β.2 (spinors.sites β.1).length a = labEncode nf (spinors.sites β.1) ℓ := by
    conv_lhs => rw [ha]
    exact blockSlice_labEncode nf hv hβ y
  have hcomp : labCompact nf (spinors.sites β.1) (blockSlice nf β.2 (spinors.sites β.1).length a) =
      concatCoords nf.rank nf.coord (spinors.sites β.1) ℓ := by
    rw [hsl, labCompact_labEncode nf _ ℓ ((Factor.mem_validLists _ ℓ).mp hℓ).1]
  have hne : spinors.coeff β.1 ℓ ≠ 0 := by
    obtain ⟨ℓ', hℓ', he, hne'⟩ := hS β hβ
    rw [hsl] at he
    have hts : AllLabelled nf (spinors.sites β.1) := fun f hf => hl β hβ f hf
    rw [← labEncode_inj nf hts hℓ' hℓ he]; exact hne'
  have hmem := (d.coeff_ne_zero_iff nf hℓ).mp hne
  rw [hcomp]
  refine ⟨hmem, ?_⟩
  rw [d.coeff_eq ℓ hℓ]
  have hin : concatCoords nf.rank nf.coord (spinors.sites β.1) ℓ ∈ (fun j => d.o + j) '' (d.J : Set _) :=
    ⟨_, hmem, by simp⟩
  simp only [hin, ↓reduceIte]

/-- A quotient of list products is the list product of quotients. -/
theorem list_prod_div {ι : Type*} (l : List ι) (f g : ι → ℂ) :
    (l.map f).prod / (l.map g).prod = (l.map fun i => f i / g i).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, ← ih]; ring

/-- The quotient of two signs is the sign of the difference. -/
theorem sgnC_div (x y : ZMod 2) : sgnC x / sgnC y = sgnC (x - y) := by
  have h := sgnC_add (x - y) y
  rw [sub_add_cancel] at h
  rw [h, mul_div_assoc, div_self (sgnC_ne_zero y), mul_one]

/-- **The labelled integrand is an easy mark**: zero, or a nonzero scalar times a quadratic phase on
its support coset and zero outside. -/
theorem lab_easy (conj : L.K →+* L.K)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
    (hv : OverlapValid spinors (u, A, B)) (hl : LabelledBlocks nf (u, A, B)) :
    GroupCopyEasyMark (fun a : Fin (u.length * labWidth nf) → ZMod nf.modulus =>
      L.complexEmbedding (readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors)
        (labVals spinors) (labCVals spinors conj) (u, A, B) (labWord nf a))) := by
  classical
  have hu := allLabelled_of nf hv hl
  have hiff := readValue_ne_zero_iff nf conj hv hl
  by_cases hS : ∃ a₀ : Fin (u.length * labWidth nf) → ZMod nf.modulus,
      ∀ β ∈ A ++ B, blockSlice nf β.2 (spinors.sites β.1).length a₀ ∈ labSupp nf β.1
  swap
  · left
    funext a
    have : readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
        (labCVals spinors conj) (u, A, B) (labWord nf a) = 0 := by
      by_contra h
      exact hS ⟨a, (hiff a).mp h⟩
    simp [this]
  right
  obtain ⟨a₀, h₀⟩ := hS
  let dat : ∀ β ∈ A ++ B, LabData nf β.1 := fun β hβ =>
    Classical.choice (exists_labData_of_supp nf (hl β hβ) (h₀ β hβ))
  let K := labK nf hl dat
  let E := L.complexEmbedding
  let rv := fun a : Fin (u.length * labWidth nf) → ZMod nf.modulus =>
    readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
      (labCVals spinors conj) (u, A, B) (labWord nf a)
  let D := fun a : Fin (u.length * labWidth nf) → ZMod nf.modulus =>
    decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)
  have hsupp : ∀ k : K, ∀ β ∈ A ++ B,
      blockSlice nf β.2 (spinors.sites β.1).length (a₀ + k.val) ∈ labSupp nf β.1 :=
    fun k => (mem_support_iff_sub nf hl dat h₀ _).mpr (by simp)
  have hval : ∀ a, (∀ β ∈ A ++ B, blockSlice nf β.2 (spinors.sites β.1).length a ∈ labSupp nf β.1) →
      lettersValid u (D a) = true :=
    fun a ha => valid_of_supports nf hv hl a fun β hβ => ha β (List.mem_append_left _ hβ)
  have hm0 : E (rv a₀) ≠ 0 := (map_ne_zero E).mpr ((hiff a₀).mpr h₀)
  let ratio : Block spinors.size → K → ℂ := fun β k =>
    E (spinors.coeff β.1 (β.2.map fun p => (D (a₀ + k.val)).getD p 0)) /
      E (spinors.coeff β.1 (β.2.map fun p => (D a₀).getD p 0))
  let P : ℕ → K → ZMod 2 := fun p k => parL u (D (a₀ + k.val)) p
  let f : K → ZMod 2 := fun k => kz (fun p => P p k) (positions B) + kz (fun p => P p k) (positions A)
  have hf0 : f 0 = kz (parL u (D a₀)) (positions B) + kz (parL u (D a₀)) (positions A) := by
    simp [f, P]
  have hphase : ∀ k : K, E (rv (a₀ + k.val)) / E (rv a₀) =
      sgnC (f k - f 0) * ((B.map fun β => starRingEnd ℂ (ratio β k)).prod * (A.map fun β => ratio β k).prod) := by
    intro k
    have e1 := mark_on_support nf conj hconj hv (a₀ + k.val) (hval _ (hsupp k))
    have e0 := mark_on_support nf conj hconj hv a₀ (hval _ h₀)
    change E (rv (a₀ + k.val)) = _ at e1
    change E (rv a₀) = _ at e0
    rw [e1, e0, mul_div_mul_comm, mul_div_mul_comm, sgnC_div, list_prod_div, list_prod_div, hf0]
    congr 2
    congr 1
    apply List.map_congr_left
    intro β _
    rw [map_div₀]
  have hquadRatio : ∀ β ∈ A ++ B, GroupCopyQuadraticPhase K (ratio β) := by
    intro β hβ
    let d := dat β hβ
    let X := fun a : Fin (u.length * labWidth nf) → ZMod nf.modulus =>
      labCompact nf (spinors.sites β.1) (blockSlice nf β.2 (spinors.sites β.1).length a)
    have hXadd : ∀ a b, X (a + b) = X a + X b := fun a b => by simp [X, map_add]
    have hXK : ∀ k : K, X k.val ∈ d.J := fun k => by
      have := k.prop β hβ
      exact (AddSubgroup.mem_inf.mp this).2
    let κ : K →+ d.J :=
      { toFun := fun k => ⟨X k.val, hXK k⟩
        map_zero' := by apply Subtype.ext; simp [X]
        map_add' := fun k k' => by apply Subtype.ext; simp only [AddSubgroup.coe_add, AddMemClass.mk_add_mk]; exact hXadd _ _ }
    obtain ⟨hj0, hc0⟩ := coeff_on_support nf hv hl a₀ h₀ hβ d
    let j0 : d.J := ⟨X a₀ - d.o, hj0⟩
    obtain ⟨b, hb, hchar⟩ := quadratic_of_polar_char E nf.modulus_pos d.quad j0
    have hq := (quadratic_of_rootQuadratic E nf.modulus_pos d.quad).comp κ
    have hprod := hq.mul (hchar.comp κ)
    convert hprod using 1
    funext k
    obtain ⟨_, hck⟩ := coeff_on_support nf hv hl (a₀ + k.val) (hsupp k) hβ d
    change E (spinors.coeff β.1 _) / E (spinors.coeff β.1 _) = _
    rw [hck, hc0]
    have hsum : X (a₀ + k.val) - d.o = (j0 + κ k).val := by
      simp only [AddSubgroup.coe_add, j0, κ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hXadd]; ring
    change E (d.c * d.q (X (a₀ + k.val) - d.o)) / E (d.c * d.q (X a₀ - d.o)) = _
    rw [hsum, hb]
    have hcne : E d.c ≠ 0 := (map_ne_zero E).mpr d.c_ne
    have hqne : E (d.q j0.val) ≠ 0 := (map_ne_zero E).mpr (rootQuadratic_ne_zero nf.modulus_pos d.quad j0)
    simp only [map_mul]
    change _ / (E d.c * E (d.q j0.val)) = _
    field_simp
  have hP : ∀ p x y, secondDiff (P p) x y = 0 := by
    intro p
    obtain ⟨c, g, hg⟩ := parL_iota nf hu p
    apply secondDiff_eq_zero_of_iota nf (P p) (c + g a₀) (g.comp K.subtype)
    intro k
    rw [hg _ (hval _ (hsupp k)), AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, map_add]
    ring
  have hquadSign : GroupCopyQuadraticPhase K (fun k => sgnC (f k - f 0)) :=
    quadratic_of_sign f (addSecond_add (addSecond_kz P hP _) (addSecond_kz P hP _))
  refine ⟨GroupCopyQuadraticOnCoset.mk K a₀ (E (rv a₀)) hm0 (fun k => E (rv (a₀ + k.val)) / E (rv a₀))
    ?_ ?_ ?_⟩
  · have := hquadSign.mul ((quadratic_list_prod _ B fun β hβ =>
      quadratic_star (hquadRatio β (List.mem_append_right _ hβ))).mul
        (quadratic_list_prod _ A fun β hβ => hquadRatio β (List.mem_append_left _ hβ)))
    convert this using 1
    funext k
    exact hphase k
  · intro x
    change E (rv (a₀ + x.val)) = E (rv a₀) * (E (rv (a₀ + x.val)) / E (rv a₀))
    field_simp
  · intro a ha
    have : rv a = 0 := by
      by_contra h
      exact ha ((mem_support_iff_sub nf hl dat h₀ a).mp ((hiff a).mp h))
    change E (rv a) = 0
    rw [this, map_zero]

end SymPlGH.Evaluation.Odd.Overlap
