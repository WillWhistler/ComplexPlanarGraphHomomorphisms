module

public import SymPlGH.Even.Direct.Regions

/-!
# The corner law of a fringe leaf on the drawing

See Section 14. A fringe leaf of a host
product is a corner coupon (`P` for `j_L`, `Q` for `j_R`) whose leg is the output of a
decoder (`decoderNode`, ports `[input word, leg]`). The corner law moves a fringe leaf that
follows a corner of the host product to the other side of that corner: the corner then
carries, on its stem, the strip of the passage of the input word of the fringe (Theorem 14.10: the stem of
that corner is rerouted along the boundary of a regular neighbourhood of the fringe tree, so that it crosses the whole
input word of the fringe).

On the drawing, the region `corner (ℓ; a → h)`, `leaf (k; h → b)`, `decoder (z; k)` is
replaced by `leaf (k; a → h)`, `corner (ℓ'; h → b)`, `strip (ℓ; z → z'; ℓ')`,
`decoder (z'; k)`: the boundary ribbons `ℓ, a, b, z` are kept.

* `cornerLaw_PP`: a corner `P` and a leaf `j_L` of a decoder of `A_L`, from the own root
  square of the decoder (`ReplayTable.ownSquare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A decoder node: the coupon `label` with ports `[input word, leg]`. -/
def decoderNode (label input leg : ℕ) : MacroVertex := (.inl label,[(input,false),(leg,false)])

/-- A sum over `Fin n` of a function supported at `a` is its value at `a`. -/
theorem sum_fin_single {K : Type} [AddCommMonoid K] {n : ℕ} (a : ℕ) (ha : a < n) (f : Fin n → K)
    (vanish : ∀ m : Fin n, m.val ≠ a → f m = 0) : ∑ m, f m = f ⟨a,ha⟩ := by
  rw [Finset.sum_eq_single ⟨a,ha⟩]
  · exact fun m _ hm => vanish m fun e => hm (Fin.ext e)
  · simp

/-- Summing a function of `m` restricted to `m = a` gives its value at `a` when `a < n`. -/
theorem sum_fin_eq_ite {K : Type} [AddCommMonoid K] {n : ℕ} (a : ℕ) (g : ℕ → K) :
    (∑ m : Fin n, if m.val = a then g m.val else 0) = if a < n then g a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = a then g m else 0) n,Finset.sum_ite_eq']
  simp

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The coupons of the alphabet are those of the old alphabet. -/
theorem alphabet_coupon_decoder {s : Bool} {l : ℕ} (member : l ∈ T.decoders s) :
    T.alphabet.coupon l = T.old.coupon l := by
  obtain ⟨_,copy,cP,cQ,sL,sR⟩ := T.decodersApart s l member
  rw [alphabet_coupon_physical T sL sR]
  funext U V o i
  simp [physicalAlphabet,copy,cP,cQ]

/-- The dimension of a strand letter is `q`. -/
theorem dim_strand (s : Bool) : T.alphabet.dim (T.L.strand s) = T.q := by
  cases s <;> simp [alphabet,physicalAlphabet,PhysicalLabels.strand]

/-- The dimension of the host letter is `q`. -/
theorem dim_host : T.alphabet.dim T.L.host = T.q := by
  simp [alphabet,physicalAlphabet]

/-- Summing over the assignments for the alphabet is summing for the old alphabet. -/
theorem sumOver_old_dim (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) (f : List ℕ → K) :
    sumOver T.alphabet.dim W f = sumOver T.old.dim W f := by
  induction W generalizing f with
  | nil => rfl
  | cons x W ih =>
      simp only [sumOver]
      have same := T.dim_old (old x List.mem_cons_self)
      rw [Fin.sum_univ_eq_sum_range (fun i => sumOver T.alphabet.dim W fun l => f (i :: l)),
        Fin.sum_univ_eq_sum_range (fun i => sumOver T.old.dim W fun l => f (i :: l)),same]
      exact Finset.sum_congr rfl fun i _ => ih (fun b hb => old b (List.mem_cons_of_mem x hb)) _

/-- A valid assignment for the alphabet is valid for the old alphabet. -/
theorem valid_old_dim {W : Word} (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) {l : List ℕ}
    (valid : Valid T.alphabet.dim W l) : Valid T.old.dim W l := by
  induction W generalizing l with
  | nil => cases valid; exact List.Forall₂.nil
  | cons x W ih =>
      cases valid with
      | cons hd tl =>
          refine List.Forall₂.cons ?_ (ih (fun b hb => old b (List.mem_cons_of_mem x hb)) tl)
          rw [← T.dim_old (old x List.mem_cons_self)]
          exact hd

/-- The tensor of a corner `P` node is the corner `P` entry of its colouring. -/
theorem vertexTensor_P (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ) (leg hin hout : ℕ) :
    vertexTensor T.alphabet ws word c (cornerNode T.L.cornerP leg hin hout) =
      cornerPEntry (c leg ++ (c hin ++ c hout)) := by
  unfold vertexTensor cornerNode
  simp only [List.flatMap_cons,List.flatMap_nil,portColour,Bool.false_eq_true,↓reduceIte,List.append_nil]
  rw [alphabet_coupon_physical T (T.stripDistinct.2 false).2.1.symm (T.stripDistinct.2 true).2.1.symm]
  simp [physicalAlphabet,T.distinct.copyP.symm]

/-- The tensor of a corner `Q` node is the corner `Q` entry of its colouring. -/
theorem vertexTensor_Q (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ) (leg hin hout : ℕ) :
    vertexTensor T.alphabet ws word c (cornerNode T.L.cornerQ leg hin hout) =
      cornerQEntry T.H (c leg ++ (c hin ++ c hout)) := by
  unfold vertexTensor cornerNode
  simp only [List.flatMap_cons,List.flatMap_nil,portColour,Bool.false_eq_true,↓reduceIte,List.append_nil]
  rw [alphabet_coupon_physical T (T.stripDistinct.2 false).2.2.1.symm (T.stripDistinct.2 true).2.2.1.symm]
  simp [physicalAlphabet,T.distinct.copyQ.symm,T.distinct.PQ.symm]

/-- The tensor of a decoder node is the coupon of the old alphabet. -/
theorem vertexTensor_decoder {s : Bool} {l : ℕ} (member : l ∈ T.decoders s) (ws : WordProgram) (word : ℕ → Word)
    (c : ℕ → List ℕ) (input leg : ℕ) :
    vertexTensor T.alphabet ws word c (decoderNode l input leg) =
      T.old.coupon l [] (word input ++ word leg) (c input ++ c leg) [] := by
  unfold vertexTensor decoderNode
  simp only [List.flatMap_cons,List.flatMap_nil,portWord,portColour,Bool.false_eq_true,↓reduceIte,List.append_nil]
  rw [T.alphabet_coupon_decoder member]

/-- A sum over `Fin n` with `n = q` is a sum over `Fin q`. -/
theorem sum_dim_eq {n : ℕ} (hn : n = T.q) (f : ℕ → K) : ∑ x : Fin n, f x.val = ∑ x : Fin T.q, f x.val := by
  subst hn
  rfl

/-- The natural entry of `H` is the matrix entry at an index below `q`. -/
theorem natEntry_fin (x : Fin T.q) (i : ℕ) (hi : i < T.q) : natEntry T.H x.val i = T.H x ⟨i,hi⟩ := by
  simp [natEntry,x.isLt,hi]

/-- The natural entry of `H` at a row below `q` is the matrix entry. -/
theorem natEntry_fin' (a : ℕ) (ha : a < T.q) (x : Fin T.q) : natEntry T.H a x.val = T.H ⟨a,ha⟩ x := by
  simp [natEntry,x.isLt,ha]

/-- The entries of a Hadamard matrix are unitary. -/
theorem natEntry_unit (b x : ℕ) (hb : b < T.q) (hx : x < T.q) :
    star (natEntry T.H b x) * natEntry T.H b x = 1 ∧ natEntry T.H b x * star (natEntry T.H b x) = 1 := by
  have mem := T.hadamard.apply_mem ⟨b,hb⟩ ⟨x,hx⟩
  simp only [natEntry,hb,hx,and_self,dite_true]
  exact ⟨Unitary.star_mul_self_of_mem mem,Unitary.mul_star_self_of_mem mem⟩

/-- The columns of a Hadamard matrix are orthogonal: `Hᴴ H = q`. -/
theorem column_orth (i k : ℕ) (hi : i < T.q) (hk : k < T.q) :
    ∑ m : Fin T.q, star (natEntry T.H m.val i) * natEntry T.H m.val k = if i = k then (T.q : K) else 0 := by
  have h := congrFun (congrFun T.hadamard.conjTranspose_mul ⟨i,hi⟩) ⟨k,hk⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,Fintype.card_fin,
    Fin.mk.injEq,smul_eq_mul,mul_ite,mul_one,mul_zero] at h
  simp only [natEntry_fin T _ i hi,natEntry_fin T _ k hk]
  exact h

/-- The rows of a Hadamard matrix are orthogonal: `H Hᴴ = q`. -/
theorem row_orth (a i : ℕ) (ha : a < T.q) (hi : i < T.q) :
    ∑ x : Fin T.q, natEntry T.H a x.val * star (natEntry T.H i x.val) = if a = i then (T.q : K) else 0 := by
  have h := congrFun (congrFun T.hadamard.mul_conjTranspose ⟨a,ha⟩) ⟨i,hi⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,Fintype.card_fin,
    Fin.mk.injEq,smul_eq_mul,mul_ite,mul_one,mul_zero] at h
  simp only [natEntry_fin' T a ha,natEntry_fin' T i hi]
  exact h

omit [StarRing K] in
/-- In a group with zero, `x⁻¹ * x⁻¹ * x = x⁻¹`. -/
theorem inv_inv_mul_self (x : K) : x⁻¹ * x⁻¹ * x = x⁻¹ := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

/-- **Two corners `Q` in a row** (Theorem 14.1): `Q_i Q_k = [i = k] Q_i`, the columns of `H` being
orthogonal. -/
theorem qq_sum (i k a b : ℕ) (hi : i < T.q) (hk : k < T.q) (X : K) :
    ∑ m : Fin (T.alphabet.dim T.L.host), cornerQEntry T.H [i,a,m.val] * (cornerQEntry T.H [k,m.val,b] * X) =
      if i = k then cornerQEntry T.H [i,a,b] * X else 0 := by
  have e := sum_dim_eq T T.dim_host (fun m => cornerQEntry T.H [i,a,m] * (cornerQEntry T.H [k,m,b] * X))
  beta_reduce at e
  rw [e]
  simp only [cornerQEntry]
  have term : ∀ m : Fin T.q, (T.q : K)⁻¹ * natEntry T.H a i * star (natEntry T.H m.val i) *
      ((T.q : K)⁻¹ * natEntry T.H m.val k * star (natEntry T.H b k) * X) =
      ((T.q : K)⁻¹ * (T.q : K)⁻¹ * natEntry T.H a i * star (natEntry T.H b k) * X) *
        (star (natEntry T.H m.val i) * natEntry T.H m.val k) := fun m => by ring
  simp only [term]
  rw [← Finset.mul_sum,column_orth T i k hi hk]
  split_ifs with same
  · subst same
    have := inv_inv_mul_self (T.q : K)
    linear_combination (natEntry T.H a i * star (natEntry T.H b i) * X) * this
  · simp

end ReplayTable

end SymPlGH.Record.Direct
