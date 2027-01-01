module

public import SymPlGH.Evaluation.Odd.Record.Routing
public import SymPlGH.Evaluation.Odd.Record.LiveMaps
public import SymPlGH.Algebra.SuperPoly.SpanningTensors

@[expose] public section

attribute [local simp] Function.swap

/-!
# States of words as tensors on positions

Lemma 15.24 (the neutral states as
elements of the free graded-commutative algebra on the matrix units of the sites).

The matrix units of the sites of all pieces are the variables `SiteVar` (a piece with a matrix unit of
its site), of parity `sitePar` (`p(s) + p(s')`) and class the piece. A coordinate `z` of a word `U` of
sites is the tuple `vOf z` of variables at the positions of `U`, injectively (`vOf_injective`), onto the
tuples whose pieces are the letters of `U` (`exists_vOf`). A vector of the coordinates of `U` is a tensor
on the positions (`tvec`), zero off these tuples; `stVec f` is the tensor of a state `f` of `U`.

* `stVec_tensor`: the tensor of a tensor product of states is the tensor product of tensors;
* `stVec_parityMap`: the curls on the letters of a set of pieces multiply by the class parity sign;
* `contractState_ω`: the contraction of the tail of a state with a state;
* `sum_parZ_stVec`: the tensors of states are even.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx SiteMatrix siteKron siteAdj WordSiteIdx siteAppendEquiv
  siteParity wordParity sgn)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators Kronecker

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "S" => pieceSites V.spin V.parity

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

variable (V) in
/-- **The matrix units of the sites**: a piece with a matrix unit of its site. -/
abbrev SiteVar := Σ a : Fin V.pieces, SiteIdx (pieceSites V.spin V.parity) a

/-- The piece of a matrix unit. -/
def siteCls (w : V.SiteVar) : Fin V.pieces := w.1

/-- The parity `p(s) + p(s')` of a matrix unit `E_{s s'}`. -/
def sitePar (w : V.SiteVar) : ZMod 2 := siteParity (pieceSites V.spin V.parity) w.2

/-- The parity `p(s)` of the row of a matrix unit. -/
def rowPar (w : V.SiteVar) : ZMod 2 := V.parity w.1 w.2.1.val

/-- The parity `p(s')` of the column of a matrix unit. -/
def colPar (w : V.SiteVar) : ZMod 2 := V.parity w.1 w.2.2.val

/-- The site parity is the sum of the row and column parities. -/
theorem sitePar_eq (w : V.SiteVar) : sitePar w = rowPar w + colPar w := rfl

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The bit sign is the complex sign. -/
theorem bitSign_eq_sgn (e : ZMod 2) : bitSign e = sgn ℂ e := rfl

/-! ## Coordinates of words as tuples of matrix units -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The matrix unit of a coordinate at a position. -/
def siteAt : ∀ {U : List (Fin V.pieces)}, WordSiteIdx S U → (i : Fin U.length) → SiteIdx S (U.get i)
  | [], _, i => i.elim0
  | _ :: _, z, ⟨0, _⟩ => z.1
  | _ :: _, z, ⟨i + 1, h⟩ => siteAt z.2 ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- **The tuple of matrix units of a coordinate.** -/
def vOf {U : List (Fin V.pieces)} (z : WordSiteIdx S U) : Fin U.length → V.SiteVar :=
  fun i => ⟨U.get i, siteAt z i⟩

/-- The site at position zero of an index of `a :: U` is its head. -/
theorem vOf_zero (a : Fin V.pieces) (U : List (Fin V.pieces)) (z : WordSiteIdx S (a :: U))
    (h : 0 < (a :: U).length) : vOf z ⟨0, h⟩ = ⟨a, z.1⟩ := rfl

/-- The site at position `i + 1` of an index of `a :: U` is the site of its tail at `i`. -/
theorem vOf_succ (a : Fin V.pieces) (U : List (Fin V.pieces)) (z : WordSiteIdx S (a :: U)) (i : ℕ)
    (h : i + 1 < (a :: U).length) : vOf z ⟨i + 1, h⟩ = vOf z.2 ⟨i, Nat.lt_of_succ_lt_succ h⟩ := rfl

/-- The piece of the site at position `i` is the `i`-th piece of the word. -/
theorem vOf_fst {U : List (Fin V.pieces)} (z : WordSiteIdx S U) (i : Fin U.length) :
    (vOf z i).1 = U.get i := rfl

/-- The site function of an index is injective. -/
theorem vOf_injective : ∀ {U : List (Fin V.pieces)}, Function.Injective (vOf (V := V) (U := U))
  | [], _, _, _ => rfl
  | a :: U, z, z', h => by
    have h0 := congrFun h ⟨0, by simp⟩
    rw [vOf_zero, vOf_zero] at h0
    have h1 : vOf z.2 = vOf z'.2 := funext fun i => by
      have := congrFun h ⟨i.val + 1, by simp⟩
      rwa [vOf_succ, vOf_succ] at this
    exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp h0).2) (vOf_injective h1)

/-- Every site function matching the pieces of the word comes from an index. -/
theorem exists_vOf : ∀ {U : List (Fin V.pieces)} (v : Fin U.length → V.SiteVar),
    (∀ i, (v i).1 = U.get i) → ∃ z : WordSiteIdx S U, vOf z = v
  | [], v, _ => ⟨(), funext fun i => i.elim0⟩
  | a :: U, v, hv => by
    obtain ⟨z, hz⟩ := exists_vOf (U := U) (fun i => v ⟨i.val + 1, by simp⟩)
      (fun i => hv ⟨i.val + 1, by simp⟩)
    rcases hw : v ⟨0, by simp⟩ with ⟨a', x⟩
    have ha : a' = a := by
      have := hv ⟨0, by simp⟩
      rw [hw] at this
      exact this
    subst ha
    refine ⟨(x, z), funext fun i => ?_⟩
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => rw [vOf_zero, hw]
    | succ i => rw [vOf_succ]; exact congrFun hz ⟨i, _⟩

end VerShared

namespace VerificationData
open VerShared (exists_vOf vOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The sum of the parities of the matrix units of a coordinate is its parity. -/
theorem sum_sitePar_vOf : ∀ {U : List (Fin V.pieces)} (z : WordSiteIdx S U),
    ∑ i, sitePar (vOf z i) = wordParity S z
  | [], _ => by simp [wordParity]
  | a :: U, z => by
    have h := sum_sitePar_vOf (U := U) z.2
    change ∑ i : Fin (U.length + 1), sitePar (vOf z i) = siteParity S z.1 + wordParity S z.2
    rw [Fin.sum_univ_succ, ← h]
    rfl

/-! ## Vectors of coordinates as tensors on positions -/

variable (V) in
/-- **A vector of the coordinates of a word as a tensor on the positions**, zero off the tuples of
coordinates. -/
def tvec (U : List (Fin V.pieces)) :
    (WordSiteIdx S U → ℂ) →ₗ[ℂ] ((Fin U.length → V.SiteVar) → ℂ) where
  toFun x v := ∑ z, if vOf z = v then x z else 0
  map_add' x y := by
    funext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  map_smul' c x := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp

/-- The transported vector at the site function of an index is the vector at the index. -/
theorem tvec_vOf {U : List (Fin V.pieces)} (x : WordSiteIdx S U → ℂ) (z : WordSiteIdx S U) :
    V.tvec U x (vOf z) = x z := by
  change (∑ z', if vOf z' = vOf z then x z' else 0) = x z
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz'
    rw [ite_eq_right_iff]
    intro h
    exact absurd (vOf_injective h) hz'
  · simp

/-- The transported vector vanishes off the site functions of indices. -/
theorem tvec_eq_zero {U : List (Fin V.pieces)} (x : WordSiteIdx S U → ℂ) {v : Fin U.length → V.SiteVar}
    (hv : ¬ ∃ z : WordSiteIdx S U, vOf z = v) : V.tvec U x v = 0 := by
  change (∑ z, if vOf z = v then x z else 0) = 0
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [ite_eq_right_iff]
  intro h
  exact absurd ⟨z, h⟩ hv

/-- A site function where the transported vector is nonzero comes from an index. -/
theorem exists_of_tvec_ne_zero {U : List (Fin V.pieces)} {x : WordSiteIdx S U → ℂ}
    {v : Fin U.length → V.SiteVar} (hv : V.tvec U x v ≠ 0) : ∃ z : WordSiteIdx S U, vOf z = v := by
  by_contra h
  exact hv (tvec_eq_zero x h)

/-- The vector transport is injective. -/
theorem tvec_injective (U : List (Fin V.pieces)) : Function.Injective (V.tvec U) := by
  intro x y h
  funext z
  rw [← tvec_vOf x z, ← tvec_vOf y z, h]

end VerShared

namespace VerificationData
open VerShared (exists_of_tvec_ne_zero siteCls tvec tvec_injective tvec_vOf vOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The tensor of a state. -/
def stVec {U : List (Fin V.pieces)} (f : V.NMor [] U) : (Fin U.length → V.SiteVar) → ℂ :=
  V.tvec U fun z => f.ω z ()

/-- The state vector at the site function of an index is the fibre of the state. -/
theorem stVec_vOf {U : List (Fin V.pieces)} (f : V.NMor [] U) (z : WordSiteIdx S U) :
    stVec f (vOf z) = f.ω z () :=
  tvec_vOf _ z

/-- The tensor of a state on a word with a dead piece is zero. -/
theorem stVec_eq_zero_of_not_liveWord {U : List (Fin V.pieces)} (f : V.NMor [] U) (hU : ¬ V.LiveWord U) :
    stVec f = 0 := by
  have h0 : (fun z : WordSiteIdx S U => f.ω z ()) = 0 := by
    funext z
    rw [f.ω_eq_zero_of_not_liveWord_tgt hU]
    rfl
  unfold stVec
  rw [h0, map_zero]

/-- The tensor of a state is supported on the letters of the word. -/
theorem stVec_supported {U : List (Fin V.pieces)} (f : V.NMor [] U) :
    Supported siteCls U.get (stVec f) := by
  intro v hv
  obtain ⟨z, rfl⟩ := exists_of_tvec_ne_zero hv
  rfl

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- Summing the class parities of a site function gives the sum of the site parities. -/
theorem sum_parZ {n : ℕ} (v : Fin n → V.SiteVar) :
    ∑ c, parZ siteCls sitePar v c = ∑ i, sitePar (v i) := by
  unfold parZ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

end VerShared

namespace VerificationData
open VerShared (exists_of_tvec_ne_zero siteCls sitePar sum_parZ sum_sitePar_vOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- **The tensors of states are even.** -/
theorem sum_parZ_stVec {U : List (Fin V.pieces)} (f : V.NMor [] U) (v : Fin U.length → V.SiteVar)
    (hv : stVec f v ≠ 0) : ∑ c, parZ siteCls sitePar v c = 0 := by
  obtain ⟨z, rfl⟩ := exists_of_tvec_ne_zero hv
  rw [sum_parZ, sum_sitePar_vOf]
  rw [stVec_vOf] at hv
  have h := NMor.ω_even_entry f 1 z ()
  simp only [one_mul] at h
  have h0 : wordParity (w := ([] : List (Fin V.pieces))) S () = 0 := rfl
  rw [h0] at h
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (wordParity S z) with h1 | h1
  · exact h1
  · rw [h1] at h
    have hs0 : sgn ℂ (0 : ZMod 2) = 1 := by simp [sgn]
    have hs1 : sgn ℂ (1 : ZMod 2) = -1 := by simp [sgn]
    rw [hs0, hs1] at h
    exact absurd (by linear_combination h / 2) hv

/-! ## Concatenations -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The site function of a split index at a left position is that of the left part. -/
theorem vOf_append_left : ∀ (U U' : List (Fin V.pieces)) (z₁ : WordSiteIdx S U) (z₂ : WordSiteIdx S U')
    (i : ℕ) (hi : i < U.length) (h : i < (U ++ U').length),
    vOf ((siteAppendEquiv S U U').symm (z₁, z₂)) ⟨i, h⟩ = vOf z₁ ⟨i, hi⟩
  | [], _, _, _, _, hi, _ => absurd hi (by simp)
  | a :: U, U', z₁, z₂, 0, _, _ => rfl
  | a :: U, U', z₁, z₂, i + 1, hi, h => by
    rw [vOf_succ, vOf_succ]
    exact vOf_append_left U U' z₁.2 z₂ i _ _

/-- The site function of a split index at a right position is that of the right part. -/
theorem vOf_append_right : ∀ (U U' : List (Fin V.pieces)) (z₁ : WordSiteIdx S U) (z₂ : WordSiteIdx S U')
    (j : ℕ) (hj : j < U'.length) (h : U.length + j < (U ++ U').length),
    vOf ((siteAppendEquiv S U U').symm (z₁, z₂)) ⟨U.length + j, h⟩ = vOf z₂ ⟨j, hj⟩
  | [], _, _, _, j, _, _ => by
    simp only [List.length_nil, Nat.zero_add]
    rfl
  | a :: U, U', z₁, z₂, j, hj, h => by
    have e : (a :: U).length + j = (U.length + j) + 1 := by simp; omega
    have h' : U.length + j + 1 < (a :: U ++ U').length := e ▸ h
    rw [show (⟨(a :: U).length + j, h⟩ : Fin (a :: U ++ U').length) = ⟨U.length + j + 1, h'⟩ from
      Fin.ext e]
    rw [vOf_succ]
    exact vOf_append_right U U' z₁.2 z₂ j hj _

/-- The tuple of a concatenated coordinate. -/
theorem vOf_append (U U' : List (Fin V.pieces)) (z₁ : WordSiteIdx S U) (z₂ : WordSiteIdx S U') :
    vOf ((siteAppendEquiv S U U').symm (z₁, z₂)) =
      fun i => Fin.append (vOf z₁) (vOf z₂) (finCongr (List.length_append) i) := by
  funext ⟨i, hi⟩
  by_cases h : i < U.length
  · rw [vOf_append_left U U' z₁ z₂ i h hi]
    have : (finCongr (List.length_append (as := U) (bs := U')) ⟨i, hi⟩) =
        Fin.castAdd U'.length ⟨i, h⟩ := Fin.ext rfl
    rw [this, Fin.append_left]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    have hj : j < U'.length := by simp at hi; omega
    rw [vOf_append_right U U' z₁ z₂ j hj hi]
    have : (finCongr (List.length_append (as := U) (bs := U')) ⟨U.length + j, hi⟩) =
        Fin.natAdd U.length ⟨j, hj⟩ := Fin.ext rfl
    rw [this, Fin.append_right]

/-- The pieces of `U ++ U'` read through the length equivalence are the appended pieces. -/
theorem get_append_finCongr (U U' : List (Fin V.pieces)) (i : Fin (U ++ U').length) :
    (U ++ U').get i = Fin.append U.get U'.get (finCongr (List.length_append) i) := by
  obtain ⟨i, hi⟩ := i
  by_cases h : i < U.length
  · have : (finCongr (List.length_append (as := U) (bs := U')) ⟨i, hi⟩) =
        Fin.castAdd U'.length ⟨i, h⟩ := Fin.ext rfl
    rw [this, Fin.append_left]
    simp [List.getElem_append_left h]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    have hj : j < U'.length := by simp at hi; omega
    have : (finCongr (List.length_append (as := U) (bs := U')) ⟨U.length + j, hi⟩) =
        Fin.natAdd U.length ⟨j, hj⟩ := Fin.ext rfl
    rw [this, Fin.append_right]
    simp [List.getElem_append_right (Nat.le_add_right _ _)]

end VerShared

namespace VerificationData
open VerShared (exists_of_tvec_ne_zero tvec_eq_zero vOf vOf_append)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- **The tensor of a tensor product of states** is the tensor product of their tensors. -/
theorem stVec_tensor {U U' : List (Fin V.pieces)} (f : V.NMor [] U) (g : V.NMor [] U') :
    stVec (V := V) (U := U ++ U') (f.tensor g) =
      fun w => tensorVec (stVec f) (stVec g) (fun i => w ((finCongr List.length_append).symm i)) := by
  funext w
  by_cases hw : ∃ z : WordSiteIdx S (U ++ U'), vOf z = w
  · obtain ⟨z, rfl⟩ := hw
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ := (siteAppendEquiv S U U').symm.surjective z
    rw [stVec_vOf, NMor.ω_tensor, vOf_append]
    simp only [tensorVec, Equiv.apply_symm_apply, Fin.append_left, Fin.append_right]
    rw [stVec_vOf, stVec_vOf]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply]
  · rw [stVec, tvec_eq_zero _ hw]
    symm
    by_contra hne
    simp only [tensorVec] at hne
    obtain ⟨z₁, hz₁⟩ := exists_of_tvec_ne_zero (left_ne_zero_of_mul hne)
    obtain ⟨z₂, hz₂⟩ := exists_of_tvec_ne_zero (right_ne_zero_of_mul hne)
    apply hw
    refine ⟨(siteAppendEquiv S U U').symm (z₁, z₂), ?_⟩
    rw [vOf_append]
    funext i
    refine Fin.addCases (motive := fun k => Fin.append (vOf z₁) (vOf z₂) k =
      w ((finCongr List.length_append).symm k)) (fun a => ?_) (fun b => ?_)
      (finCongr List.length_append i) |>.trans (by simp)
    · rw [Fin.append_left, hz₁]
    · rw [Fin.append_right, hz₂]

/-! ## Class parity signs: curls -/

/-- **The curls on the letters of a set of pieces**, the identity on the other letters. -/
def parityMap (T : Finset (Fin V.pieces)) : ∀ U : List (Fin V.pieces), V.NMor U U
  | [] => NMor.id V []
  | a :: U => (if a ∈ T then NMor.curl V a else NMor.id V [a]).tensor (parityMap T U)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The parity of the matrix units of a coordinate on the letters of a set of pieces. -/
def parT (T : Finset (Fin V.pieces)) : ∀ {U : List (Fin V.pieces)}, WordSiteIdx S U → ZMod 2
  | [], _ => 0
  | a :: _, z => (if a ∈ T then siteParity S z.1 else 0) + parT T z.2

end VerShared

namespace VerificationData
open VerShared (parT)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- On a live word, the fibre of the parity map of `T` is the diagonal of the signs of the parities
    in `T`. -/
theorem ω_parityMap (T : Finset (Fin V.pieces)) : ∀ (U : List (Fin V.pieces)), V.LiveWord U →
    (parityMap (V := V) T U).ω = Matrix.diagonal fun z => sgn ℂ (parT T z)
  | [], _ => by
    rw [parityMap, NMor.ω_id [] (VerComp.liveWord_nil _)]
    ext z z'
    simp [parT, sgn]
  | a :: U, hlive => by
    have hla : V.Live a := hlive a (by simp)
    have ih := ω_parityMap T U fun p hp => hlive p (by simp [hp])
    ext ⟨x, z⟩ ⟨x', z'⟩
    change ((if a ∈ T then NMor.curl V a else NMor.id V [a]).tensor (parityMap T U)).ω (x, z) (x', z') = _
    rw [NMor.ω_tensor, siteKron_cons_apply, ih]
    simp only [Matrix.diagonal_apply, Prod.mk.injEq, parT]
    by_cases ha : a ∈ T
    · simp only [ha, ite_true, NMor.ω_curl a hla, Overlap.parityOp, Matrix.diagonal_apply, Prod.mk.injEq,
        and_true, wordParity, add_zero]
      rw [sgn_add]
      split_ifs <;> simp_all
    · simp only [ha, ite_false, NMor.ω_id [a] (liveWord_single hla), Matrix.one_apply, Prod.mk.injEq, and_true,
        zero_add]
      split_ifs <;> simp_all

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The parity in `T` of a site index is the sum of its class parities over `T`. -/
theorem parT_eq (T : Finset (Fin V.pieces)) : ∀ {U : List (Fin V.pieces)} (z : WordSiteIdx S U),
    parT T z = ∑ c ∈ T, parZ siteCls sitePar (vOf z) c
  | [], _ => by simp [parT, parZ]
  | a :: U, z => by
    have ih := parT_eq T z.2
    have hs : ∀ c, parZ siteCls sitePar (vOf z) c =
        (if a = c then sitePar (⟨a, z.1⟩ : V.SiteVar) else 0) + parZ siteCls sitePar (vOf z.2) c := by
      intro c
      change ∑ i : Fin (U.length + 1), _ = _
      rw [Fin.sum_univ_succ]
      rfl
    simp only [parT, ih, hs, Finset.sum_add_distrib, Finset.sum_ite_eq]
    rfl

end VerShared

namespace VerificationData
open VerShared (parT_eq siteCls sitePar tvec_eq_zero vOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- **Curls multiply the tensor of a state by the class parity sign.** -/
theorem stVec_parityMap (T : Finset (Fin V.pieces)) {U : List (Fin V.pieces)} (f : V.NMor [] U) :
    stVec ((parityMap T U).comp f) = classParitySign siteCls sitePar T (stVec f) := by
  by_cases hU : V.LiveWord U
  swap
  · rw [stVec_eq_zero_of_not_liveWord _ hU, stVec_eq_zero_of_not_liveWord f hU]
    funext v
    simp [classParitySign]
  funext v
  by_cases hv : ∃ z : WordSiteIdx S U, vOf z = v
  · obtain ⟨z, rfl⟩ := hv
    rw [stVec_vOf, NMor.ω_comp, ω_parityMap T U hU, Matrix.diagonal_mul, classParitySign, stVec_vOf,
      ← parT_eq, bitSign_eq_sgn]
  · rw [stVec, tvec_eq_zero _ hv, classParitySign, stVec, tvec_eq_zero _ hv, mul_zero]

/-! ## Contraction with a state -/

/-- **The contraction of the tail of a state with a state** `(id ⊗ g*) f`. -/
def contractState {A B : List (Fin V.pieces)} (f : V.NMor [] (A ++ B)) (g : V.NMor [] B) :
    V.NMor [] (A ++ []) :=
  ((NMor.id V A).tensor g.adj).comp f

/-- The fibre of a contracted state is the sum over the contracted indices of the fibre of the
    first state times the conjugate fibre of the second. -/
theorem contractState_ω {A B : List (Fin V.pieces)} (f : V.NMor [] (A ++ B)) (g : V.NMor [] B)
    (z₁ : WordSiteIdx S A) :
    (contractState f g).ω ((siteAppendEquiv S A []).symm (z₁, ())) () =
      ∑ y₂ : WordSiteIdx S B, f.ω ((siteAppendEquiv S A B).symm (z₁, y₂)) () * star (g.ω y₂ ()) := by
  by_cases hA : V.LiveWord A
  swap
  · rw [(contractState f g).ω_eq_zero_of_not_liveWord_tgt fun h => hA (VerComp.LiveWord.left h),
      f.ω_eq_zero_of_not_liveWord_tgt fun h => hA (VerComp.LiveWord.left h)]
    simp
  rw [contractState, NMor.ω_comp, Matrix.mul_apply, NMor.ω_tensor, NMor.ω_id A hA, NMor.ω_adj]
  rw [← (siteAppendEquiv S A B).symm.sum_comp, Fintype.sum_prod_type]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
    siteAdj, Matrix.map_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single z₁]
  · simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [mul_comm]
    rfl
  · intro y₁ _ hy₁
    simp [Ne.symm hy₁]
  · simp

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- Appending the empty word keeps the length. -/
theorem length_append_nil (A : List (Fin V.pieces)) : (A ++ []).length = A.length := by simp

/-- The site function of an index of `A ++ []` is that of its left part. -/
theorem vOf_append_nil {A : List (Fin V.pieces)} (z₁ : WordSiteIdx S A) :
    vOf ((siteAppendEquiv S A []).symm (z₁, ())) =
      fun k => vOf z₁ (finCongr (length_append_nil A) k) := by
  funext ⟨i, hi⟩
  have hi' : i < A.length := by simpa using hi
  rw [vOf_append_left A [] z₁ () i hi' hi]
  rfl

end VerShared

namespace VerificationData
open VerShared (exists_vOf length_append_nil sitePar tvec_eq_zero vOf vOf_append vOf_append_nil vOf_fst)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- **The tensor of a contraction of states** is the contraction of their tensors. -/
theorem contract_stVec {A B : List (Fin V.pieces)} (f : V.NMor [] (A ++ B)) (g : V.NMor [] B) :
    contractVec (permVecE sitePar (finCongr List.length_append) (stVec f)) (stVec g) =
      permVecE sitePar (finCongr (length_append_nil A))
        (stVec (contractState f g)) := by
  funext v
  rw [permVecE_apply_of_strictMono (strictMono_finCongr _)]
  simp only [contractVec, permVecE_apply_of_strictMono (strictMono_finCongr _)]
  by_cases hv : ∃ z₁ : WordSiteIdx S A, vOf z₁ = v
  · obtain ⟨z₁, rfl⟩ := hv
    rw [← vOf_append_nil, stVec_vOf, contractState_ω]
    have hg : ∀ w, stVec g w = ∑ y₂ : WordSiteIdx S B, if vOf y₂ = w then g.ω y₂ () else 0 :=
      fun w => rfl
    simp only [hg, star_sum, apply_ite star, star_zero, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    rw [← vOf_append, stVec_vOf]
  · have hR : ¬ ∃ z : WordSiteIdx S (A ++ []), vOf z = fun k =>
        v (finCongr (length_append_nil A) k) := by
      rintro ⟨z, hz⟩
      apply hv
      refine exists_vOf v fun i => ?_
      have h1 := congrFun hz ((finCongr (length_append_nil A)).symm i)
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1, vOf_fst]
      simp
    have h0 : stVec (contractState f g) (fun k => v (finCongr (length_append_nil A) k)) = 0 :=
      tvec_eq_zero _ hR
    rw [h0]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [stVec, tvec_eq_zero, zero_mul]
    rintro ⟨z, hz⟩
    apply hv
    refine exists_vOf v fun i => ?_
    have h1 := congrFun hz ((finCongr (List.length_append (as := A) (bs := B))).symm
      (Fin.castAdd B.length i))
    simp only [Equiv.apply_symm_apply, Fin.append_left] at h1
    rw [← h1, vOf_fst]
    have hi : i.val < A.length := i.isLt
    simp [List.getElem_append_left hi]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
