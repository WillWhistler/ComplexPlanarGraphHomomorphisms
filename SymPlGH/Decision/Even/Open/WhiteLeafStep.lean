module

public import SymPlGH.Decision.Even.Open.BigonMerge
public import SymPlGH.Decision.Even.Open.DiskBend
public import SymPlGH.Decision.Even.Open.FoldedEmission
public import SymPlGH.Decision.Even.Open.RegionPlane
public import SymPlGH.Decision.Even.Open.OldCollect

/-!
# The folded white petal between two frames

Lemma 14.11 (the unshaded leaf with repeated host: by the corner law the coefficient on the interior input `ψ`
is `Σ_i (s_{ix} ⊗ P_i)(1 ⊗ F)(ψ)(1 ⊗ P_x) = (1 ⊗ F)(Σ_i (s_{ix} ⊗ h^Y_{xi})ψ) (1 ⊗ P_x)`, so the diagonal
block is that of the entire word `VY`; at the cut just before `V` the normal form writes `ψ = L ω_N` with `L`
natural for the hub, and the block gives `L h^N_{xx} ω_N`; the genuine cup checked by the certificate has one
leg entering `L` and the other feeding the tested decoder at the hub; the interval stays once as a fringe, the
two hub incidences become one, and the leaf disappears), on the open state.

The hub of the shore `s` is rooted at its corner `P_j` (colour `x`), bare; the stack on the stem of its corner `P_i`
(word `V`, first sides `a` read by the petal, second sides `b` read by the face beyond the stem) hangs from the root
COPY. The host interval between `P_i` and `P_j` is the fringes `I₁`, the corner of the leaf `u` (its tree `T_u`) and
the fringes `I₂`; the petal reads `a` and the legs `y` of the interval through `Σ_m L(·, m) ω(m)`, `L` natural for the
passage of the hub. Summed over the colours of `P_i` and of the leaf and over the indices of `a`, `b`, `y`: the leaf
is the fringe `j_{s_u}(T_u)` (`fringeMat_insert_leaf`); the corner law of the interval moves `P_i` across it, which
leaves the interval once, renamed, before `P_j` and the passage `h^Y_{xi}` on its old legs (`sum_trace_pass`); with
the stack this is the diagonal block `T_{xx}` of the whole word `V^∨ Y`; naturality brings it onto the gathered vacuum,
`T_{xx} L = L h^A_{xx}`, and the emission law gives `h^A_{xx} ω = c · d(x)`. After the move the hub reads the decoder
`d` at its root colour on the new legs `n`, the interval sits before the merged corner with new legs `y'`, and the face
beyond the stem of `P_i` reads `y'` and `n` through `c · L`. The value is kept.

* `corner_mul_corner`, `fringeMat_insert_leaf`: two corners of a shore; a corner with its tree inside an interval.
* `isNaturalMap_feedRight`, `NFTerm.state_feedA`, `NFTerm.state_feedB`, `emit_of_foldedEmission`:
  the term of the petal as `Σ_m L(·, m) ω(m)` with `L` natural, for a hub of either shore, and the emission law of
  a current from the folded emission of the kit.
* `whiteLeaf_core`: the identity on assignments.
* `sumVars_surgery_swap`: the surgery of a value that replaces legs and removes corner names.
* `compose_mem`: a plane map composed with a plane state along a block of its reading is plane, the region lemma of
  the move (the face beyond the stem of `P_i` reads the emitted state where it read the stack); the same lemma gives
  the face beyond the deleted `P` of the white bigon.
* `WhiteLeafStep`, `WhiteLeafStep.value_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Corners of one shore -/

section Corners

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0)

include hH hn in
/-- **Two corners of one shore**: `C_j C_t = [t = j] C_j`. -/
theorem corner_mul_corner (s : Bool) (j t : Fin n) :
    corner H s j * corner H s t = if t = j then corner H s j else 0 := by
  cases s
  · simp only [corner, Bool.false_eq_true, ↓reduceIte]
    exact Pc_mul_Pc j t
  · simp only [corner, ↓reduceIte]
    exact Qc_mul_Qc hH hn j t

end Corners

/-! ### A corner with its tree inside an interval -/

/-- **A corner with its tree is a fringe leaf** (Lemma 14.8: the single corner of the
unmarked degree-two vertex, including all its grafts, is a fringe when read from its host): summed over its colour,
the tree of a vertex with a single corner, times its corner inside a host interval, is the leaf `j_s` of the tree in
that interval. -/
theorem fringeMat_insert_leaf {Kt : OpenKit} (s : Bool) (T : CTree) (I₁ I₂ : List (Bool × CTree)) (κ ℓ : ℕ → ℕ)
    (A B : Matrix (Fin Kt.q) (Fin Kt.q) ℂ) :
    ∑ c : Fin Kt.q, T.val (Kt.strand s) c.val κ ℓ *
        Matrix.trace (A * fringeMat Kt I₁ κ ℓ * cornerAt Kt s c.val * fringeMat Kt I₂ κ ℓ * B) =
      Matrix.trace (A * fringeMat Kt (I₁ ++ (s, T) :: I₂) κ ℓ * B) := by
  rw [fringeMat_append]
  have e : fringeMat Kt ((s, T) :: I₂) κ ℓ =
      jLeaf Kt.H s (fun x => T.val (Kt.strand s) x κ ℓ) * fringeMat Kt I₂ κ ℓ := by
    simp only [fringeMat, List.map_cons, List.prod_cons]
  rw [e, jLeaf]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cornerAt_of_lt s c.isLt, Fin.eta]
  simp only [Matrix.mul_assoc]

/-! ### The term of the petal -/

section Feed

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}

/-- **A natural map fed by a natural state on its last inputs** (the mirror of `isNaturalMap_feed`): if
`J : A B → Y` is natural and the state `ω` on `B` is natural, then `J(I_A ⊗ ω) : A → Y` is natural. -/
theorem isNaturalMap_feedRight (A B Y : Word) (J : List ℕ → List ℕ → K) (ω : List ℕ → K)
    (natJ : IsNaturalMap dim n h (A ++ B) Y J) (natω : IsNaturalState dim n h B ω) :
    IsNaturalMap dim n h A Y (fun y a => sumOver dim B (fun b => J y (a ++ b) * ω b)) := by
  have nB : IsNaturalMap dim n h [] B (fun o _ => ω o) := isNaturalMap_ofState natω
  have nT := isNaturalMap_tensor (isNaturalMap_identity (dim := dim) (n := n) (h := h) A) nB
  rw [List.append_nil] at nT
  have nC := isNaturalMap_comp nT natJ
  refine isNaturalMap_congr nC fun y a vy va => ?_
  have la : a.length = A.length := (List.Forall₂.length_eq va).symm
  rw [sumOver_append_words]
  calc _ = sumOver dim A (fun a' => (if a = a' then (1 : K) else 0) *
          sumOver dim B (fun b => J y (a' ++ b) * ω b)) := by
        refine sumOver_congr dim A fun a' va' => ?_
        have la' : a'.length = A.length := (List.Forall₂.length_eq va').symm
        rw [← sumOver_mul_left]
        refine sumOver_congr dim B fun b _ => ?_
        rw [List.take_left' la', List.drop_left' la', List.take_of_length_le (le_of_eq la)]
        by_cases e : a = a'
        · rw [ite_eq_left e.symm, ite_eq_left e]; ring
        · rw [ite_eq_right (fun e' => e e'.symm), ite_eq_right e]; ring
    _ = _ := MagicBlocks.sumOver_delta dim A a va (fun a' => sumOver dim B (fun b => J y (a' ++ b) * ω b))

end Feed

/-- **The term at a hub of the shore `L`**: the vacuum of `B` fed into `J`, then the vacuum of `A`. -/
theorem NFTerm.state_feedA (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (τ : NFTerm) (z : List ℕ) :
    τ.state dim vac z = sumOver dim τ.A.toList (fun m =>
      sumOver dim τ.B.toList (fun b => τ.J z (b ++ m) * vacProd vac τ.B.toList b) * vacProd vac τ.A.toList m) := by
  simp only [NFTerm.state, NFTerm.word]
  rw [sumOver_append_words, sumOver_comm dim]
  refine sumOver_congr dim _ fun m _ => ?_
  rw [← sumOver_mul_right' dim]
  refine sumOver_congr dim _ fun b vb => ?_
  rw [NFLaws.vacProd_append vac (List.Forall₂.length_eq vb).symm _ m]
  ring

/-- **The term at a hub of the shore `R`**: the vacuum of `A` fed into `J`, then the vacuum of `B`. -/
theorem NFTerm.state_feedB (dim : ℕ → ℕ) (vac : Letter → ℕ → ℂ) (τ : NFTerm) (z : List ℕ) :
    τ.state dim vac z = sumOver dim τ.B.toList (fun m =>
      sumOver dim τ.A.toList (fun a => τ.J z (m ++ a) * vacProd vac τ.A.toList a) * vacProd vac τ.B.toList m) := by
  simp only [NFTerm.state, NFTerm.word]
  rw [sumOver_append_words]
  refine sumOver_congr dim _ fun m vm => ?_
  rw [← sumOver_mul_right' dim]
  refine sumOver_congr dim _ fun a _ => ?_
  rw [NFLaws.vacProd_append vac (List.Forall₂.length_eq vm).symm _ a]
  ring

/-- **The emission law of a current** from the folded emission of the kit (Lemma 14.11; the diagonal reader test of
Section 42): for a current `N`
of the bank of the shore `s`, the diagonal block of the passage of `s` on `[N]` applied to the vacuum is the constant
times the listed decoder. -/
theorem emit_of_foldedEmission {Kt : OpenKit} (s : Bool) (N : Letter) (vac : Letter → ℕ → ℂ) (d : ℕ) (c : ℂ)
    (hfold : ∀ x < Kt.q, ∀ a < Kt.dim N.1,
      ∑ a' : Fin (Kt.dim N.1), Kt.pass s N x x a a'.val * vac N a'.val = c * Kt.decEntry s d x [a])
    (x : ℕ) (hx : x < Kt.q) (m' : List ℕ) (vm' : Valid Kt.dim [N] m') :
    sumOver Kt.dim [N] (fun m => wordBlock Kt.q (Kt.pass s) [N] x x m' m * vacProd vac [N] m) =
      c * Kt.decEntry s d x m' := by
  obtain ⟨a, rfl⟩ : ∃ a, m' = [a] := by
    cases vm' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have ha : a < Kt.dim N.1 := by cases vm'; assumption
  rw [← hfold x hx a ha]
  simp only [sumOver, wordBlock, vacProd, mul_one]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin Kt.q) (fun k _ hk => by
      have : ¬ x = k.val := fun e => hk (Fin.ext e.symm)
      simp [this]) (by simp)]
  simp

/-! ### The identity on assignments -/

section Core

variable {Kt : OpenKit} (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0)

include hH hn in
/-- **The folded white petal on assignments** (Section 14): `β` the assignment of the second sides
of the stack of `P_i` (on `V^∨`), `α` that of its first sides read reversed (on `V`), `υ` that of the legs of the
interval (on `Y`); `x` the root colour of the hub. Summed over the colour `i` of `P_i`, the stack and the corner law
of the interval give the diagonal block of `V^∨ Y`, naturality of `L` moves it onto the vacuum `ω`, and the emission
law replaces `h^A_{xx} ω` by `c · d`. -/
theorem whiteLeaf_core (s : Bool) (Vm Y Aw : Word)
    (mateV : ∀ z ∈ Vm, ∀ j i a b, Kt.pass s (z.1, !z.2) j i a b = Kt.pass s z i j b a)
    (F : List ℕ → Matrix (Fin Kt.q) (Fin Kt.q) ℂ) (hF : CornerLaw Kt.q Kt.H s Kt.dim (Kt.pass s) Y F)
    (L : List ℕ → List ℕ → ℂ) (nat_l : IsNaturalMap Kt.dim Kt.q (Kt.pass s) Aw (WordNode.dualWord Vm ++ Y) L)
    (ω : List ℕ → ℂ) (c : ℂ) (dec : List ℕ → ℂ) (x : ℕ) (hx : x < Kt.q)
    (emit : ∀ m', Valid Kt.dim Aw m' →
      sumOver Kt.dim Aw (fun m => wordBlock Kt.q (Kt.pass s) Aw x x m' m * ω m) = c * dec m')
    (X₀ X₁ : Matrix (Fin Kt.q) (Fin Kt.q) ℂ) (R : List ℕ → ℂ) :
    ∑ i : Fin Kt.q, sumOver Kt.dim (WordNode.dualWord Vm) (fun β => sumOver Kt.dim Vm (fun α =>
      sumOver Kt.dim Y (fun υ =>
        (wordBlock Kt.q (Kt.pass s) Vm x i.val α β.reverse *
          Matrix.trace (X₀ * corner Kt.H s i * F υ * corner Kt.H s ⟨x, hx⟩ * X₁)) *
        (sumOver Kt.dim Aw (fun m => L (α.reverse ++ υ) m * ω m) * R β)))) =
    sumOver Kt.dim Y (fun υ => sumOver Kt.dim Aw (fun m' =>
      (dec m' * Matrix.trace (X₀ * F υ * corner Kt.H s ⟨x, hx⟩ * X₁)) *
        sumOver Kt.dim (WordNode.dualWord Vm) (fun β => c * L (β ++ υ) m' * R β))) := by
  set U := WordNode.dualWord Vm with hU
  set P := corner Kt.H s ⟨x, hx⟩ with hP
  have lenU : U.length = Vm.length := by simp [hU, WordNode.dualWord]
  set T : List ℕ → List ℕ → ℂ := fun z' z => wordBlock Kt.q (Kt.pass s) (U ++ Y) x x z' z with hT
  -- the corner `P_i` passes the interval and meets `P_x`; with the stack, the diagonal block of `V^∨ Y`
  have stepA : ∀ β α υ, Valid Kt.dim U β → Valid Kt.dim Vm α → Valid Kt.dim Y υ →
      ∑ i : Fin Kt.q, wordBlock Kt.q (Kt.pass s) Vm x i.val α β.reverse *
          Matrix.trace (X₀ * corner Kt.H s i * F υ * P * X₁) =
        sumOver Kt.dim Y (fun υ'' => T (β ++ υ'') (α.reverse ++ υ) * Matrix.trace (X₀ * F υ'' * P * X₁)) := by
    intro β α υ vβ vα vυ
    have e₁ : ∀ i : Fin Kt.q, Matrix.trace (X₀ * corner Kt.H s i * F υ * P * X₁) =
        Matrix.trace (X₀ * corner Kt.H s i * F υ * (P * X₁)) := fun i => by rw [Matrix.mul_assoc _ P X₁]
    simp only [e₁]
    rw [sum_trace_pass hF X₀ (P * X₁) (fun c => wordBlock Kt.q (Kt.pass s) Vm x c α β.reverse) υ vυ,
      Finset.sum_eq_single (⟨x, hx⟩ : Fin Kt.q) (fun j _ hj => ?_) (by simp)]
    · refine sumOver_congr Kt.dim Y fun υ'' _ => ?_
      have hPP : Matrix.trace (X₀ * F υ'' * P * (P * X₁)) = Matrix.trace (X₀ * F υ'' * P * X₁) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ P P, hP, corner_mul_corner hH hn, ite_eq_left rfl]
      rw [hPP]
      congr 1
      show _ = wordBlock Kt.q (Kt.pass s) (U ++ Y) x x (β ++ υ'') (α.reverse ++ υ)
      rw [wordBlock_append Kt.q (Kt.pass s) Y x υ'' υ U x β α.reverse hx
        (by rw [← vβ.length_eq]) (by rw [List.length_reverse, ← vα.length_eq, lenU])]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd := wordBlock_dualWord Kt.q (Kt.pass s) Vm mateV k.val x β.reverse α k.isLt hx
        (by rw [List.length_reverse, ← vβ.length_eq, lenU]) (by rw [← vα.length_eq])
      rw [List.reverse_reverse] at hd
      rw [← hd]
    · refine (sumOver_congr Kt.dim Y fun υ'' _ => ?_).trans (sumOver_zero' Kt.dim Y)
      have hne : ¬ (⟨x, hx⟩ : Fin Kt.q) = j := fun e => hj e.symm
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (corner Kt.H s j) P, hP, corner_mul_corner hH hn,
        ite_eq_right hne, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
  -- the diagonal block on the state `Σ_m L(·, m) ω(m)`
  have stepC : ∀ z', Valid Kt.dim (U ++ Y) z' →
      sumOver Kt.dim (U ++ Y) (fun z => T z' z * sumOver Kt.dim Aw (fun m => L z m * ω m)) =
        sumOver Kt.dim Aw (fun m' => L z' m' * (c * dec m')) := by
    intro z' vz'
    calc _ = sumOver Kt.dim (U ++ Y) (fun z => sumOver Kt.dim Aw (fun m => T z' z * L z m * ω m)) :=
          sumOver_congr Kt.dim _ fun z _ => by
            rw [← sumOver_mul_left]; exact sumOver_congr Kt.dim _ fun m _ => by ring
      _ = sumOver Kt.dim Aw (fun m => sumOver Kt.dim (U ++ Y) (fun z => T z' z * L z m * ω m)) :=
          sumOver_comm Kt.dim _ _ _
      _ = sumOver Kt.dim Aw (fun m => sumOver Kt.dim (U ++ Y) (fun z => T z' z * L z m) * ω m) :=
          sumOver_congr Kt.dim _ fun m _ => (sumOver_mul_right' Kt.dim _ (ω m) _)
      _ = sumOver Kt.dim Aw (fun m => sumOver Kt.dim Aw (fun m' =>
            L z' m' * wordBlock Kt.q (Kt.pass s) Aw x x m' m) * ω m) :=
          sumOver_congr Kt.dim _ fun m vm => by rw [hT, nat_l x x hx hx z' m vz' vm]
      _ = sumOver Kt.dim Aw (fun m => sumOver Kt.dim Aw (fun m' =>
            L z' m' * wordBlock Kt.q (Kt.pass s) Aw x x m' m * ω m)) :=
          sumOver_congr Kt.dim _ fun m _ => (sumOver_mul_right' Kt.dim _ (ω m) _).symm
      _ = sumOver Kt.dim Aw (fun m' => sumOver Kt.dim Aw (fun m =>
            L z' m' * wordBlock Kt.q (Kt.pass s) Aw x x m' m * ω m)) := sumOver_comm Kt.dim _ _ _
      _ = sumOver Kt.dim Aw (fun m' => L z' m' *
            sumOver Kt.dim Aw (fun m => wordBlock Kt.q (Kt.pass s) Aw x x m' m * ω m)) :=
          sumOver_congr Kt.dim _ fun m' _ => by
            rw [← sumOver_mul_left]; exact sumOver_congr Kt.dim _ fun m _ => by ring
      _ = _ := sumOver_congr Kt.dim _ fun m' vm' => by rw [emit m' vm']
  -- at a fixed assignment `β` of the second sides
  have stepB : ∀ β, Valid Kt.dim U β →
      ∑ i : Fin Kt.q, sumOver Kt.dim Vm (fun α => sumOver Kt.dim Y (fun υ =>
        (wordBlock Kt.q (Kt.pass s) Vm x i.val α β.reverse *
          Matrix.trace (X₀ * corner Kt.H s i * F υ * P * X₁)) *
          sumOver Kt.dim Aw (fun m => L (α.reverse ++ υ) m * ω m))) =
      sumOver Kt.dim Y (fun υ'' => Matrix.trace (X₀ * F υ'' * P * X₁) *
        sumOver Kt.dim Aw (fun m' => L (β ++ υ'') m' * (c * dec m'))) := by
    intro β vβ
    set G : List ℕ → ℂ := fun z => sumOver Kt.dim Aw (fun m => L z m * ω m) with hG
    calc _ = sumOver Kt.dim Vm (fun α => sumOver Kt.dim Y (fun υ =>
            (∑ i : Fin Kt.q, wordBlock Kt.q (Kt.pass s) Vm x i.val α β.reverse *
              Matrix.trace (X₀ * corner Kt.H s i * F υ * P * X₁)) * G (α.reverse ++ υ))) := by
          rw [← sumOver_finset_sum_gen]
          refine sumOver_congr Kt.dim _ fun α _ => ?_
          rw [← sumOver_finset_sum_gen]
          exact sumOver_congr Kt.dim _ fun υ _ => by rw [Finset.sum_mul]
      _ = sumOver Kt.dim Vm (fun α => sumOver Kt.dim Y (fun υ => sumOver Kt.dim Y (fun υ'' =>
            Matrix.trace (X₀ * F υ'' * P * X₁) * (T (β ++ υ'') (α.reverse ++ υ) * G (α.reverse ++ υ))))) := by
          refine sumOver_congr Kt.dim _ fun α vα => sumOver_congr Kt.dim _ fun υ vυ => ?_
          rw [stepA β α υ vβ vα vυ, ← sumOver_mul_right' Kt.dim]
          exact sumOver_congr Kt.dim _ fun υ'' _ => by ring
      _ = sumOver Kt.dim Vm (fun α => sumOver Kt.dim Y (fun υ'' => sumOver Kt.dim Y (fun υ =>
            Matrix.trace (X₀ * F υ'' * P * X₁) * (T (β ++ υ'') (α.reverse ++ υ) * G (α.reverse ++ υ))))) :=
          sumOver_congr Kt.dim _ fun α _ => sumOver_comm Kt.dim _ _ _
      _ = sumOver Kt.dim Y (fun υ'' => sumOver Kt.dim Vm (fun α => sumOver Kt.dim Y (fun υ =>
            Matrix.trace (X₀ * F υ'' * P * X₁) * (T (β ++ υ'') (α.reverse ++ υ) * G (α.reverse ++ υ))))) :=
          sumOver_comm Kt.dim _ _ _
      _ = sumOver Kt.dim Y (fun υ'' => Matrix.trace (X₀ * F υ'' * P * X₁) *
            sumOver Kt.dim (U ++ Y) (fun z => T (β ++ υ'') z * G z)) := by
          refine sumOver_congr Kt.dim _ fun υ'' _ => ?_
          rw [sumOver_append_words, hU, SymPlGH.Record.Direct.sumOver_dualWord, ← sumOver_mul_left]
          refine sumOver_congr Kt.dim _ fun α _ => ?_
          rw [← sumOver_mul_left]
      _ = _ := sumOver_congr Kt.dim _ fun υ'' vυ'' => by
          rw [stepC (β ++ υ'') (valid_append_iff.mpr ⟨β, υ'', rfl, vβ, vυ''⟩)]
  -- the two sides
  calc _ = sumOver Kt.dim U (fun β => R β * ∑ i : Fin Kt.q, sumOver Kt.dim Vm (fun α => sumOver Kt.dim Y (fun υ =>
          (wordBlock Kt.q (Kt.pass s) Vm x i.val α β.reverse *
            Matrix.trace (X₀ * corner Kt.H s i * F υ * P * X₁)) *
            sumOver Kt.dim Aw (fun m => L (α.reverse ++ υ) m * ω m)))) := by
        rw [← sumOver_finset_sum_gen]
        refine sumOver_congr Kt.dim _ fun β _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sumOver_mul_left]
        refine sumOver_congr Kt.dim _ fun α _ => ?_
        rw [← sumOver_mul_left]
        exact sumOver_congr Kt.dim _ fun υ _ => by ring
    _ = sumOver Kt.dim U (fun β => R β * sumOver Kt.dim Y (fun υ'' => Matrix.trace (X₀ * F υ'' * P * X₁) *
          sumOver Kt.dim Aw (fun m' => L (β ++ υ'') m' * (c * dec m')))) :=
        sumOver_congr Kt.dim _ fun β vβ => by rw [stepB β vβ]
    _ = sumOver Kt.dim U (fun β => sumOver Kt.dim Y (fun υ => sumOver Kt.dim Aw (fun m' =>
          (dec m' * Matrix.trace (X₀ * F υ * P * X₁)) * (c * L (β ++ υ) m' * R β)))) := by
        refine sumOver_congr Kt.dim _ fun β _ => ?_
        rw [← sumOver_mul_left]
        refine sumOver_congr Kt.dim _ fun υ _ => ?_
        rw [← sumOver_mul_left, ← sumOver_mul_left]
        exact sumOver_congr Kt.dim _ fun m' _ => by ring
    _ = sumOver Kt.dim Y (fun υ => sumOver Kt.dim U (fun β => sumOver Kt.dim Aw (fun m' =>
          (dec m' * Matrix.trace (X₀ * F υ * P * X₁)) * (c * L (β ++ υ) m' * R β)))) := sumOver_comm Kt.dim _ _ _
    _ = sumOver Kt.dim Y (fun υ => sumOver Kt.dim Aw (fun m' => sumOver Kt.dim U (fun β =>
          (dec m' * Matrix.trace (X₀ * F υ * P * X₁)) * (c * L (β ++ υ) m' * R β)))) :=
        sumOver_congr Kt.dim _ fun υ _ => sumOver_comm Kt.dim _ _ _
    _ = _ := sumOver_congr Kt.dim _ fun υ _ => sumOver_congr Kt.dim _ fun m' _ => sumOver_mul_left Kt.dim _ _ _

end Core

/-! ### The surgery of a value that replaces legs -/

/-- **The surgery of a value that replaces legs and removes corner names**: the colours of the names `gone` and the
indices of the legs `rem` leave the sum and the legs `new` enter it, when at every visited assignment of the other
names the two sums agree up to the scalar `s`. -/
theorem sumVars_surgery_swap (q : ℕ) (ldim ldim' : ℕ → ℕ) (corners corners' gone legs legs' others rem new : List ℕ)
    (hc : corners.Perm (gone ++ corners')) (hcnd : corners.Nodup)
    (hl : legs.Perm (others ++ rem)) (hlnd : legs.Nodup) (hl' : legs'.Perm (others ++ new)) (hlnd' : legs'.Nodup)
    (hld : ∀ m ∈ others, ldim' m = ldim m) (I I' : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) (s : ℂ) (base lbase : ℕ → ℕ)
    (hpt : ∀ κ ℓ, Visits (fun _ => q) corners' base κ → Visits ldim others lbase ℓ →
      sumVars (fun _ => q) gone (fun κ₁ => sumVars ldim rem (I κ₁) ℓ) κ = s * sumVars ldim' new (I' κ) ℓ) :
    sumVars (fun _ => q) corners (fun κ => sumVars ldim legs (I κ) lbase) base =
      s * sumVars (fun _ => q) corners' (fun κ => sumVars ldim' legs' (I' κ) lbase) base := by
  rw [sumVars_perm _ hc hcnd, sumVars_append, sumVars_disjoint_comm _ gone corners' (hc.nodup_iff.mp hcnd),
    ← sumVars_mul_left]
  refine sumVars_congr_on _ corners' _ _ base fun κ hκ => ?_
  rw [sumVars_perm _ hl' hlnd', sumVars_append, sumVars_congr_range ldim' ldim others hld, ← sumVars_mul_left]
  have e : ∀ κ₁, sumVars ldim legs (I κ₁) lbase =
      sumVars ldim others (fun ℓ => sumVars ldim rem (I κ₁) ℓ) lbase := fun κ₁ => by
    rw [sumVars_perm _ hl hlnd, sumVars_append]
  simp only [e]
  rw [sumVars_sumVars_comm]
  exact sumVars_congr_on _ others _ _ lbase fun ℓ hℓ => hpt κ ℓ hκ hℓ

/-! ### The folded white petal between two frames -/

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- **The folded white petal between two frames** (Lemma 14.11, the unshaded leaf with repeated host),
per term of the normal form of the petal. The hub of the shore `s` is rooted at its corner `nj`, bare; the stack of the
corner `ki` (word `Vm`, sides `a` and `b`) hangs from its root COPY; the host interval between `ki` and `nj` is the
fringes `I₁`, the corner `ku` of the leaf (tree `Tu`, shore `su`) and the fringes `I₂`; the petal reads `a` and the legs
of the interval through `Σ_m L(·, m) ω(m)`. After the move the corners `ki` and `ku` and the legs `b`, `a` and those of
the interval are gone; the hub reads the decoder `dec` at its root colour on the new legs `n`; the interval, with the
leaf as a fringe, stands before the corner `nj` with the new legs `y'`; the face beyond the stem of `ki`, which read
`b`, reads `y'` and `n` through `c · L`. `Ψ` is the rest of the vertex trees, `X₀`, `X₁` the rest of the host of the
face, `Rh` the other hosts, `Rd` the other regions and the outer content; they do not read the removed or the new
names. -/
structure WhiteLeafStep (Kt : OpenKit) (s : Bool) (Vm Aw : Word) (fr fr' : Frame D) where
  ki : ℕ
  ku : ℕ
  nj : ℕ
  su : Bool
  Tu : CTree
  I₁ : List (Bool × CTree)
  I₂ : List (Bool × CTree)
  a : List ℕ
  b : List ℕ
  y' : List ℕ
  n : List ℕ
  others : List ℕ
  L : List ℕ → List ℕ → ℂ
  ω : List ℕ → ℂ
  c : ℂ
  dec : ℕ → List ℕ → ℂ
  Ψ : (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  X₀ : (ℕ → ℕ) → (ℕ → ℕ) → Matrix (Fin Kt.q) (Fin Kt.q) ℂ
  X₁ : (ℕ → ℕ) → (ℕ → ℕ) → Matrix (Fin Kt.q) (Fin Kt.q) ℂ
  Rh : (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  Rd : (ℕ → ℕ) → (ℕ → ℕ) → ℂ
  corners_perm : fr.corners.Perm ([ki, ku] ++ fr'.corners)
  corners_nodup : fr.corners.Nodup
  nj_mem : nj ∈ fr'.corners
  legs_perm : fr.legs.Perm (others ++ (b ++ (a ++ intervalLegs (I₁ ++ (su, Tu) :: I₂))))
  legs_nodup : fr.legs.Nodup
  legs'_perm : fr'.legs.Perm (others ++ (y' ++ n))
  legs'_nodup : fr'.legs.Nodup
  ltr_others : ∀ m ∈ others, fr'.ltr m = fr.ltr m
  fresh : ∀ m ∈ b, m ∉ y' ++ n
  dims_a : a.map (fun m => (fr.ltr m).1) = (Vm.map Prod.fst).reverse
  dims_b : b.map (fun m => (fr.ltr m).1) = Vm.map Prod.fst
  dims_y : (intervalLegs (I₁ ++ (su, Tu) :: I₂)).map (fun m => (fr.ltr m).1) =
    (intervalWord Kt (I₁ ++ (su, Tu) :: I₂)).map Prod.fst
  dims_y' : y'.map (fun m => (fr'.ltr m).1) = (intervalWord Kt (I₁ ++ (su, Tu) :: I₂)).map Prod.fst
  dims_n : n.map (fun m => (fr'.ltr m).1) = Aw.map Prod.fst
  vert : ∀ κ ℓ : ℕ → ℕ, (∀ k ∈ fr.corners, κ k < Kt.q) → fr.vertexProd Kt κ ℓ =
    wordBlock Kt.q (Kt.pass s) Vm (κ nj) (κ ki) (a.map ℓ).reverse (b.map ℓ) * Tu.val (Kt.strand su) (κ ku) κ ℓ *
      Ψ κ ℓ
  vert' : ∀ κ ℓ : ℕ → ℕ, fr'.vertexProd Kt κ ℓ = dec (κ nj) (n.map ℓ) * Ψ κ ℓ
  host : ∀ κ ℓ : ℕ → ℕ, fr.hostProd Kt κ ℓ =
    Matrix.trace (X₀ κ ℓ * cornerAt Kt s (κ ki) * fringeMat Kt I₁ κ ℓ * cornerAt Kt su (κ ku) *
      fringeMat Kt I₂ κ ℓ * cornerAt Kt s (κ nj) * X₁ κ ℓ) * Rh κ ℓ
  host' : ∀ κ ℓ : ℕ → ℕ, fr'.hostProd Kt κ ℓ =
    Matrix.trace (X₀ κ ℓ * fringeMat Kt (m2Renamed (I₁ ++ (su, Tu) :: I₂) y') κ ℓ * cornerAt Kt s (κ nj) *
      X₁ κ ℓ) * Rh κ ℓ
  region : ∀ κ ℓ : ℕ → ℕ, fr.regionProd ℓ * fr.outerVal Kt κ ℓ =
    sumOver Kt.dim Aw (fun m => L (a.map ℓ ++ (intervalLegs (I₁ ++ (su, Tu) :: I₂)).map ℓ) m * ω m) * Rd κ ℓ
  region' : ∀ κ ℓ : ℕ → ℕ, fr'.regionProd ℓ * fr'.outerVal Kt κ ℓ =
    sumVars (fr.ldim Kt) b (fun ℓ₁ => c * L ((b.map ℓ₁).reverse ++ y'.map ℓ₁) (n.map ℓ₁) * Rd κ ℓ₁) ℓ
  off : ∀ κ κ' ℓ ℓ' : ℕ → ℕ, (∀ m, m ∉ [ki, ku] → κ m = κ' m) →
    (∀ m, m ∉ b ++ (a ++ (intervalLegs (I₁ ++ (su, Tu) :: I₂) ++ (y' ++ n))) → ℓ m = ℓ' m) →
      Ψ κ ℓ = Ψ κ' ℓ' ∧ X₀ κ ℓ = X₀ κ' ℓ' ∧ X₁ κ ℓ = X₁ κ' ℓ' ∧ Rh κ ℓ = Rh κ' ℓ'
  Rd_off : ∀ κ κ' ℓ ℓ' : ℕ → ℕ, (∀ m, m ∉ [ki, ku] → κ m = κ' m) →
    (∀ m, m ∉ a ++ (intervalLegs (I₁ ++ (su, Tu) :: I₂) ++ (y' ++ n)) → ℓ m = ℓ' m) → Rd κ ℓ = Rd κ' ℓ'

namespace WhiteLeafStep

variable {s : Bool} {Vm Aw : Word} {fr fr' : Frame D} (st : WhiteLeafStep Kt s Vm Aw fr fr')

include st in
/-- **The value of the folded white petal** (Section 14): the move keeps the value. -/
theorem value_eq (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
    (mateV : ∀ z ∈ Vm, ∀ j i a b, Kt.pass s (z.1, !z.2) j i a b = Kt.pass s z i j b a)
    (hgood : GoodFringes Kt letters (st.I₁ ++ (st.su, st.Tu) :: st.I₂))
    (hpass : LeavesPass (H := Kt.H) s Kt.dim (Kt.pass s) ((st.I₁ ++ (st.su, st.Tu) :: st.I₂).map (toFringe Kt)))
    (nat_l : IsNaturalMap Kt.dim Kt.q (Kt.pass s) Aw
      (WordNode.dualWord Vm ++ intervalWord Kt (st.I₁ ++ (st.su, st.Tu) :: st.I₂)) st.L)
    (emit : ∀ x < Kt.q, ∀ m', Valid Kt.dim Aw m' →
      sumOver Kt.dim Aw (fun m => wordBlock Kt.q (Kt.pass s) Aw x x m' m * st.ω m) = st.c * st.dec x m')
    (m₁ m₂ : ℕ) : fr.value Kt m₁ m₂ = fr'.value Kt m₁ m₂ := by
  set Ifr := st.I₁ ++ (st.su, st.Tu) :: st.I₂ with hIfr
  set yl := intervalLegs Ifr with hyl
  set Y := intervalWord Kt Ifr with hY
  -- the names
  have hcn : ([st.ki, st.ku] ++ fr'.corners).Nodup := st.corners_perm.nodup_iff.mp st.corners_nodup
  have hik : st.ki ≠ st.ku := by
    intro e
    have := (List.nodup_append.mp hcn).1
    simp [e] at this
  have hgone : ∀ m ∈ fr'.corners, m ≠ st.ki ∧ m ≠ st.ku := fun m hm =>
    ⟨fun e => (List.nodup_append.mp hcn).2.2 st.ki (by simp) m hm e.symm,
      fun e => (List.nodup_append.mp hcn).2.2 st.ku (by simp) m hm e.symm⟩
  have hln : (st.others ++ (st.b ++ (st.a ++ yl))).Nodup := st.legs_perm.nodup_iff.mp st.legs_nodup
  have nbay : (st.b ++ (st.a ++ yl)).Nodup := (List.nodup_append.mp hln).2.1
  have oth : ∀ m ∈ st.others, m ∉ st.b ++ (st.a ++ yl) := fun m hm hm' =>
    (List.nodup_append.mp hln).2.2 m hm m hm' rfl
  have ndb : st.b.Nodup := (List.nodup_append.mp nbay).1
  have nay : (st.a ++ yl).Nodup := (List.nodup_append.mp nbay).2.1
  have ndy : yl.Nodup := (List.nodup_append.mp nay).2.1
  have hln' : (st.others ++ (st.y' ++ st.n)).Nodup := st.legs'_perm.nodup_iff.mp st.legs'_nodup
  have nyn : (st.y' ++ st.n).Nodup := (List.nodup_append.mp hln').2.1
  have ndy' : st.y'.Nodup := (List.nodup_append.mp nyn).1
  have ndn : st.n.Nodup := (List.nodup_append.mp nyn).2.1
  have dy'n : ∀ m ∈ st.y', m ∉ st.n := fun m hm hm' => (List.nodup_append.mp nyn).2.2 m hm m hm' rfl
  have hld : fr.ldim Kt = fun m => Kt.dim (fr.ltr m).1 := rfl
  have hld' : fr'.ldim Kt = fun m => Kt.dim (fr'.ltr m).1 := rfl
  have dimsU_b : st.b.map (fun m => (fr.ltr m).1) = ((WordNode.dualWord Vm).map Prod.fst).reverse := by
    rw [map_fst_dualWord, List.reverse_reverse, st.dims_b]
  -- the interval
  have hfl : ∀ f ∈ Ifr, f.2.leaves = [] := fun f hf => (hgood f hf).1
  have hTu : st.Tu.leaves = [] := hfl (st.su, st.Tu) (by simp [hIfr])
  have hI₁ : ∀ f ∈ st.I₁, f.2.leaves = [] := fun f hf => hfl f (by simp [hIfr, hf])
  have hI₂ : ∀ f ∈ st.I₂, f.2.leaves = [] := fun f hf => hfl f (by simp [hIfr, hf])
  have hFY : fringeWord (Ifr.map (toFringe Kt)) = Y := fringeWord_map_toFringe Ifr
  have hF : CornerLaw Kt.q Kt.H s Kt.dim (Kt.pass s) Y (fringeProd Kt.H (Ifr.map (toFringe Kt))) := by
    rw [← hFY]; exact cornerLaw_fringeProd hH hn s _ hpass
  have hylen : yl.length = Y.length := intervalLegs_length Ifr hgood
  have hy'len : st.y'.length = Y.length := length_eq_of_dims fr'.ltr st.dims_y'
  unfold Frame.value
  refine (sumVars_surgery_swap Kt.q (fr.ldim Kt) (fr'.ldim Kt) fr.corners fr'.corners [st.ki, st.ku] fr.legs
    fr'.legs st.others (st.b ++ (st.a ++ yl)) (st.y' ++ st.n) st.corners_perm st.corners_nodup st.legs_perm
    st.legs_nodup st.legs'_perm st.legs'_nodup (fun m hm => by simp only [Frame.ldim, st.ltr_others m hm])
    (fr.integrand Kt) (fr'.integrand Kt) 1 (markBase m₁ m₂) (fun _ => 0) ?_).trans (one_mul _)
  intro κ ℓ hκ hℓ
  have hx : κ st.nj < Kt.q := hκ.1 _ st.nj_mem
  -- the other regions read the second sides of the stack
  set R : List ℕ → ℂ := fun β => st.Ψ κ ℓ * st.Rh κ ℓ * st.Rd κ (assign ℓ st.b.reverse β) with hR
  have hRd : ∀ κ' ℓ' : ℕ → ℕ, (∀ m, m ∉ [st.ki, st.ku] → κ' m = κ m) →
      (∀ m, m ∉ st.b ++ (st.a ++ (yl ++ (st.y' ++ st.n))) → ℓ' m = ℓ m) →
      st.Rd κ' ℓ' = st.Rd κ (assign ℓ st.b.reverse (st.b.map ℓ').reverse) := by
    intro κ' ℓ' hκ' hℓ'
    refine st.Rd_off κ' κ ℓ' _ hκ' fun m hm => ?_
    rw [← List.map_reverse]
    by_cases hmb : m ∈ st.b
    · rw [assign_map_self ℓ' ℓ st.b.reverse (List.nodup_reverse.mpr ndb) m (List.mem_reverse.mpr hmb)]
    · rw [assign_of_not_mem ℓ st.b.reverse _ (fun h => hmb (List.mem_reverse.mp h))]
      exact hℓ' m fun h => by
        rcases List.mem_append.mp h with h | h
        · exact hmb h
        · exact hm h
  -- the old side, at the colour `i` of the corner `ki`
  have hold : ∀ i : Fin Kt.q, ∑ cu : Fin Kt.q, sumVars (fr.ldim Kt) (st.b ++ (st.a ++ yl))
      (fr.integrand Kt (Function.update (Function.update κ st.ki i.val) st.ku cu.val)) ℓ =
      sumOver Kt.dim (WordNode.dualWord Vm) (fun β => sumOver Kt.dim Vm (fun α => sumOver Kt.dim Y (fun υ =>
        (wordBlock Kt.q (Kt.pass s) Vm (κ st.nj) i.val α β.reverse *
          Matrix.trace (st.X₀ κ ℓ * corner Kt.H s i * fringeProd Kt.H (Ifr.map (toFringe Kt)) υ *
            corner Kt.H s ⟨κ st.nj, hx⟩ * st.X₁ κ ℓ)) *
        (sumOver Kt.dim Aw (fun m => st.L (α.reverse ++ υ) m * st.ω m) * R β)))) := by
    intro i
    rw [← sumVars_fin_sum, hld]
    refine (sumVars_congr_on _ _ _ _ ℓ fun ℓ₃ hv => ?_).trans (sumVars_three Kt.dim fr.ltr st.b st.a yl nbay
      (WordNode.dualWord Vm) Vm Y dimsU_b st.dims_a st.dims_y (fun β α υ =>
        (wordBlock Kt.q (Kt.pass s) Vm (κ st.nj) i.val α β.reverse *
          Matrix.trace (st.X₀ κ ℓ * corner Kt.H s i * fringeProd Kt.H (Ifr.map (toFringe Kt)) υ *
            corner Kt.H s ⟨κ st.nj, hx⟩ * st.X₁ κ ℓ)) *
        (sumOver Kt.dim Aw (fun m => st.L (α.reverse ++ υ) m * st.ω m) * R β)) ℓ)
    have hℓ₃ : ∀ m, m ∉ st.b ++ (st.a ++ (yl ++ (st.y' ++ st.n))) → ℓ₃ m = ℓ m := fun m hm =>
      hv.2 m fun h => hm (by
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ h
        · rcases List.mem_append.mp h with h | h
          · exact List.mem_append_right _ (List.mem_append_left _ h)
          · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
    -- the integrand at the colour `cu` of the corner of the leaf
    have pt : ∀ cu : Fin Kt.q, fr.integrand Kt (Function.update (Function.update κ st.ki i.val) st.ku cu.val) ℓ₃ =
        (wordBlock Kt.q (Kt.pass s) Vm (κ st.nj) i.val (st.a.map ℓ₃).reverse (st.b.map ℓ₃) *
          (sumOver Kt.dim Aw (fun m => st.L (st.a.map ℓ₃ ++ yl.map ℓ₃) m * st.ω m) *
            R (st.b.map ℓ₃).reverse)) *
        (st.Tu.val (Kt.strand st.su) cu.val κ ℓ₃ *
          Matrix.trace ((st.X₀ κ ℓ * corner Kt.H s i) * fringeMat Kt st.I₁ κ ℓ₃ * cornerAt Kt st.su cu.val *
            fringeMat Kt st.I₂ κ ℓ₃ * (corner Kt.H s ⟨κ st.nj, hx⟩ * st.X₁ κ ℓ))) := by
      intro cu
      set κ₁ := Function.update (Function.update κ st.ki i.val) st.ku cu.val with hκ₁
      have k_nj : κ₁ st.nj = κ st.nj := by
        rw [hκ₁, Function.update_of_ne (hgone _ st.nj_mem).2, Function.update_of_ne (hgone _ st.nj_mem).1]
      have k_ki : κ₁ st.ki = i.val := by rw [hκ₁, Function.update_of_ne hik, Function.update_self]
      have k_ku : κ₁ st.ku = cu.val := by rw [hκ₁, Function.update_self]
      have k_off : ∀ m, m ∉ [st.ki, st.ku] → κ₁ m = κ m := fun m hm => by
        rw [hκ₁, Function.update_of_ne (fun e => hm (by simp [e])), Function.update_of_ne (fun e => hm (by simp [e]))]
      have off := st.off κ₁ κ ℓ₃ ℓ k_off fun m hm => hℓ₃ m (by simpa [List.append_assoc] using hm)
      have hκ₁ : ∀ k ∈ fr.corners, κ₁ k < Kt.q := by
        intro k hk
        by_cases hki : k = st.ki
        · rw [hki, k_ki]; exact i.isLt
        · by_cases hku : k = st.ku
          · rw [hku, k_ku]; exact cu.isLt
          · have hk' : k ∈ fr'.corners := by
              rcases List.mem_append.mp (st.corners_perm.subset hk) with h | h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with h | h
                · exact absurd h hki
                · exact absurd h hku
              · exact h
            rw [k_off k (by simp [hki, hku])]
            exact hκ.1 k hk'
      simp only [Frame.integrand]
      rw [mul_assoc _ (fr.regionProd ℓ₃), st.region, st.vert κ₁ ℓ₃ hκ₁, st.host, k_nj, k_ki, k_ku, off.1, off.2.1,
        off.2.2.1,
        off.2.2.2, hRd κ₁ ℓ₃ k_off hℓ₃, fringeMat_colours st.I₁ hI₁ κ₁ κ ℓ₃, fringeMat_colours st.I₂ hI₂ κ₁ κ ℓ₃,
        CTree.val_colours_of_leaves_nil st.Tu hTu _ κ₁ κ ℓ₃, cornerAt_of_lt s i.isLt, Fin.eta, cornerAt_of_lt s hx]
      simp only [hR, Matrix.mul_assoc]
      ring
    simp only [pt]
    rw [← Finset.mul_sum, fringeMat_insert_leaf, ← hIfr, fringeMat_eq_fringeProd κ ℓ₃ Ifr hgood]
    simp only [Matrix.mul_assoc, List.reverse_reverse]
    ring
  -- the new side
  have hnew : sumVars (fr'.ldim Kt) (st.y' ++ st.n) (fr'.integrand Kt κ) ℓ =
      sumOver Kt.dim Y (fun υ => sumOver Kt.dim Aw (fun m' =>
        (st.dec (κ st.nj) m' * Matrix.trace (st.X₀ κ ℓ * fringeProd Kt.H (Ifr.map (toFringe Kt)) υ *
          corner Kt.H s ⟨κ st.nj, hx⟩ * st.X₁ κ ℓ)) *
          sumOver Kt.dim (WordNode.dualWord Vm) (fun β => st.c * st.L (β ++ υ) m' * R β))) := by
    rw [hld', sumVars_append]
    refine (sumVars_congr_on _ _ _ _ ℓ fun ℓ₁ hv₁ => ?_).trans (sumVars_block Kt.dim fr'.ltr st.y' ndy' Y st.dims_y'
      (fun υ => sumOver Kt.dim Aw (fun m' =>
        (st.dec (κ st.nj) m' * Matrix.trace (st.X₀ κ ℓ * fringeProd Kt.H (Ifr.map (toFringe Kt)) υ *
          corner Kt.H s ⟨κ st.nj, hx⟩ * st.X₁ κ ℓ)) *
          sumOver Kt.dim (WordNode.dualWord Vm) (fun β => st.c * st.L (β ++ υ) m' * R β))) ℓ)
    refine (sumVars_congr_on _ _ _ _ ℓ₁ fun ℓ₂ hv₂ => ?_).trans (sumVars_block Kt.dim fr'.ltr st.n ndn Aw st.dims_n
      (fun m' => (st.dec (κ st.nj) m' * Matrix.trace (st.X₀ κ ℓ * fringeProd Kt.H (Ifr.map (toFringe Kt))
          (st.y'.map ℓ₁) * corner Kt.H s ⟨κ st.nj, hx⟩ * st.X₁ κ ℓ)) *
        sumOver Kt.dim (WordNode.dualWord Vm) (fun β => st.c * st.L (β ++ st.y'.map ℓ₁) m' * R β)) ℓ₁)
    have hy'₂ : st.y'.map ℓ₂ = st.y'.map ℓ₁ := List.map_congr_left fun m hm => hv₂.2 m (dy'n m hm)
    have hℓ₂ : ∀ m, m ∉ st.y' ++ st.n → ℓ₂ m = ℓ m := fun m hm => by
      rw [hv₂.2 m fun h => hm (List.mem_append_right _ h)]
      exact hv₁.2 m fun h => hm (List.mem_append_left _ h)
    have off := st.off κ κ ℓ₂ ℓ (fun _ _ => rfl) fun m hm => hℓ₂ m fun h => hm (by
      simp only [List.mem_append] at h ⊢; (first | (clear * -; tauto) | tauto))
    -- the renamed interval
    have hren : fringeMat Kt (m2Renamed Ifr st.y') κ ℓ₂ = fringeProd Kt.H (Ifr.map (toFringe Kt)) (st.y'.map ℓ₂) := by
      rw [m2Renamed, fringeMat_mapLegs, fringeMat_eq_fringeProd κ _ Ifr hgood, ← List.map_map,
        map_renameTo yl st.y' ndy (by rw [hylen, hy'len])]
    -- the region of the face beyond the stem
    have hreg : sumVars (fr.ldim Kt) st.b
        (fun ℓ₃ => st.c * st.L ((st.b.map ℓ₃).reverse ++ st.y'.map ℓ₃) (st.n.map ℓ₃) * st.Rd κ ℓ₃) ℓ₂ =
        sumOver Kt.dim (WordNode.dualWord Vm) (fun β =>
          st.c * st.L (β ++ st.y'.map ℓ₂) (st.n.map ℓ₂) * st.Rd κ (assign ℓ st.b.reverse β)) := by
      rw [hld]
      refine (sumVars_congr_on _ _ _ _ ℓ₂ fun ℓ₃ hv₃ => ?_).trans (sumVars_block_rev Kt.dim fr.ltr st.b ndb
        (WordNode.dualWord Vm) dimsU_b (fun β => st.c * st.L (β ++ st.y'.map ℓ₂) (st.n.map ℓ₂) *
          st.Rd κ (assign ℓ st.b.reverse β)) ℓ₂)
      have hy'₃ : st.y'.map ℓ₃ = st.y'.map ℓ₂ :=
        List.map_congr_left fun m hm => hv₃.2 m fun h => st.fresh m h (List.mem_append_left _ hm)
      have hn₃ : st.n.map ℓ₃ = st.n.map ℓ₂ :=
        List.map_congr_left fun m hm => hv₃.2 m fun h => st.fresh m h (List.mem_append_right _ hm)
      have hℓ₃ : ∀ m, m ∉ st.b ++ (st.a ++ (yl ++ (st.y' ++ st.n))) → ℓ₃ m = ℓ m := fun m hm => by
        rw [hv₃.2 m fun h => hm (List.mem_append_left _ h)]
        exact hℓ₂ m fun h => hm (by simp only [List.mem_append] at h ⊢; (first | (clear * -; tauto) | tauto))
      rw [hy'₃, hn₃, hRd κ ℓ₃ (fun _ _ => rfl) hℓ₃]
    simp only [Frame.integrand]
    rw [mul_assoc _ (fr'.regionProd ℓ₂), st.region', hreg, st.vert', st.host', off.1, off.2.1, off.2.2.1, off.2.2.2,
      hren, hy'₂, cornerAt_of_lt s hx]
    have e : sumOver Kt.dim (WordNode.dualWord Vm) (fun β => st.c * st.L (β ++ st.y'.map ℓ₁) (st.n.map ℓ₂) * R β) =
        (st.Ψ κ ℓ * st.Rh κ ℓ) * sumOver Kt.dim (WordNode.dualWord Vm) (fun β =>
          st.c * st.L (β ++ st.y'.map ℓ₁) (st.n.map ℓ₂) * st.Rd κ (assign ℓ st.b.reverse β)) := by
      rw [← sumOver_mul_left]
      exact sumOver_congr Kt.dim _ fun β _ => by simp only [hR]; ring
    rw [e]
    ring
  -- the identity
  simp only [sumVars]
  rw [Finset.sum_congr rfl fun i _ => hold i, hnew, one_mul]
  exact whiteLeaf_core hH hn s Vm Y Aw mateV _ hF st.L nat_l st.ω st.c (st.dec (κ st.nj)) (κ st.nj) hx
    (emit (κ st.nj) hx) (st.X₀ κ ℓ) (st.X₁ κ ℓ) R

end WhiteLeafStep

/-! ### The region lemma -/

section Region

variable {dim : ℕ → ℕ} (PM : SymPlGH.Decision.Even.PlaneMaps dim ℂ)

/-- **A plane map composed with a plane state along a block of its reading is plane** (Section 14: the new old
maps consist of allowed terms and bends; Lemma 14.11, the emitted state in the face beyond the stem): if `R` is
plane on
`A Wb C` and `E` is plane on `Wb^∨ Z`, then reading `Z` in place of the block, `Σ_w R(a w c) · E(w̄ z)`, is plane on
`A Z C`. It is `E` inserted after the block and capped against it (`retireMap_mem`). -/
theorem compose_mem {A Wb C Z : Word} {R E : List ℕ → ℂ} (hR : PM.mem (A ++ Wb ++ C) R)
    (hE : PM.mem (WordNode.dualWord Wb ++ Z) E) :
    PM.mem (A ++ Z ++ C) (fun l => sumOver dim Wb (fun w =>
      R (l.take A.length ++ w ++ (l.drop A.length).drop Z.length) *
        E (w.reverse ++ (l.drop A.length).take Z.length))) := by
  have lWb : (WordNode.dualWord Wb).length = Wb.length := by simp [WordNode.dualWord]
  set X : List ℕ → ℂ := fun k => E ((k.take Wb.length).reverse ++ k.drop Wb.length) with hX
  have hXm : PM.mem (WordNode.dualWord Wb ++ Z ++ []) fun l =>
      X ((l.take Wb.length).reverse ++ (l.drop Wb.length).take Z.length ++
        (l.drop (Wb.length + Z.length)).reverse) := by
    refine PM.ext (PM.cast hE (by simp)) fun l hl => ?_
    have hlen : l.length = Wb.length + Z.length := by
      rw [← hl.length_eq]; simp [lWb]
    obtain ⟨u, z, rfl, hu, hz⟩ := split_len _ hlen
    have e₁ : (u ++ z).take Wb.length = u := List.take_left' hu
    have e₂ : (u ++ z).drop Wb.length = z := List.drop_left' hu
    have e₃ : (u ++ z).drop (Wb.length + Z.length) = [] := by
      rw [← List.drop_drop, e₂]; exact List.drop_of_length_le (le_of_eq hz)
    have e₄ : z.take Z.length = z := List.take_of_length_le (le_of_eq hz)
    simp only [hX, e₁, e₂, e₃, e₄, List.reverse_nil, List.append_nil]
    rw [List.take_left' (by simp [hu]), List.drop_left' (by simp [hu]), List.reverse_reverse]
  have h := retireMap_mem PM hR hXm
  refine PM.ext (PM.cast h (by simp)) fun l hl => ?_
  unfold retireMap
  refine sumOver_congr dim Wb fun w hw => ?_
  have hwl : w.length = Wb.length := hw.length_eq.symm
  simp only [List.length_nil, List.drop_zero, List.take_zero, List.reverse_nil, List.append_nil, hX]
  rw [List.take_left' hwl, List.drop_left' hwl]

end Region

end SymPlGH.Decision.Even.Open
