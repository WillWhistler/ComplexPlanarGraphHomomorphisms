module

public import SymPlGH.Even.Direct.White.WhitePetalFuseNorm

/-!
# The state of a map fed by vacua, under rotation, cap and juxtaposition

See Section 14. A node of the fusion is a map `J` from the words of
its vacua to the word of its row; the state it stands for is `J` fed by the vacua,
`Σ_x J(y, x) v(x)` (`fedState`). The three steps of the elimination act on it as follows:

* rotating the first output past the input with a map carrying the vacua across `Pᵛ` multiplies the rotated state by
  the scale of the carrying map (`fedState_rot`);
* a cap at a position sums the state over the capped word (`fedState_cap`);
* juxtaposing two maps and feeding them by a map that feeds the juxtaposed vacua gives the product of the two states
  times the scale of the feeding map (`fedState_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Fed

variable {K : Type} [CommRing K] {dim : ℕ → ℕ}

/-- **The state of a map fed by vacua**: `Σ_x G(y, x) v(x)` over the assignments of the vacuum word `U`. -/
def fedState (dim : ℕ → ℕ) (U : Word) (G : List ℕ → List ℕ → K) (v : List ℕ → K) (y : List ℕ) : K :=
  sumOver dim U (fun x => G y x * v x)

/-- **The rotated state** (Section 14): the snake of `P` with a map carrying the vacua across `Pᵛ` reads the state of
`J` at the rotated assignment, times the scale of the carrying map. -/
theorem fedState_rot {U' U Q R P : Word} (dQ : Q = WordNode.dualWord P) {G GT : List ℕ → List ℕ → K}
    {v' v : List ℕ → K} {c : K} (carry : CarriesVacua dim U' Q U GT v' v c) (o : List ℕ) (vo : Valid dim (R ++ P) o) :
    fedState dim U' (fun o i => sumOver dim Q (fun z => sumOver dim U (fun u =>
        GT (z ++ u) (i ++ (o.drop R.length).reverse) * G (z.reverse ++ o.take R.length) u))) v' o =
      c * fedState dim U G v (o.drop R.length ++ o.take R.length) := by
  have vp := vo.drop_append
  have vpr : Valid dim Q (o.drop R.length).reverse := by rw [dQ]; exact valid_dualWord_reverse vp
  unfold fedState
  calc sumOver dim U' (fun i => sumOver dim Q (fun z => sumOver dim U (fun u =>
        GT (z ++ u) (i ++ (o.drop R.length).reverse) * G (z.reverse ++ o.take R.length) u)) * v' i)
      = sumOver dim Q (fun z => sumOver dim U (fun u => G (z.reverse ++ o.take R.length) u *
          sumOver dim U' (fun i => GT (z ++ u) (i ++ (o.drop R.length).reverse) * v' i))) := by
        rw [show (fun i => sumOver dim Q (fun z => sumOver dim U (fun u =>
            GT (z ++ u) (i ++ (o.drop R.length).reverse) * G (z.reverse ++ o.take R.length) u)) * v' i) =
            fun i => sumOver dim Q (fun z => sumOver dim U (fun u =>
              GT (z ++ u) (i ++ (o.drop R.length).reverse) * G (z.reverse ++ o.take R.length) u * v' i)) from
          funext fun i => by
            rw [← fuseSum_mul_right]
            exact sumOver_congr dim Q fun z _ => by rw [← fuseSum_mul_right]]
        rw [sumOver_comm]
        refine sumOver_congr dim Q fun z _ => ?_
        rw [sumOver_comm]
        refine sumOver_congr dim U fun u _ => ?_
        rw [← sumOver_mul_left]
        exact sumOver_congr dim U' fun i _ => by ring
    _ = sumOver dim Q (fun z => sumOver dim U (fun u => G (z.reverse ++ o.take R.length) u *
          (c * (if z = (o.drop R.length).reverse then 1 else 0) * v u))) :=
        sumOver_congr dim Q fun z vz => sumOver_congr dim U fun u vu => by
          rw [carry z _ u vz vpr vu]
    _ = sumOver dim Q (fun z => (if (o.drop R.length).reverse = z then 1 else 0) *
          (c * sumOver dim U (fun u => G (z.reverse ++ o.take R.length) u * v u))) := by
        refine sumOver_congr dim Q fun z _ => ?_
        rw [← sumOver_mul_left,← sumOver_mul_left]
        refine sumOver_congr dim U fun u _ => ?_
        by_cases e : z = (o.drop R.length).reverse
        · subst e; simp; ring
        · simp [e,Ne.symm e]
    _ = c * sumOver dim U (fun u => G (o.drop R.length ++ o.take R.length) u * v u) := by
        rw [MagicBlocks.sumOver_delta dim Q _ vpr,List.reverse_reverse]

/-- **The capped state** (Section 14): a cap at a position sums the state over the capped word. -/
theorem fedState_cap {U W : Word} (G : List ℕ → List ℕ → K) (v : List ℕ → K) (n : ℕ) (o : List ℕ) :
    fedState dim U (fun o i => sumOver dim W (fun x => G (o.take n ++ ((x ++ x.reverse) ++ o.drop n)) i)) v o =
      sumOver dim W (fun x => fedState dim U G v (o.take n ++ ((x ++ x.reverse) ++ o.drop n))) := by
  unfold fedState
  rw [← sumOver_comm]
  refine sumOver_congr dim U fun i _ => ?_
  rw [fuseSum_mul_right]

/-- **The juxtaposed state** (Section 14): two juxtaposed maps fed by a map that feeds their juxtaposed vacua give
the product of the two states times the scale of the feeding map. -/
theorem fedState_tensor {U₁ U₂ U V₁ : Word} {G₁ G₂ GC : List ℕ → List ℕ → K} {v₁ v₂ v : List ℕ → K} {c : K}
    (feed : FeedsVacua dim U (U₁ ++ U₂) GC v (fun x => v₁ (x.take U₁.length) * v₂ (x.drop U₁.length)) c)
    (o : List ℕ) :
    fedState dim U (fun o i => sumOver dim (U₁ ++ U₂) (fun m =>
        (G₁ (o.take V₁.length) (m.take U₁.length) * G₂ (o.drop V₁.length) (m.drop U₁.length)) * GC m i)) v o =
      c * (fedState dim U₁ G₁ v₁ (o.take V₁.length) * fedState dim U₂ G₂ v₂ (o.drop V₁.length)) := by
  unfold fedState
  calc sumOver dim U (fun i => sumOver dim (U₁ ++ U₂) (fun m =>
        (G₁ (o.take V₁.length) (m.take U₁.length) * G₂ (o.drop V₁.length) (m.drop U₁.length)) * GC m i) * v i)
      = sumOver dim (U₁ ++ U₂) (fun m =>
          (G₁ (o.take V₁.length) (m.take U₁.length) * G₂ (o.drop V₁.length) (m.drop U₁.length)) *
            sumOver dim U (fun i => GC m i * v i)) := by
        rw [show (fun i => sumOver dim (U₁ ++ U₂) (fun m =>
            (G₁ (o.take V₁.length) (m.take U₁.length) * G₂ (o.drop V₁.length) (m.drop U₁.length)) * GC m i) * v i) =
            fun i => sumOver dim (U₁ ++ U₂) (fun m =>
              (G₁ (o.take V₁.length) (m.take U₁.length) * G₂ (o.drop V₁.length) (m.drop U₁.length)) * GC m i * v i)
          from funext fun i => by rw [← fuseSum_mul_right]]
        rw [sumOver_comm]
        refine sumOver_congr dim (U₁ ++ U₂) fun m _ => ?_
        rw [← sumOver_mul_left]
        exact sumOver_congr dim U fun i _ => by ring
    _ = sumOver dim (U₁ ++ U₂) (fun m =>
          (G₁ (o.take V₁.length) (m.take U₁.length) * G₂ (o.drop V₁.length) (m.drop U₁.length)) *
            (c * (v₁ (m.take U₁.length) * v₂ (m.drop U₁.length)))) :=
        sumOver_congr dim (U₁ ++ U₂) fun m vm => by rw [feed m vm]
    _ = c * (sumOver dim U₁ (fun x => G₁ (o.take V₁.length) x * v₁ x) *
          sumOver dim U₂ (fun x => G₂ (o.drop V₁.length) x * v₂ x)) := by
        rw [sumOver_append_words,sumOver_congr dim U₁ (g := fun x => (c * (G₁ (o.take V₁.length) x * v₁ x)) *
          sumOver dim U₂ (fun x' => G₂ (o.drop V₁.length) x' * v₂ x')) (fun x vx => ?_)]
        · rw [fuseSum_mul_right,sumOver_mul_left]
          ring
        · have lx := fuseValid_length vx
          rw [← sumOver_mul_left]
          refine sumOver_congr dim U₂ fun y _ => ?_
          rw [List.take_left' lx,List.drop_left' lx]
          ring

end Fed

end SymPlGH.Record.Direct
